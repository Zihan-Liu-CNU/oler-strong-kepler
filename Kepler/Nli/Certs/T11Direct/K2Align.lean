/-
Kepler.Nli.T11Direct.K2Align — Unified `Flat56` Soundness & Alignment Bridge for `T11Direct`.

Connects the strictly zero-Mathlib `Flat56`-backed `K2Core` checker (`d = 3, 4, 5`) directly
to `K2Flat56Sound` (`k2EvalRootFlat56_sound`, `k2SlackOk56_pos`) with ZERO direct OR transitive
imports of `Kepler.Text.TaylorSecond.*` or `Kepler.Text.TaylorCert.*`!

Exports:
1. `cqrToR`, `cqr_lt_iff`, `valLit`, `evalPt`, `FoldC`, `coreLeaf_pos`.
2. Universal `checkTree_sound` for top-down guillotine cover trees with symmetry pruning.
3. Modular relative-offset `FoldC` alignment lemmas for `pushAff3`, `pushDelta`, `pushD4`,
   `pushRho`, `pushDih` (plain & Möbius `π/4`), `pushTaumFromSD`, `mkTaum3DDag`,
   `mk5405Dag4D`, `mk2314Dag4D`, `mkPade1Dag3D`, `mk7796Poly1Dag4D`, `mk7796Poly2Dag4D`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.K2Core
public import Kepler.Nli.Certs.T11Direct.PadeMatan
public import Kepler.Nli.Certs.T11Direct.K2Flat56Sound

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Kepler.Nli.T11Direct.K2Align

open Kepler.Text
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.PadeMatan
open Kepler.Nli.T11Direct.K2Flat56Sound
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 boxValidB mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact (mkFlatBox56 pRuleFlat56 pFuseNodesFlat56
  pEvalRootFlat56 pSlackOk56 FlatJet6 Tree4 SJet56 SBox56 sFuseNodes56 sRule56
  sEvalRoot56 lpLit7S56 flatBox56ToSBox)

/-! ## 1. Real interpretation of `CQR`, `valLit`, `evalPt`, `FoldC` -/

noncomputable def cqrToR (x : CQR) : ℝ :=
  (x.n : ℝ) / ((x.d : ℝ) + 1)

theorem cqr_lt_iff {a b : CQR} (h : a.lt b = true) : cqrToR a < cqrToR b := by
  unfold CQR.lt at h
  simp only [decide_eq_true_eq] at h
  unfold cqrToR
  have hda : (0 : ℝ) < (a.d : ℝ) + 1 := by positivity
  have hdb : (0 : ℝ) < (b.d : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hda hdb]
  exact_mod_cast h

private theorem qrToQ_cqrToOxQR (x : CQR) : (qrToQ (cqrToOxQR x) : ℝ) = cqrToR x := by
  unfold qrToQ cqrToOxQR cqrToR
  push_cast
  rfl

noncomputable def valLit : Nat → ℝ
  | 0 => Real.pi / 2
  | 1 => sol0
  | 2 => const1 * (25 / 13 : ℝ)
  | 3 => (1 + const1) * Real.pi
  | 4 => Real.pi / 4
  | _ => 0

/-- Pointwise real evaluation step directly on `CNode`. -/
noncomputable def evalPt {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (nd : CNode) : Option ℝ :=
  match nd.op with
  | 0 => some (cqrToR nd.p0)
  | 1 => if h : nd.a < d then some (x ⟨nd.a, h⟩) else none
  | 2 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A + B) | _, _ => none
  | 3 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A - B) | _, _ => none
  | 4 => match idxGetC prev nd.a, idxGetC prev nd.b with
         | some A, some B => some (A * B) | _, _ => none
  | 5 => match idxGetC prev nd.a with | some A => some A⁻¹ | none => none
  | 6 => match idxGetC prev nd.a with | some A => some (Real.sqrt A) | none => none
  | 7 => if nd.a < 5 then some (valLit nd.a) else none
  | 11 => match idxGetC prev nd.a with | some A => some (Real.arctan A) | none => none
  | _ => none

/-- Polymorphic option fold over `List α`. -/
def FoldC {α β : Type} (step : List β → α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc
  | nd :: rest, acc => match step acc nd with
    | none => none
    | some v => FoldC step rest (v :: acc)

/-! ## 2. Polymorphic `{d : Nat}` `Flat56` leaf soundness (`coreLeaf_pos`) -/

private def pad6d {d : Nat} (x : Fin d → ℝ) : Fin 6 → ℝ :=
  fun i => if h : i.val < d then x ⟨i.val, h⟩ else 0

private theorem mem_finToBox6 {d : Nat} {lo hi : Fin d → CQR} {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i)) :
    boxMem6 (finToBox6 lo hi) (pad6d x) := by
  intro i
  fin_cases i <;>
    (dsimp only [finToBox6, finToVec6, vec6, pad6d]
     split_ifs with h
     · rw [qrToQ_cqrToOxQR, qrToQ_cqrToOxQR]; exact hx ⟨_, h⟩
     · norm_num [qrToQ, OxI.dZero])

private theorem nthOptF_some_of_lt {α : Type} :
    ∀ (l : List α) (k : Nat), k < l.length → ∃ v, nthOptF l k = some v
  | [], _, hk => by simp at hk
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: xs, k + 1, hk => nthOptF_some_of_lt xs k (by simp at hk; omega)

private theorem idxGetF_some_of_lt {α : Type} (l : List α) {i : Nat} (hi : i < l.length) :
    ∃ v, idxGetF l i = some v :=
  nthOptF_some_of_lt l (l.length - 1 - i) (by omega)

private theorem idxGetF_cons_lt {α : Type} (v : α) (l : List α) {k : Nat} (hk : k < l.length) :
    idxGetF (v :: l) k = idxGetF l k := by
  unfold idxGetF
  have hsub : (v :: l).length - 1 - k = (l.length - 1 - k) + 1 := by simp; omega
  rw [hsub]; rfl

private theorem idxGetF_cons_self {α : Type} (v : α) (l : List α) :
    idxGetF (v :: l) l.length = some v := by
  unfold idxGetF; simp [nthOptF]

private theorem idxGetC_cons_lt_aux {α : Type} (v : α) (l : List α) {k : Nat} (hk : k < l.length) :
    idxGetC (v :: l) k = idxGetC l k := by
  unfold idxGetC
  have hsub : (v :: l).length - 1 - k = (l.length - 1 - k) + 1 := by simp; omega
  rw [hsub]; rfl

private theorem idxGetC_cons_self_aux {α : Type} (v : α) (l : List α) :
    idxGetC (v :: l) l.length = some v := by
  unfold idxGetC; simp [nthOptC]

private theorem foldF_append {α β : Type} (step : List β → α → Option β)
    (l₁ l₂ : List α) (acc mid out : List β)
    (h1 : FoldF step l₁ acc = some mid) (h2 : FoldF step l₂ mid = some out) :
    FoldF step (l₁ ++ l₂) acc = some out := by
  induction l₁ generalizing acc with
  | nil => simp only [List.nil_append, FoldF, Option.some.injEq] at h1 ⊢; subst h1; exact h2
  | cons a rest ih =>
    simp only [List.cons_append, FoldF] at h1 ⊢
    cases h : step acc a with
    | none => simp [h] at h1
    | some v => simp only [h] at h1; exact ih (v :: acc) h1

private theorem pFuse_evalPt_align {d : Nat} (hd : d ≤ 6) (sbox : Kepler.Nli.Engines.LpCompact.SBox56)
    (x : Fin d → ℝ) :
    ∀ (nodes : List CNode) (len : Nat) (pre : Tree4 SJet56) (last : Option SJet56)
      (acc : List ((Fin 6 → ℝ) → ℝ)) (prev : List ℝ)
      (out : SJet56) (outP : List ℝ),
      len = acc.length →
      acc.length = prev.length + 2 →
      idxGetF acc 0 = some (fun _ => Real.pi) →
      idxGetF acc 1 = some (fun _ => sol0) →
      (∀ k < prev.length, idxGetC prev k = (idxGetF acc (k + 2)).map (fun f => f (pad6d x))) →
      sFuseNodes56 false lpLit7S56 sbox (nodes.map (cNodeToOx6D d)) len pre last = some out →
      FoldC (evalPt x) nodes prev = some outP →
      ∃ outF, FoldF evalFlatFunI (nodes.map (cNodeToOx6D d)) acc = some outF ∧
        outF.length = outP.length + 2 ∧
        (∀ k < outP.length, idxGetC outP k = (idxGetF outF (k + 2)).map (fun f => f (pad6d x)))
  | [], _, _, _, acc, prev, _, outP, _, hl2, _, _, hinv, _, hpt => by
      simp only [FoldC, Option.some.injEq] at hpt; subst hpt
      exact ⟨acc, rfl, hl2, hinv⟩
  | nd :: rest, len, pre, _, acc, prev, out, outP, hlen, hl2, h0, h1, hinv, hfuse, hpt => by
      simp only [List.map_cons, sFuseNodes56] at hfuse
      split at hfuse
      · rename_i hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hkids := hok.2
        cases hR : sRule56 false lpLit7S56 sbox pre (cNodeToOx6D d nd) with
        | none => simp [hR] at hfuse
        | some R =>
          simp only [hR] at hfuse
          simp only [FoldC] at hpt
          cases hv : evalPt x prev nd with
          | none => simp [hv] at hpt
          | some v =>
            simp only [hv] at hpt
            have hstep : ∃ fr, evalFlatFunI acc (cNodeToOx6D d nd) = some fr ∧ fr (pad6d x) = v := by
              rcases nd with ⟨op, a, b, p0, p1, p2, p3⟩
              match op with
              | 0 =>
                simp only [evalPt, Option.some.injEq] at hv; subst hv
                exact ⟨fun _ => (qrToQ (cqrToOxQR p0) : ℝ), rfl, qrToQ_cqrToOxQR p0⟩
              | 1 =>
                unfold cNodeToOx6D at hR ⊢
                dsimp only at hR ⊢
                by_cases ha : a < d
                · simp only [ha, ↓reduceIte] at hR ⊢
                  simp only [evalPt, ha, ↓reduceDIte, Option.some.injEq] at hv; subst hv
                  have ha6 : a < 6 := by omega
                  refine ⟨fun z => z ⟨a, ha6⟩, ?_, ?_⟩
                  · simp [evalFlatFunI, mk2, ha6]
                  · simp [pad6d, ha]
                · simp only [ha, ↓reduceIte] at hR
                  simp [sRule56, mk7, Kepler.Nli.Engines.LpCompact.lpLit7S56] at hR
              | 2 =>
                have hka : a < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                have hkb : b < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa⟩ := idxGetF_some_of_lt acc (i := a + 2) (by omega)
                obtain ⟨fb, hfb⟩ := idxGetF_some_of_lt acc (i := b + 2) (by omega)
                have haP := hinv a hka; rw [hfa] at haP
                have hbP := hinv b hkb; rw [hfb] at hbP
                simp only [evalPt, haP, hbP, Option.map_some, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => fa z + fb z, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa, hfb], rfl⟩
              | 3 =>
                have hka : a < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                have hkb : b < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa⟩ := idxGetF_some_of_lt acc (i := a + 2) (by omega)
                obtain ⟨fb, hfb⟩ := idxGetF_some_of_lt acc (i := b + 2) (by omega)
                have haP := hinv a hka; rw [hfa] at haP
                have hbP := hinv b hkb; rw [hfb] at hbP
                simp only [evalPt, haP, hbP, Option.map_some, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => fa z - fb z, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa, hfb], rfl⟩
              | 4 =>
                have hka : a < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                have hkb : b < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa⟩ := idxGetF_some_of_lt acc (i := a + 2) (by omega)
                obtain ⟨fb, hfb⟩ := idxGetF_some_of_lt acc (i := b + 2) (by omega)
                have haP := hinv a hka; rw [hfa] at haP
                have hbP := hinv b hkb; rw [hfb] at hbP
                simp only [evalPt, haP, hbP, Option.map_some, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => fa z * fb z, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa, hfb], rfl⟩
              | 5 =>
                have hka : a < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa⟩ := idxGetF_some_of_lt acc (i := a + 2) (by omega)
                have haP := hinv a hka; rw [hfa] at haP
                simp only [evalPt, haP, Option.map_some, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => (fa z)⁻¹, by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa], rfl⟩
              | 6 =>
                have hka : a < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mks, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa⟩ := idxGetF_some_of_lt acc (i := a + 2) (by omega)
                have haP := hinv a hka; rw [hfa] at haP
                simp only [evalPt, haP, Option.map_some, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => Real.sqrt (fa z), by simp [cNodeToOx6D, evalFlatFunI, mks, hfa], rfl⟩
              | 7 =>
                match a with
                | 0 =>
                  simp only [evalPt, show (0 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv
                  exact ⟨fun _ => Real.pi / 2, rfl, rfl⟩
                | 1 =>
                  simp only [evalPt, show (1 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv
                  exact ⟨fun _ => sol0, rfl, rfl⟩
                | 2 =>
                  simp only [evalPt, show (2 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv
                  exact ⟨fun _ => (25 / 13 : ℝ) * const1, rfl, by ring⟩
                | 3 =>
                  simp only [evalPt, show (3 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv
                  exact ⟨fun _ => Real.pi + sol0,
                    by simp [cNodeToOx6D, evalFlatFunI, mk2, h0, h1],
                    one_add_const1_mul_pi.symm⟩
                | 4 =>
                  simp only [evalPt, show (4 : Nat) < 5 by decide, ↓reduceIte, valLit, Option.some.injEq] at hv; subst hv
                  exact ⟨fun _ => Real.pi / 4, rfl, rfl⟩
                | _ + 5 =>
                  simp [cNodeToOx6D, sRule56, mk7, Kepler.Nli.Engines.LpCompact.lpLit7S56] at hR
              | 11 =>
                have hka : a < prev.length := by
                  simp [cNodeToOx6D, OxI.pKidsOK, mk2, hlen, hl2] at hkids; omega
                obtain ⟨fa, hfa⟩ := idxGetF_some_of_lt acc (i := a + 2) (by omega)
                have haP := hinv a hka; rw [hfa] at haP
                simp only [evalPt, haP, Option.map_some, Option.some.injEq] at hv; subst hv
                exact ⟨fun z => Real.arctan (fa z), by simp [cNodeToOx6D, evalFlatFunI, mk2, hfa], rfl⟩
              | 8 | 9 | 10 | _ + 12 =>
                simp [cNodeToOx6D, sRule56, mk7, Kepler.Nli.Engines.LpCompact.lpLit7S56] at hR
            obtain ⟨fr, hfr, hfrv⟩ := hstep
            have h0' : idxGetF (fr :: acc) 0 = some (fun _ => Real.pi) := by
              rw [idxGetF_cons_lt _ _ (by omega)]; exact h0
            have h1' : idxGetF (fr :: acc) 1 = some (fun _ => sol0) := by
              rw [idxGetF_cons_lt _ _ (by omega)]; exact h1
            have hinv' : ∀ k < (v :: prev).length,
                idxGetC (v :: prev) k = (idxGetF (fr :: acc) (k + 2)).map (fun f => f (pad6d x)) := by
              intro k hk
              simp only [List.length_cons] at hk
              by_cases hkeq : k = prev.length
              · subst hkeq
                rw [idxGetC_cons_self_aux, show prev.length + 2 = acc.length from hl2.symm,
                    idxGetF_cons_self, Option.map_some, hfrv]
              · have hklt : k < prev.length := by omega
                rw [idxGetC_cons_lt_aux _ _ hklt, idxGetF_cons_lt _ _ (by omega)]
                exact hinv k hklt
            obtain ⟨outF, houtF, hlenF, hinvF⟩ :=
              pFuse_evalPt_align hd sbox x rest (len + 1) _ (some R) (fr :: acc) (v :: prev) out outP
                (by simp [hlen]) (by simp [hl2]) h0' h1' hinv' hfuse hpt
            exact ⟨outF, by simp only [List.map_cons, FoldF, hfr]; exact houtF, hlenF, hinvF⟩
      · cases hfuse

/-- Polymorphic `{d : Nat}` pointwise leaf positivity from `cCheckFlat56`. -/
theorem coreLeaf_pos {d : Nat} (lo hi : Fin d → CQR) (nodes : List CNode)
    (hchk : cCheckFlat56 lo hi nodes = true)
    (x : Fin d → ℝ)
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i))
    {v : ℝ} {vs : List ℝ}
    (hpt : FoldC (evalPt x) nodes [] = some (v :: vs)) :
    0 < v := by
  unfold cCheckFlat56 at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hd, hv⟩, hbody⟩ := hchk
  set b := finToBox6 lo hi
  set fb := mkFlatBox56 b
  cases heval : pEvalRootFlat56 fb (cNodesToOx6 d nodes) with
  | none => simp [heval] at hbody
  | some root =>
    simp only [heval] at hbody
    have hwalk : ∃ sroot, sFuseNodes56 false lpLit7S56 (flatBox56ToSBox fb) (cNodesToOx6 d nodes) 0 .empty none = some sroot := by
      unfold pEvalRootFlat56 sEvalRoot56 at heval
      cases hw : sFuseNodes56 false lpLit7S56 (flatBox56ToSBox fb) (cNodesToOx6 d nodes) 0 .empty none with
      | none => simp [hw] at heval
      | some sr => exact ⟨sr, rfl⟩
    obtain ⟨sroot, hwalk⟩ := hwalk
    -- Unroll the 2-node prefix `[mk7 2, mk7 3]` in `sFuseNodes56`
    have hpre2 : ∃ pre2 last2,
        sFuseNodes56 false lpLit7S56 (flatBox56ToSBox fb) (nodes.map (cNodeToOx6D d)) 2 pre2 last2 = some sroot := by
      unfold cNodesToOx6 at hwalk
      simp only [List.cons_append, List.nil_append, sFuseNodes56, OxI.pKidsOK, mk7,
        sRule56, Kepler.Nli.Engines.LpCompact.lpLit7S56] at hwalk
      exact ⟨_, _, hwalk⟩
    obtain ⟨pre2, last2, hfuseRest⟩ := hpre2
    let acc2 : List ((Fin 6 → ℝ) → ℝ) := [fun _ => sol0, fun _ => Real.pi]
    have hfold2 : FoldF evalFlatFunI [mk7 2, mk7 3] [] = some acc2 := rfl
    obtain ⟨outF, houtF, hlenF, hinvF⟩ :=
      pFuse_evalPt_align hd (flatBox56ToSBox fb) x nodes 2 pre2 last2 acc2 [] sroot (v :: vs)
        rfl rfl rfl rfl (fun k hk => by simp at hk) hfuseRest hpt
    cases outF with
    | nil => simp at hlenF
    | cons ff fs =>
      have hff_eq : ff (pad6d x) = v := by
        have hk := hinvF vs.length (by simp)
        rw [idxGetC_cons_self_aux] at hk
        have hfs : vs.length + 2 = fs.length := by simp at hlenF; omega
        rw [hfs, idxGetF_cons_self, Option.map_some] at hk
        exact (Option.some.inj hk).symm
      have hfoldAll : FoldF evalFlatFunI (cNodesToOx6 d nodes) [] = some (ff :: fs) :=
        foldF_append evalFlatFunI [mk7 2, mk7 3] (nodes.map (cNodeToOx6D d)) [] acc2 (ff :: fs)
          hfold2 houtF
      have hAE := k2EvalRootFlat56_sound hv hfoldAll heval
      have hpos := k2SlackOk56_pos hv hAE hbody (pad6d x) (mem_finToBox6 hx)
      rwa [hff_eq] at hpos

/-! ## 3. Universal `checkTree_sound` for top-down guillotine cover trees -/

def symHolds {d : Nat} (sm : SymMode) (x : Fin d → ℝ) : Prop :=
  match sm with
  | .none => True
  | .ord12 => ∀ (h0 : 0 < d) (h1 : 1 < d), x ⟨0, h0⟩ ≤ x ⟨1, h1⟩
  | .ord23 => ∀ (h1 : 1 < d) (h2 : 2 < d), x ⟨1, h1⟩ ≤ x ⟨2, h2⟩
  | .ord123 =>
      (∀ (h0 : 0 < d) (h1 : 1 < d), x ⟨0, h0⟩ ≤ x ⟨1, h1⟩) ∧
      (∀ (h1 : 1 < d) (h2 : 2 < d), x ⟨1, h1⟩ ≤ x ⟨2, h2⟩)

theorem checkTree_sound {d : Nat} (mkDag : Nat → SqHint → List CNode) (sm : SymMode)
    (lo hi : Fin d → CQR) (t : CTree d)
    (hchk : checkTree mkDag sm lo hi t = true)
    (x : Fin d → ℝ)
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i))
    (hsym : symHolds sm x) :
    ∃ tag sq, ∀ v vs, FoldC (evalPt x) (mkDag tag sq) [] = some (v :: vs) → 0 < v := by
  induction t generalizing lo hi with
  | sym i j =>
    dsimp only [checkTree] at hchk
    rw [Bool.and_eq_true] at hchk
    have hlt : cqrToR (hi j) < cqrToR (lo i) := cqr_lt_iff hchk.2
    have hi_le := (hx i).1
    have hj_le := (hx j).2
    have hij : x i ≤ x j := by
      cases sm with
      | none => simp [symAllowed] at hchk
      | ord12 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h0d : 0 < d := by omega
        have h1d : 1 < d := by omega
        have h0 : i = ⟨0, h0d⟩ := Fin.ext hchk.1.1
        have h1 : j = ⟨1, h1d⟩ := Fin.ext hchk.1.2
        rw [h0, h1]; exact hsym h0d h1d
      | ord23 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h1d : 1 < d := by omega
        have h2d : 2 < d := by omega
        have h1 : i = ⟨1, h1d⟩ := Fin.ext hchk.1.1
        have h2 : j = ⟨2, h2d⟩ := Fin.ext hchk.1.2
        rw [h1, h2]; exact hsym h1d h2d
      | ord123 =>
        simp only [symAllowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk.1 with ⟨hi0, hj1⟩ | ⟨hi1, hj2⟩
        · have h0d : 0 < d := by omega
          have h1d : 1 < d := by omega
          have h0 : i = ⟨0, h0d⟩ := Fin.ext hi0
          have h1 : j = ⟨1, h1d⟩ := Fin.ext hj1
          rw [h0, h1]; exact hsym.1 h0d h1d
        · have h1d : 1 < d := by omega
          have h2d : 2 < d := by omega
          have h1 : i = ⟨1, h1d⟩ := Fin.ext hi1
          have h2 : j = ⟨2, h2d⟩ := Fin.ext hj2
          rw [h1, h2]; exact hsym.2 h1d h2d
    linarith
  | leaf tag _ _ sq =>
    dsimp only [checkTree] at hchk
    exact ⟨tag, sq, fun v vs hpt => coreLeaf_pos lo hi (mkDag tag sq) hchk x hx hpt⟩
  | split axis mid l r ihl ihr =>
    dsimp only [checkTree] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases le_total (x axis) (cqrToR mid) with hle | hge
    · refine ihl lo (updFin hi axis mid) hchk.1 (fun i => ?_)
      unfold updFin; by_cases h : i = axis
      · subst h; rw [if_pos rfl]; exact ⟨(hx i).1, hle⟩
      · rw [if_neg h]; exact hx i
    · refine ihr (updFin lo axis mid) hi hchk.2 (fun i => ?_)
      unfold updFin; by_cases h : i = axis
      · subst h; rw [if_pos rfl]; exact ⟨hge, (hx i).2⟩
      · rw [if_neg h]; exact hx i

/-! ## 5. Composable relative-offset `FoldC` alignment lemmas -/

theorem FoldC_append {α β : Type} (step : List β → α → Option β)
    (l₁ l₂ : List α) (acc mid : List β)
    (h1 : FoldC step l₁ acc = some mid) :
    FoldC step (l₁ ++ l₂) acc = FoldC step l₂ mid := by
  induction l₁ generalizing acc with
  | nil => simp only [FoldC, Option.some.injEq] at h1; subst h1; rfl
  | cons a as ih =>
    simp only [List.cons_append, FoldC] at h1 ⊢
    cases hs : step acc a with
    | none => simp [hs] at h1
    | some v => simp only [hs] at h1; exact ih (v :: acc) h1

theorem FoldC_append_of {α β : Type} (step : List β → α → Option β)
    {l₁ l₁' l₂ : List α} {acc mid : List β} (heq : l₁ = l₁')
    (h1 : FoldC step l₁' acc = some mid) :
    FoldC step (l₁ ++ l₂) acc = FoldC step l₂ mid := by
  subst heq; exact FoldC_append step l₁ l₂ acc mid h1

theorem idxGetC_cons_self {β : Type} (v : β) (l : List β) :
    idxGetC (v :: l) l.length = some v := by
  unfold idxGetC
  simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, nthOptC]

theorem idxGetC_cons_self' {β : Type} (v : β) (l : List β) {k : Nat}
    (hk : k ≤ l.length ∧ l.length ≤ k) :
    idxGetC (v :: l) k = some v := by
  have heq : k = l.length := by omega
  subst heq; exact idxGetC_cons_self v l

theorem idxGetC_cons_lt {β : Type} (v : β) (l : List β) {k : Nat} (hk : k < l.length) :
    idxGetC (v :: l) k = idxGetC l k := by
  unfold idxGetC
  have h1 : (v :: l).length - 1 - k = (l.length - 1 - k) + 1 := by simp; omega
  rw [h1]; rfl

/-- Real evaluation of an `Aff3` linear form. -/
noncomputable def evalAff3 (a : Aff3) (y1 y2 y3 : ℝ) : ℝ :=
  cqrToR a.c0 + cqrToR a.c1 * y1 + cqrToR a.c2 * y2 + cqrToR a.c3 * y3

theorem FoldC_pushAff3 {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (v0 v1 v2 : Nat) (y1 y2 y3 : ℝ) (c0 c1 c2 c3 : CQR)
    (hv0 : v0 < prev.length) (hv1 : v1 < prev.length) (hv2 : v2 < prev.length)
    (h0 : idxGetC prev v0 = some y1) (h1 : idxGetC prev v1 = some y2) (h2 : idxGetC prev v2 = some y3) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushAff3 prev.length v0 v1 v2 c0 c1 c2 c3) prev = some out ∧
      out.length = prev.length + 10 ∧
      idxGetC out (prev.length + 9) = some (cqrToR c0 + cqrToR c1 * y1 + cqrToR c2 * y2 + cqrToR c3 * y3) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushAff3
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nCst, nMul, nAdd, idxGetC_cons_lt, idxGetC_cons_self', h0, h1, h2]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

theorem FoldC_pushDelta {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (i1 i2 i3 i4 i5 i6 : Nat) (x1 x2 x3 x4 x5 x6 : ℝ)
    (hi1 : i1 < prev.length) (hi2 : i2 < prev.length) (hi3 : i3 < prev.length)
    (hi4 : i4 < prev.length) (hi5 : i5 < prev.length) (hi6 : i6 < prev.length)
    (h1 : idxGetC prev i1 = some x1) (h2 : idxGetC prev i2 = some x2) (h3 : idxGetC prev i3 = some x3)
    (h4 : idxGetC prev i4 = some x4) (h5 : idxGetC prev i5 = some x5) (h6 : idxGetC prev i6 = some x6) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushDelta prev.length i1 i2 i3 i4 i5 i6) prev = some out ∧
      out.length = prev.length + 35 ∧
      idxGetC out (prev.length + 34) = some (deltaX x1 x2 x3 x4 x5 x6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushDelta
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self', h1, h2, h3, h4, h5, h6]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]; congr 1; unfold deltaX; ring
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

theorem FoldC_pushD4 {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (i1 i2 i3 i4 i5 i6 : Nat) (a1 a2 a3 a4 a5 a6 : ℝ)
    (hi1 : i1 < prev.length) (hi2 : i2 < prev.length) (hi3 : i3 < prev.length)
    (hi4 : i4 < prev.length) (hi5 : i5 < prev.length) (hi6 : i6 < prev.length)
    (h1 : idxGetC prev i1 = some a1) (h2 : idxGetC prev i2 = some a2) (h3 : idxGetC prev i3 = some a3)
    (h4 : idxGetC prev i4 = some a4) (h5 : idxGetC prev i5 = some a5) (h6 : idxGetC prev i6 = some a6) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushD4 prev.length i1 i2 i3 i4 i5 i6) prev = some out ∧
      out.length = prev.length + 16 ∧
      idxGetC out (prev.length + 15) = some (deltaX4 a1 a2 a3 a4 a5 a6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushD4
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
     h1, h2, h3, h4, h5, h6, h2R]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]; congr 1; unfold deltaX4; ring
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

theorem FoldC_pushRho {d : Nat} (x : Fin d → ℝ) (prev : List ℝ) (iy : Nat) (y : ℝ)
    (hiy : iy < prev.length) (hy : idxGetC prev iy = some y) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushRho prev.length iy) prev = some out ∧
      out.length = prev.length + 6 ∧
      idxGetC out (prev.length + 5) = some (rhoICD_t11 y) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  unfold pushRho
  have h1R : cqrToR cOne = (1 : ℝ) := by norm_num [cqrToR, cOne]
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
  simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
    [FoldC, evalPt, nCst, nSub, nLit, nMul, nAdd, idxGetC_cons_lt, idxGetC_cons_self',
     hy, h1R, h2R, show (2 : Nat) < 5 by omega, ↓reduceIte, valLit]
  refine ⟨_, rfl, by simp, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]; congr 1; rw [rhoICD_eq_cLy]
  · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

/-- Side condition for Möbius `π/4` shift soundness (`True` for `.plain`). -/
def dihModeOK (m : DihMode) (d4 denom : ℝ) : Prop :=
  match m with
  | .plain => True
  | .mobiusPos => 0 < -d4 + denom
  | .mobiusNeg => 0 < denom + d4

theorem FoldC_pushDih {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (id4 iy isD : Nat) (d4 y sD : ℝ) (mode : DihMode)
    (hid4 : id4 < prev.length) (hiy : iy < prev.length) (hisD : isD < prev.length)
    (hd4 : idxGetC prev id4 = some d4) (hy : idxGetC prev iy = some y)
    (hsD : idxGetC prev isD = some sD)
    (hden : 0 < 2 * y * sD) (hm : dihModeOK mode d4 (2 * y * sD)) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushDih prev.length id4 iy isD mode) prev = some out ∧
      out.length = prev.length + pushDihLen mode ∧
      idxGetC out (prev.length + pushDihLen mode - 1) =
        some (Real.pi / 2 + Real.arctan (-d4 / (2 * y * sD))) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
  have h2R : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
  cases mode with
  | plain =>
    unfold pushDih pushDihLen
    simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
      [FoldC, evalPt, nCst, nMul, nSub, nInv, nAtan, nLit, nAdd,
       idxGetC_cons_lt, idxGetC_cons_self', hd4, hy, hsD, h0R, h2R,
       show (0 : Nat) < 5 by omega, ↓reduceIte, valLit]
    refine ⟨_, rfl, by simp, ?_, ?_⟩
    · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
      congr 1; simp only [zero_sub, div_eq_mul_inv, mul_assoc]
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]
  | mobiusPos =>
    unfold pushDih pushDihLen
    simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
      [FoldC, evalPt, nCst, nMul, nSub, nInv, nAtan, nLit, nAdd,
       idxGetC_cons_lt, idxGetC_cons_self', hd4, hy, hsD, h0R, h2R,
       show (0 : Nat) < 5 by omega, show (4 : Nat) < 5 by omega, ↓reduceIte, valLit]
    refine ⟨_, rfl, by simp, ?_, ?_⟩
    · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
      congr 1
      have hmb := arctan_mobiusPos (a := -d4) (b := 2 * y * sD) hden hm
      rw [hmb]
      have harg : (0 - d4 - 2 * (y * sD)) * (0 - d4 + 2 * (y * sD))⁻¹ =
          (-d4 - 2 * y * sD) / (-d4 + 2 * y * sD) := by
        rw [div_eq_mul_inv]; ring
      rw [harg]; ring
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]
  | mobiusNeg =>
    unfold pushDih pushDihLen
    simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only
      [FoldC, evalPt, nCst, nMul, nSub, nInv, nAtan, nLit, nAdd,
       idxGetC_cons_lt, idxGetC_cons_self', hd4, hy, hsD, h0R, h2R,
       show (0 : Nat) < 5 by omega, show (4 : Nat) < 5 by omega, ↓reduceIte, valLit]
    refine ⟨_, rfl, by simp, ?_, ?_⟩
    · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons]; omega)]
      congr 1
      have hm' : 0 < 2 * y * sD - (-d4) := by linarith [show 0 < 2 * y * sD + d4 from hm]
      have hmb := arctan_mobiusNeg (a := -d4) (b := 2 * y * sD) hden hm'
      rw [hmb]
      have harg : (0 - d4 + 2 * (y * sD)) * (2 * (y * sD) + d4)⁻¹ =
          (-d4 + 2 * y * sD) / (2 * y * sD - -d4) := by
        rw [div_eq_mul_inv]; ring
      rw [harg]; ring
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons]; omega)) only [idxGetC_cons_lt]

/-- Composed `FoldC` alignment for `pushTaumFromSD` (works for BOTH 3D and 4D!). -/
theorem FoldC_pushTaumFromSD {d : Nat} (x : Fin d → ℝ) (prev : List ℝ)
    (iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6 isD : Nat)
    (y1 y2 y3 y4 y5 y6 : ℝ) (m1 m2 m3 : DihMode)
    (hiy1 : iy1 < prev.length) (hiy2 : iy2 < prev.length) (hiy3 : iy3 < prev.length)
    (hix1 : ix1 < prev.length) (hix2 : ix2 < prev.length) (hix3 : ix3 < prev.length)
    (hix4 : ix4 < prev.length) (hix5 : ix5 < prev.length) (hix6 : ix6 < prev.length)
    (hisD : isD < prev.length)
    (hy1g : idxGetC prev iy1 = some y1) (hy2g : idxGetC prev iy2 = some y2)
    (hy3g : idxGetC prev iy3 = some y3)
    (hx1g : idxGetC prev ix1 = some (y1 * y1)) (hx2g : idxGetC prev ix2 = some (y2 * y2))
    (hx3g : idxGetC prev ix3 = some (y3 * y3)) (hx4g : idxGetC prev ix4 = some (y4 * y4))
    (hx5g : idxGetC prev ix5 = some (y5 * y5)) (hx6g : idxGetC prev ix6 = some (y6 * y6))
    (hsDg : idxGetC prev isD = some (Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
    (hm1 : dihModeOK m1 (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hm2 : dihModeOK m2 (deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6))))
    (hm3 : dihModeOK m3 (deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)))) :
    ∃ out : List ℝ,
      FoldC (evalPt x) (pushTaumFromSD prev.length iy1 iy2 iy3 ix1 ix2 ix3 ix4 ix5 ix6 isD m1 m2 m3) prev =
        some out ∧
      out.length = prev.length + pushTaumLen m1 m2 m3 ∧
      idxGetC out (prev.length + pushTaumLen m1 m2 m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) ∧
      (∀ k < prev.length, idxGetC out k = idxGetC prev k) := by
  set D := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
  set sD := Real.sqrt D
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD
  obtain ⟨a1, hf1, hl1, gd1, fr1⟩ := FoldC_pushD4 x prev ix1 ix2 ix3 ix4 ix5 ix6 _ _ _ _ _ _
    hix1 hix2 hix3 hix4 hix5 hix6 hx1g hx2g hx3g hx4g hx5g hx6g
  obtain ⟨a2, hf2, hl2, gd2, fr2⟩ := FoldC_pushD4 x a1 ix2 ix3 ix1 ix5 ix6 ix4 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr1 _ hix2]; exact hx2g) (by rw [fr1 _ hix3]; exact hx3g)
    (by rw [fr1 _ hix1]; exact hx1g) (by rw [fr1 _ hix5]; exact hx5g)
    (by rw [fr1 _ hix6]; exact hx6g) (by rw [fr1 _ hix4]; exact hx4g)
  obtain ⟨a3, hf3, hl3, gd3, fr3⟩ := FoldC_pushD4 x a2 ix3 ix1 ix2 ix6 ix4 ix5 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ hix3]; exact hx3g)
    (by rw [fr2 _ (by omega), fr1 _ hix1]; exact hx1g)
    (by rw [fr2 _ (by omega), fr1 _ hix2]; exact hx2g)
    (by rw [fr2 _ (by omega), fr1 _ hix6]; exact hx6g)
    (by rw [fr2 _ (by omega), fr1 _ hix4]; exact hx4g)
    (by rw [fr2 _ (by omega), fr1 _ hix5]; exact hx5g)
  obtain ⟨a4, hf4, hl4, gr1, fr4⟩ := FoldC_pushRho x a3 iy1 y1 (by omega)
    (by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy1]; exact hy1g)
  obtain ⟨a5, hf5, hl5, gr2, fr5⟩ := FoldC_pushRho x a4 iy2 y2 (by omega)
    (by rw [fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy2]; exact hy2g)
  obtain ⟨a6, hf6, hl6, gr3, fr6⟩ := FoldC_pushRho x a5 iy3 y3 (by omega)
    (by rw [fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy3]; exact hy3g)
  obtain ⟨a7, hf7, hl7, gh1, fr7⟩ := FoldC_pushDih x a6 (prev.length + 15) iy1 isD _ y1 sD m1
    (by omega) (by omega) (by omega)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact gd1)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy1]; exact hy1g)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hisD]; exact hsDg)
    (by positivity) hm1
  obtain ⟨a8, hf8, hl8, gh2, fr8⟩ := FoldC_pushDih x a7 (prev.length + 31) iy2 isD _ y2 sD m2
    (by omega) (by omega) (by omega)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega)]; simpa [hl1] using gd2)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy2]; exact hy2g)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hisD]; exact hsDg)
    (by positivity) hm2
  obtain ⟨a9, hf9, hl9, gh3, fr9⟩ := FoldC_pushDih x a8 (prev.length + 47) iy3 isD _ y3 sD m3
    (by omega) (by omega) (by omega)
    (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; simpa [hl2, hl1] using gd3)
    (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hiy3]; exact hy3g)
    (by rw [fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hisD]; exact hsDg)
    (by positivity) hm3
  -- Normalize length arithmetic for tail
  have hL9 : a9.length = prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 := by omega
  have gR1 : idxGetC a9 (prev.length + 53) = some (rhoICD_t11 y1) := by
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega)]
    simpa [hl3, hl2, hl1] using gr1
  have gR2 : idxGetC a9 (prev.length + 59) = some (rhoICD_t11 y2) := by
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega)]
    simpa [hl4, hl3, hl2, hl1] using gr2
  have gR3 : idxGetC a9 (prev.length + 65) = some (rhoICD_t11 y3) := by
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega)]
    simpa [hl5, hl4, hl3, hl2, hl1] using gr3
  have gH1 : idxGetC a9 (prev.length + 66 + pushDihLen m1 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) / (2 * y1 * sD))) := by
    rw [fr9 _ (by omega), fr8 _ (by omega)]
    have hidx : prev.length + 66 + pushDihLen m1 - 1 = a6.length + pushDihLen m1 - 1 := by omega
    rw [hidx]; exact gh1
  have gH2 : idxGetC a9 (prev.length + 66 + pushDihLen m1 + pushDihLen m2 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) / (2 * y2 * sD))) := by
    rw [fr9 _ (by omega)]
    have hidx : prev.length + 66 + pushDihLen m1 + pushDihLen m2 - 1 = a7.length + pushDihLen m2 - 1 := by omega
    rw [hidx]; exact gh2
  have gH3 : idxGetC a9 (prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) / (2 * y3 * sD))) := by
    have hidx : prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1 = a8.length + pushDihLen m3 - 1 := by omega
    rw [hidx]; exact gh3
  -- Assemble all 10 chunks cleanly (without rewriting offsets inside later chunks!)
  unfold pushTaumFromSD pushTaumLen
  simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf1]
  rw [FoldC_append_of _ (congrArg (fun o => pushD4 o ix2 ix3 ix1 ix5 ix6 ix4) (by omega)) hf2]
  rw [FoldC_append_of _ (congrArg (fun o => pushD4 o ix3 ix1 ix2 ix6 ix4 ix5) (by omega)) hf3]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o iy1) (by omega)) hf4]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o iy2) (by omega)) hf5]
  rw [FoldC_append_of _ (congrArg (fun o => pushRho o iy3) (by omega)) hf6]
  rw [FoldC_append_of _ (congrArg (fun o => pushDih o (prev.length + 15) iy1 isD m1) (by omega)) hf7]
  have hf8' : FoldC (evalPt x) (pushDih (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1) (prev.length + 16 + 15) iy2 isD m2) a7 = some a8 := by
    have h1 : prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 = a7.length := by omega
    have h2 : prev.length + 16 + 15 = prev.length + 31 := by omega
    rw [h1, h2]; exact hf8
  have hf9' : FoldC (evalPt x) (pushDih (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2) (prev.length + 16 + 16 + 15) iy3 isD m3) a8 = some a9 := by
    have h1 : prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 = a8.length := by omega
    have h2 : prev.length + 16 + 16 + 15 = prev.length + 47 := by omega
    rw [h1, h2]; exact hf9
  rw [FoldC_append _ _ _ _ _ hf8']
  rw [FoldC_append _ _ _ _ _ hf9']
  -- Evaluate the 7-node tail
  have hPos1 : 0 < pushDihLen m1 := by cases m1 <;> decide
  have hPos2 : 0 < pushDihLen m2 := by cases m2 <;> decide
  have hPos3 : 0 < pushDihLen m3 := by cases m3 <;> decide
  have eR1 : idxGetC a9 (prev.length + 16 + 16 + 16 + 5) = some (rhoICD_t11 y1) := by
    simpa [show prev.length + 16 + 16 + 16 + 5 = prev.length + 53 by omega] using gR1
  have eR2 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 5) = some (rhoICD_t11 y2) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 5 = prev.length + 59 by omega] using gR2
  have eR3 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 5) = some (rhoICD_t11 y3) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 5 = prev.length + 65 by omega] using gR3
  have eH1 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) / (2 * y1 * sD))) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 - 1 = prev.length + 66 + pushDihLen m1 - 1 by omega] using gH1
  have eH2 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y2*y2) (y3*y3) (y1*y1) (y5*y5) (y6*y6) (y4*y4) / (2 * y2 * sD))) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 - 1 = prev.length + 66 + pushDihLen m1 + pushDihLen m2 - 1 by omega] using gH2
  have eH3 : idxGetC a9 (prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1) =
      some (Real.pi / 2 + Real.arctan (-deltaX4 (y3*y3) (y1*y1) (y2*y2) (y6*y6) (y4*y4) (y5*y5) / (2 * y3 * sD))) := by
    simpa [show prev.length + 16 + 16 + 16 + 6 + 6 + 6 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1 = prev.length + 66 + pushDihLen m1 + pushDihLen m2 + pushDihLen m3 - 1 by omega] using gH3
  simp (discharger := first | omega | (simp only [List.length_cons, hL9]; omega)) only
    [FoldC, evalPt, nMul, nAdd, nLit, nSub, idxGetC_cons_lt, idxGetC_cons_self',
     show (3 : Nat) < 5 by omega, ↓reduceIte, valLit, eR1, eH1, eR2, eH2, eR3, eH3]
  refine ⟨_, rfl, by simp only [List.length_cons, hL9]; omega, ?_, ?_⟩
  · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons, hL9]; omega)]
    congr 1
    rw [← taumX4Atn_eq_taum hy1 hy2 hy3 hD]
    unfold taumX4Atn; dsimp only
    have hsp1 : Real.sqrt (4 * (y1 * y1) * D) = 2 * y1 * sD := by
      have e : (4 : ℝ) * (y1 * y1) = (2 * y1) * (2 * y1) := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
    have hsp2 : Real.sqrt (4 * (y2 * y2) * D) = 2 * y2 * sD := by
      have e : (4 : ℝ) * (y2 * y2) = (2 * y2) * (2 * y2) := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
    have hsp3 : Real.sqrt (4 * (y3 * y3) * D) = 2 * y3 * sD := by
      have e : (4 : ℝ) * (y3 * y3) = (2 * y3) * (2 * y3) := by ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by linarith)]
    rw [hsp1, hsp2, hsp3, rhoICD_eq_cLy, rhoICD_eq_cLy, rhoICD_eq_cLy]
  · intro k hk
    simp (discharger := first | omega | (simp only [List.length_cons, hL9]; omega)) only [idxGetC_cons_lt]
    rw [fr9 _ (by omega), fr8 _ (by omega), fr7 _ (by omega), fr6 _ (by omega),
        fr5 _ (by omega), fr4 _ (by omega), fr3 _ (by omega), fr2 _ (by omega), fr1 _ hk]

/-! ## 6. Top-level DAG alignment theorems for all 3 families -/

/-- Family 1: `mkTaum3DDag` evaluates to `taum y1 y2 y3 y4 y5 y6 + evalAff3 p.lin y1 y2 y3`. -/
theorem eval_mkTaum3DDag (p : Taum3DParams) (sq : SqHint) (y1 y2 y3 : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
      (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
      (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
      (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
    (hm1 : dihModeOK p.m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm2 : dihModeOK p.m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
        (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm3 : dihModeOK p.m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)
        (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)))) :
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3] : Fin 3 → ℝ)) (mkTaum3DDag p sq) [] =
        some ((taum y1 y2 y3 (evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3) +
               evalAff3 p.lin y1 y2 y3) :: rs) := by
  let x : Fin 3 → ℝ := ![y1, y2, y3]
  set y4 := evalAff3 p.y4 y1 y2 y3
  set y5 := evalAff3 p.y5 y1 y2 y3
  set y6 := evalAff3 p.y6 y1 y2 y3
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2] [] = some [y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gy4, fr1⟩ := FoldC_pushAff3 x [y3, y2, y1] 0 1 2 y1 y2 y3 p.y4.c0 p.y4.c1 p.y4.c2 p.y4.c3
    (by simp) (by simp) (by simp) rfl rfl rfl
  obtain ⟨a2, hf2, hl2, gy5, fr2⟩ := FoldC_pushAff3 x a1 0 1 2 y1 y2 y3 p.y5.c0 p.y5.c1 p.y5.c2 p.y5.c3
    (by omega) (by omega) (by omega)
    (by rw [fr1 _ (by simp)]; rfl) (by rw [fr1 _ (by simp)]; rfl) (by rw [fr1 _ (by simp)]; rfl)
  obtain ⟨a3, hf3, hl3, gy6, fr3⟩ := FoldC_pushAff3 x a2 0 1 2 y1 y2 y3 p.y6.c0 p.y6.c1 p.y6.c2 p.y6.c3
    (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp)]; rfl)
  have hL3 : a3.length = 33 := by simp at hl1; omega
  have g0 : idxGetC a3 0 = some y1 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g1 : idxGetC a3 1 = some y2 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g2 : idxGetC a3 2 = some y3 := by rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp)]; rfl
  have g12 : idxGetC a3 12 = some y4 := by
    rw [fr3 _ (by omega), fr2 _ (by omega)]; exact gy4
  have g22 : idxGetC a3 22 = some y5 := by
    rw [fr3 _ (by omega)]; simpa [hl1, y5, evalAff3] using gy5
  have g32 : idxGetC a3 32 = some y6 := by simpa [hl2, hl1, y6, evalAff3] using gy6
  -- Push squares x1..x6 (6 nodes -> length 39)
  have hsq_step : ∃ a4 : List ℝ,
      FoldC (evalPt x) [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nMul 22 22, nMul 32 32] a3 = some a4 ∧
      a4.length = 39 ∧
      idxGetC a4 33 = some (y1*y1) ∧ idxGetC a4 34 = some (y2*y2) ∧ idxGetC a4 35 = some (y3*y3) ∧
      idxGetC a4 36 = some (y4*y4) ∧ idxGetC a4 37 = some (y5*y5) ∧ idxGetC a4 38 = some (y6*y6) ∧
      (∀ k < 33, idxGetC a4 k = idxGetC a3 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nMul, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g12, g22, g32]
    refine ⟨_, rfl, by simp [hL3], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a4, hf4, hL4, gx1, gx2, gx3, gx4, gx5, gx6, fr4⟩ := hsq_step
  obtain ⟨a5, hf5, hl5, gD, fr5⟩ := FoldC_pushDelta x a4 33 34 35 36 37 38 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gx5 gx6
  have hL5 : a5.length = 74 := by omega
  have gD73 : idxGetC a5 73 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    simpa [hL4] using gD
  let a6 := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) :: a5
  have hf6 : FoldC (evalPt x) [nSqrt 73 sq.s0 sq.s1 sq.s2 sq.s3] a5 = some a6 := by
    simp [FoldC, evalPt, nSqrt, gD73, a6]
  have hL6 : a6.length = 75 := by simp [a6, hL5]
  have fr6 : ∀ k < 74, idxGetC a6 k = idxGetC a5 k := fun k hk => idxGetC_cons_lt _ _ (by omega)
  obtain ⟨a7, hf7, hl7, gTm, fr7⟩ := FoldC_pushTaumFromSD x a6 0 1 2 33 34 35 36 37 38 74
    y1 y2 y3 y4 y5 y6 p.m1 p.m2 p.m3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g0)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g1)
    (by rw [fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g2)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx1)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx2)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx3)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx4)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx5)
    (by rw [fr6 _ (by omega), fr5 _ (by omega)]; exact gx6)
    (idxGetC_cons_self' _ _ (by omega))
    hy1 hy2 hy3 hD hm1 hm2 hm3
  obtain ⟨a8, hf8, hl8, gLin, fr8⟩ := FoldC_pushAff3 x a7 0 1 2 y1 y2 y3 p.lin.c0 p.lin.c1 p.lin.c2 p.lin.c3
    (by omega) (by omega) (by omega)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g0)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g1)
    (by rw [fr7 _ (by omega), fr6 _ (by omega), fr5 _ (by omega), fr4 _ (by omega)]; exact g2)
  have hPosTm : 0 < pushTaumLen p.m1 p.m2 p.m3 := by
    unfold pushTaumLen; omega
  unfold mkTaum3DDag; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (by rw [show (3 : Nat) = [y3, y2, y1].length by rfl]) hf1]
  rw [FoldC_append_of _ (by rw [show (13 : Nat) = a1.length by simp at hl1; omega]) hf2]
  rw [FoldC_append_of _ (by rw [show (23 : Nat) = a2.length by simp at hl1; omega]) hf3]
  rw [FoldC_append _ _ _ _ _ hf4]
  rw [FoldC_append_of _ (by rw [show (39 : Nat) = a4.length by omega]) hf5]
  rw [FoldC_append _ _ _ _ _ hf6]
  rw [FoldC_append_of _ (by rw [show (75 : Nat) = a6.length by omega]) hf7]
  rw [FoldC_append_of _ (by rw [show (75 + pushTaumLen p.m1 p.m2 p.m3 : Nat) = a7.length by omega]) hf8]
  have gTm8 : idxGetC a8 (75 + pushTaumLen p.m1 p.m2 p.m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) := by
    rw [fr8 _ (by omega), show 75 + pushTaumLen p.m1 p.m2 p.m3 - 1 = a6.length + pushTaumLen p.m1 p.m2 p.m3 - 1 by omega]
    exact gTm
  have gLin8 : idxGetC a8 (75 + pushTaumLen p.m1 p.m2 p.m3 + 9) = some (evalAff3 p.lin y1 y2 y3) := by
    rw [show 75 + pushTaumLen p.m1 p.m2 p.m3 + 9 = a7.length + 9 by omega]; exact gLin
  simp only [FoldC, evalPt, nAdd, gTm8, gLin8]
  exact ⟨a8, rfl⟩

/-- Family 2a: `mk5405Dag4D` evaluates to `taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th`. -/
theorem eval_mk5405Dag4D (y5c y6c c4 th : CQR) (m1 m2 m3 : DihMode) (sq : SqHint)
    (y1 y2 y3 y4 : ℝ) (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
    (hm1 : dihModeOK m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm2 : dihModeOK m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm3 : dihModeOK m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (cqrToR y6c * cqrToR y6c) (y4*y4) (cqrToR y5c * cqrToR y5c))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c)))) :
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, y4] : Fin 4 → ℝ)) (mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq) [] =
        some ((taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, y4]
  set y5 := cqrToR y5c; set y6 := cqrToR y6c
  let a0 : List ℝ := [y6*y6, y5*y5, y4*y4, y3*y3, y2*y2, y1*y1, y6, y5, y4, y3, y2, y1]
  have hf0 : FoldC (evalPt x)
      [nVar 0, nVar 1, nVar 2, nVar 3, nCst y5c, nCst y6c,
       nMul 0 0, nMul 1 1, nMul 2 2, nMul 3 3, nMul 4 4, nMul 5 5] [] = some a0 := by
    simp [FoldC, evalPt, nVar, nCst, nMul, idxGetC, nthOptC, x, a0, y5, y6]
  obtain ⟨a1, hf1, hl1, gD, fr1⟩ := FoldC_pushDelta x a0 6 7 8 9 10 11 _ _ _ _ _ _
    (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0]) (by simp [a0])
    rfl rfl rfl rfl rfl rfl
  have hL1 : a1.length = 47 := by simp [a0] at hl1; exact hl1
  have gD46 : idxGetC a1 46 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    simpa [a0] using gD
  let a2 := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) :: a1
  have hf2 : FoldC (evalPt x) [nSqrt 46 sq.s0 sq.s1 sq.s2 sq.s3] a1 = some a2 := by
    simp [FoldC, evalPt, nSqrt, gD46, a2]
  have hL2 : a2.length = 48 := by simp [a2, hL1]
  have fr2 : ∀ k < 47, idxGetC a2 k = idxGetC a1 k := fun k hk => idxGetC_cons_lt _ _ (by omega)
  obtain ⟨a3, hf3, hl3, gTm, fr3⟩ := FoldC_pushTaumFromSD x a2 0 1 2 6 7 8 9 10 11 47
    y1 y2 y3 y4 y5 y6 m1 m2 m3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (by rw [fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl)
    (idxGetC_cons_self' _ _ (by omega))
    hy1 hy2 hy3 hD hm1 hm2 hm3
  have hPosTm : 0 < pushTaumLen m1 m2 m3 := by unfold pushTaumLen; omega
  have hL3 : a3.length = 48 + pushTaumLen m1 m2 m3 := by omega
  have gy4_3 : idxGetC a3 3 = some y4 := by
    rw [fr3 _ (by omega), fr2 _ (by omega), fr1 _ (by simp [a0])]; rfl
  have gTm_3 : idxGetC a3 (48 + pushTaumLen m1 m2 m3 - 1) = some (taum y1 y2 y3 y4 y5 y6) := by
    simpa [hL2] using gTm
  unfold mk5405Dag4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (by rw [show (12 : Nat) = a0.length by rfl]) hf1]
  rw [FoldC_append _ _ _ _ _ hf2]
  rw [FoldC_append_of _ (by rw [show (48 : Nat) = a2.length by omega]) hf3]
  simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
    [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4_3, gTm_3]
  exact ⟨_, rfl⟩

/-- Shared prefix evaluation for `push2314Prefix4D`. -/
noncomputable def u4_2314 (y1 y2 y3 : ℝ) : ℝ :=
  (3.34 : ℝ) - 0.62 * (y1 - 2) + 0.54 * (y2 + y3 - 4)

theorem eval_push2314Prefix4D (y1 y2 y3 t : ℝ) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ out : List ℝ,
      FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) push2314Prefix4D [] = some out ∧
      out.length = 57 ∧
      idxGetC out 0 = some y1 ∧ idxGetC out 1 = some y2 ∧ idxGetC out 2 = some y3 ∧
      idxGetC out 17 = some (y1*y1) ∧ idxGetC out 18 = some (y2*y2) ∧
      idxGetC out 19 = some (y3*y3) ∧ idxGetC out 20 = some (y4*y4) ∧
      idxGetC out 21 = some (4 : ℝ) ∧
      idxGetC out 56 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, t]
  set y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2, nVar 3] [] = some [t, y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gU, fr1⟩ := FoldC_pushAff3 x [t, y3, y2, y1] 0 1 2 y1 y2 y3
    ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩
    (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 14 := by simp at hl1; exact hl1
  have hUeq : cqrToR ⟨-59, 99⟩ + cqrToR ⟨-62, 99⟩ * y1 + cqrToR ⟨54, 99⟩ * y2 + cqrToR ⟨54, 99⟩ * y3 =
      u4_2314 y1 y2 y3 - 3.01 := by
    unfold u4_2314 cqrToR; norm_num; ring
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g3 : idxGetC a1 3 = some t := by rw [fr1 _ (by simp)]; rfl
  have g13 : idxGetC a1 13 = some (u4_2314 y1 y2 y3 - 3.01) := by rw [← hUeq]; exact gU
  have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR]
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  have hmid : ∃ a2 : List ℝ,
      FoldC (evalPt x) [nMul 3 13, nCst ⟨301, 99⟩, nAdd 15 14,
        nMul 0 0, nMul 1 1, nMul 2 2, nMul 16 16, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 22 ∧
      idxGetC a2 17 = some (y1*y1) ∧ idxGetC a2 18 = some (y2*y2) ∧
      idxGetC a2 19 = some (y3*y3) ∧ idxGetC a2 20 = some (y4*y4) ∧
      idxGetC a2 21 = some (4 : ℝ) ∧ (∀ k < 14, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nMul, nCst, nAdd, idxGetC_cons_lt, idxGetC_cons_self',
       g0, g1, g2, g3, g13, h301, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']; rfl
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a2, hf2, hL2, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hmid
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 17 18 19 20 21 21 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  unfold push2314Prefix4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨-59, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩) (show (4 : Nat) = [t, y3, y2, y1].length by rfl)) hf1]
  rw [FoldC_append _ _ _ _ _ hf2]
  have hf3' : FoldC (evalPt x) (pushDelta 22 17 18 19 20 21 21) a2 = some a3 := by
    have h22 : (22 : Nat) = a2.length := by omega
    rw [h22]; exact hf3
  rw [hf3']
  refine ⟨a3, rfl, by omega,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g0,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g1,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g2,
    by rw [fr3 _ (by omega)]; exact gx1,
    by rw [fr3 _ (by omega)]; exact gx2,
    by rw [fr3 _ (by omega)]; exact gx3,
    by rw [fr3 _ (by omega)]; exact gx4,
    by rw [fr3 _ (by omega)]; exact gc4,
    by simpa [hL2] using gD⟩

/-- Family 2b: `mk2314Dag4D` (`tag=0`: `80 - delta`, `tag=1`: `taum - taud`). -/
theorem eval_mk2314Dag4D_tag0 (sq : SqHint) (y1 y2 y3 t : ℝ) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) (mk2314Dag4D 0 sq) [] =
        some ((80 - deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) :: rs) := by
  obtain ⟨a0, hf0, hL0, _, _, _, _, _, _, _, _, gD⟩ := eval_push2314Prefix4D y1 y2 y3 t
  have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
  simp only [mk2314Dag4D]
  rw [FoldC_append _ _ _ _ _ hf0]
  simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
    [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]
  exact ⟨_, rfl⟩

theorem eval_mk2314Dag4D_tag1 (tag : Nat) (htag : tag ≠ 0) (sq : SqHint) (y1 y2 y3 t : ℝ)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
      (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)
    (hm1 : dihModeOK .mobiusPos
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)))
    (hm2 : dihModeOK .mobiusNeg
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4)))
    (hm3 : dihModeOK .mobiusNeg
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4)
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)) * ((3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01))) 4 4))) :
    let y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, t] : Fin 4 → ℝ)) (mk2314Dag4D tag sq) [] =
        some ((taum y1 y2 y3 y4 2 2 -
          (sol0 * (25 / 13 : ℝ) * (y1 - 2.52) +
           Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) * muY_t11 y1 y2 y3)) :: rs) := by
  cases tag with
  | zero => exact absurd rfl htag
  | succ k =>
    let x : Fin 4 → ℝ := ![y1, y2, y3, t]
    set y4 := (3.01 : ℝ) + t * (u4_2314 y1 y2 y3 - 3.01)
    obtain ⟨a0, hf0, hL0, g0, g1, g2, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push2314Prefix4D y1 y2 y3 t
    have hc4_eq : (4 : ℝ) = 2 * 2 := by norm_num
    let sDv := Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2))
    let a1 := sDv :: a0
    have gD' : idxGetC a0 56 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2)) := by
      rwa [← hc4_eq]
    have hf1 : FoldC (evalPt x) [nSqrt 56 sq.s0 sq.s1 sq.s2 sq.s3] a0 = some a1 := by
      simp [FoldC, evalPt, nSqrt, gD', a1, sDv]
    have hL1 : a1.length = 58 := by simp [a1, hL0]
    have fr1 : ∀ i < 57, idxGetC a1 i = idxGetC a0 i := fun i hi => idxGetC_cons_lt _ _ (by omega)
    have hD' : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2) := by rwa [← hc4_eq]
    have hm1' : dihModeOK .mobiusPos (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (2*2) (2*2)) (2 * y1 * sDv) := by
      simpa [sDv, hc4_eq] using hm1
    have hm2' : dihModeOK .mobiusNeg (deltaX4 (y2*y2) (y3*y3) (y1*y1) (2*2) (2*2) (y4*y4)) (2 * y2 * sDv) := by
      simpa [sDv, hc4_eq] using hm2
    have hm3' : dihModeOK .mobiusNeg (deltaX4 (y3*y3) (y1*y1) (y2*y2) (2*2) (y4*y4) (2*2)) (2 * y3 * sDv) := by
      simpa [sDv, hc4_eq] using hm3
    obtain ⟨a2, hf2, hl2, gTm, fr2⟩ := FoldC_pushTaumFromSD x a1 0 1 2 17 18 19 20 21 21 57
      y1 y2 y3 y4 2 2 .mobiusPos .mobiusNeg .mobiusNeg
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [fr1 _ (by omega)]; exact g0) (by rw [fr1 _ (by omega)]; exact g1) (by rw [fr1 _ (by omega)]; exact g2)
      (by rw [fr1 _ (by omega)]; exact gx1) (by rw [fr1 _ (by omega)]; exact gx2)
      (by rw [fr1 _ (by omega)]; exact gx3) (by rw [fr1 _ (by omega)]; exact gx4)
      (by rw [fr1 _ (by omega)]; rw [← hc4_eq]; exact gc4) (by rw [fr1 _ (by omega)]; rw [← hc4_eq]; exact gc4)
      (idxGetC_cons_self' _ _ (by omega))
      hy1 hy2 hy3 hD' hm1' hm2' hm3'
    have hL2 : a2.length = 173 := by
      have hlen : pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg = 115 := by decide
      omega
    have g0_2 : idxGetC a2 0 = some y1 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g0
    have g1_2 : idxGetC a2 1 = some y2 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g1
    have g2_2 : idxGetC a2 2 = some y3 := by rw [fr2 _ (by omega), fr1 _ (by omega)]; exact g2
    have g57_2 : idxGetC a2 57 = some sDv := by rw [fr2 _ (by omega)]; exact idxGetC_cons_self' _ _ (by omega)
    have g172_2 : idxGetC a2 172 = some (taum y1 y2 y3 y4 2 2) := by
      have hlen : pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg = 115 := by decide
      simpa [hL1, hlen] using gTm
    have h2513 : cqrToR ⟨25, 12⟩ = (25 / 13 : ℝ) := by norm_num [cqrToR]
    have h252 : cqrToR ⟨252, 99⟩ = (2.52 : ℝ) := by norm_num [cqrToR]
    -- Push ft (6 nodes -> length 179)
    have hft_step : ∃ a3 : List ℝ,
        FoldC (evalPt x) [nLit 1, nCst ⟨25, 12⟩, nMul 173 174, nCst ⟨252, 99⟩, nSub 0 176, nMul 175 177] a2 = some a3 ∧
        a3.length = 179 ∧ idxGetC a3 178 = some (sol0 * (25 / 13 : ℝ) * (y1 - 2.52)) ∧
        (∀ i < 173, idxGetC a3 i = idxGetC a2 i) := by
      simp (discharger := first | omega | (simp only [List.length_cons, hL2]; omega)) only
        [FoldC, evalPt, nLit, nCst, nMul, nSub, idxGetC_cons_lt, idxGetC_cons_self',
         g0_2, h2513, h252, show (1 : Nat) < 5 by omega, ↓reduceIte, valLit]
      refine ⟨_, rfl, by simp [hL2], ?_, ?_⟩
      · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons, hL2]; omega)]
      · intro i hi; simp (discharger := first | omega | (simp only [List.length_cons, hL2]; omega)) only [idxGetC_cons_lt]
    obtain ⟨a3, hf3, hL3, gFt, fr3⟩ := hft_step
    obtain ⟨a4, hf4, hl4, gMu, fr4⟩ := FoldC_pushAff3 x a3 0 1 2 y1 y2 y3
      ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩
      (by omega) (by omega) (by omega)
      (by rw [fr3 _ (by omega)]; exact g0_2)
      (by rw [fr3 _ (by omega)]; exact g1_2)
      (by rw [fr3 _ (by omega)]; exact g2_2)
    have hL4 : a4.length = 189 := by omega
    have hMuEq : cqrToR ⟨2388, 9999⟩ + cqrToR ⟨-7, 99⟩ * y1 + cqrToR ⟨-1, 99⟩ * y2 + cqrToR ⟨-1, 99⟩ * y3 =
        muY_t11 y1 y2 y3 := by
      unfold muY_t11 cqrToR; norm_num; ring
    have gMu4 : idxGetC a4 188 = some (muY_t11 y1 y2 y3) := by rw [← hMuEq]; simpa [hL3] using gMu
    have g57_4 : idxGetC a4 57 = some sDv := by rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g57_2
    have g178_4 : idxGetC a4 178 = some (sol0 * (25 / 13 : ℝ) * (y1 - 2.52)) := by
      rw [fr4 _ (by omega)]; exact gFt
    have g172_4 : idxGetC a4 172 = some (taum y1 y2 y3 y4 2 2) := by
      rw [fr4 _ (by omega), fr3 _ (by omega)]; exact g172_2
    simp only [mk2314Dag4D]
    have hlenT : pushTaumLen .mobiusPos .mobiusNeg .mobiusNeg = 115 := by decide
    simp only [hlenT, Nat.reduceAdd, Nat.reduceSub, List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0, FoldC_append _ _ _ _ _ hf1]
    rw [FoldC_append_of _ (congrArg (fun o => pushTaumFromSD o 0 1 2 17 18 19 20 21 21 57 .mobiusPos .mobiusNeg .mobiusNeg) (show (58 : Nat) = a1.length by omega)) hf2]
    rw [FoldC_append _ _ _ _ _ hf3]
    rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨2388, 9999⟩ ⟨-7, 99⟩ ⟨-1, 99⟩ ⟨-1, 99⟩) (show (179 : Nat) = a3.length by omega)) hf4]
    simp (discharger := first | omega | (simp only [List.length_cons, hL4]; omega)) only
      [FoldC, evalPt, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
       g57_4, gMu4, g178_4, g172_4]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    simp [sDv, hc4_eq]

/-- Family 3a: `mkPade1Dag3D` (`tag=0`: `pade1X - rhs`, `tag=1`: `-delta`, `tag=2`: `delta - 80`). -/
theorem eval_mkPade1Dag3D (y4a rhs : Aff3) (tag : Nat) (sq : SqHint) (y1 y2 y3 : ℝ) :
    let y4 := evalAff3 y4a y1 y2 y3
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3] : Fin 3 → ℝ)) (mkPade1Dag3D y4a rhs tag sq) [] =
        some ((match tag with
          | 0 => pade1X y1 y2 y3 (y4 * y4) - evalAff3 rhs y1 y2 y3
          | 1 => -deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4
          | _ => deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 - 80) :: rs) := by
  let x : Fin 3 → ℝ := ![y1, y2, y3]
  set y4 := evalAff3 y4a y1 y2 y3
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2] [] = some [y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gy4, fr1⟩ := FoldC_pushAff3 x [y3, y2, y1] 0 1 2 y1 y2 y3
    y4a.c0 y4a.c1 y4a.c2 y4a.c3 (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 13 := by simp at hl1; exact hl1
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g12 : idxGetC a1 12 = some y4 := gy4
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  have hsq : ∃ a2 : List ℝ,
      FoldC (evalPt x) [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 18 ∧
      idxGetC a2 13 = some (y1*y1) ∧ idxGetC a2 14 = some (y2*y2) ∧
      idxGetC a2 15 = some (y3*y3) ∧ idxGetC a2 16 = some (y4*y4) ∧
      idxGetC a2 17 = some (4 : ℝ) ∧ (∀ k < 13, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nMul, nCst, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g12, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a2, hf2, hL2, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hsq
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 13 14 15 16 17 17 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  have hL3 : a3.length = 53 := by omega
  have hpre_fold : FoldC (evalPt x)
      ([nVar 0, nVar 1, nVar 2] ++ pushAff3 3 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3 ++
       [nMul 0 0, nMul 1 1, nMul 2 2, nMul 12 12, nCst ⟨4, 0⟩] ++ pushDelta 18 13 14 15 16 17 17) [] = some a3 := by
    simp only [List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0]
    rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 y4a.c0 y4a.c1 y4a.c2 y4a.c3) (show (3 : Nat) = [y3, y2, y1].length by rfl)) hf1]
    rw [FoldC_append _ _ _ _ _ hf2]
    have hf3' : FoldC (evalPt x) (pushDelta 18 13 14 15 16 17 17) a2 = some a3 := by
      have h18 : (18 : Nat) = a2.length := by omega
      rw [h18]; exact hf3
    exact hf3'
  have gD52 : idxGetC a3 52 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by simpa [hL2] using gD
  match tag with
  | 1 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD52, h0R, zero_sub]
    exact ⟨_, rfl⟩
  | tag' + 2 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL3]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD52, h80]
    exact ⟨_, rfl⟩
  | 0 =>
    simp only [mkPade1Dag3D]; rw [FoldC_append _ _ _ _ _ hpre_fold]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a3 13 14 15 16 17 17 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [fr3 _ (by omega)]; exact gx1) (by rw [fr3 _ (by omega)]; exact gx2)
      (by rw [fr3 _ (by omega)]; exact gx3) (by rw [fr3 _ (by omega)]; exact gx4)
      (by rw [fr3 _ (by omega)]; exact gc4) (by rw [fr3 _ (by omega)]; exact gc4)
    obtain ⟨b2, hfb2, hlb2, gd2, frb2⟩ := FoldC_pushD4 x b1 14 15 13 17 17 16 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx2)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx3)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx1)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
      (by rw [frb1 _ (by omega), fr3 _ (by omega)]; exact gx4)
    obtain ⟨b3, hfb3, hlb3, gd3, frb3⟩ := FoldC_pushD4 x b2 15 13 14 17 16 17 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx3)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx1)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx2)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx4)
      (by rw [frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gc4)
    obtain ⟨b4, hfb4, hlb4, gr1, frb4⟩ := FoldC_pushRho x b3 0 y1 (by omega)
      (by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g0)
    obtain ⟨b5, hfb5, hlb5, gr2, frb5⟩ := FoldC_pushRho x b4 1 y2 (by omega)
      (by rw [frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g1)
    obtain ⟨b6, hfb6, hlb6, gr3, frb6⟩ := FoldC_pushRho x b5 2 y3 (by omega)
      (by rw [frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g2)
    have hLb6 : b6.length = 119 := by omega
    have m0 : idxGetC b6 0 = some y1 := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g0
    have m1 : idxGetC b6 1 = some y2 := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g1
    have m2 : idxGetC b6 2 = some y3 := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega), fr2 _ (by omega)]; exact g2
    have m13 : idxGetC b6 13 = some (y1*y1) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx1
    have m14 : idxGetC b6 14 = some (y2*y2) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx2
    have m15 : idxGetC b6 15 = some (y3*y3) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gx3
    have m17 : idxGetC b6 17 = some (4 : ℝ) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega), fr3 _ (by omega)]; exact gc4
    have m52 : idxGetC b6 52 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gD52
    have m68 : idxGetC b6 68 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega), frb2 _ (by omega)]; simpa [hL3] using gd1
    have m84 : idxGetC b6 84 = some (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (y4*y4)) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega), frb3 _ (by omega)]; simpa [hlb1, hL3] using gd2
    have m100 : idxGetC b6 100 = some (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 (y4*y4) 4) := by rw [frb6 _ (by omega), frb5 _ (by omega), frb4 _ (by omega)]; simpa [hlb2, hlb1, hL3] using gd3
    have m106 : idxGetC b6 106 = some (rhoICD_t11 y1) := by rw [frb6 _ (by omega), frb5 _ (by omega)]; simpa [hlb3, hlb2, hlb1, hL3] using gr1
    have m112 : idxGetC b6 112 = some (rhoICD_t11 y2) := by rw [frb6 _ (by omega)]; simpa [hlb4, hlb3, hlb2, hlb1, hL3] using gr2
    have m118 : idxGetC b6 118 = some (rhoICD_t11 y3) := by simpa [hlb5, hlb4, hlb3, hlb2, hlb1, hL3] using gr3
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
    have hc3 : cqrToR ⟨3, 0⟩ = (3 : ℝ) := by norm_num [cqrToR]
    have hc6 : cqrToR ⟨6, 0⟩ = (6 : ℝ) := by norm_num [cqrToR]
    have hc15 : cqrToR ⟨15, 0⟩ = (15 : ℝ) := by norm_num [cqrToR]
    have hc16 : cqrToR ⟨16, 0⟩ = (16 : ℝ) := by norm_num [cqrToR]
    have hc36 : cqrToR ⟨36, 0⟩ = (36 : ℝ) := by norm_num [cqrToR]
    have hs1 : cqrToR ⟨1, 65535⟩ = (1 / 65536 : ℝ) := by norm_num [cqrToR]
    have hs2 : cqrToR ⟨1, 4095⟩ = (1 / 4096 : ℝ) := by norm_num [cqrToR]
    have hscale : ∀ (s N D : ℝ), s ≠ 0 → (s * N) * (s * D)⁻¹ = N * D⁻¹ := by
      intro s N D hs; rw [mul_inv_rev]; field_simp [hs]
    unfold pushPade1MinusRhs; simp only [List.append_assoc]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 13 14 15 16 17 17) (by omega)) hfb1]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 14 15 13 17 17 16) (by omega)) hfb2]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 13 14 17 16 17) (by omega)) hfb3]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 0) (by omega)) hfb4]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 1) (by omega)) hfb5]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 2) (by omega)) hfb6]
    -- Evaluate 49-node scaled Pade1 body -> b7 (length 168)
    have hbody : ∃ b7 : List ℝ,
        FoldC (evalPt x)
          [ nCst cTwo, nMul 119 0, nMul 106 120, nMul 68 68, nCst ⟨15, 0⟩, nMul 123 122,
            nMul 13 52, nCst ⟨16, 0⟩, nMul 126 125, nAdd 124 127, nCst ⟨36, 0⟩, nMul 129 125,
            nAdd 124 130, nMul 68 131, nCst ⟨1, 65535⟩, nMul 133 132, nInv 134, nMul 133 128,
            nMul 136 135, nMul 121 137,
            nCst ⟨6, 0⟩, nMul 1 84, nMul 139 140, nMul 112 141, nCst ⟨3, 0⟩, nMul 84 84,
            nMul 143 144, nMul 14 52, nMul 17 146, nAdd 145 147, nCst ⟨1, 4095⟩, nMul 149 148,
            nInv 150, nMul 149 142, nMul 152 151,
            nMul 2 100, nMul 139 154, nMul 118 155, nMul 100 100, nMul 143 157, nMul 15 52,
            nMul 17 159, nAdd 158 160, nMul 149 161, nInv 162, nMul 149 156, nMul 164 163,
            nAdd 138 153, nAdd 166 165 ] b6 = some b7 ∧
        b7.length = 168 ∧ idxGetC b7 167 = some (pade1X y1 y2 y3 (y4 * y4)) ∧
        (∀ k < 119, idxGetC b7 k = idxGetC b6 k) := by
      simp (discharger := first | omega | (simp only [List.length_cons, hLb6]; omega)) only
        [FoldC, evalPt, nCst, nMul, nAdd, nInv, idxGetC_cons_lt, idxGetC_cons_self',
         m0, m1, m2, m13, m14, m15, m17, m52, m68, m84, m100, m106, m112, m118,
         hc2, hc3, hc6, hc15, hc16, hc36, hs1, hs2]
      refine ⟨_, rfl, by simp [hLb6], ?_, ?_⟩
      · rw [idxGetC_cons_self' _ _ (by simp only [List.length_cons, hLb6]; omega)]
        congr 1
        rw [hscale (1 / 65536 : ℝ) _ _ (by norm_num),
            hscale (1 / 4096 : ℝ) _ _ (by norm_num),
            hscale (1 / 4096 : ℝ) _ _ (by norm_num)]
        rfl
      · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hLb6]; omega)) only [idxGetC_cons_lt]
    obtain ⟨b7, hfb7, hLb7, gP1, frb7⟩ := hbody
    obtain ⟨b8, hfb8, hlb8, gRhs, frb8⟩ := FoldC_pushAff3 x b7 0 1 2 y1 y2 y3 rhs.c0 rhs.c1 rhs.c2 rhs.c3
      (by omega) (by omega) (by omega)
      (by rw [frb7 _ (by omega)]; exact m0)
      (by rw [frb7 _ (by omega)]; exact m1)
      (by rw [frb7 _ (by omega)]; exact m2)
    rw [FoldC_append _ _ _ _ _ hfb7]
    rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 rhs.c0 rhs.c1 rhs.c2 rhs.c3) (by omega)) hfb8]
    have gP1_8 : idxGetC b8 167 = some (pade1X y1 y2 y3 (y4 * y4)) := by
      rw [frb8 _ (by omega)]; exact gP1
    have gRhs_8 : idxGetC b8 177 = some (evalAff3 rhs y1 y2 y3) := by simpa [hLb7, evalAff3] using gRhs
    simp only [FoldC, evalPt, nSub, gP1_8, gRhs_8]
    exact ⟨b8, rfl⟩

/-- Shared prefix for `7796879304` 4D sheared pure-poly certificates (`y4 = L4(y1,y2,y3) + s`). -/
noncomputable def l4_7796 (y1 y2 y3 : ℝ) : ℝ :=
  (3.16 : ℝ) - 0.62 * (y1 - 2) + 0.54 * (y2 + y3 - 4)

theorem eval_push7796ShearPrefix4D (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    ∃ out : List ℝ,
      FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) push7796ShearPrefix4D [] = some out ∧
      out.length = 55 ∧
      idxGetC out 0 = some y1 ∧ idxGetC out 1 = some y2 ∧ idxGetC out 2 = some y3 ∧
      idxGetC out 14 = some y4 ∧
      idxGetC out 15 = some (y1*y1) ∧ idxGetC out 16 = some (y2*y2) ∧
      idxGetC out 17 = some (y3*y3) ∧ idxGetC out 18 = some (y4*y4) ∧
      idxGetC out 19 = some (4 : ℝ) ∧
      idxGetC out 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]
  set y4 := l4_7796 y1 y2 y3 + s
  have hf0 : FoldC (evalPt x) [nVar 0, nVar 1, nVar 2, nVar 3] [] = some [s, y3, y2, y1] := by
    simp [FoldC, evalPt, nVar, x]
  obtain ⟨a1, hf1, hl1, gL4, fr1⟩ := FoldC_pushAff3 x [s, y3, y2, y1] 0 1 2 y1 y2 y3
    ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩ (by simp) (by simp) (by simp) rfl rfl rfl
  have hL1 : a1.length = 14 := by simp at hl1; exact hl1
  have hL4eq : cqrToR ⟨224, 99⟩ + cqrToR ⟨-62, 99⟩ * y1 + cqrToR ⟨54, 99⟩ * y2 + cqrToR ⟨54, 99⟩ * y3 =
      l4_7796 y1 y2 y3 := by unfold l4_7796 cqrToR; norm_num; ring
  have g0 : idxGetC a1 0 = some y1 := by rw [fr1 _ (by simp)]; rfl
  have g1 : idxGetC a1 1 = some y2 := by rw [fr1 _ (by simp)]; rfl
  have g2 : idxGetC a1 2 = some y3 := by rw [fr1 _ (by simp)]; rfl
  have g3 : idxGetC a1 3 = some s := by rw [fr1 _ (by simp)]; rfl
  have g13 : idxGetC a1 13 = some (l4_7796 y1 y2 y3) := by rw [← hL4eq]; exact gL4
  have h4R : cqrToR ⟨4, 0⟩ = (4 : ℝ) := by norm_num [cqrToR]
  have hmid : ∃ a2 : List ℝ,
      FoldC (evalPt x) [nAdd 13 3, nMul 0 0, nMul 1 1, nMul 2 2, nMul 14 14, nCst ⟨4, 0⟩] a1 = some a2 ∧
      a2.length = 20 ∧ idxGetC a2 14 = some y4 ∧
      idxGetC a2 15 = some (y1*y1) ∧ idxGetC a2 16 = some (y2*y2) ∧
      idxGetC a2 17 = some (y3*y3) ∧ idxGetC a2 18 = some (y4*y4) ∧
      idxGetC a2 19 = some (4 : ℝ) ∧ (∀ k < 14, idxGetC a2 k = idxGetC a1 k) := by
    simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only
      [FoldC, evalPt, nAdd, nMul, nCst, idxGetC_cons_lt, idxGetC_cons_self', g0, g1, g2, g3, g13, h4R]
    refine ⟨_, rfl, by simp [hL1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']; rfl
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']; rfl
    · simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt, idxGetC_cons_self']
    · intro k hk; simp (discharger := first | omega | (simp only [List.length_cons, hL1]; omega)) only [idxGetC_cons_lt]
  obtain ⟨a2, hf2, hL2, gy4, gx1, gx2, gx3, gx4, gc4, fr2⟩ := hmid
  obtain ⟨a3, hf3, hl3, gD, fr3⟩ := FoldC_pushDelta x a2 15 16 17 18 19 19 _ _ _ _ _ _
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
  unfold push7796ShearPrefix4D; simp only [List.append_assoc]
  rw [FoldC_append _ _ _ _ _ hf0]
  rw [FoldC_append_of _ (congrArg (fun o => pushAff3 o 0 1 2 ⟨224, 99⟩ ⟨-62, 99⟩ ⟨54, 99⟩ ⟨54, 99⟩) (show (4 : Nat) = [s, y3, y2, y1].length by rfl)) hf1]
  rw [FoldC_append _ _ _ _ _ hf2]
  have hf3' : FoldC (evalPt x) (pushDelta 20 15 16 17 18 19 19) a2 = some a3 := by
    have h20 : (20 : Nat) = a2.length := by omega
    rw [h20]; exact hf3
  rw [hf3']
  refine ⟨a3, rfl, by omega,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g0,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g1,
    by rw [fr3 _ (by omega), fr2 _ (by omega)]; exact g2,
    by rw [fr3 _ (by omega)]; exact gy4,
    by rw [fr3 _ (by omega)]; exact gx1, by rw [fr3 _ (by omega)]; exact gx2,
    by rw [fr3 _ (by omega)]; exact gx3, by rw [fr3 _ (by omega)]; exact gx4,
    by rw [fr3 _ (by omega)]; exact gc4, by simpa [hL2] using gD⟩

/-- Family 3b: `mk7796Poly1Dag4D` (pure-poly `dt1 - 0.002*(y1-2) > 0.002` + pruners). -/
theorem eval_mk7796Poly1Dag4D (tag : Nat) (sq : SqHint) (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
    let d := deltaX x1 x2 x3 x4 4 4
    let d4_1 := deltaX4 x1 x2 x3 x4 4 4
    let Q1 := 15 * (d4_1 * d4_1) + 36 * (x1 * d)
    let num1 := 75 * (d4_1 * d4_1) ^ 2 + 180 * (x1 * d) * (d4_1 * d4_1) + 576 * (x1 * d) ^ 2
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) (mk7796Poly1Dag4D tag sq) [] =
        some ((match tag with
          | 1 => (3.01 : ℝ) - y4
          | 2 => -d
          | 3 => d - 80
          | _ => rhoICD_t11 y1 * (4 * (y1 * x1)) * num1 -
                 ((0.002 : ℝ) + 0.002 * (y1 - 2)) * ((d4_1 * d4_1) * (Q1 * Q1))) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]
  set y4 := l4_7796 y1 y2 y3 + s
  obtain ⟨a0, hf0, hL0, g0, g1, g2, gy4, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push7796ShearPrefix4D y1 y2 y3 s
  match tag with
  | 1 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4, h301]
    exact ⟨_, rfl⟩
  | 2 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h0R, zero_sub]
    exact ⟨_, rfl⟩
  | 3 =>
    simp only [mk7796Poly1Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]
    exact ⟨_, rfl⟩
  | 0 | _ + 4 =>
    unfold mk7796Poly1Dag4D; simp only [List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a0 15 16 17 18 19 19 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
    obtain ⟨b2, hfb2, hlb2, gr1, frb2⟩ := FoldC_pushRho x b1 0 y1 (by omega)
      (by rw [frb1 _ (by omega)]; exact g0)
    have hLb2 : b2.length = 77 := by omega
    have m0 : idxGetC b2 0 = some y1 := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact g0
    have m15 : idxGetC b2 15 = some (y1*y1) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gx1
    have m19 : idxGetC b2 19 = some (4 : ℝ) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gc4
    have m54 : idxGetC b2 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact gD
    have m70 : idxGetC b2 70 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb2 _ (by omega)]; simpa [hL0] using gd1
    have m76 : idxGetC b2 76 = some (rhoICD_t11 y1) := by simpa [hlb1, hL0] using gr1
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
    have hc15 : cqrToR ⟨15, 0⟩ = (15 : ℝ) := by norm_num [cqrToR]
    have hc36 : cqrToR ⟨36, 0⟩ = (36 : ℝ) := by norm_num [cqrToR]
    have hc75 : cqrToR ⟨75, 0⟩ = (75 : ℝ) := by norm_num [cqrToR]
    have hc180 : cqrToR ⟨180, 0⟩ = (180 : ℝ) := by norm_num [cqrToR]
    have hc576 : cqrToR ⟨576, 0⟩ = (576 : ℝ) := by norm_num [cqrToR]
    have hc002 : cqrToR ⟨2, 999⟩ = (0.002 : ℝ) := by norm_num [cqrToR]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 16 17 18 19 19) (by omega)) hfb1]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 0) (by omega)) hfb2]
    simp (discharger := first | omega | (simp only [List.length_cons, hLb2]; omega)) only
      [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
       m0, m15, m19, m54, m70, m76, hc2, hc15, hc36, hc75, hc180, hc576, hc002]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    ring

/-- Family 3c: `mk7796Poly2Dag4D` (pure-poly `dt2 + 0.001*(y1-2) + 0.0005*(y2-y3) + 0.001 > 0` + pruners). -/
theorem eval_mk7796Poly2Dag4D (tag : Nat) (sq : SqHint) (y1 y2 y3 s : ℝ) :
    let y4 := l4_7796 y1 y2 y3 + s
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3; let x4 := y4 * y4
    let d := deltaX x1 x2 x3 x4 4 4
    let d4_1 := deltaX4 x1 x2 x3 x4 4 4
    let d4_2 := deltaX4 x2 x3 x1 4 4 x4
    let D2 := 3 * (d4_2 * d4_2) + 4 * (x2 * d)
    let c2 := x1 + x2 - 4
    ∃ rs : List ℝ,
      FoldC (evalPt (![y1, y2, y3, s] : Fin 4 → ℝ)) (mk7796Poly2Dag4D tag sq) [] =
        some ((match tag with
          | 1 => (3.01 : ℝ) - y4
          | 2 => -d
          | 3 => d - 80
          | _ => rhoICD_t11 y2 * (6 * y2) *
                   (c2 * (4 * (x2 * d) - 3 * (d4_2 * d4_2)) - 4 * (x2 * (d4_2 * d4_1))) +
                 ((0.001 : ℝ) + 0.001 * (y1 - 2) + 0.0005 * (y2 - y3)) * (D2 * D2)) :: rs) := by
  let x : Fin 4 → ℝ := ![y1, y2, y3, s]
  set y4 := l4_7796 y1 y2 y3 + s
  obtain ⟨a0, hf0, hL0, g0, g1, g2, gy4, gx1, gx2, gx3, gx4, gc4, gD⟩ := eval_push7796ShearPrefix4D y1 y2 y3 s
  match tag with
  | 1 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h301 : cqrToR ⟨301, 99⟩ = (3.01 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gy4, h301]
    exact ⟨_, rfl⟩
  | 2 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h0R : cqrToR cZero = (0 : ℝ) := by norm_num [cqrToR, cZero]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h0R, zero_sub]
    exact ⟨_, rfl⟩
  | 3 =>
    simp only [mk7796Poly2Dag4D]; rw [FoldC_append _ _ _ _ _ hf0]
    have h80 : cqrToR ⟨80, 0⟩ = (80 : ℝ) := by norm_num [cqrToR]
    simp (discharger := first | omega | (simp only [List.length_cons, hL0]; omega)) only
      [FoldC, evalPt, nCst, nSub, idxGetC_cons_lt, idxGetC_cons_self', gD, h80]
    exact ⟨_, rfl⟩
  | 0 | _ + 4 =>
    unfold mk7796Poly2Dag4D; simp only [List.append_assoc]
    rw [FoldC_append _ _ _ _ _ hf0]
    obtain ⟨b1, hfb1, hlb1, gd1, frb1⟩ := FoldC_pushD4 x a0 15 16 17 18 19 19 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) gx1 gx2 gx3 gx4 gc4 gc4
    obtain ⟨b2, hfb2, hlb2, gd2, frb2⟩ := FoldC_pushD4 x b1 16 17 15 19 19 18 _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [frb1 _ (by omega)]; exact gx2) (by rw [frb1 _ (by omega)]; exact gx3)
      (by rw [frb1 _ (by omega)]; exact gx1) (by rw [frb1 _ (by omega)]; exact gc4)
      (by rw [frb1 _ (by omega)]; exact gc4) (by rw [frb1 _ (by omega)]; exact gx4)
    obtain ⟨b3, hfb3, hlb3, gr2, frb3⟩ := FoldC_pushRho x b2 1 y2 (by omega)
      (by rw [frb2 _ (by omega), frb1 _ (by omega)]; exact g1)
    have hLb3 : b3.length = 93 := by omega
    have m0 : idxGetC b3 0 = some y1 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g0
    have m1 : idxGetC b3 1 = some y2 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g1
    have m2 : idxGetC b3 2 = some y3 := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact g2
    have m15 : idxGetC b3 15 = some (y1*y1) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gx1
    have m16 : idxGetC b3 16 = some (y2*y2) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gx2
    have m19 : idxGetC b3 19 = some (4 : ℝ) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gc4
    have m54 : idxGetC b3 54 = some (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb3 _ (by omega), frb2 _ (by omega), frb1 _ (by omega)]; exact gD
    have m70 : idxGetC b3 70 = some (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4) := by rw [frb3 _ (by omega), frb2 _ (by omega)]; simpa [hL0] using gd1
    have m86 : idxGetC b3 86 = some (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 (y4*y4)) := by rw [frb3 _ (by omega)]; simpa [hlb1, hL0] using gd2
    have m92 : idxGetC b3 92 = some (rhoICD_t11 y2) := by simpa [hlb2, hlb1, hL0] using gr2
    have hc2 : cqrToR cTwo = (2 : ℝ) := by norm_num [cqrToR, cTwo]
    have hc3 : cqrToR ⟨3, 0⟩ = (3 : ℝ) := by norm_num [cqrToR]
    have hc6 : cqrToR ⟨6, 0⟩ = (6 : ℝ) := by norm_num [cqrToR]
    have hc001 : cqrToR ⟨1, 999⟩ = (0.001 : ℝ) := by norm_num [cqrToR]
    have hc0005 : cqrToR ⟨5, 9999⟩ = (0.0005 : ℝ) := by norm_num [cqrToR]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 15 16 17 18 19 19) (by omega)) hfb1]
    rw [FoldC_append_of _ (congrArg (fun o => pushD4 o 16 17 15 19 19 18) (by omega)) hfb2]
    rw [FoldC_append_of _ (congrArg (fun o => pushRho o 1) (by omega)) hfb3]
    simp (discharger := first | omega | (simp only [List.length_cons, hLb3]; omega)) only
      [FoldC, evalPt, nCst, nMul, nAdd, nSub, idxGetC_cons_lt, idxGetC_cons_self',
       m0, m1, m2, m15, m16, m19, m54, m70, m86, m92, hc2, hc3, hc6, hc001, hc0005]
    refine ⟨_, congrArg some (congrArg (· :: _) ?_)⟩
    ring

end Kepler.Nli.T11Direct.K2Align
