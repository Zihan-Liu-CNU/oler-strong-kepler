/-
Kepler.Nli.Tier1Diet.W64b5b.LpExtSound — Soundness of `SimTreeL2Plus` & W4b/W5b DAG Builders.

Proves:
1. `checkSimTreeL2Plus_sound`: master multi-DAG L2+ soundness with `simMonoPin` & tag predicates.
2. Vocab + `FoldI evalLpFunI` soundness for all Wave W4b DAGs (`eulerTaumPureBlock`,
   `mud222Block`, `flatTerm2Block`, `mkDeltaGtNodes`, `mkW4b{2320,7903,7997,2565,1008}Nodes`).
3. Vocab + `FoldI evalLpFunI` soundness for all Wave W5b DAGs (`mkX4StarGtNodes`,
   `atanShiftedBlock`, `mkScoutTaumNodes`, `mkD234LtNodes`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtCore
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.LpDihWeak
public import Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import Kepler.Nli.Engines.LpCompact.BridgesFold

public import Kepler.Nli.Engines.LpCompact.BridgesEulerCos
public import Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI (QR NNode idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def qrVal_le qrVal_lt FoldI fold_append idxGetG_append
  fold_cons_eq fold_append_chain boxValidB boxSplitLeft boxSplitRight deltaXY mk2 mkc mks)
open Kepler.Nli.Engines.LpCompact

private theorem lp_hd0 (acc : List ((Fin 6 → ℝ) → ℝ)) {base : Nat} (hb : acc.length = base)
    (f : (Fin 6 → ℝ) → ℝ) :
    idxGetG ([f] ++ acc) base = some f := by
  have h := lp_hd acc hb f []
  simp only [List.length_nil, Nat.add_zero] at h
  exact h

private theorem lp_st_p (acc : List ((Fin 6 → ℝ) → ℝ)) {base : Nat} (hb : acc.length = base)
    (p q : List ((Fin 6 → ℝ) → ℝ)) (f : (Fin 6 → ℝ) → ℝ)
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = p ++ f :: q := by rfl) :
    idxGetG (m ++ acc) (base + q.length) = some f :=
  lp_st acc hb f p q hm

private theorem lp_st0 (acc : List ((Fin 6 → ℝ) → ℝ)) {base : Nat} (hb : acc.length = base)
    (p : List ((Fin 6 → ℝ) → ℝ)) (f : (Fin 6 → ℝ) → ℝ)
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = p ++ [f] := by rfl) :
    idxGetG (m ++ acc) base = some f := by
  simpa using lp_st acc hb f p [] hm

private theorem inv_hy0 {acc} (h : LpPreludeInv acc) : idxGetG acc 0 = some (fun x => x 0) := h.hy 0
private theorem inv_hy1 {acc} (h : LpPreludeInv acc) : idxGetG acc 1 = some (fun x => x 1) := h.hy 1
private theorem inv_hy2 {acc} (h : LpPreludeInv acc) : idxGetG acc 2 = some (fun x => x 2) := h.hy 2
private theorem inv_hx0 {acc} (h : LpPreludeInv acc) : idxGetG acc 6 = some (fun x => x 0 * x 0) := h.hx 0
private theorem inv_hx1 {acc} (h : LpPreludeInv acc) : idxGetG acc 7 = some (fun x => x 1 * x 1) := h.hx 1
private theorem inv_hx2 {acc} (h : LpPreludeInv acc) : idxGetG acc 8 = some (fun x => x 2 * x 2) := h.hx 2
private theorem inv_hx3 {acc} (h : LpPreludeInv acc) : idxGetG acc 9 = some (fun x => x 3 * x 3) := h.hx 3
private theorem inv_hx4 {acc} (h : LpPreludeInv acc) : idxGetG acc 10 = some (fun x => x 4 * x 4) := h.hx 4
private theorem inv_hx5 {acc} (h : LpPreludeInv acc) : idxGetG acc 11 = some (fun x => x 5 * x 5) := h.hx 5

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. `SimTreeL2Plus` Master Soundness (with `simMonoPin` & `simTreeTagOk`) -/

/-- Pure boolean tag-validity predicate over `SimTreeL2Plus` (decidable in kernel). -/
def simTreeTagOk (tagOk : Nat → Nat → Bool) : SimTreeL2Plus → Bool
  | .k2t t _ | .quad t _ | .dualChol t _ _ => tagOk 0 t
  | .disj d (.k2t t _) | .disj d (.quad t _) | .disj d (.dualChol t _ _) => tagOk d t
  | .disj _ _ => false
  | .bisect _ _ l r => simTreeTagOk tagOk l && simTreeTagOk tagOk r
  | .monoPin _ _ t _ ch => tagOk 0 t && simTreeTagOk tagOk ch
  | .simMonoPin _ _ ts _ ch =>
      (let rec go : Nat → List Nat → Bool
        | _, [] => true
        | i, t :: rest => tagOk i t && go (i + 1) rest
       go 0 ts) && simTreeTagOk tagOk ch
  | .concaveSplit _ t _ lo hi => tagOk 0 t && simTreeTagOk tagOk lo && simTreeTagOk tagOk hi
  | .symPrune _ _ | .guardPrune => true

private theorem simTagGo_get (tagOk : Nat → Nat → Bool) :
    ∀ (k : Nat) (ts : List Nat),
      (simTreeTagOk.go tagOk k ts = true) →
      ∀ (j : Nat) (t : Nat), ts[j]? = some t → tagOk (k + j) t = true
  | _, [], _, _, _, h => by simp at h
  | k, t0 :: rest, hok, 0, t, h => by
      simp only [simTreeTagOk.go, Bool.and_eq_true] at hok
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; simpa using hok.1
  | k, t0 :: rest, hok, j + 1, t, h => by
      simp only [simTreeTagOk.go, Bool.and_eq_true] at hok
      simp only [List.getElem?_cons_succ] at h
      have := simTagGo_get tagOk (k + 1) rest hok.2 j t h
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

private theorem sim_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox; by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact ⟨le_rfl, le_rfl⟩)
  · simp only [if_neg h, Function.update_of_ne h]; exact hx i

private theorem sim_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (d : Fin 6) (toHi : Bool) :
    ∀ y, (tBox (boxPinFace b d toHi)).mem y → (tBox b).mem y := by
  intro y hy i; have hyi := hy i; unfold boxPinFace tBox at hyi; unfold tBox
  by_cases h : i = d
  · subst h; simp only [↓reduceIte] at hyi
    have hle : (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
      have hbi : (b.lo i).le (b.hi i) = true := (List.all_eq_true.mp hv) i (List.mem_finRange i)
      exact_mod_cast (qrVal_le _ _).mp hbi
    cases toHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyi <;> constructor <;> linarith
  · simp only [if_neg h] at hyi; exact hyi

private theorem sim_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h1]; exact hbase

private theorem sim_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h2]; exact hbase

private theorem sim_checkLpLeafL2Plus_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (tagOk : Nat → Bool) (root cur : CBox6) (leaf : LpTreeL2Plus)
    (htok : match leaf with
      | .k2t t _ | .quad t _ | .dualChol t _ _ => tagOk t = true
      | _ => False)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ (b : CBox6) (hv : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : OxI.PJet 6),
      (∀ x, (tBox b).mem x → (tBox root).mem x) →
      tagOk tags = true →
      pEvalRoot (wpOfBox b) (mkLpCert b (mkNodes tags sqrts)) = some r →
      mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox b).mem x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkLpLeafL2Plus mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → 0 < F x := by
  intro x hx
  cases leaf with
  | k2t tags sqrts =>
    unfold checkLpLeafL2Plus at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv; split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp, Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval cur hv tags sqrts r hsub htok hr hne
        obtain ⟨hE⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pSlackOk_pos hv hE hchk x hx
        rw [← hff x hx]; exact hpos
      · cases hchk
    · cases hchk
  | quad tags sqrts =>
    unfold checkLpLeafL2Plus at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv; split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp, Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval cur hv tags sqrts r hsub htok hr hne
        obtain ⟨hE⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pCheckQuadCert_pos hv hE hchk x hx
        rw [← hff x hx]; exact hpos
      · cases hchk
    · cases hchk
  | dualChol tags sqrts lam =>
    unfold checkLpLeafL2Plus at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv; split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp, Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval cur hv tags sqrts r hsub htok hr hne
        obtain ⟨hE⟩ := pEvalRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pCheckDualChol_pos hv hE lam hchk x hx
        rw [← hff x hx]; exact hpos
      · cases hchk
    · cases hchk
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ | guardPrune =>
    exact False.elim htok

private theorem checkSimMonoAll_valid :
    ∀ {mks : List (Nat → List OxI.QR → List (OxI.NNode 6))}
      {ts : List Nat} {sqs : List (List OxI.QR)} {cur : CBox6} {dim : Fin 6} {toHi : Bool},
      mks ≠ [] → checkSimMonoAll mks ts sqs cur dim toHi = true → boxValidB cur.lo cur.hi = true
  | [], _, _, _, _, _, hne, _ => absurd rfl hne
  | mk :: _, [], _, _, _, _, _, h => by simp [checkSimMonoAll] at h
  | mk :: _, _ :: _, [], _, _, _, _, h => by simp [checkSimMonoAll] at h
  | mk :: _, t :: _, sq :: _, cur, dim, toHi, _, h => by
      simp only [checkSimMonoAll, Bool.and_eq_true] at h
      have hm := h.1; unfold checkMonoStep at hm
      split at hm
      · assumption
      · cases hm

private theorem checkSimMonoAll_get :
    ∀ {mks : List (Nat → List OxI.QR → List (OxI.NNode 6))}
      {ts : List Nat} {sqs : List (List OxI.QR)} {cur : CBox6} {dim : Fin 6} {toHi : Bool},
      checkSimMonoAll mks ts sqs cur dim toHi = true →
      ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
        mks[idx]? = some mk →
        ∃ t sq, ts[idx]? = some t ∧ sqs[idx]? = some sq ∧ checkMonoStep mk cur dim toHi t sq = true
  | [], [], [], _, _, _, _, _, _, h => by simp at h
  | [], _ :: _, _, _, _, _, h, _, _, _ => by simp [checkSimMonoAll] at h
  | [], [], _ :: _, _, _, _, h, _, _, _ => by simp [checkSimMonoAll] at h
  | _ :: _, [], _, _, _, _, h, _, _, _ => by simp [checkSimMonoAll] at h
  | _ :: _, _ :: _, [], _, _, _, h, _, _, _ => by simp [checkSimMonoAll] at h
  | mk0 :: mks, t0 :: ts, sq0 :: sqs, cur, dim, toHi, h, 0, mk, hget => by
      simp only [checkSimMonoAll, Bool.and_eq_true] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget; exact ⟨t0, sq0, rfl, rfl, h.1⟩
  | mk0 :: mks, t0 :: ts, sq0 :: sqs, cur, dim, toHi, h, idx + 1, mk, hget => by
      simp only [checkSimMonoAll, Bool.and_eq_true] at h
      simp only [List.getElem?_cons_succ] at hget
      exact checkSimMonoAll_get h.2 idx mk hget

/-- **Master `SimTreeL2Plus` Soundness** (with `simMonoPin`, `simTreeTagOk`, and leaf-local `pEvalRoot`). -/
private theorem simTagOk_disj {tagOk : Nat → Nat → Bool} {d : Nat} (leaf : LpTreeL2Plus) :
    simTreeTagOk tagOk (.disj d leaf) = true →
    (match leaf with | .k2t t _ | .quad t _ | .dualChol t _ _ => tagOk d t = true | _ => False) := by
  cases leaf <;> intro h <;> simp only [simTreeTagOk] at h ⊢ <;> first | exact h | cases h

theorem checkSimTreeL2Plus_sound
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (tagOk : Nat → Nat → Bool)
    (guard : Option LpGuard)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ (b : CBox6) (hv : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : OxI.PJet 6),
        (∀ x, (tBox b).mem x → (tBox root).mem x) →
        tagOk idx tags = true →
        pEvalRoot (wpOfBox b) (mkLpCert b (mk tags sqrts)) = some r →
        mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox b).mem x → ff x = F x))) :
    ∀ (tree : SimTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      simTreeTagOk tagOk tree = true →
      checkSimTreeL2Plus mkDags guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x := by
  have hlookup : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
      mkDags[idx]? = some mk → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx mk hmk
    have hlt : idx < mkDags.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmk; cases hmk
    have hltF : idx < Fs.length := by omega
    exact ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeL2Plus at hchk; simp only [simTreeTagOk] at htok
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafL2Plus_sound mk F (tagOk 0) root cur _ htok hvoc hev hsub hchk x hx⟩
  | quad tags sqrts =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeL2Plus at hchk; simp only [simTreeTagOk] at htok
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafL2Plus_sound mk F (tagOk 0) root cur _ htok hvoc hev hsub hchk x hx⟩
  | dualChol tags sqrts lam =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeL2Plus at hchk; simp only [simTreeTagOk] at htok
    cases hmk : mkDags[0]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
      obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafL2Plus_sound mk F (tagOk 0) root cur _ htok hvoc hev hsub hchk x hx⟩
  | disj dagIdx leaf =>
    intro symPairs cur hsub htok hchk x hx _ _
    unfold checkSimTreeL2Plus at hchk
    cases hmk : mkDags[dagIdx]? with
    | none => rw [hmk] at hchk; cases hchk
    | some mk =>
      rw [hmk] at hchk
      obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx mk hmk
      obtain ⟨hvoc, hev⟩ := hspec dagIdx mk F hmk hF
      exact ⟨F, hFmem, sim_checkLpLeafL2Plus_sound mk F (tagOk dagIdx) root cur leaf (simTagOk_disj leaf htok) hvoc hev hsub hchk x hx⟩
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub htok hchk x hx hsym hact
    simp only [simTreeTagOk, Bool.and_eq_true] at htok
    unfold checkSimTreeL2Plus at hchk; simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hlo_c
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hc_hi
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i; dsimp only [boxSplitLeft, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [if_neg h] at hyi; exact hyi
      have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := by
        intro i; unfold boxSplitLeft tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [if_neg h]; exact hx i
      exact ihl symPairs (boxSplitLeft cur dim cut) hsubL htok.1 hchkL x hxL hsym hact
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i; dsimp only [boxSplitRight, tBox] at hyi ⊢
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [if_neg h] at hyi; exact hyi
      have hxR : (tBox (boxSplitRight cur dim cut)).mem x := by
        intro i; unfold boxSplitRight tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [if_neg h]; exact hx i
      exact ihr symPairs (boxSplitRight cur dim cut) hsubR htok.2 hchkR x hxR hsym hact
  | monoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub htok hchk x hx hsym hact
    simp only [simTreeTagOk, Bool.and_eq_true] at htok
    unfold checkSimTreeL2Plus at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        dsimp only at hchk; split at hchk
        · rename_i hstep; rw [Bool.and_eq_true] at hstep; obtain ⟨hgsafe, hmstep⟩ := hstep
          cases Fs with
          | nil => simp at hlen
          | cons F restF =>
            cases restF with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
              unfold checkMonoStep at hmstep; split at hmstep
              · rename_i hv
                cases hr : pEvalRoot (wpOfBox cur) (mkLpCert cur (mk tags sqrts)) with
                | none => simp [hr] at hmstep
                | some r =>
                  simp only [hr] at hmstep
                  have hne : mk tags sqrts ≠ [] := by
                    intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp, Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at hr
                  obtain ⟨ff, fs, hfold, hff⟩ := hev cur hv tags sqrts r hsub htok.1 hr hne
                  obtain ⟨hE⟩ := pEvalRoot_sound hv (hvoc tags sqrts) hfold hr
                  have hle := pCheckMonoDir_sound hv hE dim toHi hmstep x hx
                  set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
                  have hx' := sim_boxPinFace_mem hx dim toHi
                  have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (sim_boxPinFace_sub hv dim toHi y hy)
                  set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
                  have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
                    cases toHi
                    · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact sim_symPairs_update_lo hsym dim (hx dim).1
                    · simp only [nsp, ↓reduceIte] at x' ⊢; exact sim_symPairs_update_hi hsym dim (hx dim).2
                  have hact' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
                  obtain ⟨F', hF'mem, hF'pos⟩ := ih nsp (boxPinFace cur dim toHi) hsub' htok.2 hchk x' hx' hsym' hact'
                  simp only [List.mem_singleton] at hF'mem; subst hF'mem
                  have h1 := hff x' (sim_boxPinFace_sub hv dim toHi x' hx'); have h2 := hff x hx
                  exact ⟨F', List.mem_singleton.mpr rfl, by linarith⟩
              · cases hmstep
        · cases hchk
  | simMonoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub htok hchk x hx hsym hact
    simp only [simTreeTagOk, Bool.and_eq_true] at htok
    unfold checkSimTreeL2Plus at hchk; dsimp only at hchk
    split at hchk
    · rename_i hstep; rw [Bool.and_eq_true] at hstep; obtain ⟨hgsafe, hall⟩ := hstep
      cases mkDags with
      | nil =>
        have hFnil : Fs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
        subst hFnil
        have hne : False := by
          have hv : boxValidB cur.lo cur.hi = true := by
            have := hx 0; exact List.all_eq_true.mpr fun i _ => by
              rw [qrVal_le]; exact_mod_cast le_trans (hx i).1 (hx i).2
          set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
          have hx' := sim_boxPinFace_mem hx dim toHi
          have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (sim_boxPinFace_sub hv dim toHi y hy)
          set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
          have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
            cases toHi
            · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact sim_symPairs_update_lo hsym dim (hx dim).1
            · simp only [nsp, ↓reduceIte] at x' ⊢; exact sim_symPairs_update_hi hsym dim (hx dim).2
          have hact' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
          obtain ⟨_, hm, _⟩ := ih nsp (boxPinFace cur dim toHi) hsub' htok.2 hchk x' hx' hsym' hact'
          cases hm
        exact False.elim hne
      | cons mk0 mkr =>
        have hv : boxValidB cur.lo cur.hi = true := checkSimMonoAll_valid (List.cons_ne_nil _ _) hall
        set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
        have hx' := sim_boxPinFace_mem hx dim toHi
        have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
          fun y hy => hsub y (sim_boxPinFace_sub hv dim toHi y hy)
        set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
        have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
          cases toHi
          · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact sim_symPairs_update_lo hsym dim (hx dim).1
          · simp only [nsp, ↓reduceIte] at x' ⊢; exact sim_symPairs_update_hi hsym dim (hx dim).2
        have hact' := guardMonoSafeB_sound guard cur dim toHi x hx hact hgsafe
        obtain ⟨F', hF'mem, hF'pos⟩ := ih nsp (boxPinFace cur dim toHi) hsub' htok.2 hchk x' hx' hsym' hact'
        obtain ⟨idx, hidx_lt, hF'eq⟩ := List.getElem_of_mem hF'mem
        have hidx_mk : idx < (mk0 :: mkr).length := by omega
        set mk := (mk0 :: mkr)[idx]
        have hmk_get : (mk0 :: mkr)[idx]? = some mk := List.getElem?_eq_getElem hidx_mk
        have hF_get : Fs[idx]? = some F' := by rw [List.getElem?_eq_getElem hidx_lt, hF'eq]
        obtain ⟨t, sq, ht_get, _, hmstep⟩ := checkSimMonoAll_get hall idx mk hmk_get
        have htok_i : tagOk idx t = true := by
          have := simTagGo_get tagOk 0 tags htok.1 idx t ht_get; simpa using this
        obtain ⟨hvoc, hev⟩ := hspec idx mk F' hmk_get hF_get
        unfold checkMonoStep at hmstep; rw [if_pos hv] at hmstep
        cases hr : pEvalRoot (wpOfBox cur) (mkLpCert cur (mk t sq)) with
        | none => simp [hr] at hmstep
        | some r =>
          simp only [hr] at hmstep
          have hne : mk t sq ≠ [] := by
            intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp, Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at hr
          obtain ⟨ff, fs, hfold, hff⟩ := hev cur hv t sq r hsub htok_i hr hne
          obtain ⟨hE⟩ := pEvalRoot_sound hv (hvoc t sq) hfold hr
          have hle := pCheckMonoDir_sound hv hE dim toHi hmstep x hx
          have h1 := hff x' (sim_boxPinFace_sub hv dim toHi x' hx'); have h2 := hff x hx
          exact ⟨F', hF'mem, by linarith⟩
    · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    intro symPairs cur hsub htok hchk x hx hsym hact
    simp only [simTreeTagOk, Bool.and_eq_true] at htok
    unfold checkSimTreeL2Plus at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        dsimp only at hchk; split at hchk
        · rename_i hstep; rw [Bool.and_eq_true] at hstep hchk
          obtain ⟨hgsafe, hcstep⟩ := hstep; obtain ⟨hchkLo, hchkHi⟩ := hchk
          cases Fs with
          | nil => simp at hlen
          | cons F restF =>
            cases restF with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
              unfold checkConcaveStep at hcstep; split at hcstep
              · rename_i hv
                cases hr : pEvalRoot (wpOfBox cur) (mkLpCert cur (mk tags sqrts)) with
                | none => simp [hr] at hcstep
                | some r =>
                  simp only [hr] at hcstep
                  have hne : mk tags sqrts ≠ [] := by
                    intro hemp; unfold pEvalRoot at hr; simp [mkLpCert, hemp, Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at hr
                  obtain ⟨ff, fs, hfold, hff⟩ := hev cur hv tags sqrts r hsub htok.1.1 hr hne
                  obtain ⟨hE⟩ := pEvalRoot_sound hv (hvoc tags sqrts) hfold hr
                  have hmin := pCheckConcave_sound hv hE dim hcstep x hx
                  set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
                  set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
                  have hxLo := sim_boxPinFace_mem hx dim false
                  have hxHi := sim_boxPinFace_mem hx dim true
                  have hsubLo : ∀ y, (tBox (boxPinFace cur dim false)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (sim_boxPinFace_sub hv dim false y hy)
                  have hsubHi : ∀ y, (tBox (boxPinFace cur dim true)).mem y → (tBox root).mem y :=
                    fun y hy => hsub y (sim_boxPinFace_sub hv dim true y hy)
                  have hactLo := guardConcSafeB_sound guard cur dim false x hx hact hgsafe
                  have hactHi := guardConcSafeB_sound guard cur dim true x hx hact hgsafe
                  obtain ⟨FLo, hFLoMem, hFLoPos⟩ := ihLo (symPairs.filter (fun p => p.2 != dim))
                    (boxPinFace cur dim false) hsubLo htok.1.2 hchkLo xLo hxLo (sim_symPairs_update_lo hsym dim (hx dim).1) hactLo
                  obtain ⟨FHi, hFHiMem, hFHiPos⟩ := ihHi (symPairs.filter (fun p => p.1 != dim))
                    (boxPinFace cur dim true) hsubHi htok.2 hchkHi xHi hxHi (sim_symPairs_update_hi hsym dim (hx dim).2) hactHi
                  simp only [List.mem_singleton] at hFLoMem hFHiMem; subst hFLoMem; subst hFHiMem
                  have h1 := hff xLo (sim_boxPinFace_sub hv dim false xLo hxLo)
                  have h2 := hff xHi (sim_boxPinFace_sub hv dim true xHi hxHi)
                  have h3 := hff x hx
                  have hltmin : 0 < min (ff xLo) (ff xHi) := lt_min (by linarith) (by linarith)
                  exact ⟨FHi, List.mem_singleton.mpr rfl, by linarith⟩
              · cases hcstep
        · cases hchk
  | symPrune a b =>
    intro symPairs cur _ _ hchk x hx hsym _
    unfold checkSimTreeL2Plus at hchk; rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem; obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (qrVal_lt _ _).mp hlt
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | guardPrune =>
    intro symPairs cur _ _ hchk x hx _ hact
    unfold checkSimTreeL2Plus at hchk
    cases guard with
    | none => cases hchk
    | some g =>
      rw [Bool.and_eq_true] at hchk
      have hpos := guardPrunedB_sound g cur x hx hchk.2
      unfold guardActive at hact
      linarith

/-! ## 2. Wave W4b DAG Vocabulary & Fold Soundness -/

theorem vocab_eulerTaumPureBlock (sig : Nat) (s0 s1 s2 s3 : QR) :
    ∀ nd ∈ (eulerTaumPureBlock sig s0 s1 s2 s3).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold eulerTaumPureBlock; dsimp only
  refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list
    vocab_lpPrelude (vocab_lpDelta _ _ _ _ _)) ?_) (vocab_lpDih _ _ _)) (vocab_lpDih _ _ _))
    (vocab_lpDih _ _ _)) ?_
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]

theorem vocab_mud222Block (ia ib ic : Nat) (m0 m1 m2 m3 : QR) (base : Nat) :
    ∀ nd ∈ mud222Block ia ib ic m0 m1 m2 m3 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mud222Block
  refine vocab_list (vocab_list ?_ (vocab_deltaFromABlock _ _ _ _ _ _ _)) ?_
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl <;> simp [mk2]
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc, mks]

theorem vocab_flatTerm2Block (dVal : QR) (ia ib ic : Nat) (f0 f1 f2 f3 e0 e1 e2 e3 : QR) (base : Nat) :
    ∀ nd ∈ flatTerm2Block dVal ia ib ic f0 f1 f2 f3 e0 e1 e2 e3 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold flatTerm2Block
  refine vocab_list (vocab_ups _ _ _ _) ?_
  intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [mk2, mkc, mks]

theorem vocab_mkDeltaGtNodes (sVal thresh : QR) (ia ib ic tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkDeltaGtNodes sVal thresh ia ib ic tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkDeltaGtNodes
  refine vocab_list (vocab_list (vocab_list vocab_lpPrelude ?_) (vocab_deltaFromABlock _ _ _ _ _ _ _)) ?_
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl <;> simp [mk2, mkc]

theorem vocab_mkW4b2320Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b2320Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b2320Nodes
  split
  · refine vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _) (vocab_mud222Block _ _ _ _ _ _ _ _)) ?_
    intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b7903Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b7903Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b7903Nodes
  split
  · refine vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _) (vocab_mud222Block _ _ _ _ _ _ _ _)) ?_
    intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b7997Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b7997Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b7997Nodes
  split
  · refine vocab_list (vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _)
      (vocab_mud222Block _ _ _ _ _ _ _ _)) (vocab_mud222Block _ _ _ _ _ _ _ _)) ?_
    intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b2565Nodes (c0 : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b2565Nodes c0 sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b2565Nodes
  split
  · refine vocab_list (vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _)
      (vocab_flatTerm2Block _ _ _ _ _ _ _ _ _ _ _ _ _)) (vocab_mud222Block _ _ _ _ _ _ _ _)) ?_
    intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkW4b1008Nodes (cLin : QR) (sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkW4b1008Nodes cLin sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkW4b1008Nodes
  split
  · refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_eulerTaumPureBlock _ _ _ _ _)
      (vocab_flatTerm2Block _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_)
      (vocab_flatTerm2Block _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_
    · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl|rfl <;> simp [mk2, mkc]
    · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro _ h; cases h

/-- Helper: fold `eulerTaumPureBlock` cleanly via `fold_lpDihBlock_pt` (`t0 ∈ {0, 1}`, `t1 = 0`, `t2 = 0`). -/
theorem fold_eulerTaumPureBlock {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdelta : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (s0 s1 s2 s3 : QR) :
    ∃ (ft : (Fin 6 → ℝ) → ℝ) (rest : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (eulerTaumPureBlock sig s0 s1 s2 s3).1 [] = some (ft :: rest) ∧
      (ft :: rest).length = (eulerTaumPureBlock sig s0 s1 s2 s3).2 + 1 ∧
      LpPreludeInv (ft :: rest) ∧
      (∀ x, (tBox root).mem x → ft x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨n51, h51⟩ := opaque_fn (fun x => x 1 * x 2)
  obtain ⟨n52, h52⟩ := opaque_fn (fun x => x 0 * n51 x)
  obtain ⟨n53, h53⟩ := opaque_fn (fun x => n52 x * 2)
  obtain ⟨n54, h54⟩ := opaque_fn (fun x => x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3))
  obtain ⟨n55, h55⟩ := opaque_fn (fun x => x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))
  obtain ⟨n56, h56⟩ := opaque_fn (fun x => n54 x + n55 x)
  obtain ⟨n57, h57⟩ := opaque_fn (fun x => x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
  obtain ⟨n58, h58⟩ := opaque_fn (fun x => n56 x + n57 x)
  obtain ⟨n59, h59⟩ := opaque_fn (fun x => n53 x + n58 x)
  obtain ⟨n60, h60⟩ := opaque_fn (fun x => (n59 x)⁻¹)
  obtain ⟨n61, h61⟩ := opaque_fn (fun x => Real.sqrt (deltaXY x) * n60 x)
  obtain ⟨n62, h62⟩ := opaque_fn (fun x => Real.arctan (n61 x))
  obtain ⟨n63, h63⟩ := opaque_fn (fun x => n62 x * 2)
  set mSol := [n63, n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51]
  have hfoldSol : FoldI evalLpFunI
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
      some (mSol ++ acc0) := by
    have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
        idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
    have hy0 := inv_hy0 hinv0.toLpPreludeInv
    have hy1 := inv_hy1 hinv0.toLpPreludeInv
    have hy2 := inv_hy2 hinv0.toLpPreludeInv
    have s0' : evalLpFunI acc0 (mk2 4 1 2) = some n51 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hy1, hy2, h51]
    have s1' : evalLpFunI ([n51] ++ acc0) (mk2 4 0 51) = some n52 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, lp_hd0 acc0 hlen0 n51, h52]
    have s2' : evalLpFunI ([n52, n51] ++ acc0) (mk2 4 52 14) = some n53 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (52 : Nat) = 51 + [n51].length from rfl, lp_hd acc0 hlen0 n52 _, go0 _ 14 (by omega), hinv0.hc2, h53]
    have s3' : evalLpFunI ([n53, n52, n51] ++ acc0) (mk2 4 0 25) = some n54 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 25 (by omega), hinv0.ha1, h54]
    have s4' : evalLpFunI ([n54, n53, n52, n51] ++ acc0) (mk2 4 1 29) = some n55 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 1 (by omega), hy1, go0 _ 29 (by omega), hinv0.ha2, h55]
    have s5' : evalLpFunI ([n55, n54, n53, n52, n51] ++ acc0) (mk2 2 54 55) = some n56 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (54 : Nat) = 51 + [n53, n52, n51].length from rfl, lp_st_p acc0 hlen0 [n55] _ n54, show (55 : Nat) = 51 + [n54, n53, n52, n51].length from rfl, lp_hd acc0 hlen0 n55 _, h56]
    have s6' : evalLpFunI ([n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 2 33) = some n57 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 2 (by omega), hy2, go0 _ 33 (by omega), hinv0.ha3, h57]
    have s7' : evalLpFunI ([n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 56 57) = some n58 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (56 : Nat) = 51 + [n55, n54, n53, n52, n51].length from rfl, lp_st_p acc0 hlen0 [n57] _ n56, show (57 : Nat) = 51 + [n56, n55, n54, n53, n52, n51].length from rfl, lp_hd acc0 hlen0 n57 _, h58]
    have s8' : evalLpFunI ([n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 53 58) = some n59 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (53 : Nat) = 51 + [n52, n51].length from rfl, lp_st_p acc0 hlen0 [n58, n57, n56, n55, n54] _ n53, show (58 : Nat) = 51 + [n57, n56, n55, n54, n53, n52, n51].length from rfl, lp_hd acc0 hlen0 n58 _, h59]
    have s9' : evalLpFunI ([n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 5 59 0) = some n60 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (59 : Nat) = 51 + [n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, lp_hd acc0 hlen0 n59 _, h60]
    have s10' : evalLpFunI ([n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 45 60) = some n61 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 45 (by omega), hinv0.hsqrtD, show (60 : Nat) = 51 + [n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, lp_hd acc0 hlen0 n60 _, h61]
    have s11' : evalLpFunI ([n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 11 61 0) = some n62 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (61 : Nat) = 51 + [n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, lp_hd acc0 hlen0 n61 _, h62]
    have s12' : evalLpFunI ([n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 62 14) = some n63 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (62 : Nat) = 51 + [n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, lp_hd acc0 hlen0 n62 _, go0 _ 14 (by omega), hinv0.hc2, h63]
    exact fold_cons_eq s0' (fold_cons_eq s1' (fold_cons_eq s2' (fold_cons_eq s3' (fold_cons_eq s4'
      (fold_cons_eq s5' (fold_cons_eq s6' (fold_cons_eq s7' (fold_cons_eq s8' (fold_cons_eq s9'
      (fold_cons_eq s10' (fold_cons_eq s11' (fold_cons_eq s12' rfl))))))))))))
  set accS := mSol ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append mSol
  have hlenS : accS.length = 64 := by simp [accS, mSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = 51 + [n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl]
    exact lp_hd acc0 hlen0 n63 _
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64
  set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length
  set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_pt 0 (by omega) t0 accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 : LpDeltaInv accD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlenS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_pt 1 (by omega) t1 accD0 hinvD0
  rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 : LpDeltaInv accD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlenD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_pt 2 (by omega) t2 accD1 hinvD1
  rw [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1
  have hinvD2 : LpDeltaInv accD2 := hinvD1.append (fd2 :: md2)
  have hlenD2 : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hget_63 : idxGetG accD2 63 = some n63 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1) ++ (fd0 :: md0)) ++ accS := by simp [accD2, accD1, accD0, List.append_assoc]
    rw [hm, idxGetG_append _ accS 63 (by rw [hlenS]; omega), hget63]
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1)) ++ accD0 := by simp [accD2, accD1, List.append_assoc]
    rw [hm, idxGetG_append _ accD0 _ (by rw [hlenD0]; simp only [List.length_cons] at hld0; omega)]
    rw [show b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length by rw [hlenS]; simp only [List.length_cons] at hld0; omega]
    exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [idxGetG_append (fd2 :: md2) accD1 _ (by rw [hlenD1]; simp only [List.length_cons, b2] at hld1 ⊢; omega)]
    rw [show b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length by rw [hlenD0]; simp only [List.length_cons] at hld1; omega]
    exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 := by
    rw [show b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length by rw [hlenD1]; simp only [List.length_cons] at hld2; omega]
    exact get_head_lp fd2 md2 accD1
  have hb64 : 64 ≤ b := by
    have : (lpDihBlock 0 t0 b0).length ≥ 0 := Nat.zero_le _; omega
  have go2 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b →
      idxGetG (m ++ accD2) idx = idxGetG accD2 idx := fun m idx hi => idxGetG_append m accD2 idx (by rw [hlenD2]; exact hi)
  obtain ⟨u0, hu0⟩ := opaque_fn (fun x => x 0 - 2)
  obtain ⟨u1, hu1'⟩ := opaque_fn (fun x => u0 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u2, hu2'⟩ := opaque_fn (fun x => x 1 - 2)
  obtain ⟨u3, hu3'⟩ := opaque_fn (fun x => u2 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u4, hu4⟩ := opaque_fn (fun x => x 2 - 2)
  obtain ⟨u5, hu5⟩ := opaque_fn (fun x => u4 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u6, hu6⟩ := opaque_fn (fun x => fd0 x * u1 x)
  obtain ⟨u7, hu7⟩ := opaque_fn (fun x => fd1 x * u3 x)
  obtain ⟨u8, hu8⟩ := opaque_fn (fun x => u6 x + u7 x)
  obtain ⟨u9, hu9⟩ := opaque_fn (fun x => fd2 x * u5 x)
  obtain ⟨u10, hu10⟩ := opaque_fn (fun x => u8 x + u9 x)
  obtain ⟨u11, hu11⟩ := opaque_fn (fun x => n63 x + u10 x)
  obtain ⟨u12, hu12⟩ := opaque_fn (fun x => u11 x - sol0)
  set mT := [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  have hidx0 : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by simp only [List.length_cons] at hld0; omega
  have hidx1 : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by simp only [List.length_cons] at hld1; omega
  have hidx2 : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by simp only [List.length_cons] at hld2; omega
  have hfoldT : FoldI evalLpFunI
      [mk2 3 0 14, mk2 4 b 22, mk2 3 1 14, mk2 4 (b+2) 22, mk2 3 2 14, mk2 4 (b+4) 22,
       mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+1),
       mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+3),
       mk2 2 (b+6) (b+7),
       mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+5),
       mk2 2 (b+8) (b+9), mk2 2 63 (b+10), mk2 3 (b+11) 20] accD2 = some (mT ++ accD2) := by
    have r0 : evalLpFunI accD2 (mk2 3 0 14) = some u0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [inv_hy0 hinvD2.toLpPreludeInv, hinvD2.hc2, hu0]
    have r1 : evalLpFunI ([u0] ++ accD2) (mk2 4 b 22) = some u1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_hd0 accD2 hlenD2 u0, go2 _ 22 (by omega), hinvD2.hRhoSlope, hu1']
    have r2 : evalLpFunI ([u1, u0] ++ accD2) (mk2 3 1 14) = some u2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ 1 (by omega), inv_hy1 hinvD2.toLpPreludeInv, go2 _ 14 (by omega), hinvD2.hc2, hu2']
    have r3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 4 (b+2) 22) = some u3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+2 = b+[u1,u0].length from rfl, lp_hd accD2 hlenD2 u2 _, go2 _ 22 (by omega), hinvD2.hRhoSlope, hu3']
    have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ 2 (by omega), inv_hy2 hinvD2.toLpPreludeInv, go2 _ 14 (by omega), hinvD2.hc2, hu4]
    have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+4 = b+[u3,u2,u1,u0].length from rfl, lp_hd accD2 hlenD2 u4 _, go2 _ 22 (by omega), hinvD2.hRhoSlope, hu5]
    have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+1)) = some u6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ _ hidx0, hget_d0, show b+1 = b+[u0].length from rfl, lp_st_p accD2 hlenD2 [u5,u4,u3,u2] _ u1, hu6]
    have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+3)) = some u7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ _ hidx1, hget_d1, show b+3 = b+[u2,u1,u0].length from rfl, lp_st_p accD2 hlenD2 [u6,u5,u4] _ u3, hu7]
    have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+6) (b+7)) = some u8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+6 = b+[u5,u4,u3,u2,u1,u0].length from rfl, lp_st_p accD2 hlenD2 [u7] _ u6, show b+7 = b+[u6,u5,u4,u3,u2,u1,u0].length from rfl, lp_hd accD2 hlenD2 u7 _, hu8]
    have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+5)) = some u9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ _ hidx2, hget_d2, show b+5 = b+[u4,u3,u2,u1,u0].length from rfl, lp_st_p accD2 hlenD2 [u8,u7,u6] _ u5, hu9]
    have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+8) (b+9)) = some u10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+8 = b+[u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, lp_st_p accD2 hlenD2 [u9] _ u8, show b+9 = b+[u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, lp_hd accD2 hlenD2 u9 _, hu10]
    have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 63 (b+10)) = some u11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ 63 (by omega), hget_63, show b+10 = b+[u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, lp_hd accD2 hlenD2 u10 _, hu11]
    have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+11) 20) = some u12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+11 = b+[u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, lp_hd accD2 hlenD2 u11 _, go2 _ 20 (by omega), hinvD2.hSol0, hu12]
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 rfl))))))))))))
  have hfull : FoldI evalLpFunI (eulerTaumPureBlock sig s0 s1 s2 s3).1 [] = some (mT ++ accD2) := by
    unfold eulerTaumPureBlock; dsimp only
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        ← List.append_assoc lpPreludeNodes]
    exact fold_append_chain hfold0 (fold_append_chain hfoldSol
      (fold_append_chain hfd0 (fold_append_chain hfd1 (fold_append_chain hfd2 hfoldT))))
  refine ⟨u12, [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2, hfull, ?_, ?_, ?_⟩
  · simp only [eulerTaumPureBlock, List.length_cons, List.length_append, List.length_nil, hlenD2, b, b2, b1, b0, t0, t1, t2]; omega
  · exact (hinvD2.append mT).toLpPreludeInv
  · intro x hx
    have hinv_d0 := hfd0_eq x (hcoord x hx) (hdelta x hx) (fun _ => hlo0 x hx) (fun h0 h1 => by omega)
    have hinv_d1 := hfd1_eq x (hcoord x hx) (hdelta x hx) (fun h1 => by omega) (fun h0 _ => by omega)
    have hinv_d2 := hfd2_eq x (hcoord x hx) (hdelta x hx) (fun h1 => by omega) (fun h0 _ => by omega)
    simp only [cycDihY] at hinv_d0 hinv_d1 hinv_d2
    have h59x : n59 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      simp only [h59, h53, h52, h51, h58, h56, h54, h55, h57]
      unfold twoEulerAY; ring
    have htc := taumCombo_eq_eulerTaum 0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hcoord x hx 0) (hcoord x hx 1) (hcoord x hx 2)
      (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hdelta x hx)
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [hu12, hu11, hu10, hu9, hu8, hu7, hu6, hu5, hu4, hu3', hu2', hu1', hu0,
        h63, h62, h61, h60, h59x, hdxy, hinv_d0, hinv_d1, hinv_d2]
    linarith

/-- Compositional fold of `mud222Block` (24 nodes): returns `mu * sqrt(deltaX(4, xa, xb, xc, 4, 4))`. -/
theorem fold_mud222Block (ia ib ic : Fin 6) (m0 m1 m2 m3 : QR)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ (fm : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (mud222Block ia.val ib.val ic.val m0 m1 m2 m3 acc.length) acc =
        some (fm :: more ++ acc) ∧
      more.length = 23 ∧
      (∀ x, fm x = (247 / 2500 - (1 / 100 : ℝ) * (x ia + x ib)) *
        Real.sqrt (deltaX 4 (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4)) := by
  set base := acc.length
  have h24 : 24 ≤ base := hinv.hlen
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  obtain ⟨a0, ha0⟩ := opaque_fn (fun x => x ia * x ia + x ib * x ib)
  obtain ⟨a1, ha1⟩ := opaque_fn (fun x => a0 x - x ic * x ic)
  have hfA1 : FoldI evalLpFunI [mk2 2 (6 + ia.val) (6 + ib.val), mk2 3 base (6 + ic.val)] acc =
      some ([a1, a0] ++ acc) := by
    have s0 : evalLpFunI acc (mk2 2 (6 + ia.val) (6 + ib.val)) = some a0 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hx ia, hinv.hx ib, ha0]
    have s1 : evalLpFunI ([a0] ++ acc) (mk2 3 base (6 + ic.val)) = some a1 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [lp_hd0 acc rfl a0, go _ (6 + ic.val) (by omega), hinv.hx ic, ha1]
    exact fold_cons_eq s0 (fold_cons_eq s1 rfl)
  set acc1 := [a1, a0] ++ acc
  have hlen1 : acc1.length = base + 2 := by simp [acc1, base]
  have hinv1 : LpPreludeInv acc1 := hinv.append [a1, a0]
  have hga1 : idxGetG acc1 (base + 1) = some a1 := by
    rw [show base + 1 = acc.length + [a0].length from rfl]; exact lp_hd acc rfl a1 _
  obtain ⟨fDx, mDx, hfDx, hlDx, hfDx_eq⟩ := fold_deltaFromABlock 16 (6 + ia.val) (6 + ib.val)
    (base + 1) (6 + ib.val) (6 + ia.val) acc1
    (fun _ => 4) (fun x => x ia * x ia) (fun x => x ib * x ib) a1 (fun x => x ib * x ib) (fun x => x ia * x ia)
    hinv1 hinv1.hc4 (by omega) (hinv1.hx ia) (by omega) (hinv1.hx ib) (by omega)
    hga1 (by omega) (hinv1.hx ib) (by omega) (hinv1.hx ia) (by omega)
  rw [hlen1] at hfDx
  set acc2 := (fDx :: mDx) ++ acc1
  have hlen2 : acc2.length = base + 17 := by simp [acc2, hlDx, hlen1]; omega
  have hinv2 : LpPreludeInv acc2 := hinv1.append (fDx :: mDx)
  have hgetDx : idxGetG acc2 (base + 16) = some fDx := by
    rw [show base + 16 = acc1.length + mDx.length by rw [hlen1, hlDx]]; exact get_head_lp fDx mDx acc1
  have go2 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base + 17 →
      idxGetG (m ++ acc2) idx = idxGetG acc2 idx := fun m idx hi => idxGetG_append m acc2 idx (by rw [hlen2]; exact hi)
  obtain ⟨t0, ht0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨247, 2499⟩ : ℝ))
  obtain ⟨t1, ht1⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨1, 99⟩ : ℝ))
  obtain ⟨t2, ht2⟩ := opaque_fn (fun x => x ia + x ib)
  obtain ⟨t3, ht3⟩ := opaque_fn (fun x => t1 x * t2 x)
  obtain ⟨t4, ht4⟩ := opaque_fn (fun x => t0 x - t3 x)
  obtain ⟨t5, ht5⟩ := opaque_fn (fun x => Real.sqrt (fDx x))
  obtain ⟨t6, ht6⟩ := opaque_fn (fun x => t4 x * t5 x)
  set mT := [t6, t5, t4, t3, t2, t1, t0]
  have hfT : FoldI evalLpFunI
      [mkc ⟨247, 2499⟩, mkc ⟨1, 99⟩, mk2 2 ia.val ib.val, mk2 4 (base+18) (base+19),
       mk2 3 (base+17) (base+20), mks (base+16) m0 m1 m2 m3, mk2 4 (base+21) (base+22)] acc2 =
      some (mT ++ acc2) := by
    have r0 : evalLpFunI acc2 (mkc ⟨247, 2499⟩) = some t0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, ht0]
    have r1 : evalLpFunI ([t0] ++ acc2) (mkc ⟨1, 99⟩) = some t1 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, ht1]
    have r2 : evalLpFunI ([t1, t0] ++ acc2) (mk2 2 ia.val ib.val) = some t2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ ia.val (by omega), hinv2.hy ia, go2 _ ib.val (by omega), hinv2.hy ib, ht2]
    have r3 : evalLpFunI ([t2, t1, t0] ++ acc2) (mk2 4 (base+18) (base+19)) = some t3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+18 = (base+17)+[t0].length from rfl, lp_st_p acc2 hlen2 [t2] _ t1, show base+19 = (base+17)+[t1,t0].length from rfl, lp_hd acc2 hlen2 t2 _, ht3]
    have r4 : evalLpFunI ([t3, t2, t1, t0] ++ acc2) (mk2 3 (base+17) (base+20)) = some t4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+17 = (base+17)+[].length from rfl, lp_st_p acc2 hlen2 [t3,t2,t1] _ t0, show base+20 = (base+17)+[t2,t1,t0].length from rfl, lp_hd acc2 hlen2 t3 _, ht4]
    have r5 : evalLpFunI ([t4, t3, t2, t1, t0] ++ acc2) (mks (base+16) m0 m1 m2 m3) = some t5 := by simp only [evalLpFunI, evalLpFun, mks]; rw [go2 _ (base+16) (by omega), hgetDx, ht5]
    have r6 : evalLpFunI ([t5, t4, t3, t2, t1, t0] ++ acc2) (mk2 4 (base+21) (base+22)) = some t6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+21 = (base+17)+[t3,t2,t1,t0].length from rfl, lp_st_p acc2 hlen2 [t5] _ t4, show base+22 = (base+17)+[t4,t3,t2,t1,t0].length from rfl, lp_hd acc2 hlen2 t5 _, ht6]
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 (fold_cons_eq r6 rfl))))))
  refine ⟨t6, [t5, t4, t3, t2, t1, t0] ++ (fDx :: mDx) ++ [a1, a0], ?_, ?_, ?_⟩
  · unfold mud222Block; rw [List.append_assoc]
    have h := fold_append_chain hfA1 (fold_append_chain hfDx hfT)
    simpa [mT, acc2, acc1, List.append_assoc] using h
  · simp [hlDx]
  · intro x
    simp only [ht6, ht5, ht4, ht3, ht2, ht1, ht0, hfDx_eq, ha1, ha0, qrToQ_eq_real]
    have hdel : 4 * 4 * (x ia * x ia * (x ib * x ib)) - 4 * ((x ia * x ia + x ib * x ib - x ic * x ic) *
        (x ia * x ia + x ib * x ib - x ic * x ic)) - x ia * x ia * (x ib * x ib * (x ib * x ib)) -
        x ib * x ib * (x ia * x ia * (x ia * x ia)) +
        (x ia * x ia + x ib * x ib - x ic * x ic) * (x ib * x ib) * (x ia * x ia) =
        deltaX 4 (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4 := by unfold deltaX; ring
    rw [hdel]; norm_num

/-- Compositional fold of `flatTerm2Block` (28 nodes). -/
theorem fold_flatTerm2Block (dVal : QR) (ia ib ic : Fin 6) (f0 f1 f2 f3 e0 e1 e2 e3 : QR)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (flatTerm2Block dVal ia.val ib.val ic.val f0 f1 f2 f3 e0 e1 e2 e3 acc.length) acc =
        some (ff :: more ++ acc) ∧
      more.length = 27 ∧
      (∀ x, ff x = sol0 * (25 / 13 : ℝ) *
        (Real.sqrt (((x ia * x ia + x ib * x ib - x ic * x ic + 8) * (1 / 2)) +
          Real.sqrt ((16 - x ic * x ic) * upsX (x ia * x ia) (x ib * x ib) (x ic * x ic) -
            4 * (qrToQ dVal : ℝ)) * (2 * x ic)⁻¹) - 63 / 25)) := by
  set base := acc.length
  have h24 : 24 ≤ base := hinv.hlen
  obtain ⟨mU, hfU, hlU⟩ := fold_upsBlock ia ib ic acc hinv
  set fUps : (Fin 6 → ℝ) → ℝ := fun x => upsX (x ia * x ia) (x ib * x ib) (x ic * x ic)
  set acc1 := (fUps :: mU) ++ acc
  have hlen1 : acc1.length = base + 6 := by simp [acc1, hlU, base]; omega
  have hinv1 : LpPreludeInv acc1 := hinv.append (fUps :: mU)
  have hgetU : idxGetG acc1 (base + 5) = some fUps := by
    rw [show base + 5 = acc.length + mU.length by rw [hlU]]; exact get_head_lp fUps mU acc
  have go1 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base + 6 →
      idxGetG (m ++ acc1) idx = idxGetG acc1 idx := fun m idx hi => idxGetG_append m acc1 idx (by rw [hlen1]; exact hi)
  obtain ⟨c0, hc0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨16, 0⟩ : ℝ))
  obtain ⟨c1, hc1⟩ := opaque_fn (fun x => c0 x - x ic * x ic)
  obtain ⟨c2, hc2⟩ := opaque_fn (fun x => c1 x * fUps x)
  obtain ⟨c3, hc3⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ (dVal.mul ⟨4, 0⟩) : ℝ))
  obtain ⟨c4, hc4⟩ := opaque_fn (fun x => c2 x - c3 x)
  obtain ⟨c5, hc5⟩ := opaque_fn (fun x => x ia * x ia + x ib * x ib)
  obtain ⟨c6, hc6⟩ := opaque_fn (fun x => c5 x - x ic * x ic)
  obtain ⟨c7, hc7⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨8, 0⟩ : ℝ))
  obtain ⟨c8, hc8⟩ := opaque_fn (fun x => c6 x + c7 x)
  obtain ⟨c9, hc9⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨1, 1⟩ : ℝ))
  obtain ⟨c10, hc10⟩ := opaque_fn (fun x => c8 x * c9 x)
  obtain ⟨c11, hc11⟩ := opaque_fn (fun x => Real.sqrt (c4 x))
  obtain ⟨c12, hc12⟩ := opaque_fn (fun x => 2 * x ic)
  obtain ⟨c13, hc13⟩ := opaque_fn (fun x => (c12 x)⁻¹)
  obtain ⟨c14, hc14⟩ := opaque_fn (fun x => c11 x * c13 x)
  obtain ⟨c15, hc15⟩ := opaque_fn (fun x => c10 x + c14 x)
  obtain ⟨c16, hc16⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨25, 12⟩ : ℝ))
  obtain ⟨c17, hc17⟩ := opaque_fn (fun x => sol0 * c16 x)
  obtain ⟨c18, hc18⟩ := opaque_fn (fun x => Real.sqrt (c15 x))
  obtain ⟨c19, hc19⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨63, 24⟩ : ℝ))
  obtain ⟨c20, hc20⟩ := opaque_fn (fun x => c18 x - c19 x)
  obtain ⟨c21, hc21⟩ := opaque_fn (fun x => c17 x * c20 x)
  set mR := [c21, c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0]
  have hfR : FoldI evalLpFunI
      [mkc ⟨16, 0⟩, mk2 3 (base+6) (6+ic.val), mk2 4 (base+7) (base+5),
       mkc (dVal.mul ⟨4, 0⟩), mk2 3 (base+8) (base+9),
       mk2 2 (6+ia.val) (6+ib.val), mk2 3 (base+11) (6+ic.val), mkc ⟨8, 0⟩,
       mk2 2 (base+12) (base+13), mkc ⟨1, 1⟩, mk2 4 (base+14) (base+15),
       mks (base+10) f0 f1 f2 f3, mk2 4 14 ic.val, mk2 5 (base+18) 0,
       mk2 4 (base+17) (base+19), mk2 2 (base+16) (base+20),
       mkc ⟨25, 12⟩, mk2 4 20 (base+22), mks (base+21) e0 e1 e2 e3,
       mkc ⟨63, 24⟩, mk2 3 (base+24) (base+25), mk2 4 (base+23) (base+26)] acc1 = some (mR ++ acc1) := by
    have s0 : evalLpFunI acc1 (mkc ⟨16, 0⟩) = some c0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hc0]
    have s1 : evalLpFunI ([c0] ++ acc1) (mk2 3 (base+6) (6+ic.val)) = some c1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_hd0 acc1 hlen1 c0, go1 _ (6+ic.val) (by omega), hinv1.hx ic, hc1]
    have s2 : evalLpFunI ([c1, c0] ++ acc1) (mk2 4 (base+7) (base+5)) = some c2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+7 = (base+6)+[c0].length from rfl, lp_hd acc1 hlen1 c1 _, go1 _ (base+5) (by omega), hgetU, hc2]
    have s3 : evalLpFunI ([c2, c1, c0] ++ acc1) (mkc (dVal.mul ⟨4, 0⟩)) = some c3 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hc3]
    have s4 : evalLpFunI ([c3, c2, c1, c0] ++ acc1) (mk2 3 (base+8) (base+9)) = some c4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+8 = (base+6)+[c1,c0].length from rfl, lp_st_p acc1 hlen1 [c3] _ c2, show base+9 = (base+6)+[c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c3 _, hc4]
    have s5 : evalLpFunI ([c4, c3, c2, c1, c0] ++ acc1) (mk2 2 (6+ia.val) (6+ib.val)) = some c5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go1 _ (6+ia.val) (by omega), hinv1.hx ia, go1 _ (6+ib.val) (by omega), hinv1.hx ib, hc5]
    have s6 : evalLpFunI ([c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 3 (base+11) (6+ic.val)) = some c6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+11 = (base+6)+[c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c5 _, go1 _ (6+ic.val) (by omega), hinv1.hx ic, hc6]
    have s7 : evalLpFunI ([c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mkc ⟨8, 0⟩) = some c7 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hc7]
    have s8 : evalLpFunI ([c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 2 (base+12) (base+13)) = some c8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+12 = (base+6)+[c5,c4,c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c7] _ c6, show base+13 = (base+6)+[c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c7 _, hc8]
    have s9 : evalLpFunI ([c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mkc ⟨1, 1⟩) = some c9 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hc9]
    have s10 : evalLpFunI ([c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 4 (base+14) (base+15)) = some c10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+14 = (base+6)+[c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c9] _ c8, show base+15 = (base+6)+[c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c9 _, hc10]
    have s11 : evalLpFunI ([c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mks (base+10) f0 f1 f2 f3) = some c11 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show base+10 = (base+6)+[c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c10,c9,c8,c7,c6,c5] _ c4, hc11]
    have s12 : evalLpFunI ([c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 4 14 ic.val) = some c12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go1 _ 14 (by omega), hinv1.hc2, go1 _ ic.val (by omega), hinv1.hy ic, hc12]
    have s13 : evalLpFunI ([c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 5 (base+18) 0) = some c13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+18 = (base+6)+[c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c12 _, hc13]
    have s14 : evalLpFunI ([c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 4 (base+17) (base+19)) = some c14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+17 = (base+6)+[c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c13,c12] _ c11, show base+19 = (base+6)+[c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c13 _, hc14]
    have s15 : evalLpFunI ([c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 2 (base+16) (base+20)) = some c15 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+16 = (base+6)+[c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c14,c13,c12,c11] _ c10, show base+20 = (base+6)+[c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c14 _, hc15]
    have s16 : evalLpFunI ([c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mkc ⟨25, 12⟩) = some c16 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hc16]
    have s17 : evalLpFunI ([c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 4 20 (base+22)) = some c17 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go1 _ 20 (by omega), hinv1.hSol0, show base+22 = (base+6)+[c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c16 _, hc17]
    have s18 : evalLpFunI ([c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mks (base+21) e0 e1 e2 e3) = some c18 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show base+21 = (base+6)+[c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c17,c16] _ c15, hc18]
    have s19 : evalLpFunI ([c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mkc ⟨63, 24⟩) = some c19 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hc19]
    have s20 : evalLpFunI ([c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 3 (base+24) (base+25)) = some c20 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+24 = (base+6)+[c17,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c19] _ c18, show base+25 = (base+6)+[c18,c17,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c19 _, hc20]
    have s21 : evalLpFunI ([c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ acc1) (mk2 4 (base+23) (base+26)) = some c21 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+23 = (base+6)+[c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_st_p acc1 hlen1 [c20,c19,c18] _ c17, show base+26 = (base+6)+[c19,c18,c17,c16,c15,c14,c13,c12,c11,c10,c9,c8,c7,c6,c5,c4,c3,c2,c1,c0].length from rfl, lp_hd acc1 hlen1 c20 _, hc21]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
      (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
      (fold_cons_eq s20 (fold_cons_eq s21 rfl)))))))))))))))))))))
  refine ⟨c21, [c20, c19, c18, c17, c16, c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1, c0] ++ (fUps :: mU), ?_, ?_, ?_⟩
  · unfold flatTerm2Block; have h := fold_append_chain hfU hfR; simpa [mR, acc1, List.append_assoc] using h
  · simp [hlU]
  · intro x
    have h4d : (qrToQ (dVal.mul ⟨4, 0⟩) : ℝ) = 4 * (qrToQ dVal : ℝ) := by
      have hd1 : (dVal.d + 1) * (0 + 1) - 1 = dVal.d := by omega
      simp only [OxI.QR.mul, qrToQ_eq_real, hd1]; push_cast; ring
    simp only [hc21, hc20, hc19, hc18, hc17, hc16, hc15, hc14, hc13, hc12, hc11, hc10, hc9, hc8, hc7, hc6, hc5,
        hc4, hc3, hc2, hc1, hc0, h4d]
    simp only [qrToQ_eq_real, fUps]; norm_num

/-- Fold of `mkDeltaGtNodes` (`deltaX(sVal, xa, xb, xc, 4, 4) - thresh`). -/
theorem fold_mkDeltaGtNodes (sVal thresh : QR) (ia ib ic : Fin 6) (tags : Nat) (sqrts : List QR) :
    ∃ ff fs, FoldI evalLpFunI (mkDeltaGtNodes sVal thresh ia.val ib.val ic.val tags sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = deltaX (qrToQ sVal : ℝ) (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4 - (qrToQ thresh : ℝ)) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
  have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
      idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
  obtain ⟨h0, hh0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ sVal : ℝ))
  obtain ⟨h1, hh1⟩ := opaque_fn (fun x => x ia * x ia + x ib * x ib)
  obtain ⟨h2, hh2⟩ := opaque_fn (fun x => h1 x - x ic * x ic)
  obtain ⟨h3, hh3⟩ := opaque_fn (fun x => h0 x + x ib * x ib)
  obtain ⟨h4, hh4⟩ := opaque_fn (fun x => h3 x - 4)
  obtain ⟨h5, hh5⟩ := opaque_fn (fun x => h0 x + x ia * x ia)
  obtain ⟨h6, hh6⟩ := opaque_fn (fun x => h5 x - 4)
  set mH := [h6, h5, h4, h3, h2, h1, h0]
  have hfH : FoldI evalLpFunI
      [mkc sVal, mk2 2 (6+ia.val) (6+ib.val), mk2 3 25 (6+ic.val),
       mk2 2 24 (6+ib.val), mk2 3 27 16, mk2 2 24 (6+ia.val), mk2 3 29 16] acc0 = some (mH ++ acc0) := by
    have r0 : evalLpFunI acc0 (mkc sVal) = some h0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hh0]
    have r1 : evalLpFunI ([h0] ++ acc0) (mk2 2 (6+ia.val) (6+ib.val)) = some h1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ (6+ia.val) (by omega), hinv0.hx ia, go0 _ (6+ib.val) (by omega), hinv0.hx ib, hh1]
    have r2 : evalLpFunI ([h1, h0] ++ acc0) (mk2 3 25 (6+ic.val)) = some h2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (25 : Nat) = 24+[h0].length from rfl, lp_hd acc0 hlen0 h1 _, go0 _ (6+ic.val) (by omega), hinv0.hx ic, hh2]
    have r3 : evalLpFunI ([h2, h1, h0] ++ acc0) (mk2 2 24 (6+ib.val)) = some h3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (24 : Nat) = 24+[].length from rfl, lp_st_p acc0 hlen0 [h2,h1] _ h0, go0 _ (6+ib.val) (by omega), hinv0.hx ib, hh3]
    have r4 : evalLpFunI ([h3, h2, h1, h0] ++ acc0) (mk2 3 27 16) = some h4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (27 : Nat) = 24+[h2,h1,h0].length from rfl, lp_hd acc0 hlen0 h3 _, go0 _ 16 (by omega), hinv0.hc4, hh4]
    have r5 : evalLpFunI ([h4, h3, h2, h1, h0] ++ acc0) (mk2 2 24 (6+ia.val)) = some h5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (24 : Nat) = 24+[].length from rfl, lp_st_p acc0 hlen0 [h4,h3,h2,h1] _ h0, go0 _ (6+ia.val) (by omega), hinv0.hx ia, hh5]
    have r6 : evalLpFunI ([h5, h4, h3, h2, h1, h0] ++ acc0) (mk2 3 29 16) = some h6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (29 : Nat) = 24+[h4,h3,h2,h1,h0].length from rfl, lp_hd acc0 hlen0 h5 _, go0 _ 16 (by omega), hinv0.hc4, hh6]
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 (fold_cons_eq r6 rfl))))))
  set acc1 := mH ++ acc0
  have hlen1 : acc1.length = 31 := by simp [acc1, mH, hlen0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append mH
  have hg24 : idxGetG acc1 24 = some h0 := by rw [show (24 : Nat) = 24+[].length from rfl]; exact lp_st_p acc0 hlen0 [h6,h5,h4,h3,h2,h1] _ h0
  have hg26 : idxGetG acc1 26 = some h2 := by rw [show (26 : Nat) = 24+[h1,h0].length from rfl]; exact lp_st_p acc0 hlen0 [h6,h5,h4,h3] _ h2
  have hg28 : idxGetG acc1 28 = some h4 := by rw [show (28 : Nat) = 24+[h3,h2,h1,h0].length from rfl]; exact lp_st_p acc0 hlen0 [h6,h5] _ h4
  have hg30 : idxGetG acc1 30 = some h6 := by rw [show (30 : Nat) = 24+[h5,h4,h3,h2,h1,h0].length from rfl]; exact lp_hd acc0 hlen0 h6 _
  obtain ⟨fDx, mDx, hfDx, hlDx, hfDx_eq⟩ := fold_deltaFromABlock 24 (6+ia.val) (6+ib.val) 26 28 30 acc1
    h0 (fun x => x ia * x ia) (fun x => x ib * x ib) h2 h4 h6 hinv1
    hg24 (by omega) (hinv1.hx ia) (by omega) (hinv1.hx ib) (by omega) hg26 (by omega) hg28 (by omega) hg30 (by omega)
  rw [hlen1] at hfDx
  set acc2 := (fDx :: mDx) ++ acc1
  have hlen2 : acc2.length = 46 := by simp [acc2, hlDx, hlen1]
  have hg45 : idxGetG acc2 45 = some fDx := by
    rw [show (45 : Nat) = acc1.length + mDx.length by rw [hlen1, hlDx]]; exact get_head_lp fDx mDx acc1
  obtain ⟨t0, ht0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ thresh : ℝ))
  obtain ⟨t1, ht1⟩ := opaque_fn (fun x => fDx x - t0 x)
  have hfT : FoldI evalLpFunI [mkc thresh, mk2 3 45 46] acc2 = some ([t1, t0] ++ acc2) := by
    have s0 : evalLpFunI acc2 (mkc thresh) = some t0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, ht0]
    have s1 : evalLpFunI ([t0] ++ acc2) (mk2 3 45 46) = some t1 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [idxGetG_append [t0] acc2 45 (by rw [hlen2]; omega), hg45, lp_hd0 acc2 hlen2 t0, ht1]
    exact fold_cons_eq s0 (fold_cons_eq s1 rfl)
  refine ⟨t1, [t0] ++ acc2, ?_, ?_⟩
  · unfold mkDeltaGtNodes; rw [List.append_assoc, List.append_assoc]
    exact fold_append_chain hfold0 (fold_append_chain hfH (fold_append_chain hfDx hfT))
  · intro x; simp only [ht1, ht0, hfDx_eq, hh6, hh5, hh4, hh3, hh2, hh1, hh0]; unfold deltaX; ring

/-- Target helpers for Wave W4b (exact real expressions matching the 5 DAGs). -/
noncomputable def mud222Val (ia ib ic : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  (247 / 2500 - (1 / 100 : ℝ) * (x ia + x ib)) *
    Real.sqrt (deltaX 4 (x ia * x ia) (x ib * x ib) (x ic * x ic) 4 4)

noncomputable def flatTerm2Val (dVal : ℝ) (ia ib ic : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  sol0 * (25 / 13 : ℝ) *
    (Real.sqrt (((x ia * x ia + x ib * x ib - x ic * x ic + 8) * (1 / 2)) +
      Real.sqrt ((16 - x ic * x ic) * upsX (x ia * x ia) (x ib * x ib) (x ic * x ic) -
        4 * dVal) * (2 * x ic)⁻¹) - 63 / 25)

theorem fold_mkW4b2320Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdelta : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b2320Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b2320Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        mud222Val 0 2 4 x - sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b2320Nodes
  split
  · rename_i s0 s1 s2 s3 m0 m1 m2 m3; intro hne; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2 hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt
    set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2
    have hgetT : idxGetG accT tmIdx = some ft := by
      have : tmIdx = rt.length := by simp only [accT, List.length_cons] at hlt; omega
      rw [this]; exact get_head_lp ft [] rt
    obtain ⟨fm, mm, hfm, hlm, hfm_eq⟩ := fold_mud222Block 0 2 4 m0 m1 m2 m3 accT hinvt
    rw [hlt] at hfm
    set accM := (fm :: mm) ++ accT
    have hlenM : accM.length = tmIdx + 25 := by simp [accM, hlm, hlt]; omega
    have hinvM : LpPreludeInv accM := hinvt.append (fm :: mm)
    have hgetT2 : idxGetG accM tmIdx = some ft := by rw [idxGetG_append _ accT tmIdx (by omega), hgetT]
    have hgetM : idxGetG accM (tmIdx + 24) = some fm := by
      rw [show tmIdx + 24 = accT.length + mm.length by rw [hlt, hlm]]; exact get_head_lp fm mm accT
    have goM : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < tmIdx + 25 →
        idxGetG (m ++ accM) idx = idxGetG accM idx := fun m idx hi => idxGetG_append m accM idx (by rw [hlenM]; exact hi)
    obtain ⟨z0, hz0⟩ := opaque_fn (fun x => ft x + fm x)
    obtain ⟨z1, hz1⟩ := opaque_fn (fun x => z0 x - sol0)
    obtain ⟨z2, hz2⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ c0 : ℝ))
    obtain ⟨z3, hz3⟩ := opaque_fn (fun x => z1 x + z2 x)
    have hfZ : FoldI evalLpFunI [mk2 2 tmIdx (tmIdx+1+23), mk2 3 (tmIdx+1+24) 20, mkc c0, mk2 2 (tmIdx+1+24+1) (tmIdx+1+24+2)] accM =
        some ([z3, z2, z1, z0] ++ accM) := by
      have r0 : evalLpFunI accM (mk2 2 tmIdx (tmIdx+1+23)) = some z0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgetT2, show tmIdx+1+23 = tmIdx+24 by omega, hgetM, hz0]
      have r1 : evalLpFunI ([z0] ++ accM) (mk2 3 (tmIdx+1+24) 20) = some z1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show tmIdx+1+24 = tmIdx+25 by omega, lp_hd0 accM hlenM z0, goM _ 20 (by have := hinvt.hlen; omega), hinvM.hSol0, hz1]
      have r2 : evalLpFunI ([z1, z0] ++ accM) (mkc c0) = some z2 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hz2]
      have r3 : evalLpFunI ([z2, z1, z0] ++ accM) (mk2 2 (tmIdx+1+24+1) (tmIdx+1+24+2)) = some z3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show tmIdx+1+24+1 = (tmIdx+25)+[z0].length by simp; try omega, lp_st_p accM hlenM [z2] _ z1, show tmIdx+1+24+2 = (tmIdx+25)+[z1,z0].length by simp; try omega, lp_hd accM hlenM z2 _, hz3]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 rfl)))
    refine ⟨z3, [z2, z1, z0] ++ accM, ?_, fun x hx => by simp only [hz3, hz2, hz1, hz0, hft_eq x hx, hfm_eq x]; rfl⟩
    rw [List.append_assoc]; exact fold_append_chain hft (fold_append_chain hfm hfZ)
  · intro hne; exact absurd rfl hne

theorem fold_mkW4b7903Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdelta : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b7903Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b7903Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        mud222Val 0 1 5 x - sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b7903Nodes
  split
  · rename_i s0 s1 s2 s3 m0 m1 m2 m3; intro hne; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2 hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt
    set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2
    have hgetT : idxGetG accT tmIdx = some ft := by
      have : tmIdx = rt.length := by simp only [accT, List.length_cons] at hlt; omega
      rw [this]; exact get_head_lp ft [] rt
    obtain ⟨fm, mm, hfm, hlm, hfm_eq⟩ := fold_mud222Block 0 1 5 m0 m1 m2 m3 accT hinvt
    rw [hlt] at hfm
    set accM := (fm :: mm) ++ accT
    have hlenM : accM.length = tmIdx + 25 := by simp [accM, hlm, hlt]; omega
    have hinvM : LpPreludeInv accM := hinvt.append (fm :: mm)
    have hgetT2 : idxGetG accM tmIdx = some ft := by rw [idxGetG_append _ accT tmIdx (by omega), hgetT]
    have hgetM : idxGetG accM (tmIdx + 24) = some fm := by
      rw [show tmIdx + 24 = accT.length + mm.length by rw [hlt, hlm]]; exact get_head_lp fm mm accT
    have goM : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < tmIdx + 25 →
        idxGetG (m ++ accM) idx = idxGetG accM idx := fun m idx hi => idxGetG_append m accM idx (by rw [hlenM]; exact hi)
    obtain ⟨z0, hz0⟩ := opaque_fn (fun x => ft x + fm x)
    obtain ⟨z1, hz1⟩ := opaque_fn (fun x => z0 x - sol0)
    obtain ⟨z2, hz2⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ c0 : ℝ))
    obtain ⟨z3, hz3⟩ := opaque_fn (fun x => z1 x + z2 x)
    have hfZ : FoldI evalLpFunI [mk2 2 tmIdx (tmIdx+1+23), mk2 3 (tmIdx+1+24) 20, mkc c0, mk2 2 (tmIdx+1+24+1) (tmIdx+1+24+2)] accM =
        some ([z3, z2, z1, z0] ++ accM) := by
      have r0 : evalLpFunI accM (mk2 2 tmIdx (tmIdx+1+23)) = some z0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgetT2, show tmIdx+1+23 = tmIdx+24 by omega, hgetM, hz0]
      have r1 : evalLpFunI ([z0] ++ accM) (mk2 3 (tmIdx+1+24) 20) = some z1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show tmIdx+1+24 = tmIdx+25 by omega, lp_hd0 accM hlenM z0, goM _ 20 (by have := hinvt.hlen; omega), hinvM.hSol0, hz1]
      have r2 : evalLpFunI ([z1, z0] ++ accM) (mkc c0) = some z2 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hz2]
      have r3 : evalLpFunI ([z2, z1, z0] ++ accM) (mk2 2 (tmIdx+1+24+1) (tmIdx+1+24+2)) = some z3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show tmIdx+1+24+1 = (tmIdx+25)+[z0].length by simp; try omega, lp_st_p accM hlenM [z2] _ z1, show tmIdx+1+24+2 = (tmIdx+25)+[z1,z0].length by simp; try omega, lp_hd accM hlenM z2 _, hz3]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 rfl)))
    refine ⟨z3, [z2, z1, z0] ++ accM, ?_, fun x hx => by simp only [hz3, hz2, hz1, hz0, hft_eq x hx, hfm_eq x]; rfl⟩
    rw [List.append_assoc]; exact fold_append_chain hft (fold_append_chain hfm hfZ)
  · intro hne; exact absurd rfl hne

theorem fold_mkW4b7997Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdelta : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b7997Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b7997Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        (mud222Val 0 1 5 x + mud222Val 0 2 4 x) - 2 * sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b7997Nodes
  split
  · rename_i s0 s1 s2 s3 a0 a1 a2 a3 b0 b1 b2 b3; intro hne; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2 hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt
    set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2
    have hgetT : idxGetG accT tmIdx = some ft := by
      have : tmIdx = rt.length := by simp only [accT, List.length_cons] at hlt; omega
      rw [this]; exact get_head_lp ft [] rt
    obtain ⟨fm1, mm1, hfm1, hlm1, hfm1_eq⟩ := fold_mud222Block 0 1 5 a0 a1 a2 a3 accT hinvt
    rw [hlt] at hfm1
    set acc1 := (fm1 :: mm1) ++ accT
    have hlen1 : acc1.length = tmIdx + 25 := by simp [acc1, hlm1, hlt]; omega
    have hinv1 : LpPreludeInv acc1 := hinvt.append (fm1 :: mm1)
    obtain ⟨fm2, mm2, hfm2, hlm2, hfm2_eq⟩ := fold_mud222Block 0 2 4 b0 b1 b2 b3 acc1 hinv1
    rw [hlen1] at hfm2
    set acc2 := (fm2 :: mm2) ++ acc1
    have hlen2 : acc2.length = tmIdx + 49 := by simp [acc2, hlm2, hlen1]; omega
    have hinv2 : LpPreludeInv acc2 := hinv1.append (fm2 :: mm2)
    have hgetT2 : idxGetG acc2 tmIdx = some ft := by
      rw [idxGetG_append _ acc1 tmIdx (by omega), idxGetG_append _ accT tmIdx (by omega), hgetT]
    have hgetM1 : idxGetG acc2 (tmIdx + 24) = some fm1 := by
      rw [idxGetG_append _ acc1 (tmIdx + 24) (by omega)]
      rw [show tmIdx + 24 = accT.length + mm1.length by rw [hlt, hlm1]]; exact get_head_lp fm1 mm1 accT
    have hgetM2 : idxGetG acc2 (tmIdx + 48) = some fm2 := by
      rw [show tmIdx + 48 = acc1.length + mm2.length by rw [hlen1, hlm2]]; exact get_head_lp fm2 mm2 acc1
    have go2 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < tmIdx + 49 →
        idxGetG (m ++ acc2) idx = idxGetG acc2 idx := fun m idx hi => idxGetG_append m acc2 idx (by rw [hlen2]; exact hi)
    obtain ⟨z0, hz0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (2 : ℝ) * sol0)
    obtain ⟨z1, hz1⟩ := opaque_fn (fun x => fm1 x + fm2 x)
    obtain ⟨z2, hz2⟩ := opaque_fn (fun x => ft x + z1 x)
    obtain ⟨z3, hz3⟩ := opaque_fn (fun x => z2 x - z0 x)
    obtain ⟨z4, hz4⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ c0 : ℝ))
    obtain ⟨z5, hz5⟩ := opaque_fn (fun x => z3 x + z4 x)
    set p3 := tmIdx + 1 + 24 + 24
    have hp3 : p3 = tmIdx + 49 := by omega
    have hfZ : FoldI evalLpFunI [mk2 4 14 20, mk2 2 (tmIdx+1+23) (tmIdx+1+24+23), mk2 2 tmIdx (p3+1),
        mk2 3 (p3+2) p3, mkc c0, mk2 2 (p3+3) (p3+4)] acc2 = some ([z5, z4, z3, z2, z1, z0] ++ acc2) := by
      have r0 : evalLpFunI acc2 (mk2 4 14 20) = some z0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv2.hc2, hinv2.hSol0, hz0]
      have r1 : evalLpFunI ([z0] ++ acc2) (mk2 2 (tmIdx+1+23) (tmIdx+1+24+23)) = some z1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ (tmIdx+1+23) (by omega), show tmIdx+1+23 = tmIdx+24 by omega, hgetM1, go2 _ (tmIdx+1+24+23) (by omega), show tmIdx+1+24+23 = tmIdx+48 by omega, hgetM2, hz1]
      have r2 : evalLpFunI ([z1, z0] ++ acc2) (mk2 2 tmIdx (p3+1)) = some z2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ tmIdx (by omega), hgetT2, show p3+1 = (tmIdx+49)+[z0].length by simp; try omega, lp_hd acc2 hlen2 z1 _, hz2]
      have r3 : evalLpFunI ([z2, z1, z0] ++ acc2) (mk2 3 (p3+2) p3) = some z3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show p3+2 = (tmIdx+49)+[z1,z0].length by simp; try omega, lp_hd acc2 hlen2 z2 _, show p3 = (tmIdx+49)+[].length by simp; try omega, lp_st_p acc2 hlen2 [z2,z1] _ z0, hz3]
      have r4 : evalLpFunI ([z3, z2, z1, z0] ++ acc2) (mkc c0) = some z4 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hz4]
      have r5 : evalLpFunI ([z4, z3, z2, z1, z0] ++ acc2) (mk2 2 (p3+3) (p3+4)) = some z5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show p3+3 = (tmIdx+49)+[z2,z1,z0].length by simp; try omega, lp_st_p acc2 hlen2 [z4] _ z3, show p3+4 = (tmIdx+49)+[z3,z2,z1,z0].length by simp; try omega, lp_hd acc2 hlen2 z4 _, hz5]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 rfl)))))
    refine ⟨z5, [z4, z3, z2, z1, z0] ++ acc2, ?_, fun x hx => by simp only [hz5, hz4, hz3, hz2, hz1, hz0, hft_eq x hx, hfm1_eq x, hfm2_eq x]; rfl⟩
    rw [List.append_assoc, List.append_assoc]
    have hfm2' : FoldI evalLpFunI (mud222Block 0 2 4 b0 b1 b2 b3 (tmIdx + 1 + 24)) acc1 = some acc2 := by
      simpa [show tmIdx + 1 + 24 = tmIdx + 25 by omega] using hfm2
    exact fold_append_chain hft (fold_append_chain hfm1 (fold_append_chain hfm2' hfZ))
  · intro hne; exact absurd rfl hne

theorem fold_mkW4b2565Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdelta : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (c0 : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b2565Nodes c0 sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b2565Nodes c0 sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        (flatTerm2Val 0 0 1 5 x + mud222Val 0 2 4 x) - sol0 + (qrToQ c0 : ℝ)) := by
  revert hne; unfold mkW4b2565Nodes
  split
  · rename_i s0 s1 s2 s3 f0 f1 f2 f3 e0 e1 e2 e3 m0 m1 m2 m3; intro hne; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2 hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt
    set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2
    have hgetT : idxGetG accT tmIdx = some ft := by
      have : tmIdx = rt.length := by simp only [accT, List.length_cons] at hlt; omega
      rw [this]; exact get_head_lp ft [] rt
    obtain ⟨ff1, mf1, hff1, hlf1, hff1_eq⟩ := fold_flatTerm2Block ⟨0, 0⟩ 0 1 5 f0 f1 f2 f3 e0 e1 e2 e3 accT hinvt
    rw [hlt] at hff1
    set acc1 := (ff1 :: mf1) ++ accT
    have hlen1 : acc1.length = tmIdx + 29 := by simp [acc1, hlf1, hlt]; omega
    have hinv1 : LpPreludeInv acc1 := hinvt.append (ff1 :: mf1)
    obtain ⟨fm, mm, hfm, hlm, hfm_eq⟩ := fold_mud222Block 0 2 4 m0 m1 m2 m3 acc1 hinv1
    rw [hlen1] at hfm
    set acc2 := (fm :: mm) ++ acc1
    have hlen2 : acc2.length = tmIdx + 53 := by simp [acc2, hlm, hlen1]; omega
    have hinv2 : LpPreludeInv acc2 := hinv1.append (fm :: mm)
    have hgetT2 : idxGetG acc2 tmIdx = some ft := by
      rw [idxGetG_append _ acc1 tmIdx (by omega), idxGetG_append _ accT tmIdx (by omega), hgetT]
    have hgetF1 : idxGetG acc2 (tmIdx + 28) = some ff1 := by
      rw [idxGetG_append _ acc1 (tmIdx + 28) (by omega)]
      rw [show tmIdx + 28 = accT.length + mf1.length by rw [hlt, hlf1]]; exact get_head_lp ff1 mf1 accT
    have hgetM : idxGetG acc2 (tmIdx + 52) = some fm := by
      rw [show tmIdx + 52 = acc1.length + mm.length by rw [hlen1, hlm]]; exact get_head_lp fm mm acc1
    have go2 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < tmIdx + 53 →
        idxGetG (m ++ acc2) idx = idxGetG acc2 idx := fun m idx hi => idxGetG_append m acc2 idx (by rw [hlen2]; exact hi)
    obtain ⟨z0, hz0⟩ := opaque_fn (fun x => ff1 x + fm x)
    obtain ⟨z1, hz1⟩ := opaque_fn (fun x => ft x + z0 x)
    obtain ⟨z2, hz2⟩ := opaque_fn (fun x => z1 x - sol0)
    obtain ⟨z3, hz3⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ c0 : ℝ))
    obtain ⟨z4, hz4⟩ := opaque_fn (fun x => z2 x + z3 x)
    set p3 := tmIdx + 1 + 28 + 24
    have hfZ : FoldI evalLpFunI [mk2 2 (tmIdx+1+27) (tmIdx+1+28+23), mk2 2 tmIdx p3,
        mk2 3 (p3+1) 20, mkc c0, mk2 2 (p3+2) (p3+3)] acc2 = some ([z4, z3, z2, z1, z0] ++ acc2) := by
      have r0 : evalLpFunI acc2 (mk2 2 (tmIdx+1+27) (tmIdx+1+28+23)) = some z0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show tmIdx+1+27 = tmIdx+28 by omega, hgetF1, show tmIdx+1+28+23 = tmIdx+52 by omega, hgetM, hz0]
      have r1 : evalLpFunI ([z0] ++ acc2) (mk2 2 tmIdx p3) = some z1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go2 _ tmIdx (by omega), hgetT2, show p3 = tmIdx+53 by omega, lp_hd0 acc2 hlen2 z0, hz1]
      have r2 : evalLpFunI ([z1, z0] ++ acc2) (mk2 3 (p3+1) 20) = some z2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show p3+1 = (tmIdx+53)+[z0].length by simp; try omega, lp_hd acc2 hlen2 z1 _, go2 _ 20 (by have := hinvt.hlen; omega), hinv2.hSol0, hz2]
      have r3 : evalLpFunI ([z2, z1, z0] ++ acc2) (mkc c0) = some z3 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hz3]
      have r4 : evalLpFunI ([z3, z2, z1, z0] ++ acc2) (mk2 2 (p3+2) (p3+3)) = some z4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show p3+2 = (tmIdx+53)+[z1,z0].length by simp; try omega, lp_st_p acc2 hlen2 [z3] _ z2, show p3+3 = (tmIdx+53)+[z2,z1,z0].length by simp; try omega, lp_hd acc2 hlen2 z3 _, hz4]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 rfl))))
    refine ⟨z4, [z3, z2, z1, z0] ++ acc2, ?_, fun x hx => ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      have hfm' : FoldI evalLpFunI (mud222Block 0 2 4 m0 m1 m2 m3 (tmIdx + 1 + 28)) acc1 = some acc2 := by
        simpa [show tmIdx + 1 + 28 = tmIdx + 29 by omega] using hfm
      exact fold_append_chain hft (fold_append_chain hff1 (fold_append_chain hfm' hfZ))
    · simp only [hz4, hz3, hz2, hz1, hz0, hft_eq x hx, hff1_eq x, hfm_eq x]
      have hq0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp [qrToQ_eq_real]
      rw [hq0]; rfl
  · intro hne; exact absurd rfl hne

theorem fold_mkW4b1008Nodes {root : CBox6}
    (hcoord : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdelta : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlo0 : ∀ x, (tBox root).mem x → cycDihTan 0 x < 1)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (cLin : QR) (sig : Nat) (htag : sig % 4 ≤ 1 ∧ (sig / 4) % 4 = 0 ∧ (sig / 16) % 4 = 0)
    (sqrts : List QR) (hne : mkW4b1008Nodes cLin sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkW4b1008Nodes cLin sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        ((705 / 1000 : ℝ) * flatTerm2Val 20 0 2 4 x + flatTerm2Val 0 0 1 5 x) +
        ((qrToQ cLin : ℝ) - (447 / 10000 : ℝ) * (x 0 + x 2))) := by
  revert hne; unfold mkW4b1008Nodes
  split
  · rename_i s0 s1 s2 s3 f0 f1 f2 f3 e0 e1 e2 e3 g0 g1 g2 g3 h0 h1 h2 h3; intro hne; dsimp only
    obtain ⟨ft, rt, hft, hlt, hinvt, hft_eq⟩ := fold_eulerTaumPureBlock hcoord hdelta hlo0 hu1 hu2 hu3 hea sig htag s0 s1 s2 s3
    set accT := ft :: rt
    set tmIdx := (eulerTaumPureBlock sig s0 s1 s2 s3).2
    have hgetT : idxGetG accT tmIdx = some ft := by
      have : tmIdx = rt.length := by simp only [accT, List.length_cons] at hlt; omega
      rw [this]; exact get_head_lp ft [] rt
    obtain ⟨ff1, mf1, hff1, hlf1, hff1_eq⟩ := fold_flatTerm2Block ⟨20, 0⟩ 0 2 4 f0 f1 f2 f3 e0 e1 e2 e3 accT hinvt
    rw [hlt] at hff1
    set acc1 := (ff1 :: mf1) ++ accT
    have hlen1 : acc1.length = tmIdx + 29 := by simp [acc1, hlf1, hlt]; omega
    have hinv1 : LpPreludeInv acc1 := hinvt.append (ff1 :: mf1)
    have hgetF1 : idxGetG acc1 (tmIdx + 28) = some ff1 := by
      rw [show tmIdx + 28 = accT.length + mf1.length by rw [hlt, hlf1]]; exact get_head_lp ff1 mf1 accT
    obtain ⟨sc0, hsc0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨705, 999⟩ : ℝ))
    obtain ⟨sc1, hsc1⟩ := opaque_fn (fun x => sc0 x * ff1 x)
    have hfSc : FoldI evalLpFunI [mkc ⟨705, 999⟩, mk2 4 (tmIdx+1+28) (tmIdx+1+27)] acc1 = some ([sc1, sc0] ++ acc1) := by
      have r0 : evalLpFunI acc1 (mkc ⟨705, 999⟩) = some sc0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hsc0]
      have r1 : evalLpFunI ([sc0] ++ acc1) (mk2 4 (tmIdx+1+28) (tmIdx+1+27)) = some sc1 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show tmIdx+1+28 = tmIdx+29 by omega, lp_hd0 acc1 hlen1 sc0, idxGetG_append [sc0] acc1 _ (by rw [hlen1]; omega),
            show tmIdx+1+27 = tmIdx+28 by omega, hgetF1, hsc1]
      exact fold_cons_eq r0 (fold_cons_eq r1 rfl)
    set acc2 := [sc1, sc0] ++ acc1
    have hlen2 : acc2.length = tmIdx + 31 := by simp [acc2, hlen1]
    have hinv2 : LpPreludeInv acc2 := hinv1.append [sc1, sc0]
    obtain ⟨ff2, mf2, hff2, hlf2, hff2_eq⟩ := fold_flatTerm2Block ⟨0, 0⟩ 0 1 5 g0 g1 g2 g3 h0 h1 h2 h3 acc2 hinv2
    rw [hlen2] at hff2
    set acc3 := (ff2 :: mf2) ++ acc2
    have hlen3 : acc3.length = tmIdx + 59 := by simp [acc3, hlf2, hlen2]; omega
    have hinv3 : LpPreludeInv acc3 := hinv2.append (ff2 :: mf2)
    have hgetT3 : idxGetG acc3 tmIdx = some ft := by
      rw [idxGetG_append _ acc2 tmIdx (by omega), idxGetG_append _ acc1 tmIdx (by omega), idxGetG_append _ accT tmIdx (by omega), hgetT]
    have hgetSc : idxGetG acc3 (tmIdx + 30) = some sc1 := by
      rw [idxGetG_append _ acc2 (tmIdx + 30) (by omega), show tmIdx + 30 = (tmIdx + 29) + [sc0].length by simp; try omega]
      exact lp_hd acc1 hlen1 sc1 _
    have hgetF2 : idxGetG acc3 (tmIdx + 58) = some ff2 := by
      rw [show tmIdx + 58 = acc2.length + mf2.length by rw [hlen2, hlf2]]; exact get_head_lp ff2 mf2 acc2
    have go3 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < tmIdx + 59 →
        idxGetG (m ++ acc3) idx = idxGetG acc3 idx := fun m idx hi => idxGetG_append m acc3 idx (by rw [hlen3]; exact hi)
    obtain ⟨z0, hz0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ cLin : ℝ))
    obtain ⟨z1, hz1⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨447, 9999⟩ : ℝ))
    obtain ⟨z2, hz2⟩ := opaque_fn (fun x => x 0 + x 2)
    obtain ⟨z3, hz3⟩ := opaque_fn (fun x => z1 x * z2 x)
    obtain ⟨z4, hz4⟩ := opaque_fn (fun x => z0 x - z3 x)
    obtain ⟨z5, hz5⟩ := opaque_fn (fun x => sc1 x + ff2 x)
    obtain ⟨z6, hz6⟩ := opaque_fn (fun x => ft x + z5 x)
    obtain ⟨z7, hz7⟩ := opaque_fn (fun x => z6 x + z4 x)
    set p2 := tmIdx + 1 + 28; set p3 := p2 + 2; set p4 := p3 + 28
    have hfZ : FoldI evalLpFunI [mkc cLin, mkc ⟨447, 9999⟩, mk2 2 0 2, mk2 4 (p4+1) (p4+2),
        mk2 3 p4 (p4+3), mk2 2 (p2+1) (p3+27), mk2 2 tmIdx (p4+5), mk2 2 (p4+6) (p4+4)] acc3 =
        some ([z7, z6, z5, z4, z3, z2, z1, z0] ++ acc3) := by
      have r0 : evalLpFunI acc3 (mkc cLin) = some z0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hz0]
      have r1 : evalLpFunI ([z0] ++ acc3) (mkc ⟨447, 9999⟩) = some z1 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hz1]
      have r2 : evalLpFunI ([z1, z0] ++ acc3) (mk2 2 0 2) = some z2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go3 _ 0 (by omega), inv_hy0 hinv3, go3 _ 2 (by omega), inv_hy2 hinv3, hz2]
      have r3 : evalLpFunI ([z2, z1, z0] ++ acc3) (mk2 4 (p4+1) (p4+2)) = some z3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show p4+1 = (tmIdx+59)+[z0].length by simp; try omega, lp_st_p acc3 hlen3 [z2] _ z1, show p4+2 = (tmIdx+59)+[z1,z0].length by simp; try omega, lp_hd acc3 hlen3 z2 _, hz3]
      have r4 : evalLpFunI ([z3, z2, z1, z0] ++ acc3) (mk2 3 p4 (p4+3)) = some z4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show p4+3 = (tmIdx+59)+[z2,z1,z0].length by simp; try omega, lp_hd acc3 hlen3 z3 _, show p4 = tmIdx+59 by omega, lp_st0 acc3 hlen3 [z3,z2,z1] z0, hz4]
      have r5 : evalLpFunI ([z4, z3, z2, z1, z0] ++ acc3) (mk2 2 (p2+1) (p3+27)) = some z5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go3 _ (p2+1) (by omega), show p2+1 = tmIdx+30 by omega, hgetSc, go3 _ (p3+27) (by omega), show p3+27 = tmIdx+58 by omega, hgetF2, hz5]
      have r6 : evalLpFunI ([z5, z4, z3, z2, z1, z0] ++ acc3) (mk2 2 tmIdx (p4+5)) = some z6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go3 _ tmIdx (by omega), hgetT3, show p4+5 = (tmIdx+59)+[z4,z3,z2,z1,z0].length by simp; try omega, lp_hd acc3 hlen3 z5 _, hz6]
      have r7 : evalLpFunI ([z6, z5, z4, z3, z2, z1, z0] ++ acc3) (mk2 2 (p4+6) (p4+4)) = some z7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show p4+6 = (tmIdx+59)+[z5,z4,z3,z2,z1,z0].length by simp; try omega, lp_hd acc3 hlen3 z6 _, show p4+4 = (tmIdx+59)+[z3,z2,z1,z0].length by simp; try omega, lp_st_p acc3 hlen3 [z6,z5] _ z4, hz7]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 rfl)))))))
    refine ⟨z7, [z6, z5, z4, z3, z2, z1, z0] ++ acc3, ?_, fun x hx => ?_⟩
    · rw [List.append_assoc, List.append_assoc, List.append_assoc]
      have hff2' : FoldI evalLpFunI (flatTerm2Block ⟨0, 0⟩ 0 1 5 g0 g1 g2 g3 h0 h1 h2 h3 p3) acc2 = some acc3 := by
        simpa [show p3 = tmIdx + 31 by omega] using hff2
      exact fold_append_chain hft (fold_append_chain hff1 (fold_append_chain hfSc (fold_append_chain hff2' hfZ)))
    · simp only [hz7, hz6, hz5, hz4, hz3, hz2, hz1, hz0, hsc1, hsc0, hft_eq x hx, hff1_eq x, hff2_eq x]
      have hq20 : (qrToQ ⟨20, 0⟩ : ℝ) = 20 := by simp [qrToQ_eq_real]
      have hq0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp [qrToQ_eq_real]
      have hq705 : (qrToQ ⟨705, 999⟩ : ℝ) = 705 / 1000 := by simp [qrToQ_eq_real]; norm_num
      have hq447 : (qrToQ ⟨447, 9999⟩ : ℝ) = 447 / 10000 := by simp [qrToQ_eq_real]; norm_num
      rw [hq20, hq0, hq705, hq447]; rfl
  · intro hne; exact absurd rfl hne

/-! ## 3. Wave W5b DAG Vocabulary & Fold Soundness (`x4StarGt`, `scoutTaum`, `d234Lt`) -/

theorem vocab_mkX4StarGtNodes (inv1pCtan lbSq : QR) (tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkX4StarGtNodes inv1pCtan lbSq tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkX4StarGtNodes; split
  · refine vocab_list vocab_lpPrelude ?_
    intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [mk2, mkc, mks]
  · intro _ h; cases h

theorem vocab_atanShiftedBlock (num den tag base : Nat) :
    ∀ nd ∈ atanShiftedBlock num den tag base, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold atanShiftedBlock
  match tag with
  | 0 => intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl|rfl|rfl|rfl <;> simp [mk2]
  | 1 => intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
  | 2 => intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
  | _ + 3 => intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl|rfl|rfl <;> simp [mk2]

theorem vocab_mkScoutTaumNodes (cTan cTau : QR) (dih1Mode sig : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkScoutTaumNodes cTan cTau dih1Mode sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkScoutTaumNodes; split
  · dsimp only
    refine vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list (vocab_list
      (vocab_list vocab_lpPrelude ?_) ?_) (vocab_atanShiftedBlock _ _ _ _)) (vocab_atanShiftedBlock _ _ _ _))
      (vocab_rho _ _)) (vocab_rho _ _)) (vocab_rho _ _)) ?_
    · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [mk2, mkc, mks]
    · match dih1Mode with
      | 0 => intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl; simp [mk2]
      | 1 => intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
      | _ + 2 => intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd; rcases hnd with rfl|rfl|rfl <;> simp [mk2]
    · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro _ h; cases h

theorem vocab_mkD234LtNodes (thresh : QR) (tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkD234LtNodes thresh tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkD234LtNodes
  refine vocab_list (vocab_list (vocab_list vocab_lpPrelude ?_) (vocab_deltaFromABlock _ _ _ _ _ _ _)) ?_
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc]
  · intro nd hnd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl <;> simp [mk2, mkc]

/-- Exact real expression for `mkX4StarGtNodes`. -/
noncomputable def x4StarGtVal (inv1pCtan lbSq : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
  let x5 := x 4 * x 4; let x6 := x 5 * x 5
  let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
  2 * x1 * (x2 + x3 - lbSq) - p126 * p135 -
    Real.sqrt (4 * x1 * x2 - p126 * p126) * Real.sqrt (4 * x1 * x3 - p135 * p135) * Real.sqrt inv1pCtan

theorem vocab_mkX4StarLtNodes (inv1pCtan ubSq : QR) (tags : Nat) (sqrts : List QR) :
    ∀ nd ∈ mkX4StarLtNodes inv1pCtan ubSq tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd; unfold mkX4StarLtNodes at hnd
  cases h : mkX4StarGtNodes inv1pCtan ubSq tags sqrts with
  | nil => rw [h] at hnd; simp at hnd
  | cons a as =>
    rw [h] at hnd
    rcases List.mem_append.mp hnd with h1 | h2
    · exact vocab_mkX4StarGtNodes inv1pCtan ubSq tags sqrts nd (by rw [h]; exact h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      subst h2; simp [mk2]

theorem fold_mkX4StarGtNodes_aux (inv1pCtan lbSq : QR) (tags : Nat) (sqrts : List QR)
    (hne : mkX4StarGtNodes inv1pCtan lbSq tags sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkX4StarGtNodes inv1pCtan lbSq tags sqrts) [] = some (ff :: fs) ∧
      fs.length = 49 ∧ idxGetG (ff :: fs) 12 = some (fun _ => 0) ∧
      (∀ x, ff x = x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq : ℝ) x) := by
  revert hne; unfold mkX4StarGtNodes
  split
  · rename_i u0 u1 u2 u3 v0 v1 v2 v3 c0 c1 c2 c3; intro _
    obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
    have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
        idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
    obtain ⟨n24, h24⟩ := opaque_fn (fun x => x 0 * x 0 + x 2 * x 2)
    obtain ⟨n25, h25⟩ := opaque_fn (fun x => n24 x - x 4 * x 4)
    obtain ⟨n26, h26⟩ := opaque_fn (fun x => x 0 * x 0 + x 1 * x 1)
    obtain ⟨n27, h27⟩ := opaque_fn (fun x => n26 x - x 5 * x 5)
    obtain ⟨n28, h28⟩ := opaque_fn (fun x => (4 : ℝ) * (x 0 * x 0))
    obtain ⟨n29, h29⟩ := opaque_fn (fun x => n28 x * (x 1 * x 1))
    obtain ⟨n30, h30⟩ := opaque_fn (fun x => n27 x * n27 x)
    obtain ⟨n31, h31⟩ := opaque_fn (fun x => n29 x - n30 x)
    obtain ⟨n32, h32⟩ := opaque_fn (fun x => (4 : ℝ) * (x 0 * x 0))
    obtain ⟨n33, h33⟩ := opaque_fn (fun x => n32 x * (x 2 * x 2))
    obtain ⟨n34, h34⟩ := opaque_fn (fun x => n25 x * n25 x)
    obtain ⟨n35, h35⟩ := opaque_fn (fun x => n33 x - n34 x)
    obtain ⟨n36, h36⟩ := opaque_fn (fun x => Real.sqrt (n31 x))
    obtain ⟨n37, h37⟩ := opaque_fn (fun x => Real.sqrt (n35 x))
    obtain ⟨n38, h38⟩ := opaque_fn (fun x => n36 x * n37 x)
    obtain ⟨n39, h39⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ inv1pCtan : ℝ))
    obtain ⟨n40, h40⟩ := opaque_fn (fun x => Real.sqrt (n39 x))
    obtain ⟨n41, h41⟩ := opaque_fn (fun x => n38 x * n40 x)
    obtain ⟨n42, h42⟩ := opaque_fn (fun x => (2 : ℝ) * (x 0 * x 0))
    obtain ⟨n43, h43⟩ := opaque_fn (fun x => x 1 * x 1 + x 2 * x 2)
    obtain ⟨n44, h44⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ lbSq : ℝ))
    obtain ⟨n45, h45⟩ := opaque_fn (fun x => n43 x - n44 x)
    obtain ⟨n46, h46⟩ := opaque_fn (fun x => n42 x * n45 x)
    obtain ⟨n47, h47⟩ := opaque_fn (fun x => n27 x * n25 x)
    obtain ⟨n48, h48⟩ := opaque_fn (fun x => n46 x - n47 x)
    obtain ⟨n49, h49⟩ := opaque_fn (fun x => n48 x - n41 x)
    set m := [n49, n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36,
              n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24]
    have hf : FoldI evalLpFunI
        [mk2 2 6 8, mk2 3 24 10, mk2 2 6 7, mk2 3 26 11,
         mk2 4 16 6, mk2 4 28 7, mk2 4 27 27, mk2 3 29 30,
         mk2 4 16 6, mk2 4 32 8, mk2 4 25 25, mk2 3 33 34,
         mks 31 u0 u1 u2 u3, mks 35 v0 v1 v2 v3, mk2 4 36 37,
         mkc inv1pCtan, mks 39 c0 c1 c2 c3, mk2 4 38 40,
         mk2 4 14 6, mk2 2 7 8, mkc lbSq, mk2 3 43 44, mk2 4 42 45,
         mk2 4 27 25, mk2 3 46 47, mk2 3 48 41] acc0 = some (m ++ acc0) := by
      have s0 : evalLpFunI acc0 (mk2 2 6 8) = some n24 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [inv_hx0 hinv0, inv_hx2 hinv0, h24]
      have s1 : evalLpFunI ([n24] ++ acc0) (mk2 3 24 10) = some n25 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_hd0 acc0 hlen0 n24, go0 _ 10 (by omega), inv_hx4 hinv0, h25]
      have s2 : evalLpFunI ([n25, n24] ++ acc0) (mk2 2 6 7) = some n26 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 6 (by omega), inv_hx0 hinv0, go0 _ 7 (by omega), inv_hx1 hinv0, h26]
      have s3 : evalLpFunI ([n26, n25, n24] ++ acc0) (mk2 3 26 11) = some n27 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (26 : Nat) = 24+[n25,n24].length from rfl, lp_hd acc0 hlen0 n26 _, go0 _ 11 (by omega), inv_hx5 hinv0, h27]
      have s4 : evalLpFunI ([n27, n26, n25, n24] ++ acc0) (mk2 4 16 6) = some n28 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 16 (by omega), hinv0.hc4, go0 _ 6 (by omega), inv_hx0 hinv0, h28]
      have s5 : evalLpFunI ([n28, n27, n26, n25, n24] ++ acc0) (mk2 4 28 7) = some n29 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (28 : Nat) = 24+[n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n28 _, go0 _ 7 (by omega), inv_hx1 hinv0, h29]
      have s6 : evalLpFunI ([n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 27 27) = some n30 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (27 : Nat) = 24+[n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n29,n28] _ n27, h30]
      have s7 : evalLpFunI ([n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 29 30) = some n31 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (29 : Nat) = 24+[n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n30] _ n29, show (30 : Nat) = 24+[n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n30 _, h31]
      have s8 : evalLpFunI ([n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 16 6) = some n32 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 16 (by omega), hinv0.hc4, go0 _ 6 (by omega), inv_hx0 hinv0, h32]
      have s9 : evalLpFunI ([n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 32 8) = some n33 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (32 : Nat) = 24+[n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n32 _, go0 _ 8 (by omega), inv_hx2 hinv0, h33]
      have s10 : evalLpFunI ([n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 25 25) = some n34 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (25 : Nat) = 24+[n24].length from rfl, lp_st_p acc0 hlen0 [n33,n32,n31,n30,n29,n28,n27,n26] _ n25, h34]
      have s11 : evalLpFunI ([n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 33 34) = some n35 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (33 : Nat) = 24+[n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n34] _ n33, show (34 : Nat) = 24+[n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n34 _, h35]
      have s12 : evalLpFunI ([n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mks 31 u0 u1 u2 u3) = some n36 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show (31 : Nat) = 24+[n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n35,n34,n33,n32] _ n31, h36]
      have s13 : evalLpFunI ([n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mks 35 v0 v1 v2 v3) = some n37 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show (35 : Nat) = 24+[n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n36] _ n35, h37]
      have s14 : evalLpFunI ([n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 36 37) = some n38 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (36 : Nat) = 24+[n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n37] _ n36, show (37 : Nat) = 24+[n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n37 _, h38]
      have s15 : evalLpFunI ([n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mkc inv1pCtan) = some n39 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, h39]
      have s16 : evalLpFunI ([n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mks 39 c0 c1 c2 c3) = some n40 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show (39 : Nat) = 24+[n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n39 _, h40]
      have s17 : evalLpFunI ([n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 38 40) = some n41 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (38 : Nat) = 24+[n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n40,n39] _ n38, show (40 : Nat) = 24+[n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n40 _, h41]
      have s18 : evalLpFunI ([n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 14 6) = some n42 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 14 (by omega), hinv0.hc2, go0 _ 6 (by omega), inv_hx0 hinv0, h42]
      have s19 : evalLpFunI ([n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 2 7 8) = some n43 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 7 (by omega), inv_hx1 hinv0, go0 _ 8 (by omega), inv_hx2 hinv0, h43]
      have s20 : evalLpFunI ([n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mkc lbSq) = some n44 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, h44]
      have s21 : evalLpFunI ([n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 43 44) = some n45 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (43 : Nat) = 24+[n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n44] _ n43, show (44 : Nat) = 24+[n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n44 _, h45]
      have s22 : evalLpFunI ([n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 42 45) = some n46 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (42 : Nat) = 24+[n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n45,n44,n43] _ n42, show (45 : Nat) = 24+[n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n45 _, h46]
      have s23 : evalLpFunI ([n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 27 25) = some n47 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (27 : Nat) = 24+[n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28] _ n27, show (25 : Nat) = 24+[n24].length from rfl, lp_st_p acc0 hlen0 [n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26] _ n25, h47]
      have s24 : evalLpFunI ([n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 46 47) = some n48 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (46 : Nat) = 24+[n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n47] _ n46, show (47 : Nat) = 24+[n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n47 _, h48]
      have s25 : evalLpFunI ([n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 48 41) = some n49 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (48 : Nat) = 24+[n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n48 _, show (41 : Nat) = 24+[n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n48,n47,n46,n45,n44,n43,n42] _ n41, h49]
      exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
        (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
        (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
        (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 (fold_cons_eq s23 (fold_cons_eq s24
        (fold_cons_eq s25 rfl)))))))))))))))))))))))))
    refine ⟨n49, [n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36,
                  n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0,
      fold_append_chain hfold0 hf,
      by simp [hlen0],
      by rw [show n49 :: ([n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36,
                  n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) = m ++ acc0 from rfl,
             go0 m 12 (by omega), hinv0.hc0],
      fun x => by
        simp only [h49, h48, h47, h46, h45, h44, h43, h42, h41, h40, h39, h38, h37, h36,
            h35, h34, h33, h32, h31, h30, h29, h28, h27, h26, h25, h24]; rfl⟩
  · intro hne; exact absurd rfl hne

theorem fold_mkX4StarGtNodes (inv1pCtan lbSq : QR) (tags : Nat) (sqrts : List QR)
    (hne : mkX4StarGtNodes inv1pCtan lbSq tags sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkX4StarGtNodes inv1pCtan lbSq tags sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq : ℝ) x) := by
  obtain ⟨ff, fs, hf, _, _, hval⟩ := fold_mkX4StarGtNodes_aux inv1pCtan lbSq tags sqrts hne
  exact ⟨ff, fs, hf, hval⟩

theorem fold_mkX4StarLtNodes (inv1pCtan ubSq : QR) (tags : Nat) (sqrts : List QR)
    (hne : mkX4StarLtNodes inv1pCtan ubSq tags sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkX4StarLtNodes inv1pCtan ubSq tags sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = -x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ ubSq : ℝ) x) := by
  have hgt_ne : mkX4StarGtNodes inv1pCtan ubSq tags sqrts ≠ [] := by
    intro h0; unfold mkX4StarLtNodes at hne; rw [h0] at hne; exact hne rfl
  have hlt_eq : mkX4StarLtNodes inv1pCtan ubSq tags sqrts =
      mkX4StarGtNodes inv1pCtan ubSq tags sqrts ++ [mk2 3 12 49] := by
    unfold mkX4StarLtNodes
    cases h : mkX4StarGtNodes inv1pCtan ubSq tags sqrts with
    | nil => exact absurd h hgt_ne
    | cons _ _ => rfl
  rw [hlt_eq]
  obtain ⟨f0, fs, hf, hlen, h12, hval⟩ := fold_mkX4StarGtNodes_aux inv1pCtan ubSq tags sqrts hgt_ne
  have h49 : idxGetG (f0 :: fs) 49 = some f0 := by
    unfold idxGetG; rw [List.length_cons, hlen]; simp [nthOptG]
  have hs : evalLpFunI (f0 :: fs) (mk2 3 12 49) = some (fun x => (0 : ℝ) - f0 x) := by
    simp only [evalLpFunI, evalLpFun, mk2, h12, h49]
  refine ⟨fun x => (0 : ℝ) - f0 x, f0 :: fs,
    fold_append_chain hf (fold_cons_eq hs rfl), fun x => by dsimp only; rw [hval x]; ring⟩

/-- Compositional fold of `atanShiftedBlock` for `tag ∈ {0, 1, 2}`: returns `pi/2 - atan(num / den)`. -/
theorem fold_atanShiftedBlock {root : CBox6} (num den tag : Nat)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (fNum fDen : (Fin 6 → ℝ) → ℝ) (hinv : LpPreludeInv acc)
    (hnum : idxGetG acc num = some fNum) (hnuml : num < acc.length)
    (hden : idxGetG acc den = some fDen) (hdenl : den < acc.length)
    (hdenP : ∀ x, (tBox root).mem x → 0 < fDen x)
    (htag1 : tag = 1 → ∀ x, (tBox root).mem x → 0 < fNum x + fDen x)
    (htag2 : tag = 2 → ∀ x, (tBox root).mem x → 0 < fDen x - fNum x)
    (htag3 : tag ≠ 3 ∧ tag < 4) :
    ∃ (fA : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (atanShiftedBlock num den tag acc.length) acc = some (fA :: more ++ acc) ∧
      (fA :: more).length = (atanShiftedBlock num den tag acc.length).length ∧
      (∀ x, (tBox root).mem x → fA x = Real.pi / 2 - Real.arctan (fNum x / fDen x)) := by
  set base := acc.length; have h24 : 24 ≤ base := hinv.hlen
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  match tag with
  | 0 =>
    obtain ⟨a0, ha0⟩ := opaque_fn (fun x => (fDen x)⁻¹)
    obtain ⟨a1, ha1⟩ := opaque_fn (fun x => fNum x * a0 x)
    obtain ⟨a2, ha2⟩ := opaque_fn (fun x => Real.arctan (a1 x))
    obtain ⟨a3, ha3⟩ := opaque_fn (fun x => Real.pi / 2 - a2 x)
    have hf : FoldI evalLpFunI (atanShiftedBlock num den 0 base) acc = some ([a3, a2, a1, a0] ++ acc) := by
      unfold atanShiftedBlock
      have r0 : evalLpFunI acc (mk2 5 den 0) = some a0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hden, ha0]
      have r1 : evalLpFunI ([a0] ++ acc) (mk2 4 num base) = some a1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ num hnuml, hnum, lp_hd0 acc rfl a0, ha1]
      have r2 : evalLpFunI ([a1, a0] ++ acc) (mk2 11 (base+1) 0) = some a2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+1 = base+[a0].length from rfl, lp_hd acc rfl a1 _, ha2]
      have r3 : evalLpFunI ([a2, a1, a0] ++ acc) (mk2 3 17 (base+2)) = some a3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 17 (by omega), hinv.hPi2, show base+2 = base+[a1,a0].length from rfl, lp_hd acc rfl a2 _, ha3]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 rfl)))
    exact ⟨a3, [a2, a1, a0], hf, rfl, fun x _ => by simp only [ha3, ha2, ha1, ha0, ← div_eq_mul_inv]⟩
  | 1 =>
    obtain ⟨a0, ha0⟩ := opaque_fn (fun x => fNum x - fDen x)
    obtain ⟨a1, ha1⟩ := opaque_fn (fun x => fNum x + fDen x)
    obtain ⟨a2, ha2⟩ := opaque_fn (fun x => (a1 x)⁻¹)
    obtain ⟨a3, ha3⟩ := opaque_fn (fun x => a0 x * a2 x)
    obtain ⟨a4, ha4⟩ := opaque_fn (fun x => Real.arctan (a3 x))
    obtain ⟨a5, ha5⟩ := opaque_fn (fun x => Real.pi / 4 - a4 x)
    have hf : FoldI evalLpFunI (atanShiftedBlock num den 1 base) acc = some ([a5, a4, a3, a2, a1, a0] ++ acc) := by
      unfold atanShiftedBlock
      have r0 : evalLpFunI acc (mk2 3 num den) = some a0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hnum, hden, ha0]
      have r1 : evalLpFunI ([a0] ++ acc) (mk2 2 num den) = some a1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ num hnuml, hnum, go _ den hdenl, hden, ha1]
      have r2 : evalLpFunI ([a1, a0] ++ acc) (mk2 5 (base+1) 0) = some a2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+1 = base+[a0].length from rfl, lp_hd acc rfl a1 _, ha2]
      have r3 : evalLpFunI ([a2, a1, a0] ++ acc) (mk2 4 base (base+2)) = some a3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_st0 acc rfl [a2,a1] a0, show base+2 = base+[a1,a0].length from rfl, lp_hd acc rfl a2 _, ha3]
      have r4 : evalLpFunI ([a3, a2, a1, a0] ++ acc) (mk2 11 (base+3) 0) = some a4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+3 = base+[a2,a1,a0].length from rfl, lp_hd acc rfl a3 _, ha4]
      have r5 : evalLpFunI ([a4, a3, a2, a1, a0] ++ acc) (mk2 3 18 (base+4)) = some a5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ 18 (by omega), hinv.hPi4, show base+4 = base+[a3,a2,a1,a0].length from rfl, lp_hd acc rfl a4 _, ha5]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 rfl)))))
    refine ⟨a5, [a4, a3, a2, a1, a0], hf, rfl, fun x hx => ?_⟩
    simp only [ha5, ha4, ha3, ha2, ha1, ha0]
    have hd : 0 < fDen x := hdenP x hx
    have hs : 0 < fNum x + fDen x := htag1 rfl x hx
    have ht : -1 < fNum x / fDen x := by rw [lt_div_iff₀ hd]; linarith
    have hsh := arctan_shift_hi ht
    have harg : (fNum x - fDen x) * (fNum x + fDen x)⁻¹ = (fNum x / fDen x - 1) * (fNum x / fDen x + 1)⁻¹ := by
      have hdne : fDen x ≠ 0 := ne_of_gt hd
      have hsne : fNum x + fDen x ≠ 0 := ne_of_gt hs
      have h1ne : fNum x / fDen x + 1 ≠ 0 := by intro h; apply hsne; have := congrArg (· * fDen x) h; field_simp at this; linarith
      field_simp [hdne, hsne, h1ne]
    rw [harg]; linarith
  | 2 =>
    obtain ⟨a0, ha0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => Real.pi / 2 + Real.pi / 4)
    obtain ⟨a1, ha1⟩ := opaque_fn (fun x => fNum x + fDen x)
    obtain ⟨a2, ha2⟩ := opaque_fn (fun x => fDen x - fNum x)
    obtain ⟨a3, ha3⟩ := opaque_fn (fun x => (a2 x)⁻¹)
    obtain ⟨a4, ha4⟩ := opaque_fn (fun x => a1 x * a3 x)
    obtain ⟨a5, ha5⟩ := opaque_fn (fun x => Real.arctan (a4 x))
    obtain ⟨a6, ha6⟩ := opaque_fn (fun x => a0 x - a5 x)
    have hf : FoldI evalLpFunI (atanShiftedBlock num den 2 base) acc = some ([a6, a5, a4, a3, a2, a1, a0] ++ acc) := by
      unfold atanShiftedBlock
      have r0 : evalLpFunI acc (mk2 2 17 18) = some a0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hPi2, hinv.hPi4, ha0]
      have r1 : evalLpFunI ([a0] ++ acc) (mk2 2 num den) = some a1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ num hnuml, hnum, go _ den hdenl, hden, ha1]
      have r2 : evalLpFunI ([a1, a0] ++ acc) (mk2 3 den num) = some a2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go _ den hdenl, hden, go _ num hnuml, hnum, ha2]
      have r3 : evalLpFunI ([a2, a1, a0] ++ acc) (mk2 5 (base+2) 0) = some a3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+2 = base+[a1,a0].length from rfl, lp_hd acc rfl a2 _, ha3]
      have r4 : evalLpFunI ([a3, a2, a1, a0] ++ acc) (mk2 4 (base+1) (base+3)) = some a4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+1 = base+[a0].length from rfl, lp_st_p acc rfl [a3,a2] _ a1, show base+3 = base+[a2,a1,a0].length from rfl, lp_hd acc rfl a3 _, ha4]
      have r5 : evalLpFunI ([a4, a3, a2, a1, a0] ++ acc) (mk2 11 (base+4) 0) = some a5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show base+4 = base+[a3,a2,a1,a0].length from rfl, lp_hd acc rfl a4 _, ha5]
      have r6 : evalLpFunI ([a5, a4, a3, a2, a1, a0] ++ acc) (mk2 3 base (base+5)) = some a6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_st0 acc rfl [a5,a4,a3,a2,a1] a0, show base+5 = base+[a4,a3,a2,a1,a0].length from rfl, lp_hd acc rfl a5 _, ha6]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 (fold_cons_eq r6 rfl))))))
    refine ⟨a6, [a5, a4, a3, a2, a1, a0], hf, rfl, fun x hx => ?_⟩
    simp only [ha6, ha5, ha4, ha3, ha2, ha1, ha0]
    have hd : 0 < fDen x := hdenP x hx
    have hs : 0 < fDen x - fNum x := htag2 rfl x hx
    have hu : -1 < -(fNum x / fDen x) := by have : fNum x / fDen x < 1 := (div_lt_one hd).mpr (by linarith); linarith
    have hsh := arctan_shift_hi hu
    rw [Real.arctan_neg] at hsh
    have harg : (-(fNum x / fDen x) - 1) * (-(fNum x / fDen x) + 1)⁻¹ = -((fNum x + fDen x) * (fDen x - fNum x)⁻¹) := by
      have hdne : fDen x ≠ 0 := ne_of_gt hd
      have hsne : fDen x - fNum x ≠ 0 := ne_of_gt hs
      have h1ne : -(fNum x / fDen x) + 1 ≠ 0 := by intro h; apply hsne; have := congrArg (· * fDen x) h; field_simp at this; linarith
      have hsne' : -fNum x + fDen x ≠ 0 := by linarith
      field_simp [hdne, hsne, hsne', h1ne]; ring
    rw [harg, Real.arctan_neg] at hsh; linarith
  | _ + 3 => omega

/-- Exact real expression for `mkScoutTaumNodes` (`scout_id2` 5D `taum(x4*) - cTau`). -/
noncomputable def scoutTaumVal (cTan cTau : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
  let x5 := x 4 * x 4; let x6 := x 5 * x 5
  let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
  let s126 := Real.sqrt (4 * x1 * x2 - p126 * p126)
  let s135 := Real.sqrt (4 * x1 * x3 - p135 * p135)
  let scp1 := Real.sqrt (1 + cTan); let twoSc := 2 * Real.sqrt cTan
  let num2 := scp1 * (p135 * s126) - p126 * s135
  let den2 := twoSc * (x 0 * x 1) * s135
  let num3 := scp1 * (p126 * s135) - p135 * s126
  let den3 := twoSc * (x 0 * x 2) * s126
  let dih1 := Real.arctan (Real.sqrt cTan)
  let dih2 := Real.pi / 2 - Real.arctan (num2 / den2)
  let dih3 := Real.pi / 2 - Real.arctan (num3 / den3)
  rho (x 0) * dih1 + rho (x 1) * dih2 + rho (x 2) * dih3 - (Real.pi + sol0) - cTau

/-- Fold of `mkScoutTaumNodes` under global `t2 ∈ {0, 2}` and `t3 ∈ {0, 1}` sign conditions. -/
theorem fold_mkScoutTaumNodes {root : CBox6} (cTan cTau : QR) (dih1Mode sig : Nat) (sqrts : List QR)
    (hcPos : 0 < (qrToQ cTan : ℝ))
    (ht2 : sig % 4 = 0 ∨ sig % 4 = 2)
    (ht3 : (sig / 4) % 4 = 0 ∨ (sig / 4) % 4 = 1)
    (hden2 : ∀ x, (tBox root).mem x →
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)))
    (hden3 : ∀ x, (tBox root).mem x →
      0 < 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)))
    (hr2 : ∀ x, (tBox root).mem x →
      Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))) -
      (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) <
      2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)))
    (hr3 : ∀ x, (tBox root).mem x →
      0 < (Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))) -
      (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))) +
      2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)))
    (hne : mkScoutTaumNodes cTan cTau dih1Mode sig sqrts ≠ []) :
    ∃ ff fs, FoldI evalLpFunI (mkScoutTaumNodes cTan cTau dih1Mode sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = scoutTaumVal (qrToQ cTan : ℝ) (qrToQ cTau : ℝ) x) := by
  revert hne; unfold mkScoutTaumNodes
  split
  · rename_i u0 u1 u2 u3 v0 v1 v2 v3 p0 p1 p2 p3 q0 q1 q2 q3; intro hne'; clear hne'; dsimp only
    obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
    have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
        idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
    have hcTanP1 : (qrToQ (cTan.add ⟨1, 0⟩) : ℝ) = 1 + (qrToQ cTan : ℝ) := by
      have hd1 : (cTan.d + 1) * (0 + 1) - 1 = cTan.d := by omega
      simp only [OxI.QR.add, qrToQ_eq_real, hd1]; push_cast
      have hne : (cTan.d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    obtain ⟨n24, h24⟩ := opaque_fn (fun x => x 0 * x 0 + x 2 * x 2)
    obtain ⟨n25, h25⟩ := opaque_fn (fun x => n24 x - x 4 * x 4)
    obtain ⟨n26, h26⟩ := opaque_fn (fun x => x 0 * x 0 + x 1 * x 1)
    obtain ⟨n27, h27⟩ := opaque_fn (fun x => n26 x - x 5 * x 5)
    obtain ⟨n28, h28⟩ := opaque_fn (fun x => (4 : ℝ) * (x 0 * x 0))
    obtain ⟨n29, h29⟩ := opaque_fn (fun x => n28 x * (x 1 * x 1))
    obtain ⟨n30, h30⟩ := opaque_fn (fun x => n27 x * n27 x)
    obtain ⟨n31, h31⟩ := opaque_fn (fun x => n29 x - n30 x)
    obtain ⟨n32, h32⟩ := opaque_fn (fun x => (4 : ℝ) * (x 0 * x 0))
    obtain ⟨n33, h33⟩ := opaque_fn (fun x => n32 x * (x 2 * x 2))
    obtain ⟨n34, h34⟩ := opaque_fn (fun x => n25 x * n25 x)
    obtain ⟨n35, h35⟩ := opaque_fn (fun x => n33 x - n34 x)
    obtain ⟨n36, h36⟩ := opaque_fn (fun x => Real.sqrt (n31 x))
    obtain ⟨n37, h37⟩ := opaque_fn (fun x => Real.sqrt (n35 x))
    obtain ⟨n38, h38⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ (cTan.add ⟨1, 0⟩) : ℝ))
    obtain ⟨n39, h39⟩ := opaque_fn (fun x => Real.sqrt (n38 x))
    obtain ⟨n40, h40⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ cTan : ℝ))
    obtain ⟨n41, h41⟩ := opaque_fn (fun x => Real.sqrt (n40 x))
    obtain ⟨n42, h42⟩ := opaque_fn (fun x => (2 : ℝ) * n41 x)
    obtain ⟨n43, h43⟩ := opaque_fn (fun x => n25 x * n36 x)
    obtain ⟨n44, h44⟩ := opaque_fn (fun x => n39 x * n43 x)
    obtain ⟨n45, h45⟩ := opaque_fn (fun x => n27 x * n37 x)
    obtain ⟨n46, h46⟩ := opaque_fn (fun x => n39 x * n45 x)
    obtain ⟨n47, h47⟩ := opaque_fn (fun x => n44 x - n45 x)
    obtain ⟨n48, h48⟩ := opaque_fn (fun x => x 0 * x 1)
    obtain ⟨n49, h49⟩ := opaque_fn (fun x => n42 x * n48 x)
    obtain ⟨n50, h50⟩ := opaque_fn (fun x => n49 x * n37 x)
    obtain ⟨n51, h51⟩ := opaque_fn (fun x => n46 x - n43 x)
    obtain ⟨n52, h52⟩ := opaque_fn (fun x => x 0 * x 2)
    obtain ⟨n53, h53⟩ := opaque_fn (fun x => n42 x * n52 x)
    obtain ⟨n54, h54⟩ := opaque_fn (fun x => n53 x * n36 x)
    set mH := [n54, n53, n52, n51, n50, n49, n48, n47, n46, n45, n44, n43, n42, n41, n40,
               n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24]
    have hfH : FoldI evalLpFunI
        [mk2 2 6 8, mk2 3 24 10, mk2 2 6 7, mk2 3 26 11,
         mk2 4 16 6, mk2 4 28 7, mk2 4 27 27, mk2 3 29 30,
         mk2 4 16 6, mk2 4 32 8, mk2 4 25 25, mk2 3 33 34,
         mks 31 u0 u1 u2 u3, mks 35 v0 v1 v2 v3,
         mkc (cTan.add ⟨1, 0⟩), mks 38 p0 p1 p2 p3, mkc cTan, mks 40 q0 q1 q2 q3,
         mk2 4 14 41, mk2 4 25 36, mk2 4 39 43, mk2 4 27 37, mk2 4 39 45, mk2 3 44 45,
         mk2 4 0 1, mk2 4 42 48, mk2 4 49 37, mk2 3 46 43,
         mk2 4 0 2, mk2 4 42 52, mk2 4 53 36] acc0 = some (mH ++ acc0) := by
      have s0 : evalLpFunI acc0 (mk2 2 6 8) = some n24 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [inv_hx0 hinv0, inv_hx2 hinv0, h24]
      have s1 : evalLpFunI ([n24] ++ acc0) (mk2 3 24 10) = some n25 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_hd0 acc0 hlen0 n24, go0 _ 10 (by omega), inv_hx4 hinv0, h25]
      have s2 : evalLpFunI ([n25, n24] ++ acc0) (mk2 2 6 7) = some n26 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 6 (by omega), inv_hx0 hinv0, go0 _ 7 (by omega), inv_hx1 hinv0, h26]
      have s3 : evalLpFunI ([n26, n25, n24] ++ acc0) (mk2 3 26 11) = some n27 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (26 : Nat) = 24+[n25,n24].length from rfl, lp_hd acc0 hlen0 n26 _, go0 _ 11 (by omega), inv_hx5 hinv0, h27]
      have s4 : evalLpFunI ([n27, n26, n25, n24] ++ acc0) (mk2 4 16 6) = some n28 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 16 (by omega), hinv0.hc4, go0 _ 6 (by omega), inv_hx0 hinv0, h28]
      have s5 : evalLpFunI ([n28, n27, n26, n25, n24] ++ acc0) (mk2 4 28 7) = some n29 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (28 : Nat) = 24+[n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n28 _, go0 _ 7 (by omega), inv_hx1 hinv0, h29]
      have s6 : evalLpFunI ([n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 27 27) = some n30 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (27 : Nat) = 24+[n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n29,n28] _ n27, h30]
      have s7 : evalLpFunI ([n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 29 30) = some n31 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (29 : Nat) = 24+[n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n30] _ n29, show (30 : Nat) = 24+[n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n30 _, h31]
      have s8 : evalLpFunI ([n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 16 6) = some n32 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 16 (by omega), hinv0.hc4, go0 _ 6 (by omega), inv_hx0 hinv0, h32]
      have s9 : evalLpFunI ([n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 32 8) = some n33 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (32 : Nat) = 24+[n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n32 _, go0 _ 8 (by omega), inv_hx2 hinv0, h33]
      have s10 : evalLpFunI ([n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 25 25) = some n34 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (25 : Nat) = 24+[n24].length from rfl, lp_st_p acc0 hlen0 [n33,n32,n31,n30,n29,n28,n27,n26] _ n25, h34]
      have s11 : evalLpFunI ([n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 33 34) = some n35 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (33 : Nat) = 24+[n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n34] _ n33, show (34 : Nat) = 24+[n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n34 _, h35]
      have s12 : evalLpFunI ([n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mks 31 u0 u1 u2 u3) = some n36 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show (31 : Nat) = 24+[n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n35,n34,n33,n32] _ n31, h36]
      have s13 : evalLpFunI ([n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mks 35 v0 v1 v2 v3) = some n37 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show (35 : Nat) = 24+[n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n36] _ n35, h37]
      have s14 : evalLpFunI ([n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mkc (cTan.add ⟨1, 0⟩)) = some n38 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, h38]
      have s15 : evalLpFunI ([n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mks 38 p0 p1 p2 p3) = some n39 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show (38 : Nat) = 24+[n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n38 _, h39]
      have s16 : evalLpFunI ([n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mkc cTan) = some n40 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, h40]
      have s17 : evalLpFunI ([n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mks 40 q0 q1 q2 q3) = some n41 := by simp only [evalLpFunI, evalLpFun, mks]; rw [show (40 : Nat) = 24+[n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n40 _, h41]
      have s18 : evalLpFunI ([n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 14 41) = some n42 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 14 (by omega), hinv0.hc2, show (41 : Nat) = 24+[n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n41 _, h42]
      have s19 : evalLpFunI ([n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 25 36) = some n43 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (25 : Nat) = 24+[n24].length from rfl, lp_st_p acc0 hlen0 [n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26] _ n25, show (36 : Nat) = 24+[n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n42,n41,n40,n39,n38,n37] _ n36, h43]
      have s20 : evalLpFunI ([n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 39 43) = some n44 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (39 : Nat) = 24+[n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n43,n42,n41,n40] _ n39, show (43 : Nat) = 24+[n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n43 _, h44]
      have s21 : evalLpFunI ([n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 27 37) = some n45 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (27 : Nat) = 24+[n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28] _ n27, show (37 : Nat) = 24+[n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n44,n43,n42,n41,n40,n39,n38] _ n37, h45]
      have s22 : evalLpFunI ([n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 39 45) = some n46 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (39 : Nat) = 24+[n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n45,n44,n43,n42,n41,n40] _ n39, show (45 : Nat) = 24+[n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n45 _, h46]
      have s23 : evalLpFunI ([n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 44 45) = some n47 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (44 : Nat) = 24+[n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n46,n45] _ n44, show (45 : Nat) = 24+[n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n46] _ n45, h47]
      have s24 : evalLpFunI ([n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 0 1) = some n48 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), inv_hy0 hinv0, go0 _ 1 (by omega), inv_hy1 hinv0, h48]
      have s25 : evalLpFunI ([n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 42 48) = some n49 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (42 : Nat) = 24+[n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n48,n47,n46,n45,n44,n43] _ n42, show (48 : Nat) = 24+[n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n48 _, h49]
      have s26 : evalLpFunI ([n49, n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 49 37) = some n50 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (49 : Nat) = 24+[n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n49 _, show (37 : Nat) = 24+[n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n49,n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38] _ n37, h50]
      have s27 : evalLpFunI ([n50, n49, n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 3 46 43) = some n51 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (46 : Nat) = 24+[n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n50,n49,n48,n47] _ n46, show (43 : Nat) = 24+[n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n50,n49,n48,n47,n46,n45,n44] _ n43, h51]
      have s28 : evalLpFunI ([n51, n50, n49, n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 0 2) = some n52 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), inv_hy0 hinv0, go0 _ 2 (by omega), inv_hy2 hinv0, h52]
      have s29 : evalLpFunI ([n52, n51, n50, n49, n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 42 52) = some n53 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (42 : Nat) = 24+[n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n52,n51,n50,n49,n48,n47,n46,n45,n44,n43] _ n42, show (52 : Nat) = 24+[n51,n50,n49,n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n52 _, h53]
      have s30 : evalLpFunI ([n53, n52, n51, n50, n49, n48, n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26, n25, n24] ++ acc0) (mk2 4 53 36) = some n54 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (53 : Nat) = 24+[n52,n51,n50,n49,n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_hd acc0 hlen0 n53 _, show (36 : Nat) = 24+[n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl, lp_st_p acc0 hlen0 [n53,n52,n51,n50,n49,n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37] _ n36, h54]
      exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
        (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
        (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
        (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 (fold_cons_eq s23 (fold_cons_eq s24
        (fold_cons_eq s25 (fold_cons_eq s26 (fold_cons_eq s27 (fold_cons_eq s28 (fold_cons_eq s29
        (fold_cons_eq s30 rfl))))))))))))))))))))))))))))))
    set accH := mH ++ acc0
    have hlenH : accH.length = 55 := by simp [accH, mH, hlen0]
    have hinvH : LpPreludeInv accH := hinv0.append mH
    have hg41 : idxGetG accH 41 = some n41 := by rw [show (41 : Nat) = 24+[n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl]; exact lp_st_p acc0 hlen0 [n54,n53,n52,n51,n50,n49,n48,n47,n46,n45,n44,n43,n42] _ n41
    have hg47 : idxGetG accH 47 = some n47 := by rw [show (47 : Nat) = 24+[n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl]; exact lp_st_p acc0 hlen0 [n54,n53,n52,n51,n50,n49,n48] _ n47
    have hg50 : idxGetG accH 50 = some n50 := by rw [show (50 : Nat) = 24+[n49,n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl]; exact lp_st_p acc0 hlen0 [n54,n53,n52,n51] _ n50
    have hg51 : idxGetG accH 51 = some n51 := by rw [show (51 : Nat) = 24+[n50,n49,n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl]; exact lp_st_p acc0 hlen0 [n54,n53,n52] _ n51
    have hg54 : idxGetG accH 54 = some n54 := by rw [show (54 : Nat) = 24+[n53,n52,n51,n50,n49,n48,n47,n46,n45,n44,n43,n42,n41,n40,n39,n38,n37,n36,n35,n34,n33,n32,n31,n30,n29,n28,n27,n26,n25,n24].length from rfl]; exact lp_hd acc0 hlen0 n54 _
    -- Fold d1 (dih1Mode)
    set d1Nodes : List (NNode 6) := match dih1Mode with
      | 0 => [mk2 11 41 0]
      | 1 => [mk2 3 41 13, mk2 2 41 13, mk2 5 56 0, mk2 4 55 57, mk2 11 58 0, mk2 2 18 59]
      | _ => [mk2 5 41 0, mk2 11 55 0, mk2 3 17 56]
    have hd1 : ∃ (fd1 : (Fin 6 → ℝ) → ℝ) (md1 : List ((Fin 6 → ℝ) → ℝ)),
        FoldI evalLpFunI d1Nodes accH = some (fd1 :: md1 ++ accH) ∧
        (fd1 :: md1).length = d1Nodes.length ∧
        (∀ x, fd1 x = Real.arctan (Real.sqrt (qrToQ cTan : ℝ))) := by
      have goH : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 55 →
          idxGetG (m ++ accH) idx = idxGetG accH idx := fun m idx hi => idxGetG_append m accH idx (by rw [hlenH]; exact hi)
      rcases hdm : dih1Mode with _ | _ | n
      · obtain ⟨k0, hk0⟩ := opaque_fn (fun x => Real.arctan (n41 x))
        refine ⟨k0, [], ?_, by simp [d1Nodes, hdm], fun x => by simp only [hk0, h41, h40]⟩
        simp only [d1Nodes, hdm]
        have r0 : evalLpFunI accH (mk2 11 41 0) = some k0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hg41, hk0]
        exact fold_cons_eq r0 rfl
      · obtain ⟨k0, hk0⟩ := opaque_fn (fun x => n41 x - 1)
        obtain ⟨k1, hk1⟩ := opaque_fn (fun x => n41 x + 1)
        obtain ⟨k2, hk2⟩ := opaque_fn (fun x => (k1 x)⁻¹)
        obtain ⟨k3, hk3⟩ := opaque_fn (fun x => k0 x * k2 x)
        obtain ⟨k4, hk4⟩ := opaque_fn (fun x => Real.arctan (k3 x))
        obtain ⟨k5, hk5⟩ := opaque_fn (fun x => Real.pi / 4 + k4 x)
        refine ⟨k5, [k4, k3, k2, k1, k0], ?_, by simp [d1Nodes, hdm], fun x => ?_⟩
        · simp only [d1Nodes, hdm]
          have r0 : evalLpFunI accH (mk2 3 41 13) = some k0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hg41, hinvH.hc1, hk0]
          have r1 : evalLpFunI ([k0] ++ accH) (mk2 2 41 13) = some k1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goH _ 41 (by omega), hg41, goH _ 13 (by omega), hinvH.hc1, hk1]
          have r2 : evalLpFunI ([k1, k0] ++ accH) (mk2 5 56 0) = some k2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (56 : Nat) = 55+[k0].length from rfl, lp_hd accH hlenH k1 _, hk2]
          have r3 : evalLpFunI ([k2, k1, k0] ++ accH) (mk2 4 55 57) = some k3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (55 : Nat) = 55+[].length from rfl, lp_st_p accH hlenH [k2,k1] _ k0, show (57 : Nat) = 55+[k1,k0].length from rfl, lp_hd accH hlenH k2 _, hk3]
          have r4 : evalLpFunI ([k3, k2, k1, k0] ++ accH) (mk2 11 58 0) = some k4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (58 : Nat) = 55+[k2,k1,k0].length from rfl, lp_hd accH hlenH k3 _, hk4]
          have r5 : evalLpFunI ([k4, k3, k2, k1, k0] ++ accH) (mk2 2 18 59) = some k5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goH _ 18 (by omega), hinvH.hPi4, show (59 : Nat) = 55+[k3,k2,k1,k0].length from rfl, lp_hd accH hlenH k4 _, hk5]
          exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 rfl)))))
        · simp only [hk5, hk4, hk3, hk2, hk1, hk0, h41, h40]
          have hs := arctan_shift_hi (t := Real.sqrt (qrToQ cTan : ℝ)) (by linarith [Real.sqrt_nonneg (qrToQ cTan : ℝ)])
          linarith
      · obtain ⟨k0, hk0⟩ := opaque_fn (fun x => (n41 x)⁻¹)
        obtain ⟨k1, hk1⟩ := opaque_fn (fun x => Real.arctan (k0 x))
        obtain ⟨k2, hk2⟩ := opaque_fn (fun x => Real.pi / 2 - k1 x)
        refine ⟨k2, [k1, k0], ?_, by simp [d1Nodes, hdm], fun x => ?_⟩
        · simp only [d1Nodes, hdm]
          have r0 : evalLpFunI accH (mk2 5 41 0) = some k0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hg41, hk0]
          have r1 : evalLpFunI ([k0] ++ accH) (mk2 11 55 0) = some k1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_hd0 accH hlenH k0, hk1]
          have r2 : evalLpFunI ([k1, k0] ++ accH) (mk2 3 17 56) = some k2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goH _ 17 (by omega), hinvH.hPi2, show (56 : Nat) = 55+[k0].length from rfl, lp_hd accH hlenH k1 _, hk2]
          exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 rfl))
        · simp only [hk2, hk1, hk0, h41, h40, Real.arctan_inv_of_pos (Real.sqrt_pos.mpr hcPos)]; ring
    obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := hd1
    set acc1 := (fd1 :: md1) ++ accH
    set b2 := 55 + d1Nodes.length
    have hlen1 : acc1.length = b2 := by simp only [acc1, List.length_append, hld1, hlenH, b2]; omega
    have hinv1 : LpPreludeInv acc1 := hinvH.append (fd1 :: md1)
    have hget47_1 : idxGetG acc1 47 = some n47 := by rw [idxGetG_append _ accH 47 (by rw [hlenH]; omega), hg47]
    have hget50_1 : idxGetG acc1 50 = some n50 := by rw [idxGetG_append _ accH 50 (by rw [hlenH]; omega), hg50]
    have hget51_1 : idxGetG acc1 51 = some n51 := by rw [idxGetG_append _ accH 51 (by rw [hlenH]; omega), hg51]
    have hget54_1 : idxGetG acc1 54 = some n54 := by rw [idxGetG_append _ accH 54 (by rw [hlenH]; omega), hg54]
    have h50eq : ∀ x, n50 x = 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 1) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) := fun x => by
      simp only [h50, h49, h48, h42, h41, h40, h37, h35, h34, h33, h32, h25, h24]
    have h54eq : ∀ x, n54 x = 2 * Real.sqrt (qrToQ cTan : ℝ) * (x 0 * x 2) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) := fun x => by
      simp only [h54, h53, h52, h42, h41, h40, h36, h31, h30, h29, h28, h27, h26]
    have h47eq : ∀ x, n47 x = Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))) -
      (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) := fun x => by
      simp only [h47, h44, h43, h45, h39, h38, hcTanP1, h36, h37, h31, h30, h29, h28, h35, h34, h33, h32, h27, h26, h25, h24]
    have h51eq : ∀ x, n51 x = Real.sqrt (1 + (qrToQ cTan : ℝ)) * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) *
        Real.sqrt (4 * (x 0 * x 0) * (x 2 * x 2) - (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))) -
      (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) *
        Real.sqrt (4 * (x 0 * x 0) * (x 1 * x 1) - (x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) := fun x => by
      simp only [h51, h46, h45, h43, h39, h38, hcTanP1, h36, h37, h31, h30, h29, h28, h35, h34, h33, h32, h27, h26, h25, h24]
    -- Fold d2 (t2 = sig % 4 ∈ {0, 2})
    obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_atanShiftedBlock 47 50 (sig % 4) acc1 n47 n50 hinv1
      hget47_1 (by omega) hget50_1 (by omega) (fun x hx => by rw [h50eq]; exact hden2 x hx)
      (fun h => by omega) (fun _ x hx => by rw [h50eq, h47eq]; linarith [hr2 x hx]) (by omega)
    rw [hlen1] at hfd2 hld2
    set acc2 := (fd2 :: md2) ++ acc1
    set b3 := b2 + (atanShiftedBlock 47 50 (sig % 4) b2).length
    have hlen2 : acc2.length = b3 := by simp only [acc2, List.length_append, hld2, hlen1, b3]; omega
    have hinv2 : LpPreludeInv acc2 := hinv1.append (fd2 :: md2)
    have hget51_2 : idxGetG acc2 51 = some n51 := by rw [idxGetG_append _ acc1 51 (by omega), hget51_1]
    have hget54_2 : idxGetG acc2 54 = some n54 := by rw [idxGetG_append _ acc1 54 (by omega), hget54_1]
    -- Fold d3 (t3 = (sig / 4) % 4 ∈ {0, 1})
    obtain ⟨fd3, md3, hfd3, hld3, hfd3_eq⟩ := fold_atanShiftedBlock 51 54 ((sig / 4) % 4) acc2 n51 n54 hinv2
      hget51_2 (by omega) hget54_2 (by omega) (fun x hx => by rw [h54eq]; exact hden3 x hx)
      (fun _ x hx => by rw [h51eq, h54eq]; exact hr3 x hx) (fun h => by omega) (by omega)
    rw [hlen2] at hfd3 hld3
    set acc3 := (fd3 :: md3) ++ acc2
    set br := b3 + (atanShiftedBlock 51 54 ((sig / 4) % 4) b3).length
    have hlen3 : acc3.length = br := by simp only [acc3, List.length_append, hld3, hlen2, br]; omega
    have hinv3 : LpPreludeInv acc3 := hinv2.append (fd3 :: md3)
    -- Fold rho blocks r1, r2, r3
    obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock_pre 0 acc3 hinv3; rw [hlen3] at hfr1
    set accR1 := ((fun x => rho (x 0)) :: mr1) ++ acc3
    have hlenR1 : accR1.length = br + 3 := by simp only [accR1, List.length_append, List.length_cons, hlr1, hlen3]; omega
    have hinvR1 : LpPreludeInv accR1 := hinv3.append _
    obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock_pre 1 accR1 hinvR1; rw [hlenR1] at hfr2
    set accR2 := ((fun x => rho (x 1)) :: mr2) ++ accR1
    have hlenR2 : accR2.length = br + 6 := by simp [accR2, hlr2, hlenR1]; omega
    have hinvR2 : LpPreludeInv accR2 := hinvR1.append _
    obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock_pre 2 accR2 hinvR2; rw [hlenR2] at hfr3
    set accR3 := ((fun x => rho (x 2)) :: mr3) ++ accR2
    set bt := br + 9
    have hlenR3 : accR3.length = bt := by simp [accR3, hlr3, hlenR2, bt]; omega
    have hinvR3 : LpPreludeInv accR3 := hinvR2.append _
    -- Index lookups in accR3
    have hd1_pos : 0 < d1Nodes.length := by rcases dih1Mode with _ | _ | _ <;> simp [d1Nodes]
    have hd2_pos : 0 < (atanShiftedBlock 47 50 (sig % 4) b2).length := by rcases ht2 with h | h <;> simp [h, atanShiftedBlock]
    have hd3_pos : 0 < (atanShiftedBlock 51 54 ((sig / 4) % 4) b3).length := by rcases ht3 with h | h <;> simp [h, atanShiftedBlock]
    have hget_d1 : idxGetG accR3 (55 + d1Nodes.length - 1) = some fd1 := by
      have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x 0)) :: mr1) ++ (fd3 :: md3) ++ (fd2 :: md2)) ++ acc1 := by simp [accR3, accR2, accR1, acc3, acc2, List.append_assoc]
      rw [hm, idxGetG_append _ acc1 _ (by simp only [hlen1, b2]; omega)]
      rw [show 55 + d1Nodes.length - 1 = accH.length + md1.length by rw [hlenH]; simp only [List.length_cons] at hld1; omega]
      exact get_head_lp fd1 md1 accH
    have hget_d2 : idxGetG accR3 (b2 + (atanShiftedBlock 47 50 (sig % 4) b2).length - 1) = some fd2 := by
      have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x 0)) :: mr1) ++ (fd3 :: md3)) ++ acc2 := by simp [accR3, accR2, accR1, acc3, List.append_assoc]
      rw [hm, idxGetG_append _ acc2 _ (by simp only [hlen2, b3]; omega)]
      rw [show b2 + (atanShiftedBlock 47 50 (sig % 4) b2).length - 1 = acc1.length + md2.length by rw [hlen1]; simp only [List.length_cons] at hld2; omega]
      exact get_head_lp fd2 md2 acc1
    have hget_d3 : idxGetG accR3 (b3 + (atanShiftedBlock 51 54 ((sig / 4) % 4) b3).length - 1) = some fd3 := by
      have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x 0)) :: mr1)) ++ acc3 := by simp [accR3, accR2, accR1, List.append_assoc]
      rw [hm, idxGetG_append _ acc3 _ (by simp only [hlen3, br]; omega)]
      rw [show b3 + (atanShiftedBlock 51 54 ((sig / 4) % 4) b3).length - 1 = acc2.length + md3.length by rw [hlen2]; simp only [List.length_cons] at hld3; omega]
      exact get_head_lp fd3 md3 acc2
    have hget_r1 : idxGetG accR3 (br + 2) = some (fun x => rho (x 0)) := by
      have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2)) ++ accR1 := by simp [accR3, accR2, List.append_assoc]
      rw [hm, idxGetG_append _ accR1 _ (by rw [hlenR1]; omega), show br + 2 = acc3.length + mr1.length by rw [hlen3, hlr1]; try omega]
      exact get_head_lp _ mr1 acc3
    have hget_r2 : idxGetG accR3 (br + 5) = some (fun x => rho (x 1)) := by
      rw [idxGetG_append _ accR2 _ (by rw [hlenR2]; omega), show br + 5 = accR1.length + mr2.length by rw [hlenR1, hlr2]]
      exact get_head_lp _ mr2 accR1
    have hget_r3 : idxGetG accR3 (br + 8) = some (fun x => rho (x 2)) := by
      rw [show br + 8 = accR2.length + mr3.length by rw [hlenR2, hlr3]]
      exact get_head_lp _ mr3 accR2
    have goR : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < bt →
        idxGetG (m ++ accR3) idx = idxGetG accR3 idx := fun m idx hi => idxGetG_append m accR3 idx (by rw [hlenR3]; exact hi)
    -- Fold 9-node tail
    obtain ⟨w0, hw0⟩ := opaque_fn (fun x => rho (x 0) * fd1 x)
    obtain ⟨w1, hw1⟩ := opaque_fn (fun x => rho (x 1) * fd2 x)
    obtain ⟨w2, hw2⟩ := opaque_fn (fun x => w0 x + w1 x)
    obtain ⟨w3, hw3⟩ := opaque_fn (fun x => rho (x 2) * fd3 x)
    obtain ⟨w4, hw4⟩ := opaque_fn (fun x => w2 x + w3 x)
    obtain ⟨w5, hw5⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => Real.pi + sol0)
    obtain ⟨w6, hw6⟩ := opaque_fn (fun x => w4 x - w5 x)
    obtain ⟨w7, hw7⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ cTau : ℝ))
    obtain ⟨w8, hw8⟩ := opaque_fn (fun x => w6 x - w7 x)
    set idx1 := 55 + d1Nodes.length - 1
    set idx2 := b2 + (atanShiftedBlock 47 50 (sig % 4) b2).length - 1
    set idx3 := b3 + (atanShiftedBlock 51 54 ((sig / 4) % 4) b3).length - 1
    have hfT : FoldI evalLpFunI
        [mk2 4 (br+2) idx1, mk2 4 (br+5) idx2, mk2 2 bt (bt+1),
         mk2 4 (br+8) idx3, mk2 2 (bt+2) (bt+3), mk2 2 19 20,
         mk2 3 (bt+4) (bt+5), mkc cTau, mk2 3 (bt+6) (bt+7)] accR3 =
        some ([w8, w7, w6, w5, w4, w3, w2, w1, w0] ++ accR3) := by
      have r0 : evalLpFunI accR3 (mk2 4 (br+2) idx1) = some w0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hget_r1, hget_d1, hw0]
      have r1 : evalLpFunI ([w0] ++ accR3) (mk2 4 (br+5) idx2) = some w1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goR _ (br+5) (by omega), hget_r2, goR _ idx2 (by omega), hget_d2, hw1]
      have r2 : evalLpFunI ([w1, w0] ++ accR3) (mk2 2 bt (bt+1)) = some w2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [lp_st0 accR3 hlenR3 [w1] w0, show bt+1 = bt+[w0].length from rfl, lp_hd accR3 hlenR3 w1 _, hw2]
      have r3 : evalLpFunI ([w2, w1, w0] ++ accR3) (mk2 4 (br+8) idx3) = some w3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goR _ (br+8) (by omega), hget_r3, goR _ idx3 (by omega), hget_d3, hw3]
      have r4 : evalLpFunI ([w3, w2, w1, w0] ++ accR3) (mk2 2 (bt+2) (bt+3)) = some w4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show bt+2 = bt+[w1,w0].length from rfl, lp_st_p accR3 hlenR3 [w3] _ w2, show bt+3 = bt+[w2,w1,w0].length from rfl, lp_hd accR3 hlenR3 w3 _, hw4]
      have r5 : evalLpFunI ([w4, w3, w2, w1, w0] ++ accR3) (mk2 2 19 20) = some w5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goR _ 19 (by omega), hinvR3.hPi, goR _ 20 (by omega), hinvR3.hSol0, hw5]
      have r6 : evalLpFunI ([w5, w4, w3, w2, w1, w0] ++ accR3) (mk2 3 (bt+4) (bt+5)) = some w6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show bt+4 = bt+[w3,w2,w1,w0].length from rfl, lp_st_p accR3 hlenR3 [w5] _ w4, show bt+5 = bt+[w4,w3,w2,w1,w0].length from rfl, lp_hd accR3 hlenR3 w5 _, hw6]
      have r7 : evalLpFunI ([w6, w5, w4, w3, w2, w1, w0] ++ accR3) (mkc cTau) = some w7 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hw7]
      have r8 : evalLpFunI ([w7, w6, w5, w4, w3, w2, w1, w0] ++ accR3) (mk2 3 (bt+6) (bt+7)) = some w8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show bt+6 = bt+[w5,w4,w3,w2,w1,w0].length from rfl, lp_st_p accR3 hlenR3 [w7] _ w6, show bt+7 = bt+[w6,w5,w4,w3,w2,w1,w0].length from rfl, lp_hd accR3 hlenR3 w7 _, hw8]
      exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 rfl))))))))
    refine ⟨w8, [w7, w6, w5, w4, w3, w2, w1, w0] ++ accR3, ?_, fun x hx => ?_⟩
    · simp only [List.append_assoc]
      dsimp only [d1Nodes, b2, b3, br, bt, idx1, idx2, idx3] at hfd1 hfd2 hfd3 hfr1 hfr2 hfr3 hfT ⊢
      exact fold_append_chain hfold0 (fold_append_chain hfH (fold_append_chain hfd1
        (fold_append_chain hfd2 (fold_append_chain hfd3 (fold_append_chain hfr1
          (fold_append_chain hfr2 (fold_append_chain hfr3 hfT)))))))
    · simp only [hw8, hw7, hw6, hw5, hw4, hw3, hw2, hw1, hw0, hfd1_eq x, hfd2_eq x hx, hfd3_eq x hx,
          h47eq x, h50eq x, h51eq x, h54eq x]
      rfl
  · intro hne; exact absurd rfl hne

/-- Fold of `mkD234LtNodes`: returns `thresh - deltaX((63/25)^2, x2, x3, x4, 4, 4)`. -/
theorem fold_mkD234LtNodes (thresh : QR) (tags : Nat) (sqrts : List QR) :
    ∃ ff fs, FoldI evalLpFunI (mkD234LtNodes thresh tags sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = (qrToQ thresh : ℝ) -
        deltaX (3969 / 625) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) 4 4) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
  have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
      idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
  obtain ⟨h0, hh0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ ⟨3969, 624⟩ : ℝ))
  obtain ⟨h1, hh1⟩ := opaque_fn (fun x => x 1 * x 1 + x 2 * x 2)
  obtain ⟨h2, hh2⟩ := opaque_fn (fun x => h1 x - x 3 * x 3)
  obtain ⟨h3, hh3⟩ := opaque_fn (fun x => h0 x + x 2 * x 2)
  obtain ⟨h4, hh4⟩ := opaque_fn (fun x => h3 x - 4)
  obtain ⟨h5, hh5⟩ := opaque_fn (fun x => h0 x + x 1 * x 1)
  obtain ⟨h6, hh6⟩ := opaque_fn (fun x => h5 x - 4)
  set mH := [h6, h5, h4, h3, h2, h1, h0]
  have hfH : FoldI evalLpFunI
      [mkc ⟨3969, 624⟩, mk2 2 7 8, mk2 3 25 9, mk2 2 24 8, mk2 3 27 16, mk2 2 24 7, mk2 3 29 16] acc0 =
      some (mH ++ acc0) := by
    have r0 : evalLpFunI acc0 (mkc ⟨3969, 624⟩) = some h0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, hh0]
    have r1 : evalLpFunI ([h0] ++ acc0) (mk2 2 7 8) = some h1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 7 (by omega), inv_hx1 hinv0, go0 _ 8 (by omega), inv_hx2 hinv0, hh1]
    have r2 : evalLpFunI ([h1, h0] ++ acc0) (mk2 3 25 9) = some h2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (25 : Nat) = 24+[h0].length from rfl, lp_hd acc0 hlen0 h1 _, go0 _ 9 (by omega), inv_hx3 hinv0, hh2]
    have r3 : evalLpFunI ([h2, h1, h0] ++ acc0) (mk2 2 24 8) = some h3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (24 : Nat) = 24+[].length from rfl, lp_st_p acc0 hlen0 [h2,h1] _ h0, go0 _ 8 (by omega), inv_hx2 hinv0, hh3]
    have r4 : evalLpFunI ([h3, h2, h1, h0] ++ acc0) (mk2 3 27 16) = some h4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (27 : Nat) = 24+[h2,h1,h0].length from rfl, lp_hd acc0 hlen0 h3 _, go0 _ 16 (by omega), hinv0.hc4, hh4]
    have r5 : evalLpFunI ([h4, h3, h2, h1, h0] ++ acc0) (mk2 2 24 7) = some h5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (24 : Nat) = 24+[].length from rfl, lp_st_p acc0 hlen0 [h4,h3,h2,h1] _ h0, go0 _ 7 (by omega), inv_hx1 hinv0, hh5]
    have r6 : evalLpFunI ([h5, h4, h3, h2, h1, h0] ++ acc0) (mk2 3 29 16) = some h6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (29 : Nat) = 24+[h4,h3,h2,h1,h0].length from rfl, lp_hd acc0 hlen0 h5 _, go0 _ 16 (by omega), hinv0.hc4, hh6]
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4 (fold_cons_eq r5 (fold_cons_eq r6 rfl))))))
  set acc1 := mH ++ acc0
  have hlen1 : acc1.length = 31 := by simp [acc1, mH, hlen0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append mH
  have hg24 : idxGetG acc1 24 = some h0 := by rw [show (24 : Nat) = 24+[].length from rfl]; exact lp_st_p acc0 hlen0 [h6,h5,h4,h3,h2,h1] _ h0
  have hg26 : idxGetG acc1 26 = some h2 := by rw [show (26 : Nat) = 24+[h1,h0].length from rfl]; exact lp_st_p acc0 hlen0 [h6,h5,h4,h3] _ h2
  have hg28 : idxGetG acc1 28 = some h4 := by rw [show (28 : Nat) = 24+[h3,h2,h1,h0].length from rfl]; exact lp_st_p acc0 hlen0 [h6,h5] _ h4
  have hg30 : idxGetG acc1 30 = some h6 := by rw [show (30 : Nat) = 24+[h5,h4,h3,h2,h1,h0].length from rfl]; exact lp_hd acc0 hlen0 h6 _
  obtain ⟨fDx, mDx, hfDx, hlDx, hfDx_eq⟩ := fold_deltaFromABlock 24 7 8 26 28 30 acc1
    h0 (fun x => x 1 * x 1) (fun x => x 2 * x 2) h2 h4 h6 hinv1
    hg24 (by omega) (inv_hx1 hinv1) (by omega) (inv_hx2 hinv1) (by omega) hg26 (by omega) hg28 (by omega) hg30 (by omega)
  rw [hlen1] at hfDx
  set acc2 := (fDx :: mDx) ++ acc1
  have hlen2 : acc2.length = 46 := by simp [acc2, hlDx, hlen1]
  have hg45 : idxGetG acc2 45 = some fDx := by
    rw [show (45 : Nat) = acc1.length + mDx.length by rw [hlen1, hlDx]]; exact get_head_lp fDx mDx acc1
  obtain ⟨t0, ht0⟩ := opaque_fn (fun (_ : Fin 6 → ℝ) => (qrToQ thresh : ℝ))
  obtain ⟨t1, ht1⟩ := opaque_fn (fun x => t0 x - fDx x)
  have hfT : FoldI evalLpFunI [mkc thresh, mk2 3 46 45] acc2 = some ([t1, t0] ++ acc2) := by
    have s0 : evalLpFunI acc2 (mkc thresh) = some t0 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def, ht0]
    have s1 : evalLpFunI ([t0] ++ acc2) (mk2 3 46 45) = some t1 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [lp_hd0 acc2 hlen2 t0, idxGetG_append [t0] acc2 45 (by rw [hlen2]; omega), hg45, ht1]
    exact fold_cons_eq s0 (fold_cons_eq s1 rfl)
  refine ⟨t1, [t0] ++ acc2, ?_, ?_⟩
  · unfold mkD234LtNodes; rw [List.append_assoc, List.append_assoc]
    exact fold_append_chain hfold0 (fold_append_chain hfH (fold_append_chain hfDx hfT))
  · intro x
    have h3969 : (qrToQ ⟨3969, 624⟩ : ℝ) = 3969 / 625 := by simp [qrToQ_eq_real]; norm_num
    simp only [ht1, ht0, hfDx_eq, hh6, hh5, hh4, hh3, hh2, hh1, hh0, h3969]; unfold deltaX; ring

end Kepler.Nli.Tier1Diet.W64b5b
