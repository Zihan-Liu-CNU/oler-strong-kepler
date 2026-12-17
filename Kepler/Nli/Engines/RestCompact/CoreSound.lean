/-
Kepler.Nli.Engines.RestCompact.CoreSound — Mathlib-side Soundness for `RestCompact.Core`.

Proves:
1. `pEvalOxRoot_sound`: bridges `pEvalOxRoot` (using `oxLit7P` + `pAllInvPosAux`) to
   `HOL2JetN` + `JetEqN` + `wfP` + unconditional `InvPosCond` (every `op = 5` input is > 0).
2. `checkRestTree_sound`: master recursive soundness for ALL 11 `RestTree` constructors
   (`k2t`, `quad`, `dualChol`, `disj`, `corner`, `ord`, `bisect`, `v4Split`, `z2Split`,
   `monoPin`, `concaveSplit`), directly reusing `LpCompact.{pSlackOk_pos, pCheckQuadCert_pos,
   pCheckDualChol_pos, pCheckMonoDir_sound, pCheckConcave_sound}` and `CornerGuardSound`!
3. Shared DAG block fold soundness (`fold_restPrelude`, `fold_restDx4Block`,
   `fold_restDihFromDx4Block`, `fold_restUpsBlock`) and `fold_mkCosDihCmpNodes`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.Core
public import Kepler.Nli.Engines.RestCompact.CornerGuardSound
public import Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import Kepler.Nli.Engines.LpCompact.Bridges

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ qrToQ_def qrVal
  qrVal_le qrVal_lt qrMid qrMid_toQ FoldI evalOxFun evalOxFunI evalOxFunI_eq_evalOxFun6I
  oxLit7P isOxTag_of_le7_or_11 fold_append idxGetG_append idxGetG_cons_old idxGetG_cons_top
  fold_cons_eq fold_append_chain sumX deltaXY mk2 mkc mks mk7 cOxIdx1 cOxIdx2 cOxIdx3)
open Kepler.Nli.Engines.OxCompact.PJet96 (JetEncl96 StackEncl pFuseNodesSymK2S_sound lit7Sound_oxLit7P)
open Kepler.Nli.Engines.LpCompact (wpOfBox mkLpCert boxMidR boxRadR boxRadR_nonneg boxRadR_le_wp
  inBox_iff_tBox_mem pSlackOk_pos pCheckQuadCert_pos pCheckDualChol_pos pCheckMonoDir_sound
  pCheckConcave_sound boxPinFace arctan_shift_hi opaque_fn)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 4000000

/-! ## 1. `pEvalOxRoot_sound` with Unconditional `InvPosCond` -/

/-- Unconditional positivity of all `inv` (`op = 5`) node inputs in a folded real trace. -/
def InvPosCond (nodes : List (OxI.NNode 6)) (outF : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ) : Prop :=
  ∀ nd ∈ nodes, nd.op = 5 → ∀ f, idxGetG outF nd.a = some f → 0 < f x

private theorem pAllInvPosAux_mem {wp : Fin 6 → OxI.PInt} {l : List (OxI.PJet 6)} :
    ∀ {ns : List (OxI.NNode 6)}, pAllInvPosAux wp l ns = true →
      ∀ nd ∈ ns, nd.op = 5 →
        ∃ A, OxI.idxGetG l nd.a = some A ∧ 0 < (OxI.pVB wp A).lo.n
  | [], _, _, h, _ => by cases h
  | nd :: rest, h, m, hm, hop => by
      simp only [pAllInvPosAux, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with rfl | hrest
      · simp only [hop, beq_self_eq_true, ↓reduceIte] at h
        cases hg : OxI.idxGetG l m.a with
        | none => rw [hg] at h; cases h.1
        | some A =>
          rw [hg] at h
          exact ⟨A, rfl, by simpa using h.1⟩
      · exact pAllInvPosAux_mem h.2 m hrest hop

private theorem pSlackOk_of_pVB_lo_pos {wp : Fin 6 → OxI.PInt} {A : OxI.PJet 6}
    (h : 0 < (OxI.pVB wp A).lo.n) : OxI.pSlackOk wp A = true := by
  unfold OxI.pSlackOk OxI.PInt.lt
  unfold OxI.pVB OxI.PInt.sub at h
  dsimp only at h
  simp only [decide_eq_true_eq]
  omega

/-- **Unified `oxLit7P` Root Soundness** (with unconditional `InvPosCond`). -/
theorem pEvalOxRoot_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hvocab : ∀ nd ∈ nodes, nd.op ≤ 7 ∨ nd.op = 11)
    (hfoldF : FoldI evalOxFunI nodes [] = some (ff :: fs))
    (heval : pEvalOxRoot (wpOfBox b) (mkLpCert b nodes) = some root) :
    Nonempty (JetEncl96 (boxMidR b) (boxRadR b) ff root) ∧
    (∀ x, (tBox b).mem x → InvPosCond nodes (ff :: fs) x) := by
  unfold pEvalOxRoot at heval
  cases hwalk : OxCompact.SymK2.pFuseNodesSymK2S oxLit7P (wpOfBox b) (mkLpCert b nodes)
      (mkLpCert b nodes).nodes [] with
  | none => rw [hwalk] at heval; cases heval
  | some outP =>
    rw [hwalk] at heval
    cases outP with
    | nil => cases heval
    | cons r0 restP =>
      dsimp only at heval
      split at heval
      · rename_i hinvpos
        injection heval with heq; subst heq
        have hS0 : StackEncl (boxMidR b) (boxRadR b) [] [] :=
          ⟨rfl, fun _ _ _ hf => by simp [OxI.idxGetG, OxI.nthOptG] at hf⟩
        obtain ⟨outF, hfold', hSout⟩ := pFuseNodesSymK2S_sound
          (c := boxMidR b) (wR := boxRadR b) (wp := wpOfBox b)
          (boxRadR_nonneg hv) (boxRadR_le_wp b) lit7Sound_oxLit7P
          (fun i => rfl) nodes (fun nd hnd => isOxTag_of_le7_or_11 (hvocab nd hnd))
          hS0 hwalk
        change FoldI OxCompact.evalOxFun6I nodes [] = some outF at hfold'
        rw [← evalOxFunI_eq_evalOxFun6I, hfoldF] at hfold'
        cases hfold'
        have hlen : fs.length = restP.length := by
          have := hSout.1; simp at this; exact this
        have htopF : OxI.idxGetG (ff :: fs) fs.length = some ff := idxGetG_cons_top ff fs
        have htopP : OxI.idxGetG (r0 :: restP) fs.length = some r0 := by
          rw [hlen]; exact idxGetG_cons_top r0 restP
        refine ⟨hSout.2 fs.length ff r0 htopF htopP, ?_⟩
        intro x hx nd hnd hop f hf
        obtain ⟨A, hA_get, hA_pos⟩ := pAllInvPosAux_mem hinvpos nd hnd hop
        obtain ⟨hEA⟩ := hSout.2 nd.a f A hf hA_get
        exact pSlackOk_pos hv hEA (pSlackOk_of_pVB_lo_pos hA_pos) x hx
      · cases heval

/-! ## 2. Master Soundness of `checkRestTree` (`checkRestTree_sound`) -/

/-- Real-valued action of a permutation `p : Fin 6 → Fin 6` on `x : Fin 6 → ℝ`. -/
def permAct (p : Fin 6 → Fin 6) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun i => x (p i)

/-- Predicate invariance under `symGrp : SymGroupKind`. -/
def SymInvariant (symGrp : SymGroupKind) (P : (Fin 6 → ℝ) → Prop) : Prop :=
  match symGrp with
  | .id => True
  | .v4 =>
      (∀ x, P (permAct cOxIdx1 x) → P x) ∧
      (∀ x, P (permAct cOxIdx2 x) → P x) ∧
      (∀ x, P (permAct cOxIdx3 x) → P x)
  | .z2_12_45 => ∀ x, P (permAct cOxIdx1 x) → P x
  | .z2_14_25 => ∀ x, P (permAct cOxIdx2 x) → P x
  | .z2_15_24 => ∀ x, P (permAct cOxIdx3 x) → P x

/-- Domain-restricted predicate invariance under `symGrp : SymGroupKind`:
both `x` and `permAct p x` are guaranteed to lie in `Dom`. -/
def SymInvariantOn (symGrp : SymGroupKind) (Dom : (Fin 6 → ℝ) → Prop) (P : (Fin 6 → ℝ) → Prop) : Prop :=
  match symGrp with
  | .id => True
  | .v4 =>
      (∀ x, Dom x → Dom (permAct cOxIdx1 x) → P (permAct cOxIdx1 x) → P x) ∧
      (∀ x, Dom x → Dom (permAct cOxIdx2 x) → P (permAct cOxIdx2 x) → P x) ∧
      (∀ x, Dom x → Dom (permAct cOxIdx3 x) → P (permAct cOxIdx3 x) → P x)
  | .z2_12_45 => ∀ x, Dom x → Dom (permAct cOxIdx1 x) → P (permAct cOxIdx1 x) → P x
  | .z2_14_25 => ∀ x, Dom x → Dom (permAct cOxIdx2 x) → P (permAct cOxIdx2 x) → P x
  | .z2_15_24 => ∀ x, Dom x → Dom (permAct cOxIdx3 x) → P (permAct cOxIdx3 x) → P x

theorem SymInvariant.toOn {symGrp : SymGroupKind} {Dom P : (Fin 6 → ℝ) → Prop}
    (h : SymInvariant symGrp P) : SymInvariantOn symGrp Dom P := by
  cases symGrp with
  | id => trivial
  | v4 => exact ⟨fun x _ _ hp => h.1 x hp, fun x _ _ hp => h.2.1 x hp, fun x _ _ hp => h.2.2 x hp⟩
  | z2_12_45 => exact fun x _ _ hp => h x hp
  | z2_14_25 => exact fun x _ _ hp => h x hp
  | z2_15_24 => exact fun x _ _ hp => h x hp

private theorem qrEqB_toR {a b : OxI.QR} (h : qrEqB a b = true) :
    (qrToQ a : ℝ) = (qrToQ b : ℝ) := by
  unfold qrEqB at h; rw [Bool.and_eq_true] at h
  have h1 : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp h.1
  have h2 : (qrToQ b : ℝ) ≤ (qrToQ a : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp h.2
  linarith

private theorem boxPermSymB_mem {p : Fin 6 → Fin 6} {b : CBox6}
    (hsym : boxPermSymB p b = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    (tBox b).mem (permAct p x) := by
  intro i
  have hi := List.all_eq_true.mp hsym i (List.mem_finRange i)
  rw [Bool.and_eq_true] at hi
  have hlo := qrEqB_toR hi.1
  have hhi := qrEqB_toR hi.2
  have h1 : (qrToQ (b.lo (p i)) : ℝ) ≤ x (p i) := (hx (p i)).1
  have h2 : x (p i) ≤ (qrToQ (b.hi (p i)) : ℝ) := (hx (p i)).2
  exact ⟨by change (qrToQ (b.lo i) : ℝ) ≤ x (p i); linarith,
         by change x (p i) ≤ (qrToQ (b.hi i) : ℝ); linarith⟩

private theorem boxValidB_le {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))

private theorem qrMidRed_toR (a b : OxI.QR) :
    (qrToQ (qrMidRed a b) : ℝ) = ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 2 := by
  unfold qrMidRed
  dsimp only
  have hd : 0 < 2 * (a.d + 1) * (b.d + 1) := by positivity
  have hmk := QNorm.mkRed_toR (a.n * ((b.d + 1 : Nat) : Int) + b.n * ((a.d + 1 : Nat) : Int))
    (2 * (a.d + 1) * (b.d + 1)) hd
  unfold QNorm.toR at hmk
  have hlhs : (qrToQ ⟨(QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).n,
      (QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d⟩ : ℝ) =
      (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).n : ℝ) /
       (((QNorm.mkRed (a.n * ↑(b.d + 1) + b.n * ↑(a.d + 1)) (2 * (a.d + 1) * (b.d + 1))).d + 1 : Nat) : ℝ)) := by
    simp only [qrToQ_def]; push_cast; rfl
  rw [hlhs, hmk]
  simp only [qrToQ_def]
  have ha : ((a.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  have hb : ((b.d + 1 : Nat) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

private theorem qrMidRed_bounds {a b : OxI.QR} (hle : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ)) :
    (qrToQ a : ℝ) ≤ (qrToQ (qrMidRed a b) : ℝ) ∧ (qrToQ (qrMidRed a b) : ℝ) ≤ (qrToQ b : ℝ) := by
  rw [qrMidRed_toR]; exact ⟨by linarith, by linarith⟩

private theorem restBoxDom_mono {b1 b2 : CBox6} (hdom : RestBoxDom b1)
    (hle : ∀ i : Fin 6, (qrToQ (b1.lo i) : ℝ) ≤ (qrToQ (b2.lo i) : ℝ)) :
    RestBoxDom b2 :=
  ⟨le_trans hdom.1 (hle 0), fun i => le_trans (hdom.2 i) (hle i)⟩

private theorem boxSplitLeft_lo_ge {cur : CBox6} (dim : Fin 6) (cut : OxI.QR) (i : Fin 6) :
    (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitLeft cur dim cut).lo i) : ℝ) := by
  simp [boxSplitLeft]

private theorem boxSplitRight_lo_ge {cur : CBox6} {dim : Fin 6} {cut : OxI.QR}
    (hc : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ)) (i : Fin 6) :
    (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitRight cur dim cut).lo i) : ℝ) := by
  unfold boxSplitRight; dsimp only
  by_cases h : i = dim
  · subst h; simp only [↓reduceIte]; exact hc
  · simp only [if_neg h]; exact le_rfl

private theorem boxSplitV4_sub {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (hsym : boxV4SymB cur = true) (b1 b2 b4 b5 : Bool) :
    (∀ x, (tBox (boxSplitV4 cur b1 b2 b4 b5)).mem x → (tBox cur).mem x) ∧
    (∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitV4 cur b1 b2 b4 b5).lo i) : ℝ)) := by
  simp only [boxV4SymB, Bool.and_eq_true] at hsym
  have eq_lo : ∀ j ∈ ([1, 2, 4, 5] : List (Fin 6)), (qrToQ (cur.lo j) : ℝ) = (qrToQ (cur.lo 1) : ℝ) := by
    intro j hj
    have h1 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.1 1 (List.mem_finRange 1))).1
    have h2 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.2 1 (List.mem_finRange 1))).1
    have h3 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.2 1 (List.mem_finRange 1))).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
  have eq_hi : ∀ j ∈ ([1, 2, 4, 5] : List (Fin 6)), (qrToQ (cur.hi j) : ℝ) = (qrToQ (cur.hi 1) : ℝ) := by
    intro j hj
    have h1 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.1 1 (List.mem_finRange 1))).2
    have h2 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.1.2 1 (List.mem_finRange 1))).2
    have h3 := qrEqB_toR (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsym.2 1 (List.mem_finRange 1))).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rfl
    · exact h1
    · exact h2
    · exact h3
  have hm := qrMidRed_bounds (boxValidB_le hv 1)
  have hlo : ∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitV4 cur b1 b2 b4 b5).lo i) : ℝ) := by
    intro i; fin_cases i
    · exact le_rfl
    · cases b1 <;> [exact le_rfl; exact hm.1]
    · cases b2 <;> [exact le_rfl; exact by change (qrToQ (cur.lo 2) : ℝ) ≤ (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ); linarith [eq_lo 2 (by simp), hm.1]]
    · exact le_rfl
    · cases b4 <;> [exact le_rfl; exact by change (qrToQ (cur.lo 4) : ℝ) ≤ (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ); linarith [eq_lo 4 (by simp), hm.1]]
    · cases b5 <;> [exact le_rfl; exact by change (qrToQ (cur.lo 5) : ℝ) ≤ (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ); linarith [eq_lo 5 (by simp), hm.1]]
  have hhi : ∀ i, (qrToQ ((boxSplitV4 cur b1 b2 b4 b5).hi i) : ℝ) ≤ (qrToQ (cur.hi i) : ℝ) := by
    intro i; fin_cases i
    · exact le_rfl
    · cases b1 <;> [exact hm.2; exact le_rfl]
    · cases b2 <;> [(change (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ (qrToQ (cur.hi 2) : ℝ); linarith [eq_hi 2 (by simp), hm.2]); exact le_rfl]
    · exact le_rfl
    · cases b4 <;> [(change (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ (qrToQ (cur.hi 4) : ℝ); linarith [eq_hi 4 (by simp), hm.2]); exact le_rfl]
    · cases b5 <;> [(change (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ) ≤ (qrToQ (cur.hi 5) : ℝ); linarith [eq_hi 5 (by simp), hm.2]); exact le_rfl]
  exact ⟨fun x hx i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩, hlo⟩

private theorem boxSplitPair_sub {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    (mode : Z2SplitMode) (hsym : boxPermSymB mode.perm cur = true) (hiA hiB : Bool) :
    (∀ x, (tBox (boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB)).mem x → (tBox cur).mem x) ∧
    (∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).lo i) : ℝ)) := by
  have hperm_pair : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
  have hpair_ne : mode.pair.1 ≠ mode.pair.2 := by cases mode <;> decide
  have hi_eq := List.all_eq_true.mp hsym mode.pair.1 (List.mem_finRange _)
  rw [Bool.and_eq_true, hperm_pair] at hi_eq
  have eq_lo : (qrToQ (cur.lo mode.pair.2) : ℝ) = (qrToQ (cur.lo mode.pair.1) : ℝ) := qrEqB_toR hi_eq.1
  have eq_hi : (qrToQ (cur.hi mode.pair.2) : ℝ) = (qrToQ (cur.hi mode.pair.1) : ℝ) := qrEqB_toR hi_eq.2
  have hm := qrMidRed_bounds (boxValidB_le hv mode.pair.1)
  have hlo : ∀ i, (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).lo i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo]
      cases hiA <;> [exact le_rfl; exact hm.1]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact le_rfl
        · linarith [eq_lo, hm.1]
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  have hhi : ∀ i, (qrToQ ((boxSplitPair cur mode.pair.1 mode.pair.2 hiA hiB).hi i) : ℝ) ≤ (qrToQ (cur.hi i) : ℝ) := by
    intro i; unfold boxSplitPair; dsimp only
    by_cases h1 : i = mode.pair.1
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfHi]
      cases hiA <;> [exact hm.2; exact le_rfl]
    · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : i = mode.pair.2
      · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfHi]
        cases hiB <;> simp only [↓reduceIte, Bool.false_eq_true]
        · linarith [eq_hi, hm.2]
        · exact le_rfl
      · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
  exact ⟨fun x hx i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩, hlo⟩

private theorem checkRestLeaf_sound
    (mkNodes : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) (root cur : CBox6) (leaf : RestTree)
    (Active : (Fin 6 → ℝ) → Prop)
    (hvocab : ∀ tags sqrts nd, nd ∈ mkNodes tags sqrts → nd.op ≤ 7 ∨ nd.op = 11)
    (heval : ∀ tags sqrts, mkNodes tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalOxFunI (mkNodes tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x → Active x → InvPosCond (mkNodes tags sqrts) (ff :: fs) x → ff x = F x))
    (hsub : ∀ x, (tBox cur).mem x → (tBox root).mem x)
    (hchk : checkRestLeaf mkNodes cur leaf = true) :
    ∀ x, (tBox cur).mem x → Active x → 0 < F x := by
  intro x hx hact
  cases leaf with
  | k2t tags sqrts =>
    unfold checkRestLeaf at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalOxRoot at hr; simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨⟨hE⟩, hinv⟩ := pEvalOxRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pSlackOk_pos hv hE hchk x hx
        rw [← hff x (hsub x hx) hact (hinv x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | quad tags sqrts =>
    unfold checkRestLeaf at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalOxRoot at hr; simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨⟨hE⟩, hinv⟩ := pEvalOxRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pCheckQuadCert_pos hv hE hchk x hx
        rw [← hff x (hsub x hx) hact (hinv x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | dualChol tags sqrts lam =>
    unfold checkRestLeaf at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      split at hchk
      · rename_i r hr
        have hne : mkNodes tags sqrts ≠ [] := by
          intro hemp; unfold pEvalOxRoot at hr; simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
        obtain ⟨ff, fs, hfold, hff⟩ := heval tags sqrts hne
        obtain ⟨⟨hE⟩, hinv⟩ := pEvalOxRoot_sound hv (hvocab tags sqrts) hfold hr
        have hpos := pCheckDualChol_pos hv hE lam hchk x hx
        rw [← hff x (hsub x hx) hact (hinv x hx)]; exact hpos
      · cases hchk
    · cases hchk
  | _ => simp [checkRestLeaf] at hchk

private theorem boxPinFace_mem_r {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact ⟨le_rfl, le_rfl⟩)
  · simp only [if_neg h, Function.update_of_ne h]; exact hx i

private theorem boxPinFace_sub_r {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi : Bool) :
    (∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x) ∧
    (∀ i, (qrToQ (b.lo i) : ℝ) ≤ (qrToQ ((boxPinFace b d toHi).lo i) : ℝ)) := by
  have hle := boxValidB_le hv d
  have hlo : ∀ i, (qrToQ (b.lo i) : ℝ) ≤ (qrToQ ((boxPinFace b d toHi).lo i) : ℝ) := by
    intro i; unfold boxPinFace; dsimp only
    by_cases h : i = d
    · subst h; simp only [↓reduceIte]; cases toHi <;> [exact le_rfl; exact hle]
    · simp only [if_neg h]; exact le_rfl
  refine ⟨fun x hx i => ?_, hlo⟩
  have hxi := hx i; dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h; cases toHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxi
    · exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [if_neg h] at hxi; exact hxi

/-- Target disjunction certified by `checkRestTree`:
either some `F ∈ Fs` is positive, or some allowed corner guard holds, or some allowed order guard holds. -/
def RestTreeGoal (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (x : Fin 6 → ℝ) : Prop :=
  (∃ F ∈ Fs, 0 < F x) ∨ (∃ cg ∈ cgs, cornerGuardProp cg x) ∨ (∃ p ∈ ords, x p.1 < x p.2)

/-- Active condition: none of the corner or order guards hold at `x`. -/
def RestTreeActive (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (x : Fin 6 → ℝ) : Prop :=
  (∀ cg ∈ cgs, ¬ cornerGuardProp cg x) ∧ (∀ p ∈ ords, ¬ (x p.1 < x p.2))

/-- Returns `true` iff `t` contains neither `monoPin` nor `concaveSplit` nodes. -/
def restTreeNoMonoConcave : RestTree → Bool
  | .monoPin _ _ _ _ _ => false
  | .concaveSplit _ _ _ _ _ => false
  | .bisect _ _ l r => restTreeNoMonoConcave l && restTreeNoMonoConcave r
  | .v4Split t0 t1 t2 t3 t4 t5 t6 =>
      restTreeNoMonoConcave t0 && restTreeNoMonoConcave t1 && restTreeNoMonoConcave t2 &&
      restTreeNoMonoConcave t3 && restTreeNoMonoConcave t4 && restTreeNoMonoConcave t5 &&
      restTreeNoMonoConcave t6
  | .z2Split _ a b c => restTreeNoMonoConcave a && restTreeNoMonoConcave b && restTreeNoMonoConcave c
  | _ => true

/-- Generalized `RestTree` Soundness Theorem (allowing an arbitrary `SymInvariantOn` target
`Goal` implied by `RestTreeGoal`, with optional `allowMC = false` when `restTreeNoMonoConcave tree = true`). -/
theorem checkRestTree_sound_goal_ex
    (allowMC : Bool)
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : mkDags.length = Fs.length)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal Fs cgs ords x → Goal x)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hmono : allowMC = true → ∀ F x y, Fs = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x))) :
    ∀ (tree : RestTree), (allowMC = true ∨ restTreeNoMonoConcave tree = true) →
      ∀ (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTree mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        Goal x := by
  have hlookup : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)),
      mkDags[idx]? = some mk → ∃ F, Fs[idx]? = some F ∧ F ∈ Fs := by
    intro idx mk hmk
    have hlt : idx < mkDags.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmk; cases hmk
    have hltF : idx < Fs.length := by omega
    refine ⟨Fs[idx], List.getElem?_eq_getElem hltF, List.getElem_mem hltF⟩
  have hact_or : ∀ x, RestTreeActive cgs ords x ∨ RestTreeGoal Fs cgs ords x := by
    intro x
    by_cases hcg : ∃ cg ∈ cgs, cornerGuardProp cg x
    · exact Or.inr (Or.inr (Or.inl hcg))
    · by_cases hord : ∃ p ∈ ords, x p.1 < x p.2
      · exact Or.inr (Or.inr (Or.inr hord))
      · left; exact ⟨fun cg hc h => hcg ⟨cg, hc, h⟩, fun p hp h => hord ⟨p, hp, h⟩⟩
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTree at hchk
      cases hmk : mkDags[0]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
        obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeaf_sound mk F root cur _ (RestTreeActive cgs ords) hvoc hev hsub hchk x hx hact⟩
    · exact hgoal
  | quad tags sqrts =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTree at hchk
      cases hmk : mkDags[0]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
        obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeaf_sound mk F root cur _ (RestTreeActive cgs ords) hvoc hev hsub hchk x hx hact⟩
    · exact hgoal
  | dualChol tags sqrts lam =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTree at hchk
      cases hmk : mkDags[0]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup 0 mk hmk
        obtain ⟨hvoc, hev⟩ := hspec 0 mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeaf_sound mk F root cur _ (RestTreeActive cgs ords) hvoc hev hsub hchk x hx hact⟩
    · exact hgoal
  | disj dagIdx leaf _ =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    rcases hact_or x with hact | hgoal
    · unfold checkRestTree at hchk
      cases hmk : mkDags[dagIdx]? with
      | none => rw [hmk] at hchk; cases hchk
      | some mk =>
        rw [hmk] at hchk
        obtain ⟨F, hF, hFmem⟩ := hlookup dagIdx mk hmk
        obtain ⟨hvoc, hev⟩ := hspec dagIdx mk F hmk hF
        exact Or.inl ⟨F, hFmem, checkRestLeaf_sound mk F root cur leaf (RestTreeActive cgs ords) hvoc hev hsub hchk x hx hact⟩
    · exact hgoal
  | corner cg =>
    intro _ cur hsub hbdom hchk x hx hdom
    refine hGoal x (hsub x hx) ?_
    unfold checkRestTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hmem, _⟩, hcg_ok⟩ := hchk
    obtain ⟨cg', hcg'_mem, hcg'_eq⟩ := List.any_eq_true.mp hmem
    have hcg_eq : cg' = cg := by simpa using hcg'_eq
    subst hcg_eq
    have hcgs_ne : cgs ≠ [] := by intro h; rw [h] at hcg'_mem; cases hcg'_mem
    exact Or.inr (Or.inl ⟨cg', hcg'_mem, checkCornerGuardB_sound cg' cur x (hdom hcgs_ne) (hbdom hcgs_ne) hx hcg_ok⟩)
  | ord a b =>
    intro _ cur hsub _ hchk x hx _
    refine hGoal x (hsub x hx) ?_
    unfold checkRestTree at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hord_ok⟩ := hchk
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hlt := checkOrdGuardB_sound a b cur x hx hord_ok
    rw [← ha, ← hb] at hlt
    exact Or.inr (Or.inr ⟨p, hp_mem, hlt⟩)
  | bisect dim cut l r ihl ihr =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hmcL : allowMC = true ∨ restTreeNoMonoConcave l = true :=
      hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1)
    have hmcR : allowMC = true ∨ restTreeNoMonoConcave r = true :=
      hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.2)
    unfold checkRestTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo_c, hc_hi⟩, hchkL⟩, hchkR⟩ := hchk
    have hlo_cR : (qrToQ (cur.lo dim) : ℝ) ≤ (qrToQ cut : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hlo_c
    have hc_hiR : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi dim) : ℝ) := by
      exact_mod_cast (qrVal_le _ _).mp hc_hi
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitLeft, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨hyi.1, le_trans hyi.2 hc_hiR⟩
        · simp only [if_neg h] at hyi; exact hyi
      have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := by
        intro i; unfold boxSplitLeft tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [if_neg h]; exact hx i
      exact ihl hmcL (boxSplitLeft cur dim cut) hsubL (fun hne => restBoxDom_mono (hbdom hne) (boxSplitLeft_lo_ge dim cut)) hchkL x hxL hdom
    · have hge : (qrToQ cut : ℝ) ≤ x dim := le_of_lt (lt_of_not_ge hle)
      have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := by
        intro y hy; apply hsub; intro i; have hyi := hy i
        dsimp only [boxSplitRight, tBox] at hyi; dsimp only [tBox]
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte] at hyi; exact ⟨le_trans hlo_cR hyi.1, hyi.2⟩
        · simp only [if_neg h] at hyi; exact hyi
      have hxR : (tBox (boxSplitRight cur dim cut)).mem x := by
        intro i; unfold boxSplitRight tBox; by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
        · simp only [if_neg h]; exact hx i
      exact ihr hmcR (boxSplitRight cur dim cut) hsubR (fun hne => restBoxDom_mono (hbdom hne) (boxSplitRight_lo_ge hlo_cR)) hchkR x hxR hdom
  | v4Split t0 t1 t2 t3 t4 t5 t6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hmc0 : allowMC = true ∨ restTreeNoMonoConcave t0 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1)
    have hmc1 : allowMC = true ∨ restTreeNoMonoConcave t1 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2)
    have hmc2 : allowMC = true ∨ restTreeNoMonoConcave t2 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.1.2)
    have hmc3 : allowMC = true ∨ restTreeNoMonoConcave t3 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.1.2)
    have hmc4 : allowMC = true ∨ restTreeNoMonoConcave t4 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1.2)
    have hmc5 : allowMC = true ∨ restTreeNoMonoConcave t5 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.2)
    have hmc6 : allowMC = true ∨ restTreeNoMonoConcave t6 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.2)
    unfold checkRestTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsym_eq, hv⟩, hvsym⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩ := hchk
    have hsg : symGrp = .v4 := by simpa using hsym_eq
    subst hsg
    rcases hsymInv with ⟨hp1, hp2, hp3⟩
    rcases hdomInv with ⟨hd1, hd2, hd3⟩
    have hvsym' := hvsym; simp only [boxV4SymB, Bool.and_eq_true] at hvsym'
    set mR : ℝ := (qrToQ (qrMidRed (cur.lo 1) (cur.hi 1)) : ℝ)
    -- Helper to discharge any of the 7 canonical sub-boxes for a point `y ∈ cur`
    have runSub : ∀ (b1 b2 b4 b5 : Bool) (t : RestTree)
        (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur') →
          checkRestTree mkDags cgs ords .v4 cur' t = true → ∀ z, (tBox cur').mem z → (cgs ≠ [] → RestCornerDom z) →
          Goal z)
        (hc : checkRestTree mkDags cgs ords .v4 (boxSplitV4 cur b1 b2 b4 b5) t = true)
        (y : Fin 6 → ℝ) (hy_cur : (tBox cur).mem y) (hy_dom : cgs ≠ [] → RestCornerDom y)
        (hy1 : if b1 then mR ≤ y 1 else y 1 ≤ mR)
        (hy2 : if b2 then mR ≤ y 2 else y 2 ≤ mR)
        (hy4 : if b4 then mR ≤ y 4 else y 4 ≤ mR)
        (hy5 : if b5 then mR ≤ y 5 else y 5 ≤ mR),
        Goal y := by
      intro b1 b2 b4 b5 t ih hc y hy_cur hy_dom hy1 hy2 hy4 hy5
      obtain ⟨hsub', hlo'⟩ := boxSplitV4_sub hv hvsym b1 b2 b4 b5
      have hy_sub : (tBox (boxSplitV4 cur b1 b2 b4 b5)).mem y := by
        intro i; fin_cases i
        · exact hy_cur 0
        · cases b1 <;> [exact ⟨(hy_cur 1).1, hy1⟩; exact ⟨hy1, (hy_cur 1).2⟩]
        · cases b2 <;> [exact ⟨(hy_cur 2).1, hy2⟩; exact ⟨hy2, (hy_cur 2).2⟩]
        · exact hy_cur 3
        · cases b4 <;> [exact ⟨(hy_cur 4).1, hy4⟩; exact ⟨hy4, (hy_cur 4).2⟩]
        · cases b5 <;> [exact ⟨(hy_cur 5).1, hy5⟩; exact ⟨hy5, (hy_cur 5).2⟩]
      exact ih (boxSplitV4 cur b1 b2 b4 b5) (fun z hz => hsub z (hsub' z hz))
        (fun hne => restBoxDom_mono (hbdom hne) hlo') hc y hy_sub hy_dom
    have hcur1 : (tBox cur).mem (permAct cOxIdx1 x) := boxPermSymB_mem hvsym'.1.1 hx
    have hcur2 : (tBox cur).mem (permAct cOxIdx2 x) := boxPermSymB_mem hvsym'.1.2 hx
    have hcur3 : (tBox cur).mem (permAct cOxIdx3 x) := boxPermSymB_mem hvsym'.2 hx
    have hdom1 : cgs ≠ [] → RestCornerDom (permAct cOxIdx1 x) := fun hne => by
      have hinv1 : permAct cOxIdx1 (permAct cOxIdx1 x) = x := by funext i; fin_cases i <;> rfl
      exact hd1 (permAct cOxIdx1 x) (by rw [hinv1]; exact hdom hne)
    have hdom2 : cgs ≠ [] → RestCornerDom (permAct cOxIdx2 x) := fun hne => by
      have hinv2 : permAct cOxIdx2 (permAct cOxIdx2 x) = x := by funext i; fin_cases i <;> rfl
      exact hd2 (permAct cOxIdx2 x) (by rw [hinv2]; exact hdom hne)
    have hdom3 : cgs ≠ [] → RestCornerDom (permAct cOxIdx3 x) := fun hne => by
      have hinv3 : permAct cOxIdx3 (permAct cOxIdx3 x) = x := by funext i; fin_cases i <;> rfl
      exact hd3 (permAct cOxIdx3 x) (by rw [hinv3]; exact hdom hne)
    -- 16 cases on `(x 1 ≤ mR, x 2 ≤ mR, x 4 ≤ mR, x 5 ≤ mR)` -> 7 canonical orbits!
    by_cases h1 : x 1 ≤ mR <;> by_cases h2 : x 2 ≤ mR <;> by_cases h4 : x 4 ≤ mR <;> by_cases h5 : x 5 ≤ mR
    · -- 0000 -> 0000 (id)
      exact runSub false false false false t0 (ih0 hmc0) hc0 x hx hdom h1 h2 h4 h5
    · -- 0001 -> 0001 (id)
      exact runSub false false false true t1 (ih1 hmc1) hc1 x hx hdom h1 h2 h4 (le_of_not_ge h5)
    · -- 0010 -> 0001 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false false false true t1 (ih1 hmc1) hc1 (permAct cOxIdx1 x) hcur1 hdom1 h2 h1 h5 (le_of_not_ge h4))
    · -- 0011 -> 0011 (id)
      exact runSub false false true true t2 (ih2 hmc2) hc2 x hx hdom h1 h2 (le_of_not_ge h4) (le_of_not_ge h5)
    · -- 0100 -> 0001 (p2: 1<->4, 2<->5)
      exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false false false true t1 (ih1 hmc1) hc1 (permAct cOxIdx2 x) hcur2 hdom2 h4 h5 h1 (le_of_not_ge h2))
    · -- 0101 -> 0101 (id)
      exact runSub false true false true t3 (ih3 hmc3) hc3 x hx hdom h1 (le_of_not_ge h2) h4 (le_of_not_ge h5)
    · -- 0110 -> 0110 (id)
      exact runSub false true true false t4 (ih4 hmc4) hc4 x hx hdom h1 (le_of_not_ge h2) (le_of_not_ge h4) h5
    · -- 0111 -> 0111 (id)
      exact runSub false true true true t5 (ih5 hmc5) hc5 x hx hdom h1 (le_of_not_ge h2) (le_of_not_ge h4) (le_of_not_ge h5)
    · -- 1000 -> 0001 (p3: 1<->5, 2<->4)
      exact hp3 x (hsub x hx) (hsub _ hcur3) (runSub false false false true t1 (ih1 hmc1) hc1 (permAct cOxIdx3 x) hcur3 hdom3 h5 h4 h2 (le_of_not_ge h1))
    · -- 1001 -> 0110 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true true false t4 (ih4 hmc4) hc4 (permAct cOxIdx1 x) hcur1 hdom1 h2 (le_of_not_ge h1) (le_of_not_ge h5) h4)
    · -- 1010 -> 0101 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true false true t3 (ih3 hmc3) hc3 (permAct cOxIdx1 x) hcur1 hdom1 h2 (le_of_not_ge h1) h5 (le_of_not_ge h4))
    · -- 1011 -> 0111 (p1: 1<->2, 4<->5)
      exact hp1 x (hsub x hx) (hsub _ hcur1) (runSub false true true true t5 (ih5 hmc5) hc5 (permAct cOxIdx1 x) hcur1 hdom1 h2 (le_of_not_ge h1) (le_of_not_ge h5) (le_of_not_ge h4))
    · -- 1100 -> 0011 (p2: 1<->4, 2<->5)
      exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false false true true t2 (ih2 hmc2) hc2 (permAct cOxIdx2 x) hcur2 hdom2 h4 h5 (le_of_not_ge h1) (le_of_not_ge h2))
    · -- 1101 -> 0111 (p2: 1<->4, 2<->5)
      exact hp2 x (hsub x hx) (hsub _ hcur2) (runSub false true true true t5 (ih5 hmc5) hc5 (permAct cOxIdx2 x) hcur2 hdom2 h4 (le_of_not_ge h5) (le_of_not_ge h1) (le_of_not_ge h2))
    · -- 1110 -> 0111 (p3: 1<->5, 2<->4)
      exact hp3 x (hsub x hx) (hsub _ hcur3) (runSub false true true true t5 (ih5 hmc5) hc5 (permAct cOxIdx3 x) hcur3 hdom3 h5 (le_of_not_ge h4) (le_of_not_ge h2) (le_of_not_ge h1))
    · -- 1111 -> 1111 (id)
      exact runSub true true true true t6 (ih6 hmc6) hc6 x hx hdom (le_of_not_ge h1) (le_of_not_ge h2) (le_of_not_ge h4) (le_of_not_ge h5)
  | z2Split mode t00 t01 t11 ih00 ih01 ih11 =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hmc00 : allowMC = true ∨ restTreeNoMonoConcave t00 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.1)
    have hmc01 : allowMC = true ∨ restTreeNoMonoConcave t01 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.1.2)
    have hmc11 : allowMC = true ∨ restTreeNoMonoConcave t11 = true := hmc.imp id (fun h => by simp only [restTreeNoMonoConcave, Bool.and_eq_true] at h; exact h.2)
    unfold checkRestTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨hallow, hv⟩, hpsym⟩, hc00⟩, hc01⟩, hc11⟩ := hchk
    have hp_goal : ∀ y, (tBox root).mem y → (tBox root).mem (permAct mode.perm y) →
        Goal (permAct mode.perm y) → Goal y := by
      cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
        simp [SymInvariantOn, Z2SplitMode.perm] at hsymInv ⊢
      all_goals first | exact hsymInv | exact hsymInv.1 | exact hsymInv.2.1 | exact hsymInv.2.2
    have hp_dom : ∀ y, RestCornerDom (permAct mode.perm y) → RestCornerDom y := by
      cases symGrp <;> cases mode <;> simp [Z2SplitMode.allowedIn] at hallow <;>
        simp [SymInvariant, Z2SplitMode.perm] at hdomInv ⊢
      all_goals first | exact hdomInv | exact hdomInv.1 | exact hdomInv.2.1 | exact hdomInv.2.2
    have hperm_invol : ∀ y, permAct mode.perm (permAct mode.perm y) = y := by
      intro y; funext i; cases mode <;> (fin_cases i <;> rfl)
    have hperm_a : mode.perm mode.pair.1 = mode.pair.2 := by cases mode <;> rfl
    have hperm_b : mode.perm mode.pair.2 = mode.pair.1 := by cases mode <;> rfl
    have hne_ab : mode.pair.1 ≠ mode.pair.2 := by cases mode <;> decide
    set ia := mode.pair.1; set ib := mode.pair.2
    set mR : ℝ := (qrToQ (qrMidRed (cur.lo ia) (cur.hi ia)) : ℝ)
    have runPair : ∀ (hiA hiB : Bool) (t : RestTree)
        (ih : ∀ cur', (∀ z, (tBox cur').mem z → (tBox root).mem z) → (cgs ≠ [] → RestBoxDom cur') →
          checkRestTree mkDags cgs ords symGrp cur' t = true → ∀ z, (tBox cur').mem z → (cgs ≠ [] → RestCornerDom z) →
          Goal z)
        (hc : checkRestTree mkDags cgs ords symGrp (boxSplitPair cur ia ib hiA hiB) t = true)
        (y : Fin 6 → ℝ) (hy_cur : (tBox cur).mem y) (hy_dom : cgs ≠ [] → RestCornerDom y)
        (hya : if hiA then mR ≤ y ia else y ia ≤ mR)
        (hyb : if hiB then mR ≤ y ib else y ib ≤ mR),
        Goal y := by
      intro hiA hiB t ih hc y hy_cur hy_dom hya hyb
      obtain ⟨hsub', hlo'⟩ := boxSplitPair_sub hv mode hpsym hiA hiB
      have hy_sub : (tBox (boxSplitPair cur ia ib hiA hiB)).mem y := by
        intro i; unfold boxSplitPair tBox; dsimp only
        by_cases h1 : i = ia
        · subst h1; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
          cases hiA <;> [exact ⟨(hy_cur ia).1, hya⟩; exact ⟨hya, (hy_cur ia).2⟩]
        · simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : i = ib
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte, halfLo, halfHi]
            cases hiB <;> [exact ⟨(hy_cur ib).1, hyb⟩; exact ⟨hyb, (hy_cur ib).2⟩]
          · simp only [beq_eq_false_iff_ne.mpr h2, Bool.false_eq_true, ↓reduceIte]; exact hy_cur i
      exact ih (boxSplitPair cur ia ib hiA hiB) (fun z hz => hsub z (hsub' z hz))
        (fun hne => restBoxDom_mono (hbdom hne) hlo') hc y hy_sub hy_dom
    by_cases ha : x ia ≤ mR <;> by_cases hb : x ib ≤ mR
    · exact runPair false false t00 (ih00 hmc00) hc00 x hx hdom ha hb
    · exact runPair false true t01 (ih01 hmc01) hc01 x hx hdom ha (le_of_not_ge hb)
    · have hcur_p : (tBox cur).mem (permAct mode.perm x) := boxPermSymB_mem hpsym hx
      have hdom_p : cgs ≠ [] → RestCornerDom (permAct mode.perm x) := fun hne =>
        hp_dom (permAct mode.perm x) (by rw [hperm_invol]; exact hdom hne)
      have hpa : permAct mode.perm x ia = x ib := by unfold permAct; rw [hperm_a]
      have hpb : permAct mode.perm x ib = x ia := by unfold permAct; rw [hperm_b]
      exact hp_goal x (hsub x hx) (hsub _ hcur_p) (runPair false true t01 (ih01 hmc01) hc01 (permAct mode.perm x) hcur_p hdom_p
        (by rw [hpa]; exact hb) (by rw [hpb]; exact le_of_not_ge ha))
    · exact runPair true true t11 (ih11 hmc11) hc11 x hx hdom (le_of_not_ge ha) (le_of_not_ge hb)
  | monoPin dim toHi tags sqrts child ih =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hall : allowMC = true := hmc.resolve_right (by simp [restTreeNoMonoConcave])
    unfold checkRestTree at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        cases cgs with
        | cons _ _ => cases hchk
        | nil =>
          cases ords with
          | cons _ _ => cases hchk
          | nil =>
            dsimp only at hchk
            split at hchk
            · rename_i hmstep
              cases Fs with
              | nil => simp at hlen
              | cons F restF =>
                cases restF with
                | cons _ _ => simp at hlen
                | nil =>
                  obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
                  unfold checkRestMonoStep at hmstep
                  split at hmstep
                  · rename_i hv
                    cases hr : pEvalOxRoot (wpOfBox cur) (mkLpCert cur (mk tags sqrts)) with
                    | none => simp [hr] at hmstep
                    | some r =>
                      simp only [hr] at hmstep
                      have hne : mk tags sqrts ≠ [] := by
                        intro hemp; unfold pEvalOxRoot at hr; simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
                      obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                      obtain ⟨⟨hE⟩, hinv⟩ := pEvalOxRoot_sound hv (hvoc tags sqrts) hfold hr
                      have hle := pCheckMonoDir_sound hv hE dim toHi hmstep x hx
                      set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
                      have hx' : (tBox (boxPinFace cur dim toHi)).mem x' := boxPinFace_mem_r hx dim toHi
                      obtain ⟨hsubP, hloP⟩ := boxPinFace_sub_r hv dim toHi
                      have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
                        fun y hy => hsub y (hsubP y hy)
                      have hgoal' := ih (Or.inl hall) (boxPinFace cur dim toHi) hsub' (fun hne => absurd rfl hne) hchk x' hx' (fun hne => absurd rfl hne)
                      have hact0 : ∀ z, RestTreeActive [] [] z := fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
                      have h1 := hff x' (hsub' x' hx') (hact0 x') (hinv x' (hsubP x' hx'))
                      have h2 := hff x (hsub x hx) (hact0 x) (hinv x hx)
                      exact hmono hall F x x' rfl rfl rfl (hsub x hx) (hsub' x' hx') (by linarith) hgoal'
                  · cases hmstep
            · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    intro hmc cur hsub hbdom hchk x hx hdom
    have hall : allowMC = true := hmc.resolve_right (by simp [restTreeNoMonoConcave])
    unfold checkRestTree at hchk
    cases mkDags with
    | nil => cases hchk
    | cons mk rest =>
      cases rest with
      | cons _ _ => cases hchk
      | nil =>
        cases cgs with
        | cons _ _ => cases hchk
        | nil =>
          cases ords with
          | cons _ _ => cases hchk
          | nil =>
            dsimp only at hchk
            split at hchk
            · rename_i hcstep
              rw [Bool.and_eq_true] at hchk
              obtain ⟨hchkLo, hchkHi⟩ := hchk
              cases Fs with
              | nil => simp at hlen
              | cons F restF =>
                cases restF with
                | cons _ _ => simp at hlen
                | nil =>
                  obtain ⟨hvoc, hev⟩ := hspec 0 mk F rfl rfl
                  unfold checkRestConcaveStep at hcstep
                  split at hcstep
                  · rename_i hv
                    cases hr : pEvalOxRoot (wpOfBox cur) (mkLpCert cur (mk tags sqrts)) with
                    | none => simp [hr] at hcstep
                    | some r =>
                      simp only [hr] at hcstep
                      have hne : mk tags sqrts ≠ [] := by
                        intro hemp; unfold pEvalOxRoot at hr; simp [mkLpCert, hemp, OxCompact.SymK2.pFuseNodesSymK2S] at hr
                      obtain ⟨ff, fs, hfold, hff⟩ := hev tags sqrts hne
                      obtain ⟨⟨hE⟩, hinv⟩ := pEvalOxRoot_sound hv (hvoc tags sqrts) hfold hr
                      have hmin := pCheckConcave_sound hv hE dim hcstep x hx
                      set xLo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
                      set xHi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
                      have hxLo : (tBox (boxPinFace cur dim false)).mem xLo := boxPinFace_mem_r hx dim false
                      have hxHi : (tBox (boxPinFace cur dim true)).mem xHi := boxPinFace_mem_r hx dim true
                      obtain ⟨hsubLoP, _⟩ := boxPinFace_sub_r hv dim false
                      obtain ⟨hsubHiP, _⟩ := boxPinFace_sub_r hv dim true
                      have hgLo := ihLo (Or.inl hall) (boxPinFace cur dim false) (fun y hy => hsub y (hsubLoP y hy))
                        (fun hne => absurd rfl hne) hchkLo xLo hxLo (fun hne => absurd rfl hne)
                      have hgHi := ihHi (Or.inl hall) (boxPinFace cur dim true) (fun y hy => hsub y (hsubHiP y hy))
                        (fun hne => absurd rfl hne) hchkHi xHi hxHi (fun hne => absurd rfl hne)
                      have hact0 : ∀ z, RestTreeActive [] [] z := fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
                      have h1 := hff xLo (hsub xLo (hsubLoP xLo hxLo)) (hact0 xLo) (hinv xLo (hsubLoP xLo hxLo))
                      have h2 := hff xHi (hsub xHi (hsubHiP xHi hxHi)) (hact0 xHi) (hinv xHi (hsubHiP xHi hxHi))
                      have h3 := hff x (hsub x hx) (hact0 x) (hinv x hx)
                      rcases le_total (ff xLo) (ff xHi) with hle | hle
                      · exact hmono hall F x xLo rfl rfl rfl (hsub x hx) (hsub xLo (hsubLoP xLo hxLo))
                          (by rw [← h1, ← h3]; exact le_trans (by rwa [min_eq_left hle] at hmin) le_rfl) hgLo
                      · exact hmono hall F x xHi rfl rfl rfl (hsub x hx) (hsub xHi (hsubHiP xHi hxHi))
                          (by rw [← h2, ← h3]; exact le_trans (by rwa [min_eq_right hle] at hmin) le_rfl) hgHi
                  · cases hcstep
            · cases hchk

/-- Backward-compatible `checkRestTree_sound_goal` wrapper (`allowMC = true`). -/
theorem checkRestTree_sound_goal
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : mkDags.length = Fs.length)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal Fs cgs ords x → Goal x)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hmono : ∀ F x y, Fs = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x))) :
    ∀ (tree : RestTree) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTree mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        Goal x :=
  fun tree => checkRestTree_sound_goal_ex true mkDags Fs cgs ords symGrp root Goal hlen
    hGoal hsymInv hdomInv (fun _ => hmono) hspec tree (Or.inl rfl)

/-- No-`monoPin`/no-`concaveSplit` variant of `checkRestTree_sound_goal` (no `hmono` required!). -/
theorem checkRestTree_sound_goal_noMC
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (Goal : (Fin 6 → ℝ) → Prop)
    (hlen : mkDags.length = Fs.length)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal Fs cgs ords x → Goal x)
    (hsymInv : SymInvariantOn symGrp (tBox root).mem Goal)
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x)))
    (tree : RestTree) (hnoMC : restTreeNoMonoConcave tree = true) (cur : CBox6) :
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTree mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        Goal x :=
  checkRestTree_sound_goal_ex false mkDags Fs cgs ords symGrp root Goal hlen
    hGoal hsymInv hdomInv (fun h => by cases h) hspec tree (Or.inr hnoMC) cur

/-- **Master `RestTree` Soundness Theorem** (all 11 constructors, arbitrary `V4`/`Z2` symmetries,
corner guards, order guards, `k2t`/`quad`/`dualChol`/`disj`/`monoPin`/`concaveSplit`!). -/
theorem checkRestTree_sound
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6))
    (symGrp : SymGroupKind)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hsymInv : SymInvariant symGrp (RestTreeGoal Fs cgs ords))
    (hdomInv : SymInvariant symGrp RestCornerDom)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x))) :
    ∀ (tree : RestTree) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      (cgs ≠ [] → RestBoxDom cur) →
      checkRestTree mkDags cgs ords symGrp cur tree = true →
      ∀ x, (tBox cur).mem x → (cgs ≠ [] → RestCornerDom x) →
        RestTreeGoal Fs cgs ords x := by
  refine checkRestTree_sound_goal mkDags Fs cgs ords symGrp root (RestTreeGoal Fs cgs ords)
    hlen (fun _ _ h => h) hsymInv.toOn hdomInv ?_ hspec
  intro F x y hFs hcgs hords _ _ hle hy
  subst hFs; subst hcgs; subst hords
  rcases hy with ⟨F', hF', hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
  · simp only [List.mem_singleton] at hF'; subst hF'
    exact Or.inl ⟨F', List.mem_singleton.mpr rfl, lt_of_lt_of_le hpos hle⟩
  · cases hcg
  · cases hp

/-! ## 3. Shared DAG Block Fold Helpers (`restDx4Block`, `restDihFromDx4Block`, `restUpsBlock`, `restPreludeNodes`) -/

/-- `Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D` for `0 < y`, `0 ≤ D`. -/
theorem sqrt_4_mul_sq_mul {y D : ℝ} (hy : 0 < y) (_hD : 0 ≤ D) :
    Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D := by
  rw [show 4 * (y * y) * D = (2 * y) ^ 2 * D by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by linarith)]

/-- `shift_lo` identity: `pi/4 + atan((t + 1)/(1 - t)) = pi/2 + atan(t)` for `t < 1`. -/
theorem arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have harg : (t + 1) * (1 - t)⁻¹ = (t + 1) / (1 - t * 1) := by
    rw [div_eq_mul_inv]; congr 1; ring
  rw [harg, ← h]; ring

theorem get_head_ox (f : (Fin 6 → ℝ) → ℝ) (q acc : List ((Fin 6 → ℝ) → ℝ))
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  rw [List.cons_append, show acc.length + q.length = (q ++ acc).length by simp [Nat.add_comm],
      idxGetG_cons_top]

theorem get_in_m_ox (p q acc : List ((Fin 6 → ℝ) → ℝ)) (f : (Fin 6 → ℝ) → ℝ)
    {m : List ((Fin 6 → ℝ) → ℝ)} (hm : m = p ++ f :: q := by rfl) :
    idxGetG (m ++ acc) (acc.length + q.length) = some f := by
  subst hm
  induction p with
  | nil => simp only [List.nil_append]; exact get_head_ox f q acc
  | cons a ps ih =>
    simp only [List.cons_append]
    rw [idxGetG_cons_old _ _ _ (by simp [List.length_append]; omega)]
    exact ih

theorem fold_restDx4Block (acc : List ((Fin 6 → ℝ) → ℝ))
    {x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx : Nat}
    {f1 f2 f3 f4 f5 f6 fS : (Fin 6 → ℝ) → ℝ}
    (h1 : idxGetG acc x1 = some f1) (h2 : idxGetG acc x2 = some f2)
    (h3 : idxGetG acc x3 = some f3) (h4 : idxGetG acc x4 = some f4)
    (h5 : idxGetG acc x5 = some f5) (h6 : idxGetG acc x6 = some f6)
    (hS : idxGetG acc sIdx = some fS)
    (hc2 : idxGetG acc c2Idx = some (fun _ => (2 : ℝ)))
    (hc3 : idxGetG acc c3Idx = some (fun _ => (3 : ℝ)))
    (hl1 : x1 < acc.length) (hl2 : x2 < acc.length) (_hl3 : x3 < acc.length)
    (hl4 : x4 < acc.length) (_hl5 : x5 < acc.length) (hl6 : x6 < acc.length)
    (hlS : sIdx < acc.length) (hlc2 : c2Idx < acc.length) (hlc3 : c3Idx < acc.length) :
    ∃ (fdx : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (restDx4Block x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx acc.length) acc =
        some (fdx :: more ++ acc) ∧
      (fdx :: more).length = 9 ∧
      (∀ x, fS x = f1 x + f2 x + f3 x + f4 x + f5 x + f6 x →
        fdx x = deltaX4 (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x)) := by
  set base := acc.length
  obtain ⟨n0, h0⟩ := opaque_fn (fun x => f5 x - f3 x)
  obtain ⟨n1, h1'⟩ := opaque_fn (fun x => f2 x - f6 x)
  obtain ⟨n2, h2'⟩ := opaque_fn (fun x => n0 x * n1 x)
  obtain ⟨n3, h3'⟩ := opaque_fn (fun x => f1 x * (2 : ℝ))
  obtain ⟨n4, h4'⟩ := opaque_fn (fun x => fS x - n3 x)
  obtain ⟨n5, h5'⟩ := opaque_fn (fun x => f4 x * (3 : ℝ))
  obtain ⟨n6, h6'⟩ := opaque_fn (fun x => n4 x - n5 x)
  obtain ⟨n7, h7'⟩ := opaque_fn (fun x => f1 x * n6 x)
  obtain ⟨n8, h8'⟩ := opaque_fn (fun x => n2 x + n7 x)
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  have s0 : evalOxFunI acc (mk2 3 x5 x3) = some n0 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [h5, h3, h0]
  have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 x2 x6) = some n1 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ x2 hl2, h2, go _ x6 hl6, h6, h1']
  have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_ox n1 [n0] acc,
        show base = acc.length + [].length from by simp [base], get_in_m_ox [n1] [] acc n0, h2']
  have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 4 x1 c2Idx) = some n3 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ x1 hl1, h1, go _ c2Idx hlc2, hc2, h3']
  have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 3 sIdx (base + 3)) = some n4 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [go _ sIdx hlS, hS, show base + 3 = acc.length + [n2, n1, n0].length from by simp [base],
        get_head_ox n3 _ acc, h4']
  have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 4 x4 c3Idx) = some n5 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ x4 hl4, h4, go _ c3Idx hlc3, hc3, h5']
  have s6 : evalOxFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 4) (base + 5)) = some n6 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base],
        get_in_m_ox [n5] [n3, n2, n1, n0] acc n4,
        show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base],
        get_head_ox n5 _ acc, h6']
  have s7 : evalOxFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 x1 (base + 6)) = some n7 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [go _ x1 hl1, h1, show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp [base],
        get_head_ox n6 _ acc, h7']
  have s8 : evalOxFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) = some n8 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base],
        get_in_m_ox [n7, n6, n5, n4, n3] [n1, n0] acc n2,
        show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
        get_head_ox n7 _ acc, h8']
  refine ⟨n8, [n7, n6, n5, n4, n3, n2, n1, n0],
    fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 rfl)))))))), rfl, ?_⟩
  intro x hSx
  simp only [h8', h7', h6', h5', h4', h3', h2', h1', h0, hSx]
  unfold deltaX4; ring

/-- Generic fold soundness of `restDihFromDx4Block` for ALL 3 Möbius modes `sm = 0, 1, 2`,
discharging `t < 1` (`sm = 1`) and `-1 < t` (`sm = 2`) UNCONDITIONALLY from `InvPosCond`! -/
theorem fold_restDihFromDx4Block (acc : List ((Fin 6 → ℝ) → ℝ))
    {yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm : Nat}
    {fY fDx f2SD : (Fin 6 → ℝ) → ℝ}
    (hY : idxGetG acc yEdge = some fY) (hDx : idxGetG acc dx4Idx = some fDx)
    (h2SD : idxGetG acc twoSD = some f2SD)
    (hc0 : idxGetG acc c0 = some (fun _ => (0 : ℝ)))
    (hc1 : idxGetG acc c1 = some (fun _ => (1 : ℝ)))
    (hPi2 : idxGetG acc pPi2 = some (fun _ => Real.pi / 2))
    (hPi4 : idxGetG acc pPi4 = some (fun _ => Real.pi / 4))
    (hlY : yEdge < acc.length) (_hlDx : dx4Idx < acc.length) (hl2SD : twoSD < acc.length)
    (_hlc0 : c0 < acc.length) (hlc1 : c1 < acc.length)
    (hlPi2 : pPi2 < acc.length) (hlPi4 : pPi4 < acc.length) :
    ∃ (fdih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm acc.length) acc =
        some (fdih :: more ++ acc) ∧
      (fdih :: more).length = (restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm acc.length).length ∧
      (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
        (∀ nd ∈ restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm acc.length, nd.op = 5 →
          ∀ f, idxGetG (tail ++ (fdih :: more ++ acc)) nd.a = some f → 0 < f x) →
        fdih x = Real.pi / 2 + Real.arctan (-(fDx x) * (fY x * f2SD x)⁻¹)) := by
  set base := acc.length
  obtain ⟨n0, h0⟩ := opaque_fn (fun x => (0 : ℝ) - fDx x)
  obtain ⟨n1, h1⟩ := opaque_fn (fun x => fY x * f2SD x)
  obtain ⟨n2, h2⟩ := opaque_fn (fun x => (n1 x)⁻¹)
  obtain ⟨n3, h3⟩ := opaque_fn (fun x => n0 x * n2 x)
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n3, n2, n1, n0]
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  have hcore : FoldI evalOxFunI
      [mk2 3 c0 dx4Idx, mk2 4 yEdge twoSD, mk2 5 (base + 1) 0, mk2 4 base (base + 2)] acc =
      some (coreOut ++ acc) := by
    have s0 : evalOxFunI acc (mk2 3 c0 dx4Idx) = some n0 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [hc0, hDx, h0]
    have s1 : evalOxFunI ([n0] ++ acc) (mk2 4 yEdge twoSD) = some n1 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ yEdge hlY, hY, go _ twoSD hl2SD, h2SD, h1]
    have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 5 (base + 1) 0) = some n2 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_ox n1 _ acc, h2]
    have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 4 base (base + 2)) = some n3 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_head_ox n2 _ acc,
          show base = acc.length + [].length from by simp [base], get_in_m_ox [n2, n1] [] acc n0, h3]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 rfl)))
  have get_n3 : idxGetG (coreOut ++ acc) (base + 3) = some n3 := by
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base]]
    exact get_head_ox n3 _ acc
  have hn3_eq : ∀ x, n3 x = -(fDx x) * (fY x * f2SD x)⁻¹ := fun x => by
    simp only [h3, h2, h1, h0, zero_sub]
  unfold restDihFromDx4Block
  by_cases hsm0 : (sm == 0) = true
  · simp only [hsm0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    obtain ⟨n4, h4⟩ := opaque_fn (fun x => Real.arctan (n3 x))
    obtain ⟨n5, h5⟩ := opaque_fn (fun x => Real.pi / 2 + n4 x)
    have s4 : evalOxFunI (coreOut ++ acc) (mk2 11 (base + 3) 0) = some n4 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [get_n3, h4]
    have s5 : evalOxFunI ((n4 :: coreOut) ++ acc) (mk2 2 pPi2 (base + 4)) = some n5 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go _ pPi2 hlPi2, hPi2, show base + 4 = acc.length + coreOut.length from by simp [base, coreOut],
          get_head_ox n4 coreOut acc, h5]
    refine ⟨n5, n4 :: coreOut, fold_cons_eq s4 (fold_cons_eq s5 rfl), rfl, fun _ x _ => ?_⟩
    simp only [h5, h4, hn3_eq]
  · simp only [hsm0, Bool.false_eq_true, ↓reduceIte]
    by_cases hsm1 : (sm == 1) = true
    · simp only [hsm1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨n4, h4⟩ := opaque_fn (fun x => n3 x + (1 : ℝ))
      obtain ⟨n5, h5⟩ := opaque_fn (fun x => (1 : ℝ) - n3 x)
      obtain ⟨n6, h6⟩ := opaque_fn (fun x => (n5 x)⁻¹)
      obtain ⟨n7, h7⟩ := opaque_fn (fun x => n4 x * n6 x)
      obtain ⟨n8, h8⟩ := opaque_fn (fun x => Real.arctan (n7 x))
      obtain ⟨n9, h9⟩ := opaque_fn (fun x => Real.pi / 4 + n8 x)
      have s4 : evalOxFunI (coreOut ++ acc) (mk2 2 (base + 3) c1) = some n4 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [get_n3, go _ c1 hlc1, hc1, h4]
      have s5 : evalOxFunI ((n4 :: coreOut) ++ acc) (mk2 3 c1 (base + 3)) = some n5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go _ c1 hlc1, hc1, List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n3, h5]
      have s6 : evalOxFunI (([n5, n4] ++ coreOut) ++ acc) (mk2 5 (base + 5) 0) = some n6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut],
            get_head_ox n5 _ acc, h6]
      have s7 : evalOxFunI (([n6, n5, n4] ++ coreOut) ++ acc) (mk2 4 (base + 4) (base + 6)) = some n7 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 4 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_ox [n6, n5] coreOut acc n4,
            show base + 6 = acc.length + ([n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n6 _ acc, h7]
      have s8 : evalOxFunI (([n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 11 (base + 7) 0) = some n8 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 7 = acc.length + ([n6, n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n7 _ acc, h8]
      have s9 : evalOxFunI (([n8, n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 2 pPi4 (base + 8)) = some n9 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go _ pPi4 hlPi4, hPi4,
            show base + 8 = acc.length + ([n7, n6, n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n8 _ acc, h9]
      refine ⟨n9, [n8, n7, n6, n5, n4] ++ coreOut,
        fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9 rfl))))),
        rfl, fun tail x hinv => ?_⟩
      have hget5 : idxGetG (tail ++ (n9 :: ([n8, n7, n6, n5, n4] ++ coreOut) ++ acc)) (base + 5) = some n5 := by
        rw [idxGetG_append tail _ (base + 5) (by simp [coreOut, base])]
        rw [show n9 :: ([n8, n7, n6, n5, n4] ++ coreOut) ++ acc = ([n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc from rfl]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut]]
        exact get_in_m_ox [n9, n8, n7, n6] (n4 :: coreOut) acc n5
      have hpos5 : 0 < n5 x := hinv (mk2 5 (base + 5) 0) (by simp) rfl n5 hget5
      have htlt : n3 x < 1 := by simp only [h5] at hpos5; linarith
      simp only [h9, h8, h7, h6, h5, h4]
      rw [arctan_shift_lo htlt, hn3_eq]
    · simp only [hsm1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      obtain ⟨n4, h4⟩ := opaque_fn (fun x => n3 x - (1 : ℝ))
      obtain ⟨n5, h5⟩ := opaque_fn (fun x => n3 x + (1 : ℝ))
      obtain ⟨n6, h6⟩ := opaque_fn (fun x => (n5 x)⁻¹)
      obtain ⟨n7, h7⟩ := opaque_fn (fun x => n4 x * n6 x)
      obtain ⟨n8, h8⟩ := opaque_fn (fun x => Real.arctan (n7 x))
      obtain ⟨n9, h9⟩ := opaque_fn (fun _ : Fin 6 → ℝ => Real.pi / 2 + Real.pi / 4)
      obtain ⟨n10, h10⟩ := opaque_fn (fun x => n9 x + n8 x)
      have s4 : evalOxFunI (coreOut ++ acc) (mk2 3 (base + 3) c1) = some n4 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [get_n3, go _ c1 hlc1, hc1, h4]
      have s5 : evalOxFunI ((n4 :: coreOut) ++ acc) (mk2 2 (base + 3) c1) = some n5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n3,
            ← List.cons_append, go _ c1 hlc1, hc1, h5]
      have s6 : evalOxFunI (([n5, n4] ++ coreOut) ++ acc) (mk2 5 (base + 5) 0) = some n6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut],
            get_head_ox n5 _ acc, h6]
      have s7 : evalOxFunI (([n6, n5, n4] ++ coreOut) ++ acc) (mk2 4 (base + 4) (base + 6)) = some n7 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 4 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_ox [n6, n5] coreOut acc n4,
            show base + 6 = acc.length + ([n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n6 _ acc, h7]
      have s8 : evalOxFunI (([n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 11 (base + 7) 0) = some n8 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 7 = acc.length + ([n6, n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n7 _ acc, h8]
      have s9 : evalOxFunI (([n8, n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 2 pPi2 pPi4) = some n9 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go _ pPi2 hlPi2, hPi2, go _ pPi4 hlPi4, hPi4, h9]
      have s10 : evalOxFunI (([n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc) (mk2 2 (base + 9) (base + 8)) = some n10 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 9 = acc.length + ([n8, n7, n6, n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_head_ox n9 _ acc,
            show base + 8 = acc.length + ([n7, n6, n5, n4] ++ coreOut).length from by simp [base, coreOut],
            get_in_m_ox [n9] ([n7, n6, n5, n4] ++ coreOut) acc n8, h10]
      refine ⟨n10, [n9, n8, n7, n6, n5, n4] ++ coreOut,
        fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 rfl)))))),
        rfl, fun tail x hinv => ?_⟩
      have hget5 : idxGetG (tail ++ (n10 :: ([n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc)) (base + 5) = some n5 := by
        rw [idxGetG_append tail _ (base + 5) (by simp [coreOut, base])]
        rw [show n10 :: ([n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc = ([n10, n9, n8, n7, n6, n5, n4] ++ coreOut) ++ acc from rfl]
        rw [show base + 5 = acc.length + (n4 :: coreOut).length from by simp [base, coreOut]]
        exact get_in_m_ox [n10, n9, n8, n7, n6] (n4 :: coreOut) acc n5
      have hpos5 : 0 < n5 x := hinv (mk2 5 (base + 5) 0) (by simp) rfl n5 hget5
      have htgt : -1 < n3 x := by simp only [h5] at hpos5; linarith
      have hsh := arctan_shift_hi htgt
      simp only [h10, h9, h8, h7, h6, h5, h4, hn3_eq] at hsh ⊢
      linarith

theorem fold_restUpsBlock (acc : List ((Fin 6 → ℝ) → ℝ))
    {xa xb xc c4 : Nat} {fa fb fc : (Fin 6 → ℝ) → ℝ}
    (ha : idxGetG acc xa = some fa) (hb : idxGetG acc xb = some fb)
    (hc : idxGetG acc xc = some fc) (hc4 : idxGetG acc c4 = some (fun _ => (4 : ℝ)))
    (hla : xa < acc.length) (hlb : xb < acc.length) (hlc : xc < acc.length) (hl4 : c4 < acc.length) :
    ∃ (fups : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (restUpsBlock xa xb xc c4 acc.length) acc = some (fups :: more ++ acc) ∧
      (fups :: more).length = 6 ∧
      (∀ x, fups x = upsX (fa x) (fb x) (fc x)) := by
  set base := acc.length
  obtain ⟨n0, h0⟩ := opaque_fn (fun x => fa x + fb x)
  obtain ⟨n1, h1⟩ := opaque_fn (fun x => n0 x - fc x)
  obtain ⟨n2, h2⟩ := opaque_fn (fun x => fa x * fb x)
  obtain ⟨n3, h3⟩ := opaque_fn (fun x => n2 x * (4 : ℝ))
  obtain ⟨n4, h4⟩ := opaque_fn (fun x => n1 x * n1 x)
  obtain ⟨n5, h5⟩ := opaque_fn (fun x => n3 x - n4 x)
  have go : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < base →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx hi
  have s0 : evalOxFunI acc (mk2 2 xa xb) = some n0 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [ha, hb, h0]
  have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 base xc) = some n1 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_ox n0 [] acc, go _ xc hlc, hc, h1]
  have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 xa xb) = some n2 := by
    simp only [evalOxFunI, evalOxFun, mk2]; rw [go _ xa hla, ha, go _ xb hlb, hb, h2]
  have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 4 (base + 2) c4) = some n3 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_head_ox n2 _ acc, go _ c4 hl4, hc4, h3]
  have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 1) (base + 1)) = some n4 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 1 = acc.length + [n0].length from by simp [base], get_in_m_ox [n3, n2] [n0] acc n1, h4]
  have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 3) (base + 4)) = some n5 := by
    simp only [evalOxFunI, evalOxFun, mk2]
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_ox [n4] [n2, n1, n0] acc n3,
        show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_ox n4 _ acc, h5]
  refine ⟨n5, [n4, n3, n2, n1, n0],
    fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 rfl))))),
    rfl, fun x => ?_⟩
  simp only [h5, h4, h3, h2, h1, h0]; unfold upsX; ring

/-! ## 4. `mkCosDihCmpNodes` Fold Soundness & `dihY` Comparison Bridge -/

/-- Exact real target of `mkCosDihCmpNodes cCos greater`. -/
noncomputable def cosDihCmpTarget (cCos : ℝ) (greater : Bool) (x : Fin 6 → ℝ) : ℝ :=
  let x0 := x 0 * x 0; let x1 := x 1 * x 1; let x2 := x 2 * x 2
  let x3 := x 3 * x 3; let x4 := x 4 * x 4; let x5 := x 5 * x 5
  let dx4 := deltaX4 x0 x1 x2 x3 x4 x5
  let su := Real.sqrt (upsX x0 x1 x5 * upsX x0 x2 x4)
  if greater then cCos * su - dx4 else dx4 - cCos * su

theorem mkCosDihCmpNodes_vocab (cCos : OxI.QR) (greater : Bool) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkCosDihCmpNodes cCos greater sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold mkCosDihCmpNodes restDx4Block restUpsBlock at hnd
  cases greater <;>
    (simp only [↓reduceIte, Bool.false_eq_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd;
     rcases hnd with ((((h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) |
       (h | h | h | h | h | h | h | h | h)) | (h | h | h | h | h | h)) | (h | h | h | h | h | h)) | (h | h | h | h | h) <;>
     (subst h; left; simp [mk2, mkc, mks]))

theorem fold_mkCosDihCmpNodes (cCos : OxI.QR) (greater : Bool) (sqrts : List OxI.QR) :
    ∃ ff fs, FoldI evalOxFunI (mkCosDihCmpNodes cCos greater sqrts) [] = some (ff :: fs) ∧
      (∀ x, ff x = cosDihCmpTarget (qrToQ cCos : ℝ) greater x) := by
  unfold mkCosDihCmpNodes
  set s := unpackSqrt4 sqrts
  -- Prelude 0..19
  let y_f : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i
  let x_f : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i * x i
  obtain ⟨n15, h15⟩ := opaque_fn (fun x => x 0 * x 0 + x 1 * x 1)
  obtain ⟨n16, h16⟩ := opaque_fn (fun x => n15 x + x 2 * x 2)
  obtain ⟨n17, h17⟩ := opaque_fn (fun x => x 3 * x 3 + x 4 * x 4)
  obtain ⟨n18, h18⟩ := opaque_fn (fun x => n17 x + x 5 * x 5)
  obtain ⟨n19, h19⟩ := opaque_fn (fun x => n16 x + n18 x)
  set acc0 : List ((Fin 6 → ℝ) → ℝ) :=
    [n19, n18, n17, n16, n15,
     fun _ => (4 : ℝ), fun _ => (3 : ℝ), fun _ => (2 : ℝ),
     x_f 5, x_f 4, x_f 3, x_f 2, x_f 1, x_f 0,
     y_f 5, y_f 4, y_f 3, y_f 2, y_f 1, y_f 0]
  have hfold0 : FoldI evalOxFunI
      [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
       mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
       mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
       mk2 2 6 7, mk2 2 15 8, mk2 2 9 10, mk2 2 17 11, mk2 2 16 18] [] = some acc0 := by
    have c2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
    have c3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
    have c4 : (qrToQ ⟨4, 0⟩ : ℝ) = 4 := by simp only [qrToQ_def]; norm_num
    simp only [FoldI, evalOxFunI, evalOxFun, mk2, mkc, idxGetG, nthOptG, List.length_cons,
      List.length_nil, c2, c3, c4, x_f, y_f, h15, h16, h17, h18, h19, acc0]
    rfl
  have hlen0 : acc0.length = 20 := rfl
  obtain ⟨fdx, mdx, hfdx, hldx, hfdx_eq⟩ := fold_restDx4Block acc0
    (x1 := 6) (x2 := 7) (x3 := 8) (x4 := 9) (x5 := 10) (x6 := 11) (sIdx := 19) (c2Idx := 12) (c3Idx := 13)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlen0] at hfdx
  set acc1 := (fdx :: mdx) ++ acc0
  have hlen1 : acc1.length = 29 := by simp only [acc1, List.length_append, hldx, hlen0]
  have go0 : ∀ (idx : Nat), idx < 20 → idxGetG acc1 idx = idxGetG acc0 idx := fun idx hi =>
    idxGetG_append (fdx :: mdx) acc0 idx hi
  obtain ⟨fu1, mu1, hfu1, hlu1, hfu1_eq⟩ := fold_restUpsBlock acc1
    (xa := 6) (xb := 7) (xc := 11) (c4 := 14)
    (by rw [go0 6 (by decide)]; rfl) (by rw [go0 7 (by decide)]; rfl)
    (by rw [go0 11 (by decide)]; rfl) (by rw [go0 14 (by decide)]; rfl)
    (by omega) (by omega) (by omega) (by omega)
  rw [hlen1] at hfu1
  set acc2 := (fu1 :: mu1) ++ acc1
  have hlen2 : acc2.length = 35 := by simp only [acc2, List.length_append, hlu1, hlen1]
  have go1 : ∀ (idx : Nat), idx < 29 → idxGetG acc2 idx = idxGetG acc1 idx := fun idx hi =>
    idxGetG_append (fu1 :: mu1) acc1 idx (by omega)
  obtain ⟨fu2, mu2, hfu2, hlu2, hfu2_eq⟩ := fold_restUpsBlock acc2
    (xa := 6) (xb := 8) (xc := 10) (c4 := 14)
    (by rw [go1 6 (by omega), go0 6 (by decide)]; rfl) (by rw [go1 8 (by omega), go0 8 (by decide)]; rfl)
    (by rw [go1 10 (by omega), go0 10 (by decide)]; rfl) (by rw [go1 14 (by omega), go0 14 (by decide)]; rfl)
    (by omega) (by omega) (by omega) (by omega)
  rw [hlen2] at hfu2
  set acc3 := (fu2 :: mu2) ++ acc2
  have hlen3 : acc3.length = 41 := by simp only [acc3, List.length_append, hlu2, hlen2]
  have hget28 : idxGetG acc3 28 = some fdx := by
    rw [show acc3 = ((fu2 :: mu2) ++ (fu1 :: mu1)) ++ acc1 by simp [acc3, acc2, List.append_assoc]]
    rw [idxGetG_append _ acc1 28 (by omega)]
    rw [show (28 : Nat) = acc0.length + mdx.length from by simp only [List.length_cons] at hldx; omega]
    exact get_head_ox fdx mdx acc0
  have hget34 : idxGetG acc3 34 = some fu1 := by
    rw [show acc3 = (fu2 :: mu2) ++ acc2 from rfl, idxGetG_append _ acc2 34 (by omega)]
    rw [show (34 : Nat) = acc1.length + mu1.length from by simp only [List.length_cons] at hlu1; omega]
    exact get_head_ox fu1 mu1 acc1
  have hget40 : idxGetG acc3 40 = some fu2 := by
    rw [show (40 : Nat) = acc2.length + mu2.length from by simp only [List.length_cons] at hlu2; omega]
    exact get_head_ox fu2 mu2 acc2
  obtain ⟨n41, h41⟩ := opaque_fn (fun x => fu1 x * fu2 x)
  obtain ⟨n42, h42⟩ := opaque_fn (fun x => Real.sqrt (n41 x))
  obtain ⟨n43, h43⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cCos : ℝ))
  obtain ⟨n44, h44⟩ := opaque_fn (fun x => n43 x * n42 x)
  obtain ⟨n45, h45⟩ := opaque_fn (fun x => if greater then n44 x - fdx x else fdx x - n44 x)
  have htail : FoldI evalOxFunI
      [mk2 4 34 40, mks 41 s.1 s.2.1 s.2.2.1 s.2.2.2, mkc cCos, mk2 4 43 42,
       if greater then mk2 3 44 28 else mk2 3 28 44] acc3 = some ([n45, n44, n43, n42, n41] ++ acc3) := by
    have go3 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 41 →
        idxGetG (m ++ acc3) idx = idxGetG acc3 idx := fun m idx hi => idxGetG_append m acc3 idx (by omega)
    have s41 : evalOxFunI acc3 (mk2 4 34 40) = some n41 := by
      simp only [evalOxFunI, evalOxFun, mk2]; rw [hget34, hget40, h41]
    have s42 : evalOxFunI ([n41] ++ acc3) (mks 41 s.1 s.2.1 s.2.2.1 s.2.2.2) = some n42 := by
      simp only [evalOxFunI, evalOxFun, mks]
      rw [show (41 : Nat) = acc3.length + [].length from by simp [hlen3], get_head_ox n41 [] acc3, h42]
    have s43 : evalOxFunI ([n42, n41] ++ acc3) (mkc cCos) = some n43 := by
      simp only [evalOxFunI, evalOxFun, mkc, qrToQ_def, h43]
    have s44 : evalOxFunI ([n43, n42, n41] ++ acc3) (mk2 4 43 42) = some n44 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show (43 : Nat) = acc3.length + [n42, n41].length from by simp [hlen3], get_head_ox n43 _ acc3,
          show (42 : Nat) = acc3.length + [n41].length from by simp [hlen3], get_in_m_ox [n43] [n41] acc3 n42, h44]
    have s45 : evalOxFunI ([n44, n43, n42, n41] ++ acc3)
        (if greater then mk2 3 44 28 else mk2 3 28 44) = some n45 := by
      cases greater
      · simp only [Bool.false_eq_true, ↓reduceIte, evalOxFunI, evalOxFun, mk2]
        rw [go3 _ 28 (by omega), hget28, show (44 : Nat) = acc3.length + [n43, n42, n41].length from by simp [hlen3],
            get_head_ox n44 _ acc3, h45]; simp
      · simp only [↓reduceIte, evalOxFunI, evalOxFun, mk2]
        rw [show (44 : Nat) = acc3.length + [n43, n42, n41].length from by simp [hlen3], get_head_ox n44 _ acc3,
            go3 _ 28 (by omega), hget28, h45]; simp
    exact fold_cons_eq s41 (fold_cons_eq s42 (fold_cons_eq s43 (fold_cons_eq s44 (fold_cons_eq s45 rfl))))
  have hfull : FoldI evalOxFunI _ [] = some (n45 :: ([n44, n43, n42, n41] ++ acc3)) :=
    fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfold0 hfdx) hfu1) hfu2) htail
  refine ⟨n45, [n44, n43, n42, n41] ++ acc3, hfull, fun x => ?_⟩
  have hS : n19 x = x_f 0 x + x_f 1 x + x_f 2 x + x_f 3 x + x_f 4 x + x_f 5 x := by
    simp only [h19, h18, h17, h16, h15, x_f]; ring
  simp only [h45, h44, h43, h42, h41, hfdx_eq x hS, hfu1_eq x, hfu2_eq x, x_f, cosDihCmpTarget]

/-- Analytic `cos` elimination: if `dx4 - cCos * sqrt(u1*u2) > 0` with `Real.cos c ≤ cCos`,
`0 ≤ c ≤ π`, `0 < y1`, `0 < deltaXY`, `0 < u1`, `0 < u2`, then `dihY y < c`! -/
theorem dihY_lt_of_cosDihCmp_pos {c cCos : ℝ} {x : Fin 6 → ℝ}
    (hc0 : 0 ≤ c) (hcpi : c ≤ Real.pi) (hcos : Real.cos c ≤ cCos)
    (hy0 : 0 < x 0) (hdel : 0 < deltaXY x)
    (hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hpos : 0 < cosDihCmpTarget cCos false x) :
    dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) < c := by
  set x0 := x 0 * x 0; set x1 := x 1 * x 1; set x2 := x 2 * x 2
  set x3 := x 3 * x 3; set x4 := x 4 * x 4; set x5 := x 5 * x 5
  set dx4 := deltaX4 x0 x1 x2 x3 x4 x5
  set su := Real.sqrt (upsX x0 x1 x5 * upsX x0 x2 x4)
  have hsu_pos : 0 < su := Real.sqrt_pos.mpr (mul_pos hu1 hu2)
  have hcos_dih : Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = dx4 / su := by
    have hdih := Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel
    set den := Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5)
    have hden_pos : 0 < den := Real.sqrt_pos.mpr (mul_pos (by positivity) hdel)
    have hid : 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 + dx4 ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := by
      dsimp only [dx4]; unfold deltaX deltaX4 upsX; ring
    have hsq_den : den ^ 2 = 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 :=
      Real.sq_sqrt (le_of_lt (mul_pos (by positivity) hdel))
    have hsq_su : su ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := Real.sq_sqrt (le_of_lt (mul_pos hu1 hu2))
    rw [hdih, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, Real.sin_arctan]
    have h1 : 1 + (-dx4 * den⁻¹) ^ 2 = (su / den) ^ 2 := by
      field_simp [ne_of_gt hden_pos]; linarith
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos hsu_pos hden_pos))]
    field_simp [ne_of_gt hden_pos, ne_of_gt hsu_pos]
    dsimp only [dx4, x0, x1, x2, x3, x4, x5]; simp only [sq]
  have hdih_rng : 0 ≤ dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ Real.pi := by
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5))⁻¹)
    exact ⟨by linarith, by linarith⟩
  simp only [cosDihCmpTarget, Bool.false_eq_true, ↓reduceIte] at hpos
  have hlt_cos : Real.cos c < Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) := by
    rw [hcos_dih, lt_div_iff₀ hsu_pos]
    have hmul : Real.cos c * su ≤ cCos * su := mul_le_mul_of_nonneg_right hcos (le_of_lt hsu_pos)
    linarith
  by_contra hge; push Not at hge
  have hmono := Real.strictAntiOn_cos.antitoneOn ⟨hc0, hcpi⟩ hdih_rng hge
  linarith

/-- Analytic `cos` elimination: if `cCos * sqrt(u1*u2) - dx4 > 0` with `cCos ≤ Real.cos c`,
`0 ≤ c ≤ π`, `0 < y1`, `0 < deltaXY`, `0 < u1`, `0 < u2`, then `c < dihY y`! -/
theorem dihY_gt_of_cosDihCmp_pos {c cCos : ℝ} {x : Fin 6 → ℝ}
    (hc0 : 0 ≤ c) (hcpi : c ≤ Real.pi) (hcos : cCos ≤ Real.cos c)
    (hy0 : 0 < x 0) (hdel : 0 < deltaXY x)
    (hu1 : 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hpos : 0 < cosDihCmpTarget cCos true x) :
    c < dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  set x0 := x 0 * x 0; set x1 := x 1 * x 1; set x2 := x 2 * x 2
  set x3 := x 3 * x 3; set x4 := x 4 * x 4; set x5 := x 5 * x 5
  set dx4 := deltaX4 x0 x1 x2 x3 x4 x5
  set su := Real.sqrt (upsX x0 x1 x5 * upsX x0 x2 x4)
  have hsu_pos : 0 < su := Real.sqrt_pos.mpr (mul_pos hu1 hu2)
  have hcos_dih : Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = dx4 / su := by
    have hdih := Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel
    set den := Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5)
    have hden_pos : 0 < den := Real.sqrt_pos.mpr (mul_pos (by positivity) hdel)
    have hid : 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 + dx4 ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := by
      dsimp only [dx4]; unfold deltaX deltaX4 upsX; ring
    have hsq_den : den ^ 2 = 4 * x0 * deltaX x0 x1 x2 x3 x4 x5 :=
      Real.sq_sqrt (le_of_lt (mul_pos (by positivity) hdel))
    have hsq_su : su ^ 2 = upsX x0 x1 x5 * upsX x0 x2 x4 := Real.sq_sqrt (le_of_lt (mul_pos hu1 hu2))
    rw [hdih, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub, Real.sin_arctan]
    have h1 : 1 + (-dx4 * den⁻¹) ^ 2 = (su / den) ^ 2 := by
      field_simp [ne_of_gt hden_pos]; linarith
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos hsu_pos hden_pos))]
    field_simp [ne_of_gt hden_pos, ne_of_gt hsu_pos]
    dsimp only [dx4, x0, x1, x2, x3, x4, x5]; simp only [sq]
  have hdih_rng : 0 ≤ dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧
      dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ≤ Real.pi := by
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy0 hdel]
    have h1 := Real.neg_pi_div_two_lt_arctan (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5))⁻¹)
    have h2 := Real.arctan_lt_pi_div_two (-(dx4) * (Real.sqrt (4 * x0 * deltaX x0 x1 x2 x3 x4 x5))⁻¹)
    exact ⟨by linarith, by linarith⟩
  simp only [cosDihCmpTarget, ↓reduceIte] at hpos
  have hlt_cos : Real.cos (dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) < Real.cos c := by
    rw [hcos_dih, div_lt_iff₀ hsu_pos]
    have hmul : cCos * su ≤ Real.cos c * su := mul_le_mul_of_nonneg_right hcos (le_of_lt hsu_pos)
    linarith
  by_contra hle; push Not at hle
  have hmono := Real.strictAntiOn_cos.antitoneOn hdih_rng ⟨hc0, hcpi⟩ hle
  linarith

end Kepler.Nli.Engines.RestCompact
