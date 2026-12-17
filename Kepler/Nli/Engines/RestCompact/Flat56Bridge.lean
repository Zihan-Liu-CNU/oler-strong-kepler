/-
Kepler.Nli.Engines.RestCompact.Flat56Bridge — One-Call `Flat56` + Fallback Consumer Wrappers
for `RestCompact` (`W0` and `W1-W3`, closing all 36 `Rest + Tsk` debts + 4 shared lemmas).

Pure-additive bridge over `Flat56Sound` and `RestBridge`:
1. `restGamma4_tree_sound_flat56` (and alias `gamma4_tree_sound_flat56`, `gamma4_tree_sound`)
2. `gamma3f_tree_sound_flat56`
3. `restDeriv_tree_sound_flat56`
4. `restSpec_tree_sound_goal_flat56` & `restSpec_tree_sound_flat56`
5. `checkRestTreeAny` + `*_any` wrappers accepting EITHER `flat56` OR `l2plus` fallback shards!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public meta import Lean.Elab.Term
public import Kepler.Nli.Engines.RestCompact.Flat56Sound
public import Kepler.Nli.Engines.RestCompact.RestBridge

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def deltaXY FoldI evalOxFunI evalOxFun
  fold_append idxGetG_cons_old idxGetG_cons_top fold_cons_eq mk2 mkc mks mk7)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 800000

/-- Compatibility alias for `RestBridge.restGamma4_tree_sound`. -/
abbrev gamma4_tree_sound := @restGamma4_tree_sound

/-- One-call `Flat56` consumer for a single `mkRestGamma4Nodes cfg` tree. -/
theorem restGamma4_tree_sound_flat56 (cfg : RestFormulaCfg) (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeFlat56 [mkRestGamma4Nodes cfg] cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (hsymG : SymInvariant symGrp (RestTreeGoal [restGamma4F cfg] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal [restGamma4F cfg] cgs ords x := by
  intro x hx hdom
  refine checkRestTreeFlat56_sound [mkRestGamma4Nodes cfg] [restGamma4F cfg] cgs ords symGrp root
    rfl hsymG (restCornerDom_symInv_all symGrp) ?_ tree root (fun _ h => h) hbdom hchk x hx hdom
  intro idx mk F hmk hF
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk hF
    subst hmk; subst hF
    refine ⟨fun tags sqrts => mkRestGamma4Nodes_vocab cfg tags sqrts, fun tags sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestGamma4Nodes cfg tags sqrts
    exact ⟨ff, fs, hfold, fun x hx _ hinv => by
      rw [hfeq x (hpos x hx) (hdel x hx) hinv, restGamma4F_eq_target cfg x (hlm x hx)]⟩
  | succ k => simp at hmk

abbrev gamma4_tree_sound_flat56 := @restGamma4_tree_sound_flat56

/-- One-call `Flat56` consumer for a single `mkGamma3fNodes` tree. -/
theorem gamma3f_tree_sound_flat56 (lmY1 : Bool) (cSubDih cC : OxI.QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeFlat56 [mkGamma3fNodes lmY1 cSubDih cC] cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (hdel3 : ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
      0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hsymG : SymInvariant symGrp (RestTreeGoal [gamma3fTarget lmY1 (qrToQ cSubDih : ℝ) (qrToQ cC : ℝ)] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) →
      RestTreeGoal [gamma3fTarget lmY1 (qrToQ cSubDih : ℝ) (qrToQ cC : ℝ)] cgs ords x := by
  intro x hx hdom
  refine checkRestTreeFlat56_sound [mkGamma3fNodes lmY1 cSubDih cC]
    [gamma3fTarget lmY1 (qrToQ cSubDih : ℝ) (qrToQ cC : ℝ)] cgs ords symGrp root
    rfl hsymG (restCornerDom_symInv_all symGrp) ?_ tree root (fun _ h => h) hbdom hchk x hx hdom
  intro idx mk F hmk hF
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk hF
    subst hmk; subst hF
    refine ⟨fun tags sqrts => mkGamma3fNodes_vocab lmY1 cSubDih cC tags sqrts, fun tags sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkGamma3fNodes lmY1 cSubDih cC tags sqrts
    exact ⟨ff, fs, hfold, fun x hx hact hinv =>
      hfeq x (hpos x hx).1 (hpos x hx).2.1 (hpos x hx).2.2 (hdel3 x hx hact) hinv⟩
  | succ k => simp at hmk

/-- One-call `Flat56` consumer for a single `mkRestDerivNodes axis cfg` tree. -/
theorem restDeriv_tree_sound_flat56 (axis : Fin 6) (cfg : RestFormulaCfg)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeFlat56 [mkRestDerivNodes axis cfg] cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hsymG : SymInvariant symGrp (RestTreeGoal [restDerivTarget axis cfg] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal [restDerivTarget axis cfg] cgs ords x := by
  intro x hx hdom
  refine checkRestTreeFlat56_sound [mkRestDerivNodes axis cfg] [restDerivTarget axis cfg]
    cgs ords symGrp root rfl hsymG (restCornerDom_symInv_all symGrp) ?_ tree root (fun _ h => h) hbdom hchk x hx hdom
  intro idx mk F hmk hF
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk hF
    subst hmk; subst hF
    refine ⟨fun tags sqrts => mkRestDerivNodes_vocab axis cfg tags sqrts, fun tags sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestDerivNodes axis cfg tags sqrts
    exact ⟨ff, fs, hfold, fun x hx _ hinv => hfeq x (hpos x hx) (fun _ => hdel x hx) hinv⟩
  | succ k => simp at hmk

/-- Universal multi-formula `Flat56` consumer for ANY `RestDagSpec` list and box-restricted `Goal`. -/
theorem restSpec_tree_sound_goal_flat56 (specs : List RestDagSpec)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree) (Goal : (Fin 6 → ℝ) → Prop)
    (hchk : checkRestTreeFlat56 (specs.map RestDagSpec.mkFn) cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hspecs : ∀ s ∈ specs, match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6,
          if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | .gamma3f _ _ _ => ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
          0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      | .deriv _ _ => True
      | .cosDih _ _ => True)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal (specs.map RestDagSpec.target) cgs ords x → Goal x)
    (hsymG : SymInvariantOn symGrp (tBox root).mem Goal)
    (hmono : ∀ F x y, specs.map RestDagSpec.target = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → Goal x := by
  intro x hx hdom
  refine checkRestTreeFlat56_sound_goal (specs.map RestDagSpec.mkFn) (specs.map RestDagSpec.target)
    cgs ords symGrp root Goal (by simp) hGoal hsymG (restCornerDom_symInv_all symGrp) hmono ?_ tree root (fun _ h => h) hbdom hchk x hx hdom
  intro idx mk F hmk hF
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hmk hF
  obtain ⟨s, hs, rfl⟩ := hmk
  obtain ⟨s', hs', rfl⟩ := hF
  rw [hs] at hs'; cases hs'
  have hsmem : s ∈ specs := List.mem_of_getElem? hs
  have hsp := hspecs s hsmem
  cases s with
  | gamma4 cfg =>
    refine ⟨fun tags sqrts => mkRestGamma4Nodes_vocab cfg tags sqrts, fun tags sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestGamma4Nodes cfg tags sqrts
    exact ⟨ff, fs, hfold, fun x hx _ hinv => by
      rw [hfeq x (hpos x hx) (hdel x hx) hinv, ← restGamma4F_eq_target cfg x (hsp x hx)]; rfl⟩
  | deriv ax cfg =>
    refine ⟨fun tags sqrts => mkRestDerivNodes_vocab ax cfg tags sqrts, fun tags sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestDerivNodes ax cfg tags sqrts
    exact ⟨ff, fs, hfold, fun x hx _ hinv => hfeq x (hpos x hx) (fun _ => hdel x hx) hinv⟩
  | gamma3f lmY1 cSubDih cC =>
    refine ⟨fun tags sqrts => mkGamma3fNodes_vocab lmY1 cSubDih cC tags sqrts, fun tags sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkGamma3fNodes lmY1 cSubDih cC tags sqrts
    exact ⟨ff, fs, hfold, fun x hx hact hinv =>
      hfeq x (hpos x hx 0) (hpos x hx 1) (hpos x hx 5) (hsp x hx hact) hinv⟩
  | cosDih thr isNeg =>
    refine ⟨fun _ sqrts => mkCosDihCmpNodes_vocab thr isNeg sqrts, fun _ sqrts _ => ?_⟩
    obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkCosDihCmpNodes thr isNeg sqrts
    exact ⟨ff, fs, hfold, fun x _ _ _ => hfeq x⟩

/-- Universal multi-formula `Flat56` consumer for ANY `RestDagSpec` list. -/
theorem restSpec_tree_sound_flat56 (specs : List RestDagSpec)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeFlat56 (specs.map RestDagSpec.mkFn) cgs ords symGrp root tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hspecs : ∀ s ∈ specs, match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6,
          if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | .gamma3f _ _ _ => ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
          0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      | .deriv _ _ => True
      | .cosDih _ _ => True)
    (hsymG : SymInvariant symGrp (RestTreeGoal (specs.map RestDagSpec.target) cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal (specs.map RestDagSpec.target) cgs ords x := by
  refine restSpec_tree_sound_goal_flat56 specs cgs ords symGrp root tree _ hchk hbdom hpos hdel hspecs
    (fun _ _ h => h) hsymG.toOn ?_
  intro F x y hFs hcgs hords _ _ hle hy
  rw [hFs, hcgs, hords] at hy ⊢
  rcases hy with ⟨F', hF', hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
  · simp only [List.mem_singleton] at hF'; subst hF'
    exact Or.inl ⟨F', List.mem_singleton.mpr rfl, lt_of_lt_of_le hpos hle⟩
  · cases hcg
  · cases hp

/-- Unified `Flat56 ∨ L2+` consumer for `gamma4` (seamless automatic per-shard fallback!). -/
theorem gamma4_tree_sound_any (cfg : RestFormulaCfg) (cgs : List CornerGuardKind)
    (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny [mkRestGamma4Nodes cfg] cgs ords symGrp root tree)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (hsymG : SymInvariant symGrp (RestTreeGoal [restGamma4F cfg] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal [restGamma4F cfg] cgs ords x :=
  hchk.elim
    (fun h => restGamma4_tree_sound_flat56 cfg cgs ords symGrp root tree h hbdom hpos hdel hlm hsymG)
    (fun h => restGamma4_tree_sound cfg cgs ords symGrp root tree h hbdom hpos hdel hlm hsymG)

/-- Unified `Flat56 ∨ L2+` consumer for `gamma3f`. -/
theorem gamma3f_tree_sound_any (lmY1 : Bool) (cSubDih cC : OxI.QR)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny [mkGamma3fNodes lmY1 cSubDih cC] cgs ords symGrp root tree)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 5)
    (hdel3 : ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
      0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hsymG : SymInvariant symGrp (RestTreeGoal [gamma3fTarget lmY1 (qrToQ cSubDih : ℝ) (qrToQ cC : ℝ)] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) →
      RestTreeGoal [gamma3fTarget lmY1 (qrToQ cSubDih : ℝ) (qrToQ cC : ℝ)] cgs ords x :=
  hchk.elim
    (fun h => gamma3f_tree_sound_flat56 lmY1 cSubDih cC cgs ords symGrp root tree h hbdom hpos hdel3 hsymG)
    (fun h => gamma3f_tree_sound lmY1 cSubDih cC cgs ords symGrp root tree h hbdom hpos hdel3 hsymG)

/-- Unified `Flat56 ∨ L2+` consumer for `restDeriv`. -/
theorem restDeriv_tree_sound_any (axis : Fin 6) (cfg : RestFormulaCfg)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny [mkRestDerivNodes axis cfg] cgs ords symGrp root tree)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hsymG : SymInvariant symGrp (RestTreeGoal [restDerivTarget axis cfg] cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal [restDerivTarget axis cfg] cgs ords x :=
  hchk.elim
    (fun h => restDeriv_tree_sound_flat56 axis cfg cgs ords symGrp root tree h hbdom hpos hdel hsymG)
    (fun h => restDeriv_tree_sound axis cfg cgs ords symGrp root tree h hbdom hpos hdel hsymG)

/-- Unified `Flat56 ∨ L2+` multi-formula consumer (`Goal`). -/
theorem restSpec_tree_sound_goal_any (specs : List RestDagSpec)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree) (Goal : (Fin 6 → ℝ) → Prop)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) cgs ords symGrp root tree)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hspecs : ∀ s ∈ specs, match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6,
          if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | .gamma3f _ _ _ => ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
          0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      | .deriv _ _ => True
      | .cosDih _ _ => True)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal (specs.map RestDagSpec.target) cgs ords x → Goal x)
    (hsymG : SymInvariantOn symGrp (tBox root).mem Goal)
    (hmono : ∀ F x y, specs.map RestDagSpec.target = [F] → cgs = [] → ords = [] →
      (tBox root).mem x → (tBox root).mem y → F y ≤ F x → Goal y → Goal x) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → Goal x :=
  hchk.elim
    (fun h => restSpec_tree_sound_goal_flat56 specs cgs ords symGrp root tree Goal h hbdom hpos hdel hspecs hGoal hsymG hmono)
    (fun h => restSpec_tree_sound_goal specs cgs ords symGrp root tree Goal h hbdom hpos hdel hspecs hGoal hsymG hmono)

/-- Unified `Flat56 ∨ L2+` multi-formula consumer (`Goal`) for trees with no `monoPin`/`concaveSplit`. -/
theorem restSpec_tree_sound_goal_noMC_any (specs : List RestDagSpec)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree) (Goal : (Fin 6 → ℝ) → Prop)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) cgs ords symGrp root tree)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hspecs : ∀ s ∈ specs, match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6,
          if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | .gamma3f _ _ _ => ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
          0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      | .deriv _ _ => True
      | .cosDih _ _ => True)
    (hGoal : ∀ x, (tBox root).mem x → RestTreeGoal (specs.map RestDagSpec.target) cgs ords x → Goal x)
    (hsymG : SymInvariantOn symGrp (tBox root).mem Goal) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → Goal x := by
  have hspec_all : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      (specs.map RestDagSpec.mkFn)[idx]? = some mk → (specs.map RestDagSpec.target)[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
            InvPosCond (mk tags sqrts) (ff :: fs) x → ff x = F x)) := by
    intro idx mk F hmk hF
    have hlt : idx < specs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by rw [List.length_map]; exact Nat.le_of_not_lt hge)] at hmk
      cases hmk
    have hmk_eq : mk = (specs[idx]).mkFn := by
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt)] at hmk
      simp only [List.getElem_map, Option.some.injEq] at hmk; exact hmk.symm
    have hF_eq : F = (specs[idx]).target := by
      rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt)] at hF
      simp only [List.getElem_map, Option.some.injEq] at hF; exact hF.symm
    subst hmk_eq; subst hF_eq
    have hsp := hspecs specs[idx] (List.getElem_mem hlt)
    cases hs : specs[idx] with
    | gamma4 cfg =>
      rw [hs] at hsp
      refine ⟨fun tags sqrts => mkRestGamma4Nodes_vocab cfg tags sqrts, fun tags sqrts _ => ?_⟩
      obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestGamma4Nodes cfg tags sqrts
      exact ⟨ff, fs, hfold, fun x hx _ hinv => by
        rw [hfeq x (hpos x hx) (hdel x hx) hinv, ← restGamma4F_eq_target cfg x (hsp x hx)]; rfl⟩
    | deriv ax cfg =>
      refine ⟨fun tags sqrts => mkRestDerivNodes_vocab ax cfg tags sqrts, fun tags sqrts _ => ?_⟩
      obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestDerivNodes ax cfg tags sqrts
      exact ⟨ff, fs, hfold, fun x hx _ hinv => hfeq x (hpos x hx) (fun _ => hdel x hx) hinv⟩
    | gamma3f lmY1 cSubDih cC =>
      rw [hs] at hsp
      refine ⟨fun tags sqrts => mkGamma3fNodes_vocab lmY1 cSubDih cC tags sqrts, fun tags sqrts _ => ?_⟩
      obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkGamma3fNodes lmY1 cSubDih cC tags sqrts
      exact ⟨ff, fs, hfold, fun x hx hact hinv =>
        hfeq x (hpos x hx 0) (hpos x hx 1) (hpos x hx 5) (hsp x hx hact) hinv⟩
    | cosDih thr isNeg =>
      refine ⟨fun _ sqrts => mkCosDihCmpNodes_vocab thr isNeg sqrts, fun _ sqrts _ => ?_⟩
      obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkCosDihCmpNodes thr isNeg sqrts
      exact ⟨ff, fs, hfold, fun x _ _ _ => hfeq x⟩
  exact hchk.elim
    (fun h => checkRestTreeFlat56_sound_goal_noMC (specs.map RestDagSpec.mkFn)
      (specs.map RestDagSpec.target) cgs ords symGrp root Goal (by simp)
      hGoal hsymG (restCornerDom_symInv_all symGrp) hspec_all tree hnoMC root (fun _ h => h) hbdom h)
    (fun h => checkRestTree_sound_goal_noMC (specs.map RestDagSpec.mkFn)
      (specs.map RestDagSpec.target) cgs ords symGrp root Goal (by simp)
      hGoal hsymG (restCornerDom_symInv_all symGrp) hspec_all tree hnoMC root (fun _ h => h) hbdom h)

/-- Unified `Flat56 ∨ L2+` multi-formula consumer. -/
theorem restSpec_tree_sound_any (specs : List RestDagSpec)
    (cgs : List CornerGuardKind) (ords : List (Fin 6 × Fin 6)) (symGrp : SymGroupKind)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) cgs ords symGrp root tree)
    (hbdom : cgs ≠ [] → RestBoxDom root)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hspecs : ∀ s ∈ specs, match s with
      | .gamma4 cfg => ∀ x, (tBox root).mem x → ∀ i : Fin 6,
          if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | .gamma3f _ _ _ => ∀ x, (tBox root).mem x → RestTreeActive cgs ords x →
          0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
      | .deriv _ _ => True
      | .cosDih _ _ => True)
    (hsymG : SymInvariant symGrp (RestTreeGoal (specs.map RestDagSpec.target) cgs ords)) :
    ∀ x, (tBox root).mem x → (cgs ≠ [] → RestCornerDom x) → RestTreeGoal (specs.map RestDagSpec.target) cgs ords x :=
  hchk.elim
    (fun h => restSpec_tree_sound_flat56 specs cgs ords symGrp root tree h hbdom hpos hdel hspecs hsymG)
    (fun h => restSpec_tree_sound specs cgs ords symGrp root tree h hbdom hpos hdel hspecs hsymG)

/-! ## Ball-Augmented `GLFVCVK4` Part E1 Soundness (`mkRestGamma4BallNodes`, `mkRestDerivBallNodes`) -/

noncomputable def restGamma4BallTarget (cfg : RestFormulaCfg) (cBall : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  restGamma4F cfg x +
    cBall * ((6627 / 2500 - x 0) * (x 0 - 15397 / 6250) -
      ((x 1 - 2) * (x 1 - 2) + (x 2 - 2) * (x 2 - 2) + (x 3 - 2) * (x 3 - 2) +
       (x 4 - 2) * (x 4 - 2) + (x 5 - 2) * (x 5 - 2)))

noncomputable def restDerivBallTarget (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : ℝ)
    (x : Fin 6 → ℝ) : ℝ :=
  restDerivTarget axis cfg x - Real.sqrt (deltaXY x) * ((x axis - 2) * (2 * cBall))

private theorem foldI_len_ox : ∀ (ns : List (OxI.NNode 6)) (acc out : List ((Fin 6 → ℝ) → ℝ)),
    FoldI evalOxFunI ns acc = some out → out.length = acc.length + ns.length
  | [], acc, out, h => by simp only [FoldI, Option.some.injEq] at h; subst h; simp
  | nd :: rest, acc, out, h => by
      simp only [FoldI] at h
      cases hev : evalOxFunI acc nd with
      | none => rw [hev] at h; cases h
      | some v =>
        rw [hev] at h
        have ih := foldI_len_ox rest (v :: acc) out h
        simp only [List.length_cons] at ih ⊢; omega

private theorem foldI_idx_preserve_ox : ∀ (ns : List (OxI.NNode 6)) (acc out : List ((Fin 6 → ℝ) → ℝ)),
    FoldI evalOxFunI ns acc = some out →
    ∀ k, k < acc.length → idxGetG out k = idxGetG acc k
  | [], acc, out, h, _, _ => by simp only [FoldI, Option.some.injEq] at h; subst h; rfl
  | nd :: rest, acc, out, h, k, hk => by
      simp only [FoldI] at h
      cases hev : evalOxFunI acc nd with
      | none => rw [hev] at h; cases h
      | some v =>
        rw [hev] at h
        have ih := foldI_idx_preserve_ox rest (v :: acc) out h k (by simp; omega)
        rw [ih, idxGetG_cons_old v acc k hk]

private theorem foldI_prefix_preserve_ox {p q : List (OxI.NNode 6)}
    {acc0 out : List ((Fin 6 → ℝ) → ℝ)}
    (hp : FoldI evalOxFunI p [] = some acc0)
    (hall : FoldI evalOxFunI (p ++ q) [] = some out) :
    ∀ k, k < acc0.length → idxGetG out k = idxGetG acc0 k := by
  rw [fold_append, hp] at hall
  exact foldI_idx_preserve_ox q acc0 out hall

private theorem inv_lt_len_restDihFromDx4Block (yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm base : Nat)
    (nd : OxI.NNode 6) (hnd : nd ∈ restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm base)
    (hop : nd.op = 5) :
    nd.a < base + (restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm base).length := by
  unfold restDihFromDx4Block at hnd ⊢
  dsimp only at hnd ⊢
  split at hnd
  · rename_i h0; rw [if_pos h0]
    simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2] at hop ⊢ <;> omega
  · rename_i h0; rw [if_neg h0]
    split at hnd
    · rename_i h1; rw [if_pos h1]
      simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2] at hop ⊢ <;> omega
    · rename_i h1; rw [if_neg h1]
      simp only [List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
      rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2] at hop ⊢ <;> omega

private theorem no_inv_restPreludeNodes (needSqrt : Bool) (s0 s1 s2 s3 : OxI.QR)
    (nd : OxI.NNode 6) (hnd : nd ∈ restPreludeNodes needSqrt s0 s1 s2 s3) : nd.op ≠ 5 := by
  unfold restPreludeNodes at hnd
  rcases List.mem_append.mp hnd with h1 | h2
  · rcases List.mem_append.mp h1 with hhead | hdel
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhead
      rcases hhead with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [mk2, mkc, mk7]
    · split at hdel
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hdel; simp [mkc]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hdel
        rcases hdel with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h2a | rfl
    · split at h2a <;> subst h2a <;> simp [mks, mkc]
    · simp [mk2]

private theorem no_inv_restDx4Block (x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx base : Nat)
    (nd : OxI.NNode 6) (hnd : nd ∈ restDx4Block x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx base) : nd.op ≠ 5 := by
  unfold restDx4Block at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]

private theorem no_inv_restUpsBlock (xa xb xc c4 base : Nat)
    (nd : OxI.NNode 6) (hnd : nd ∈ restUpsBlock xa xb xc c4 base) : nd.op ≠ 5 := by
  unfold restUpsBlock at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]

private theorem no_inv_diffCBlock (cfg : RestFormulaCfg) (axis k : Fin 6)
    (idxGQ idxH02 idxCB base : Nat) (nd : OxI.NNode 6)
    (hnd : nd ∈ (diffCBlock cfg axis k idxGQ idxH02 idxCB base).1) : nd.op ≠ 5 := by
  unfold diffCBlock at hnd; dsimp only at hnd
  rcases List.mem_append.mp hnd with h1 | h2
  · rcases List.mem_append.mp h1 with ha | hb
    · split at ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl|rfl|rfl <;> simp [mk2]
      · split at ha
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl|rfl|rfl <;> simp [mk2]
        · split at ha
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2]
    · split at hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl <;> simp [mk2]
      · cases hb
  · split at h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl|rfl <;> simp [mk2]
    · cases h2

private theorem inv_lt_append_left {p q : List (OxI.NNode 6)} {k : Nat}
    (h : k < p.length) : k < (p ++ q).length := by
  rw [List.length_append]; omega

private theorem no_inv_addDih_term (lm : Bool) (hasCB : Bool) (kVal dIdx accIdx base idxNegG : Nat)
    (cB : OxI.QR) (nd : OxI.NNode 6) (hop : nd.op = 5)
    (hnd : nd ∈ (let wBlk : List (OxI.NNode 6) :=
        if !lm then [mk2 4 20 idxNegG]
        else [mk2 4 kVal 22, mk2 2 21 base, mk2 4 (base + 1) idxNegG]
      let wIdx0 := base + wBlk.length - 1
      let bB := base + wBlk.length
      let (bBlk, wIdx) : List (OxI.NNode 6) × Nat :=
        if hasCB then ([mkc cB, mk2 2 wIdx0 bB], bB + 1) else ([], wIdx0)
      let bM := bB + bBlk.length
      let mBlk : List (OxI.NNode 6) := [mk2 4 dIdx wIdx, mk2 2 accIdx bM]
      wBlk ++ bBlk ++ mBlk)) : False := by
  cases lm <;> cases hasCB <;> dsimp only at hnd <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.append_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hnd <;>
    rcases hnd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc] at hop

private theorem inv_lt_len_mkRestGamma4Nodes (cfg : RestFormulaCfg) (sig : Nat) (sqrts : List OxI.QR)
    (nd : OxI.NNode 6) (hnd : nd ∈ mkRestGamma4Nodes cfg sig sqrts) (hop : nd.op = 5) :
    nd.a < (mkRestGamma4Nodes cfg sig sqrts).length := by
  revert nd hnd hop
  change (fun nodes => ∀ nd ∈ nodes, nd.op = 5 → nd.a < nodes.length) (mkRestGamma4Nodes cfg sig sqrts)
  unfold mkRestGamma4Nodes
  cases hsq : unpackSqrt4 sqrts with | mk s0 s123 =>
  cases s123 with | mk s1 s23 =>
  cases s23 with | mk s2 s3 =>
  dsimp -zeta only
  extract_lets pre mkOneDih b0 b1 b2 b3 b4 b5 t g12 negG head idxAcc0 idxNegG addDihTerm c0 c1 c2 c3 c4 c5 u v cTail
  intro nd hnd hop
  have hpre_len : pre.length = 50 := by unfold pre restPreludeNodes; simp
  have hdx_len : ∀ x1 x2 x3 x4 x5 x6 s c2 c3 b, (restDx4Block x1 x2 x3 x4 x5 x6 s c2 c3 b).length = 9 := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have hmem_dih : ∀ k base, nd ∈ (mkOneDih k base).1 → nd.a < base + (mkOneDih k base).1.length := by
    intro k base hm
    dsimp only [mkOneDih] at hm ⊢
    rcases List.mem_append.mp hm with h1 | h2
    · exact absurd hop (no_inv_restDx4Block _ _ _ _ _ _ _ _ _ _ nd h1)
    · have hlt := inv_lt_len_restDihFromDx4Block _ _ _ _ _ _ _ _ _ nd h2 hop
      rw [List.length_append, hdx_len]; omega
  have hno_add : ∀ k dIdx accIdx base, nd ∈ (addDihTerm k dIdx accIdx base).1 → False :=
    fun k dIdx accIdx base hm => no_inv_addDih_term _ _ _ _ _ _ _ _ nd hop hm
  have hb0 : b0 = pre.length := by rw [hpre_len]
  have hb1 : b1 = b0 + (mkOneDih 0 b0).1.length := rfl
  have hb2 : b2 = b1 + (mkOneDih 1 b1).1.length := rfl
  have hb3 : b3 = b2 + (mkOneDih 2 b2).1.length := rfl
  have hb4 : b4 = b3 + (mkOneDih 3 b3).1.length := rfl
  have hb5 : b5 = b4 + (mkOneDih 4 b4).1.length := rfl
  -- Peel from the right: cTail, bumpBlk, t5..t0, head all have NO op=5 nodes!
  rcases List.mem_append.mp hnd with hnd | hcTail
  · refine inv_lt_append_left ?_
    rcases List.mem_append.mp hnd with hnd | hbump
    · refine inv_lt_append_left ?_
      rcases List.mem_append.mp hnd with hnd | ht5
      · refine inv_lt_append_left ?_
        rcases List.mem_append.mp hnd with hnd | ht4
        · refine inv_lt_append_left ?_
          rcases List.mem_append.mp hnd with hnd | ht3
          · refine inv_lt_append_left ?_
            rcases List.mem_append.mp hnd with hnd | ht2
            · refine inv_lt_append_left ?_
              rcases List.mem_append.mp hnd with hnd | ht1
              · refine inv_lt_append_left ?_
                rcases List.mem_append.mp hnd with hnd | ht0
                · refine inv_lt_append_left ?_
                  rcases List.mem_append.mp hnd with hnd | hhead
                  · refine inv_lt_append_left ?_
                    rcases List.mem_append.mp hnd with hnd | hbd5
                    · refine inv_lt_append_left ?_
                      rcases List.mem_append.mp hnd with hnd | hbd4
                      · refine inv_lt_append_left ?_
                        rcases List.mem_append.mp hnd with hnd | hbd3
                        · refine inv_lt_append_left ?_
                          rcases List.mem_append.mp hnd with hnd | hbd2
                          · refine inv_lt_append_left ?_
                            rcases List.mem_append.mp hnd with hnd | hbd1
                            · refine inv_lt_append_left ?_
                              rcases List.mem_append.mp hnd with hpre | hbd0
                              · exact absurd hop (no_inv_restPreludeNodes _ _ _ _ _ nd hpre)
                              · have hlt := hmem_dih 0 b0 hbd0; rw [List.length_append, ← hb0]; exact hlt
                            · have hlt := hmem_dih 1 b1 hbd1; simp only [List.length_append]; omega
                          · have hlt := hmem_dih 2 b2 hbd2; simp only [List.length_append]; omega
                        · have hlt := hmem_dih 3 b3 hbd3; simp only [List.length_append]; omega
                      · have hlt := hmem_dih 4 b4 hbd4; simp only [List.length_append]; omega
                    · have hlt := hmem_dih 5 b5 hbd5; simp only [List.length_append]; omega
                  · simp only [head, List.mem_cons, List.not_mem_nil, or_false] at hhead
                    rcases hhead with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc] at hop
                · exact False.elim (hno_add _ _ _ _ ht0)
              · exact False.elim (hno_add _ _ _ _ ht1)
            · exact False.elim (hno_add _ _ _ _ ht2)
          · exact False.elim (hno_add _ _ _ _ ht3)
        · exact False.elim (hno_add _ _ _ _ ht4)
      · exact False.elim (hno_add _ _ _ _ ht5)
    · split at hbump
      · cases hbump
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbump
        rcases hbump with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc] at hop
  · dsimp only [cTail] at hcTail
    split at hcTail
    · cases hcTail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcTail
      rcases hcTail with rfl|rfl <;> simp [mk2, mkc] at hop

private theorem inv_lt_len_mkRestDerivNodes (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat)
    (sqrts : List OxI.QR) (nd : OxI.NNode 6)
    (hnd : nd ∈ mkRestDerivNodes axis cfg dihShift sqrts) (hop : nd.op = 5) :
    nd.a < (mkRestDerivNodes axis cfg dihShift sqrts).length := by
  revert nd hnd hop
  change (fun nodes => ∀ nd ∈ nodes, nd.op = 5 → nd.a < nodes.length) (mkRestDerivNodes axis cfg dihShift sqrts)
  unfold mkRestDerivNodes
  cases hsq : unpackSqrt4 sqrts with | mk s0 s123 =>
  cases s123 with | mk s1 s23 =>
  cases s23 with | mk s2 s3 =>
  cases htab : schlafliAxisTable axis with | mk opp t1 =>
  cases t1 with | mk a1 t2 =>
  cases t2 with | mk a2 t3 =>
  cases t3 with | mk da1 t4 =>
  cases t4 with | mk da2 t5 =>
  cases t5 with | mk b1 t6 =>
  cases t6 with | mk b2 t7 =>
  cases t7 with | mk db1 db2 =>
  dsimp -zeta only
  extract_lets needSqrt pre dx0 dx1 dx2 dx3 dx4 dx5 dxIdx g12 csts finOf p0 p1 p2 p3 p4 q0 upsA idxUpsA q1 upsB idxUpsB r algBlk idxAlg sPos dB dIdx u negG mulBlk t coef bumpBlk
  intro nd hnd hop
  have hpre_len : pre.length = 50 := by unfold pre restPreludeNodes; split <;> simp
  have hdx_len : ∀ x1 x2 x3 x4 x5 x6 s c2 c3 b, (restDx4Block x1 x2 x3 x4 x5 x6 s c2 c3 b).length = 9 := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have hups_len : ∀ xa xb xc c4 b, (restUpsBlock xa xb xc c4 b).length = 6 := fun _ _ _ _ _ => rfl
  have hdx0 : dx0.length = 9 := hdx_len _ _ _ _ _ _ _ _ _ _
  have hdx1 : dx1.length = 9 := hdx_len _ _ _ _ _ _ _ _ _ _
  have hdx2 : dx2.length = 9 := hdx_len _ _ _ _ _ _ _ _ _ _
  have hdx3 : dx3.length = 9 := hdx_len _ _ _ _ _ _ _ _ _ _
  have hdx4 : dx4.length = 9 := hdx_len _ _ _ _ _ _ _ _ _ _
  have hdx5 : dx5.length = 9 := hdx_len _ _ _ _ _ _ _ _ _ _
  have hcsts : csts.length = 4 := rfl
  have hupsA : upsA.length = 6 := hups_len _ _ _ _ _
  have hupsB : upsB.length = 6 := hups_len _ _ _ _ _
  have halg_len : algBlk.length = 23 := rfl
  have hp0 : p0 = 108 := rfl
  have hp1 : p1 = p0 + (diffCBlock cfg axis (finOf opp) 104 105 106 p0).1.length := rfl
  have hp2 : p2 = p1 + (diffCBlock cfg axis (finOf a1) 104 105 106 p1).1.length := rfl
  have hp3 : p3 = p2 + (diffCBlock cfg axis (finOf a2) 104 105 106 p2).1.length := rfl
  have hp4 : p4 = p3 + (diffCBlock cfg axis (finOf b1) 104 105 106 p3).1.length := rfl
  have hq0 : q0 = p4 + (diffCBlock cfg axis (finOf b2) 104 105 106 p4).1.length := rfl
  have hq1 : q1 = q0 + 6 := rfl
  have hr : r = q1 + 6 := rfl
  have hsPos : sPos = r + 23 := rfl
  have hidxUpsA : idxUpsA = q0 + 5 := rfl
  have hidxUpsB : idxUpsB = q1 + 5 := rfl
  rcases List.mem_append.mp hnd with hnd | hbump
  · refine inv_lt_append_left ?_
    rcases List.mem_append.mp hnd with hnd | hdih
    · refine inv_lt_append_left ?_
      rcases List.mem_append.mp hnd with hnd | halg
      · rcases List.mem_append.mp hnd with hnd | hupsBm
        · rcases List.mem_append.mp hnd with hnd | hupsAm
          · rcases List.mem_append.mp hnd with hnd | hb2
            · rcases List.mem_append.mp hnd with hnd | hb1
              · rcases List.mem_append.mp hnd with hnd | ha2
                · rcases List.mem_append.mp hnd with hnd | ha1
                  · rcases List.mem_append.mp hnd with hnd | hopp
                    · rcases List.mem_append.mp hnd with hnd | hcstsm
                      · rcases List.mem_append.mp hnd with hnd | hdx5m
                        · rcases List.mem_append.mp hnd with hnd | hdx4m
                          · rcases List.mem_append.mp hnd with hnd | hdx3m
                            · rcases List.mem_append.mp hnd with hnd | hdx2m
                              · rcases List.mem_append.mp hnd with hnd | hdx1m
                                · rcases List.mem_append.mp hnd with hpre | hdx0m
                                  · exact absurd hop (no_inv_restPreludeNodes _ _ _ _ _ nd hpre)
                                  · exact absurd hop (no_inv_restDx4Block _ _ _ _ _ _ _ _ _ _ nd hdx0m)
                                · exact absurd hop (no_inv_restDx4Block _ _ _ _ _ _ _ _ _ _ nd hdx1m)
                              · exact absurd hop (no_inv_restDx4Block _ _ _ _ _ _ _ _ _ _ nd hdx2m)
                            · exact absurd hop (no_inv_restDx4Block _ _ _ _ _ _ _ _ _ _ nd hdx3m)
                          · exact absurd hop (no_inv_restDx4Block _ _ _ _ _ _ _ _ _ _ nd hdx4m)
                        · exact absurd hop (no_inv_restDx4Block _ _ _ _ _ _ _ _ _ _ nd hdx5m)
                      · simp only [csts, List.mem_cons, List.not_mem_nil, or_false] at hcstsm
                        rcases hcstsm with rfl|rfl|rfl|rfl <;> simp [mkc] at hop
                    · exact absurd hop (no_inv_diffCBlock _ _ _ _ _ _ _ nd hopp)
                  · exact absurd hop (no_inv_diffCBlock _ _ _ _ _ _ _ nd ha1)
                · exact absurd hop (no_inv_diffCBlock _ _ _ _ _ _ _ nd ha2)
              · exact absurd hop (no_inv_diffCBlock _ _ _ _ _ _ _ nd hb1)
            · exact absurd hop (no_inv_diffCBlock _ _ _ _ _ _ _ nd hb2)
          · exact absurd hop (no_inv_restUpsBlock _ _ _ _ _ nd hupsAm)
        · exact absurd hop (no_inv_restUpsBlock _ _ _ _ _ nd hupsBm)
      · simp only [algBlk, List.mem_cons, List.not_mem_nil, or_false] at halg
        rcases halg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [mk2] at hop ⊢
        · simp only [List.length_append, hpre_len, hdx0, hdx1, hdx2, hdx3, hdx4, hdx5, hcsts, hupsA, hupsB, halg_len]; omega
        · simp only [List.length_append, hpre_len, hdx0, hdx1, hdx2, hdx3, hdx4, hdx5, hcsts, hupsA, hupsB, halg_len]; omega
    · split at hdih
      · cases hdih
      · rename_i hlm
        rw [if_neg hlm]
        rcases List.mem_append.mp hdih with hdB | hmul
        · have hlt := inv_lt_len_restDihFromDx4Block _ _ _ _ _ _ _ _ _ nd hdB hop
          have hdB_len : dB.length = (restDihFromDx4Block (↑axis) (dxIdx opp) 49 12 13 17 18 (dihShift % 4) sPos).length := rfl
          simp only [List.length_append, hpre_len, hdx0, hdx1, hdx2, hdx3, hdx4, hdx5, hcsts, hupsA, hupsB, halg_len] at hlt ⊢
          omega
        · simp only [mulBlk, List.mem_cons, List.not_mem_nil, or_false] at hmul
          rcases hmul with rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc] at hop
  · dsimp only [bumpBlk] at hbump
    split at hbump
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbump
      rcases hbump with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mk2, mkc] at hop
    · cases hbump

private theorem fold_mkRestGamma4BallNodes_vocab (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (sig : Nat) (sqrts : List OxI.QR) (nd : OxI.NNode 6)
    (hnd : nd ∈ mkRestGamma4BallNodes cfg cBall sig sqrts) : nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkRestGamma4BallNodes at hnd; dsimp only at hnd
  rcases List.mem_append.mp hnd with h1 | h2
  · exact mkRestGamma4Nodes_vocab cfg sig sqrts nd h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Or.inl (by simp [mk2, mkc])

private theorem fold_mkRestDerivBallNodes_vocab (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (dihShift : Nat) (sqrts : List OxI.QR) (nd : OxI.NNode 6)
    (hnd : nd ∈ mkRestDerivBallNodes axis cfg cBall dihShift sqrts) : nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkRestDerivBallNodes at hnd; dsimp only at hnd
  rcases List.mem_append.mp hnd with h1 | h2
  · exact mkRestDerivNodes_vocab axis cfg dihShift sqrts nd h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl|rfl|rfl|rfl|rfl <;> exact Or.inl (by simp [mk2, mkc])

private theorem fold_step_c (q : OxI.QR) (rest : List (OxI.NNode 6))
    (l : List ((Fin 6 → ℝ) → ℝ)) :
    FoldI evalOxFunI (mkc q :: rest) l = FoldI evalOxFunI rest ((fun _ => (qrToQ q : ℝ)) :: l) := rfl

private theorem fold_step_add (i j : Nat) (fi fj : (Fin 6 → ℝ) → ℝ)
    (rest : List (OxI.NNode 6)) (l : List ((Fin 6 → ℝ) → ℝ))
    (hi : idxGetG l i = some fi) (hj : idxGetG l j = some fj) :
    FoldI evalOxFunI (mk2 2 i j :: rest) l = FoldI evalOxFunI rest ((fun x => fi x + fj x) :: l) := by
  simp [FoldI, evalOxFunI, evalOxFun, mk2, hi, hj]

private theorem fold_step_sub (i j : Nat) (fi fj : (Fin 6 → ℝ) → ℝ)
    (rest : List (OxI.NNode 6)) (l : List ((Fin 6 → ℝ) → ℝ))
    (hi : idxGetG l i = some fi) (hj : idxGetG l j = some fj) :
    FoldI evalOxFunI (mk2 3 i j :: rest) l = FoldI evalOxFunI rest ((fun x => fi x - fj x) :: l) := by
  simp [FoldI, evalOxFunI, evalOxFun, mk2, hi, hj]

private theorem fold_step_mul (i j : Nat) (fi fj : (Fin 6 → ℝ) → ℝ)
    (rest : List (OxI.NNode 6)) (l : List ((Fin 6 → ℝ) → ℝ))
    (hi : idxGetG l i = some fi) (hj : idxGetG l j = some fj) :
    FoldI evalOxFunI (mk2 4 i j :: rest) l = FoldI evalOxFunI rest ((fun x => fi x * fj x) :: l) := by
  simp [FoldI, evalOxFunI, evalOxFun, mk2, hi, hj]

private theorem mkRestGamma4Nodes_prefix (cfg : RestFormulaCfg) (sig : Nat) (sqrts : List OxI.QR) :
    ∃ q, mkRestGamma4Nodes cfg sig sqrts =
      restPreludeNodes true (unpackSqrt4 sqrts).1 (unpackSqrt4 sqrts).2.1
        (unpackSqrt4 sqrts).2.2.1 (unpackSqrt4 sqrts).2.2.2 ++ q := by
  unfold mkRestGamma4Nodes
  cases hsq : unpackSqrt4 sqrts with | mk s0 s123 =>
  cases s123 with | mk s1 s23 =>
  cases s23 with | mk s2 s3 =>
  dsimp -zeta only
  extract_lets pre mkOneDih b0 b1 b2 b3 b4 b5 t g12 negG head idxAcc0 idxNegG addDihTerm c0 c1 c2 c3 c4 c5 u v cTail
  exact ⟨_, by simp only [List.append_assoc]; rfl⟩

private theorem mkRestDerivNodes_prefix (axis : Fin 6) (cfg : RestFormulaCfg)
    (hlm_ax : cfg.lmMask axis = true) (dihShift : Nat) (sqrts : List OxI.QR) :
    ∃ q, mkRestDerivNodes axis cfg dihShift sqrts =
      restPreludeNodes true (unpackSqrt4 sqrts).1 (unpackSqrt4 sqrts).2.1
        (unpackSqrt4 sqrts).2.2.1 (unpackSqrt4 sqrts).2.2.2 ++ q := by
  unfold mkRestDerivNodes
  cases hsq : unpackSqrt4 sqrts with | mk s0 s123 =>
  cases s123 with | mk s1 s23 =>
  cases s23 with | mk s2 s3 =>
  cases htab : schlafliAxisTable axis with | mk opp t1 =>
  cases t1 with | mk a1 t2 =>
  cases t2 with | mk a2 t3 =>
  cases t3 with | mk da1 t4 =>
  cases t4 with | mk da2 t5 =>
  cases t5 with | mk b1 t6 =>
  cases t6 with | mk b2 t7 =>
  cases t7 with | mk db1 db2 =>
  dsimp -zeta only
  extract_lets needSqrt pre dx0 dx1 dx2 dx3 dx4 dx5 dxIdx g12 csts finOf p0 p1 p2 p3 p4 q0 upsA idxUpsA q1 upsB idxUpsB r algBlk idxAlg sPos
  have hns : needSqrt = true := by simp [needSqrt, hlm_ax]
  exact ⟨_, by simp only [pre, hns, List.append_assoc]; rfl⟩

private def ballGamma4Tail (cBall : OxI.QR) (b : Nat) : List (OxI.NNode 6) :=
  [ mkc ⟨6627, 2499⟩, mkc ⟨15397, 6249⟩, mk2 3 b 0, mk2 3 0 (b + 1), mk2 4 (b + 2) (b + 3),
    mk2 3 1 14, mk2 4 (b + 5) (b + 5), mk2 3 2 14, mk2 4 (b + 7) (b + 7),
    mk2 3 3 14, mk2 4 (b + 9) (b + 9), mk2 3 4 14, mk2 4 (b + 11) (b + 11),
    mk2 3 5 14, mk2 4 (b + 13) (b + 13), mk2 2 (b + 6) (b + 8), mk2 2 (b + 15) (b + 10),
    mk2 2 (b + 16) (b + 12), mk2 2 (b + 17) (b + 14), mk2 3 (b + 4) (b + 18),
    mkc cBall, mk2 4 (b + 19) (b + 20), mk2 2 (b - 1) (b + 21) ]

private theorem fold_append_ballGamma4 (g4 : List (OxI.NNode 6)) (cBall : OxI.QR)
    (f0 : (Fin 6 → ℝ) → ℝ) (fs0 : List ((Fin 6 → ℝ) → ℝ))
    (hfold0 : FoldI evalOxFunI g4 [] = some (f0 :: fs0))
    (hy : ∀ i : Fin 6, idxGetG (f0 :: fs0) i.val = some (fun x => x i))
    (h14 : idxGetG (f0 :: fs0) 14 = some (fun _ => (2 : ℝ)))
    (hb_ge : 50 ≤ (f0 :: fs0).length) :
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (g4 ++ ballGamma4Tail cBall g4.length) [] = some (ff :: fs) ∧
      (∀ k < g4.length, idxGetG (ff :: fs) k = idxGetG (f0 :: fs0) k) ∧
      (∀ x, ff x = f0 x + (qrToQ cBall : ℝ) *
        ((6627 / 2500 - x 0) * (x 0 - 15397 / 6250) -
          ((x 1 - 2) * (x 1 - 2) + (x 2 - 2) * (x 2 - 2) + (x 3 - 2) * (x 3 - 2) +
           (x 4 - 2) * (x 4 - 2) + (x 5 - 2) * (x 5 - 2)))) := by
  set acc := f0 :: fs0
  set b := g4.length
  have hlen : acc.length = b := by
    have h := foldI_len_ox g4 [] acc hfold0; simpa using h
  have htop : idxGetG acc (b - 1) = some f0 := by
    rw [← hlen]; change idxGetG (f0 :: fs0) ((f0 :: fs0).length - 1) = some f0
    simp [idxGetG, nthOptG]
  have hq_hp : (qrToQ ⟨6627, 2499⟩ : ℝ) = 6627 / 2500 := by
    simp only [qrToQ_def]; norm_num
  have hq_hm : (qrToQ ⟨15397, 6249⟩ : ℝ) = 15397 / 6250 := by
    simp only [qrToQ_def]; norm_num
  have hy_lt : ∀ i : Fin 6, i.val < b := fun i => by have := i.isLt; omega
  have h14_lt : 14 < b := by omega
  have hbm1_lt : b - 1 < b := by omega
  have hadd_lt : ∀ k m, k < b → k < b + m := fun _ _ h => Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  have hb_add_lt : ∀ m1 m2, m1 < m2 → b + m1 < b + m2 := fun _ _ h => Nat.add_lt_add_left h b
  have hb_lt_add : ∀ m, 0 < m → b < b + m := fun _ h => Nat.lt_add_of_pos_right h
  let v0 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ ⟨6627, 2499⟩ : ℝ)
  let v1 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ ⟨15397, 6249⟩ : ℝ)
  let v2 : (Fin 6 → ℝ) → ℝ := fun x => v0 x - x 0
  let v3 : (Fin 6 → ℝ) → ℝ := fun x => x 0 - v1 x
  let v4 : (Fin 6 → ℝ) → ℝ := fun x => v2 x * v3 x
  let v5 : (Fin 6 → ℝ) → ℝ := fun x => x 1 - 2
  let v6 : (Fin 6 → ℝ) → ℝ := fun x => v5 x * v5 x
  let v7 : (Fin 6 → ℝ) → ℝ := fun x => x 2 - 2
  let v8 : (Fin 6 → ℝ) → ℝ := fun x => v7 x * v7 x
  let v9 : (Fin 6 → ℝ) → ℝ := fun x => x 3 - 2
  let v10 : (Fin 6 → ℝ) → ℝ := fun x => v9 x * v9 x
  let v11 : (Fin 6 → ℝ) → ℝ := fun x => x 4 - 2
  let v12 : (Fin 6 → ℝ) → ℝ := fun x => v11 x * v11 x
  let v13 : (Fin 6 → ℝ) → ℝ := fun x => x 5 - 2
  let v14 : (Fin 6 → ℝ) → ℝ := fun x => v13 x * v13 x
  let v15 : (Fin 6 → ℝ) → ℝ := fun x => v6 x + v8 x
  let v16 : (Fin 6 → ℝ) → ℝ := fun x => v15 x + v10 x
  let v17 : (Fin 6 → ℝ) → ℝ := fun x => v16 x + v12 x
  let v18 : (Fin 6 → ℝ) → ℝ := fun x => v17 x + v14 x
  let v19 : (Fin 6 → ℝ) → ℝ := fun x => v4 x - v18 x
  let v20 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cBall : ℝ)
  let v21 : (Fin 6 → ℝ) → ℝ := fun x => v19 x * v20 x
  let ff  : (Fin 6 → ℝ) → ℝ := fun x => f0 x + v21 x
  have push : ∀ (v : (Fin 6 → ℝ) → ℝ) (l : List ((Fin 6 → ℝ) → ℝ)) (m : Nat),
      l.length = m → (v :: l).length = m + 1 ∧ idxGetG (v :: l) m = some v ∧
      ∀ k < m, idxGetG (v :: l) k = idxGetG l k := fun v l m hm =>
    ⟨by simp [hm], by rw [← hm]; exact idxGetG_cons_top v l,
     fun k hk => idxGetG_cons_old v l k (by omega)⟩
  set l0 := v0 :: acc;   obtain ⟨hl0, hg0, ho0⟩ := push v0 acc b hlen
  set l1 := v1 :: l0;    obtain ⟨hl1, hg1, ho1⟩ := push v1 l0 (b + 1) hl0
  set l2 := v2 :: l1;    obtain ⟨hl2, hg2, ho2⟩ := push v2 l1 (b + 2) hl1
  set l3 := v3 :: l2;    obtain ⟨hl3, hg3, ho3⟩ := push v3 l2 (b + 3) hl2
  set l4 := v4 :: l3;    obtain ⟨hl4, hg4, ho4⟩ := push v4 l3 (b + 4) hl3
  set l5 := v5 :: l4;    obtain ⟨hl5, hg5, ho5⟩ := push v5 l4 (b + 5) hl4
  set l6 := v6 :: l5;    obtain ⟨hl6, hg6, ho6⟩ := push v6 l5 (b + 6) hl5
  set l7 := v7 :: l6;    obtain ⟨hl7, hg7, ho7⟩ := push v7 l6 (b + 7) hl6
  set l8 := v8 :: l7;    obtain ⟨hl8, hg8, ho8⟩ := push v8 l7 (b + 8) hl7
  set l9 := v9 :: l8;    obtain ⟨hl9, hg9, ho9⟩ := push v9 l8 (b + 9) hl8
  set l10 := v10 :: l9;  obtain ⟨hl10, hg10, ho10⟩ := push v10 l9 (b + 10) hl9
  set l11 := v11 :: l10; obtain ⟨hl11, hg11, ho11⟩ := push v11 l10 (b + 11) hl10
  set l12 := v12 :: l11; obtain ⟨hl12, hg12, ho12⟩ := push v12 l11 (b + 12) hl11
  set l13 := v13 :: l12; obtain ⟨hl13, hg13, ho13⟩ := push v13 l12 (b + 13) hl12
  set l14 := v14 :: l13; obtain ⟨hl14, hg14, ho14⟩ := push v14 l13 (b + 14) hl13
  set l15 := v15 :: l14; obtain ⟨hl15, hg15, ho15⟩ := push v15 l14 (b + 15) hl14
  set l16 := v16 :: l15; obtain ⟨hl16, hg16, ho16⟩ := push v16 l15 (b + 16) hl15
  set l17 := v17 :: l16; obtain ⟨hl17, hg17, ho17⟩ := push v17 l16 (b + 17) hl16
  set l18 := v18 :: l17; obtain ⟨hl18, hg18, ho18⟩ := push v18 l17 (b + 18) hl17
  set l19 := v19 :: l18; obtain ⟨hl19, hg19, ho19⟩ := push v19 l18 (b + 19) hl18
  set l20 := v20 :: l19; obtain ⟨hl20, hg20, ho20⟩ := push v20 l19 (b + 20) hl19
  set l21 := v21 :: l20; obtain ⟨hl21, hg21, ho21⟩ := push v21 l20 (b + 21) hl20
  have htail : FoldI evalOxFunI (ballGamma4Tail cBall b) acc = some (ff :: l21) := by
    unfold ballGamma4Tail
    rw [fold_step_c, fold_step_c]
    rw [fold_step_sub b 0 v0 (fun x => x 0) _ l1
      (by rw [ho1 b (hb_lt_add 1 (by decide)), hg0])
      (by rw [ho1 0 (hadd_lt 0 1 (hy_lt 0)), ho0 0 (hy_lt 0)]; exact hy 0)]
    rw [fold_step_sub 0 (b + 1) (fun x => x 0) v1 _ l2
      (by rw [ho2 0 (hadd_lt 0 2 (hy_lt 0)), ho1 0 (hadd_lt 0 1 (hy_lt 0)), ho0 0 (hy_lt 0)]; exact hy 0)
      (by rw [ho2 (b + 1) (hb_add_lt 1 2 (by decide)), hg1])]
    rw [fold_step_mul (b + 2) (b + 3) v2 v3 _ l3
      (by rw [ho3 (b + 2) (hb_add_lt 2 3 (by decide)), hg2]) hg3]
    rw [fold_step_sub 1 14 (fun x => x 1) (fun _ => 2) _ l4
      (by rw [ho4 1 (hadd_lt 1 4 (hy_lt 1)), ho3 1 (hadd_lt 1 3 (hy_lt 1)), ho2 1 (hadd_lt 1 2 (hy_lt 1)), ho1 1 (hadd_lt 1 1 (hy_lt 1)), ho0 1 (hy_lt 1)]; exact hy 1)
      (by rw [ho4 14 (hadd_lt 14 4 h14_lt), ho3 14 (hadd_lt 14 3 h14_lt), ho2 14 (hadd_lt 14 2 h14_lt), ho1 14 (hadd_lt 14 1 h14_lt), ho0 14 h14_lt]; exact h14)]
    rw [fold_step_mul (b + 5) (b + 5) v5 v5 _ l5 hg5 hg5]
    rw [fold_step_sub 2 14 (fun x => x 2) (fun _ => 2) _ l6
      (by rw [ho6 2 (hadd_lt 2 6 (hy_lt 2)), ho5 2 (hadd_lt 2 5 (hy_lt 2)), ho4 2 (hadd_lt 2 4 (hy_lt 2)), ho3 2 (hadd_lt 2 3 (hy_lt 2)), ho2 2 (hadd_lt 2 2 (hy_lt 2)), ho1 2 (hadd_lt 2 1 (hy_lt 2)), ho0 2 (hy_lt 2)]; exact hy 2)
      (by rw [ho6 14 (hadd_lt 14 6 h14_lt), ho5 14 (hadd_lt 14 5 h14_lt), ho4 14 (hadd_lt 14 4 h14_lt), ho3 14 (hadd_lt 14 3 h14_lt), ho2 14 (hadd_lt 14 2 h14_lt), ho1 14 (hadd_lt 14 1 h14_lt), ho0 14 h14_lt]; exact h14)]
    rw [fold_step_mul (b + 7) (b + 7) v7 v7 _ l7 hg7 hg7]
    rw [fold_step_sub 3 14 (fun x => x 3) (fun _ => 2) _ l8
      (by rw [ho8 3 (hadd_lt 3 8 (hy_lt 3)), ho7 3 (hadd_lt 3 7 (hy_lt 3)), ho6 3 (hadd_lt 3 6 (hy_lt 3)), ho5 3 (hadd_lt 3 5 (hy_lt 3)), ho4 3 (hadd_lt 3 4 (hy_lt 3)), ho3 3 (hadd_lt 3 3 (hy_lt 3)), ho2 3 (hadd_lt 3 2 (hy_lt 3)), ho1 3 (hadd_lt 3 1 (hy_lt 3)), ho0 3 (hy_lt 3)]; exact hy 3)
      (by rw [ho8 14 (hadd_lt 14 8 h14_lt), ho7 14 (hadd_lt 14 7 h14_lt), ho6 14 (hadd_lt 14 6 h14_lt), ho5 14 (hadd_lt 14 5 h14_lt), ho4 14 (hadd_lt 14 4 h14_lt), ho3 14 (hadd_lt 14 3 h14_lt), ho2 14 (hadd_lt 14 2 h14_lt), ho1 14 (hadd_lt 14 1 h14_lt), ho0 14 h14_lt]; exact h14)]
    rw [fold_step_mul (b + 9) (b + 9) v9 v9 _ l9 hg9 hg9]
    rw [fold_step_sub 4 14 (fun x => x 4) (fun _ => 2) _ l10
      (by rw [ho10 4 (hadd_lt 4 10 (hy_lt 4)), ho9 4 (hadd_lt 4 9 (hy_lt 4)), ho8 4 (hadd_lt 4 8 (hy_lt 4)), ho7 4 (hadd_lt 4 7 (hy_lt 4)), ho6 4 (hadd_lt 4 6 (hy_lt 4)), ho5 4 (hadd_lt 4 5 (hy_lt 4)), ho4 4 (hadd_lt 4 4 (hy_lt 4)), ho3 4 (hadd_lt 4 3 (hy_lt 4)), ho2 4 (hadd_lt 4 2 (hy_lt 4)), ho1 4 (hadd_lt 4 1 (hy_lt 4)), ho0 4 (hy_lt 4)]; exact hy 4)
      (by rw [ho10 14 (hadd_lt 14 10 h14_lt), ho9 14 (hadd_lt 14 9 h14_lt), ho8 14 (hadd_lt 14 8 h14_lt), ho7 14 (hadd_lt 14 7 h14_lt), ho6 14 (hadd_lt 14 6 h14_lt), ho5 14 (hadd_lt 14 5 h14_lt), ho4 14 (hadd_lt 14 4 h14_lt), ho3 14 (hadd_lt 14 3 h14_lt), ho2 14 (hadd_lt 14 2 h14_lt), ho1 14 (hadd_lt 14 1 h14_lt), ho0 14 h14_lt]; exact h14)]
    rw [fold_step_mul (b + 11) (b + 11) v11 v11 _ l11 hg11 hg11]
    rw [fold_step_sub 5 14 (fun x => x 5) (fun _ => 2) _ l12
      (by rw [ho12 5 (hadd_lt 5 12 (hy_lt 5)), ho11 5 (hadd_lt 5 11 (hy_lt 5)), ho10 5 (hadd_lt 5 10 (hy_lt 5)), ho9 5 (hadd_lt 5 9 (hy_lt 5)), ho8 5 (hadd_lt 5 8 (hy_lt 5)), ho7 5 (hadd_lt 5 7 (hy_lt 5)), ho6 5 (hadd_lt 5 6 (hy_lt 5)), ho5 5 (hadd_lt 5 5 (hy_lt 5)), ho4 5 (hadd_lt 5 4 (hy_lt 5)), ho3 5 (hadd_lt 5 3 (hy_lt 5)), ho2 5 (hadd_lt 5 2 (hy_lt 5)), ho1 5 (hadd_lt 5 1 (hy_lt 5)), ho0 5 (hy_lt 5)]; exact hy 5)
      (by rw [ho12 14 (hadd_lt 14 12 h14_lt), ho11 14 (hadd_lt 14 11 h14_lt), ho10 14 (hadd_lt 14 10 h14_lt), ho9 14 (hadd_lt 14 9 h14_lt), ho8 14 (hadd_lt 14 8 h14_lt), ho7 14 (hadd_lt 14 7 h14_lt), ho6 14 (hadd_lt 14 6 h14_lt), ho5 14 (hadd_lt 14 5 h14_lt), ho4 14 (hadd_lt 14 4 h14_lt), ho3 14 (hadd_lt 14 3 h14_lt), ho2 14 (hadd_lt 14 2 h14_lt), ho1 14 (hadd_lt 14 1 h14_lt), ho0 14 h14_lt]; exact h14)]
    rw [fold_step_mul (b + 13) (b + 13) v13 v13 _ l13 hg13 hg13]
    rw [fold_step_add (b + 6) (b + 8) v6 v8 _ l14
      (by rw [ho14 (b + 6) (hb_add_lt 6 14 (by decide)), ho13 (b + 6) (hb_add_lt 6 13 (by decide)), ho12 (b + 6) (hb_add_lt 6 12 (by decide)), ho11 (b + 6) (hb_add_lt 6 11 (by decide)), ho10 (b + 6) (hb_add_lt 6 10 (by decide)), ho9 (b + 6) (hb_add_lt 6 9 (by decide)), ho8 (b + 6) (hb_add_lt 6 8 (by decide)), ho7 (b + 6) (hb_add_lt 6 7 (by decide)), hg6])
      (by rw [ho14 (b + 8) (hb_add_lt 8 14 (by decide)), ho13 (b + 8) (hb_add_lt 8 13 (by decide)), ho12 (b + 8) (hb_add_lt 8 12 (by decide)), ho11 (b + 8) (hb_add_lt 8 11 (by decide)), ho10 (b + 8) (hb_add_lt 8 10 (by decide)), ho9 (b + 8) (hb_add_lt 8 9 (by decide)), hg8])]
    rw [fold_step_add (b + 15) (b + 10) v15 v10 _ l15 hg15
      (by rw [ho15 (b + 10) (hb_add_lt 10 15 (by decide)), ho14 (b + 10) (hb_add_lt 10 14 (by decide)), ho13 (b + 10) (hb_add_lt 10 13 (by decide)), ho12 (b + 10) (hb_add_lt 10 12 (by decide)), ho11 (b + 10) (hb_add_lt 10 11 (by decide)), hg10])]
    rw [fold_step_add (b + 16) (b + 12) v16 v12 _ l16 hg16
      (by rw [ho16 (b + 12) (hb_add_lt 12 16 (by decide)), ho15 (b + 12) (hb_add_lt 12 15 (by decide)), ho14 (b + 12) (hb_add_lt 12 14 (by decide)), ho13 (b + 12) (hb_add_lt 12 13 (by decide)), hg12])]
    rw [fold_step_add (b + 17) (b + 14) v17 v14 _ l17 hg17
      (by rw [ho17 (b + 14) (hb_add_lt 14 17 (by decide)), ho16 (b + 14) (hb_add_lt 14 16 (by decide)), ho15 (b + 14) (hb_add_lt 14 15 (by decide)), hg14])]
    rw [fold_step_sub (b + 4) (b + 18) v4 v18 _ l18
      (by rw [ho18 (b + 4) (hb_add_lt 4 18 (by decide)), ho17 (b + 4) (hb_add_lt 4 17 (by decide)), ho16 (b + 4) (hb_add_lt 4 16 (by decide)), ho15 (b + 4) (hb_add_lt 4 15 (by decide)), ho14 (b + 4) (hb_add_lt 4 14 (by decide)), ho13 (b + 4) (hb_add_lt 4 13 (by decide)), ho12 (b + 4) (hb_add_lt 4 12 (by decide)), ho11 (b + 4) (hb_add_lt 4 11 (by decide)), ho10 (b + 4) (hb_add_lt 4 10 (by decide)), ho9 (b + 4) (hb_add_lt 4 9 (by decide)), ho8 (b + 4) (hb_add_lt 4 8 (by decide)), ho7 (b + 4) (hb_add_lt 4 7 (by decide)), ho6 (b + 4) (hb_add_lt 4 6 (by decide)), ho5 (b + 4) (hb_add_lt 4 5 (by decide)), hg4])
      hg18]
    rw [fold_step_c]
    rw [fold_step_mul (b + 19) (b + 20) v19 v20 _ l20 (by rw [ho20 (b + 19) (hb_add_lt 19 20 (by decide)), hg19]) hg20]
    rw [fold_step_add (b - 1) (b + 21) f0 v21 _ l21
      (by rw [ho21 (b - 1) (hadd_lt (b - 1) 21 hbm1_lt), ho20 (b - 1) (hadd_lt (b - 1) 20 hbm1_lt), ho19 (b - 1) (hadd_lt (b - 1) 19 hbm1_lt), ho18 (b - 1) (hadd_lt (b - 1) 18 hbm1_lt), ho17 (b - 1) (hadd_lt (b - 1) 17 hbm1_lt), ho16 (b - 1) (hadd_lt (b - 1) 16 hbm1_lt), ho15 (b - 1) (hadd_lt (b - 1) 15 hbm1_lt), ho14 (b - 1) (hadd_lt (b - 1) 14 hbm1_lt), ho13 (b - 1) (hadd_lt (b - 1) 13 hbm1_lt), ho12 (b - 1) (hadd_lt (b - 1) 12 hbm1_lt), ho11 (b - 1) (hadd_lt (b - 1) 11 hbm1_lt), ho10 (b - 1) (hadd_lt (b - 1) 10 hbm1_lt), ho9 (b - 1) (hadd_lt (b - 1) 9 hbm1_lt), ho8 (b - 1) (hadd_lt (b - 1) 8 hbm1_lt), ho7 (b - 1) (hadd_lt (b - 1) 7 hbm1_lt), ho6 (b - 1) (hadd_lt (b - 1) 6 hbm1_lt), ho5 (b - 1) (hadd_lt (b - 1) 5 hbm1_lt), ho4 (b - 1) (hadd_lt (b - 1) 4 hbm1_lt), ho3 (b - 1) (hadd_lt (b - 1) 3 hbm1_lt), ho2 (b - 1) (hadd_lt (b - 1) 2 hbm1_lt), ho1 (b - 1) (hadd_lt (b - 1) 1 hbm1_lt), ho0 (b - 1) hbm1_lt]; exact htop)
      hg21]
    rfl
  refine ⟨ff, l21, ?_, fun k hk => foldI_idx_preserve_ox _ acc (ff :: l21) htail k (by rw [hlen]; exact hk), fun x => ?_⟩
  · rw [fold_append, hfold0]; exact htail
  · dsimp only [ff, v21, v20, v19, v18, v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2, v1, v0]
    rw [hq_hp, hq_hm]; ring

private def ballDerivTail (axis : Fin 6) (cBall : OxI.QR) (b : Nat) : List (OxI.NNode 6) :=
  [ mk2 3 axis.val 14, mkc (cBall.mul ⟨2, 0⟩), mk2 4 b (b + 1), mk2 4 48 (b + 2), mk2 3 (b - 1) (b + 3) ]

private theorem fold_append_ballDeriv (axis : Fin 6) (d : List (OxI.NNode 6)) (cBall : OxI.QR)
    (f0 fsD : (Fin 6 → ℝ) → ℝ) (fs0 : List ((Fin 6 → ℝ) → ℝ))
    (hfold0 : FoldI evalOxFunI d [] = some (f0 :: fs0))
    (hy_ax : idxGetG (f0 :: fs0) axis.val = some (fun x => x axis))
    (h14 : idxGetG (f0 :: fs0) 14 = some (fun _ => (2 : ℝ)))
    (h48 : idxGetG (f0 :: fs0) 48 = some fsD)
    (hb_ge : 50 ≤ (f0 :: fs0).length) :
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (d ++ ballDerivTail axis cBall d.length) [] = some (ff :: fs) ∧
      (∀ k < d.length, idxGetG (ff :: fs) k = idxGetG (f0 :: fs0) k) ∧
      (∀ x, ff x = f0 x - fsD x * ((x axis - 2) * (2 * (qrToQ cBall : ℝ)))) := by
  set acc := f0 :: fs0
  set b := d.length
  have hlen : acc.length = b := by
    have h := foldI_len_ox d [] acc hfold0; simpa using h
  have htop : idxGetG acc (b - 1) = some f0 := by
    rw [← hlen]; change idxGetG (f0 :: fs0) ((f0 :: fs0).length - 1) = some f0
    simp [idxGetG, nthOptG]
  let v0 : (Fin 6 → ℝ) → ℝ := fun x => x axis - 2
  let v1 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ (cBall.mul ⟨2, 0⟩) : ℝ)
  let v2 : (Fin 6 → ℝ) → ℝ := fun x => v0 x * v1 x
  let v3 : (Fin 6 → ℝ) → ℝ := fun x => fsD x * v2 x
  let ff : (Fin 6 → ℝ) → ℝ := fun x => f0 x - v3 x
  have push : ∀ (v : (Fin 6 → ℝ) → ℝ) (l : List ((Fin 6 → ℝ) → ℝ)) (m : Nat),
      l.length = m → (v :: l).length = m + 1 ∧ idxGetG (v :: l) m = some v ∧
      ∀ k < m, idxGetG (v :: l) k = idxGetG l k := fun v l m hm =>
    ⟨by simp [hm], by rw [← hm]; exact idxGetG_cons_top v l,
     fun k hk => idxGetG_cons_old v l k (by omega)⟩
  set l0 := v0 :: acc; obtain ⟨hl0, hg0, ho0⟩ := push v0 acc b hlen
  set l1 := v1 :: l0;  obtain ⟨hl1, hg1, ho1⟩ := push v1 l0 (b + 1) hl0
  set l2 := v2 :: l1;  obtain ⟨hl2, hg2, ho2⟩ := push v2 l1 (b + 2) hl1
  set l3 := v3 :: l2;  obtain ⟨hl3, hg3, ho3⟩ := push v3 l2 (b + 3) hl2
  have htail : FoldI evalOxFunI (ballDerivTail axis cBall b) acc = some (ff :: l3) := by
    unfold ballDerivTail
    rw [fold_step_sub axis.val 14 (fun x => x axis) (fun _ => 2) _ acc hy_ax h14]
    rw [fold_step_c]
    rw [fold_step_mul b (b + 1) v0 v1 _ l1 (by rw [ho1 b (by omega), hg0]) hg1]
    rw [fold_step_mul 48 (b + 2) fsD v2 _ l2
      (by rw [ho2 48 (by omega), ho1 48 (by omega), ho0 48 (by omega)]; exact h48) hg2]
    rw [fold_step_sub (b - 1) (b + 3) f0 v3 _ l3
      (by rw [ho3 (b - 1) (by omega), ho2 (b - 1) (by omega), ho1 (b - 1) (by omega), ho0 (b - 1) (by omega)]; exact htop)
      hg3]
    rfl
  have h2c : (qrToQ (cBall.mul ⟨2, 0⟩) : ℝ) = 2 * (qrToQ cBall : ℝ) := by
    unfold OxI.QR.mul; simp only [qrToQ_def]
    simp only [Int.cast_mul, Int.cast_ofNat]
    push_cast
    rw [show (cBall.d + 1) * 1 - 1 = cBall.d from by omega]
    ring
  refine ⟨ff, l3, ?_, fun k hk => foldI_idx_preserve_ox _ acc (ff :: l3) htail k (by omega), fun x => ?_⟩
  · rw [fold_append, hfold0]; exact htail
  · dsimp only [ff, v3, v2, v1, v0]; rw [h2c]

theorem fold_mkRestGamma4BallNodes (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (sig : Nat) (sqrts : List OxI.QR) :
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (mkRestGamma4BallNodes cfg cBall sig sqrts) [] = some (ff :: fs) ∧
      (∀ x, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        (∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) →
        InvPosCond (mkRestGamma4BallNodes cfg cBall sig sqrts) (ff :: fs) x →
        ff x = restGamma4BallTarget cfg (qrToQ cBall : ℝ) x) := by
  obtain ⟨f0, fs0, hfold0, hfeq0⟩ := fold_mkRestGamma4Nodes cfg sig sqrts
  obtain ⟨q_rest, hq_rest⟩ := mkRestGamma4Nodes_prefix cfg sig sqrts
  obtain ⟨acc0, _, _, _, hpre, hpre_len, hy_pre, _, _, _, h14_pre, _⟩ :=
    fold_restPreludeNodes true (unpackSqrt4 sqrts).1 (unpackSqrt4 sqrts).2.1
      (unpackSqrt4 sqrts).2.2.1 (unpackSqrt4 sqrts).2.2.2
  have hpres : ∀ k < 50, idxGetG (f0 :: fs0) k = idxGetG acc0 k := fun k hk =>
    foldI_prefix_preserve_ox hpre (by rw [← hq_rest]; exact hfold0) k (by omega)
  have hy : ∀ i : Fin 6, idxGetG (f0 :: fs0) i.val = some (fun x => x i) := fun i => by
    rw [hpres i.val (by omega)]; exact hy_pre i
  have h14 : idxGetG (f0 :: fs0) 14 = some (fun _ => (2 : ℝ)) := by rw [hpres 14 (by omega)]; exact h14_pre
  have hb_ge : 50 ≤ (f0 :: fs0).length := by
    have h0 := foldI_len_ox (mkRestGamma4Nodes cfg sig sqrts) [] (f0 :: fs0) hfold0
    have h1 := foldI_len_ox _ [] acc0 hpre
    have h2 : (mkRestGamma4Nodes cfg sig sqrts).length =
        (restPreludeNodes true (unpackSqrt4 sqrts).1 (unpackSqrt4 sqrts).2.1
          (unpackSqrt4 sqrts).2.2.1 (unpackSqrt4 sqrts).2.2.2).length + q_rest.length := by
      rw [hq_rest, List.length_append]
    simp only [List.length_nil, Nat.zero_add] at h0 h1; omega
  have heq_ball : mkRestGamma4BallNodes cfg cBall sig sqrts =
      mkRestGamma4Nodes cfg sig sqrts ++ ballGamma4Tail cBall (mkRestGamma4Nodes cfg sig sqrts).length := rfl
  obtain ⟨ff, fs, hfold, hpres_t, hff⟩ :=
    fold_append_ballGamma4 (mkRestGamma4Nodes cfg sig sqrts) cBall f0 fs0 hfold0 hy h14 hb_ge
  refine ⟨ff, fs, by rw [heq_ball]; exact hfold, fun x hpos hdel hlm hinv => ?_⟩
  rw [heq_ball] at hinv
  have hinv0 : InvPosCond (mkRestGamma4Nodes cfg sig sqrts) (f0 :: fs0) x := fun nd hnd hop f hf => by
    have hlt := inv_lt_len_mkRestGamma4Nodes cfg sig sqrts nd hnd hop
    exact hinv nd (List.mem_append_left _ hnd) hop f (by rwa [hpres_t nd.a hlt])
  have hf0 := hfeq0 x hpos hdel hinv0
  rw [← restGamma4F_eq_target cfg x hlm] at hf0
  rw [hff x, hf0]; rfl

theorem fold_mkRestDerivBallNodes (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (hlm_ax : cfg.lmMask axis = true) (dihShift : Nat) (sqrts : List OxI.QR) :
    ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI (mkRestDerivBallNodes axis cfg cBall dihShift sqrts) [] = some (ff :: fs) ∧
      (∀ x, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        InvPosCond (mkRestDerivBallNodes axis cfg cBall dihShift sqrts) (ff :: fs) x →
        ff x = restDerivBallTarget axis cfg (qrToQ cBall : ℝ) x) := by
  obtain ⟨f0, fs0, hfold0, hfeq0⟩ := fold_mkRestDerivNodes axis cfg dihShift sqrts
  obtain ⟨q_rest, hq_rest⟩ := mkRestDerivNodes_prefix axis cfg hlm_ax dihShift sqrts
  obtain ⟨acc0, _, fsD, _, hpre, hpre_len, hy_pre, _, _, _, h14_pre, _, _, _, _, _, _, _, _, _, h48_pre, _, hfsD_eq⟩ :=
    fold_restPreludeNodes true (unpackSqrt4 sqrts).1 (unpackSqrt4 sqrts).2.1
      (unpackSqrt4 sqrts).2.2.1 (unpackSqrt4 sqrts).2.2.2
  have hpres : ∀ k < 50, idxGetG (f0 :: fs0) k = idxGetG acc0 k := fun k hk =>
    foldI_prefix_preserve_ox hpre (by rw [← hq_rest]; exact hfold0) k (by omega)
  have hy_ax : idxGetG (f0 :: fs0) axis.val = some (fun x => x axis) := by
    rw [hpres axis.val (by omega)]; exact hy_pre axis
  have h14 : idxGetG (f0 :: fs0) 14 = some (fun _ => (2 : ℝ)) := by rw [hpres 14 (by omega)]; exact h14_pre
  have h48 : idxGetG (f0 :: fs0) 48 = some fsD := by rw [hpres 48 (by omega)]; exact h48_pre
  have hb_ge : 50 ≤ (f0 :: fs0).length := by
    have h0 := foldI_len_ox (mkRestDerivNodes axis cfg dihShift sqrts) [] (f0 :: fs0) hfold0
    have h1 := foldI_len_ox _ [] acc0 hpre
    have h2 : (mkRestDerivNodes axis cfg dihShift sqrts).length =
        (restPreludeNodes true (unpackSqrt4 sqrts).1 (unpackSqrt4 sqrts).2.1
          (unpackSqrt4 sqrts).2.2.1 (unpackSqrt4 sqrts).2.2.2).length + q_rest.length := by
      rw [hq_rest, List.length_append]
    simp only [List.length_nil, Nat.zero_add] at h0 h1; omega
  have heq_ball : mkRestDerivBallNodes axis cfg cBall dihShift sqrts =
      mkRestDerivNodes axis cfg dihShift sqrts ++ ballDerivTail axis cBall (mkRestDerivNodes axis cfg dihShift sqrts).length := rfl
  obtain ⟨ff, fs, hfold, hpres_t, hff⟩ :=
    fold_append_ballDeriv axis (mkRestDerivNodes axis cfg dihShift sqrts) cBall f0 fsD fs0 hfold0 hy_ax h14 h48 hb_ge
  refine ⟨ff, fs, by rw [heq_ball]; exact hfold, fun x hpos hdel hinv => ?_⟩
  rw [heq_ball] at hinv
  have hinv0 : InvPosCond (mkRestDerivNodes axis cfg dihShift sqrts) (f0 :: fs0) x := fun nd hnd hop f hf => by
    have hlt := inv_lt_len_mkRestDerivNodes axis cfg dihShift sqrts nd hnd hop
    exact hinv nd (List.mem_append_left _ hnd) hop f (by rwa [hpres_t nd.a hlt])
  have hf0 := hfeq0 x hpos (fun _ => hdel) hinv0
  rw [hff x, hf0, (hfsD_eq.2 rfl x).1]; rfl

/-- Unified `Flat56 ∨ L2+` consumer for `mkRestGamma4BallNodes` (`GLFVCVK4` Part E1 1D). -/
theorem ballGamma4_tree_sound_any (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny [mkRestGamma4BallNodes cfg cBall] [] [] .id root tree)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hlm : ∀ x, (tBox root).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) :
    ∀ x, (tBox root).mem x → 0 < restGamma4BallTarget cfg (qrToQ cBall : ℝ) x := by
  intro x hx
  have hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      [mkRestGamma4BallNodes cfg cBall][idx]? = some mk →
      [restGamma4BallTarget cfg (qrToQ cBall : ℝ)][idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ y, (tBox root).mem y → RestTreeActive [] [] y →
            InvPosCond (mk tags sqrts) (ff :: fs) y → ff y = F y)) := by
    intro idx mk F hmk hF
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk hF; subst hmk; subst hF
      refine ⟨fun tags sqrts => fold_mkRestGamma4BallNodes_vocab cfg cBall tags sqrts, fun tags sqrts _ => ?_⟩
      obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestGamma4BallNodes cfg cBall tags sqrts
      exact ⟨ff, fs, hfold, fun y hy _ hinv => hfeq y (hpos y hy) (hdel y hy) (hlm y hy) hinv⟩
    | succ _ => simp at hmk
  have hg : RestTreeGoal [restGamma4BallTarget cfg (qrToQ cBall : ℝ)] [] [] x :=
    hchk.elim
      (fun h => checkRestTreeFlat56_sound [mkRestGamma4BallNodes cfg cBall] [restGamma4BallTarget cfg (qrToQ cBall : ℝ)]
        [] [] .id root rfl trivial (restCornerDom_symInv_all .id) hspec tree root (fun _ h => h) (fun h => absurd rfl h) h x hx (fun h => absurd rfl h))
      (fun h => checkRestTree_sound [mkRestGamma4BallNodes cfg cBall] [restGamma4BallTarget cfg (qrToQ cBall : ℝ)]
        [] [] .id root rfl trivial (restCornerDom_symInv_all .id) hspec tree root (fun _ h => h) (fun h => absurd rfl h) h x hx (fun h => absurd rfl h))
  rcases hg with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hc
  · cases ho

/-- Unified `Flat56 ∨ L2+` consumer for `mkRestDerivBallNodes` (`GLFVCVK4` Part E1 `dH2`/`dH4`). -/
theorem ballDeriv_tree_sound_any (axis : Fin 6) (cfg : RestFormulaCfg) (cBall : OxI.QR)
    (hlm_ax : cfg.lmMask axis = true) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny [mkRestDerivBallNodes axis cfg cBall] [] [] .id root tree)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdel : ∀ x, (tBox root).mem x → 0 < deltaXY x) :
    ∀ x, (tBox root).mem x → 0 < restDerivBallTarget axis cfg (qrToQ cBall : ℝ) x := by
  intro x hx
  have hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      [mkRestDerivBallNodes axis cfg cBall][idx]? = some mk →
      [restDerivBallTarget axis cfg (qrToQ cBall : ℝ)][idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ tags sqrts, mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalOxFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ y, (tBox root).mem y → RestTreeActive [] [] y →
            InvPosCond (mk tags sqrts) (ff :: fs) y → ff y = F y)) := by
    intro idx mk F hmk hF
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk hF; subst hmk; subst hF
      refine ⟨fun tags sqrts => fold_mkRestDerivBallNodes_vocab axis cfg cBall tags sqrts, fun tags sqrts _ => ?_⟩
      obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkRestDerivBallNodes axis cfg cBall hlm_ax tags sqrts
      exact ⟨ff, fs, hfold, fun y hy _ hinv => hfeq y (hpos y hy) (hdel y hy) hinv⟩
    | succ _ => simp at hmk
  have hg : RestTreeGoal [restDerivBallTarget axis cfg (qrToQ cBall : ℝ)] [] [] x :=
    hchk.elim
      (fun h => checkRestTreeFlat56_sound [mkRestDerivBallNodes axis cfg cBall] [restDerivBallTarget axis cfg (qrToQ cBall : ℝ)]
        [] [] .id root rfl trivial (restCornerDom_symInv_all .id) hspec tree root (fun _ h => h) (fun h => absurd rfl h) h x hx (fun h => absurd rfl h))
      (fun h => checkRestTree_sound [mkRestDerivBallNodes axis cfg cBall] [restDerivBallTarget axis cfg (qrToQ cBall : ℝ)]
        [] [] .id root rfl trivial (restCornerDom_symInv_all .id) hspec tree root (fun _ h => h) (fun h => absurd rfl h) h x hx (fun h => absurd rfl h))
  rcases hg with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hc
  · cases ho

end Kepler.Nli.Engines.RestCompact
