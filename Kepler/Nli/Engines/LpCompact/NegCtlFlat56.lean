/-
Kepler.Nli.Engines.LpCompact.NegCtlFlat56 — Pure-Kernel Negative Controls & Real Bridged
End-to-End Pilots for `LpCompact.FlatCore` (`flat56`).

Contents:
1. **6 Pure-Kernel Negative Controls** (`= false := by decide +kernel`):
   - `negctl_flat56_dualChol_zero_lam`: zeroing `lam` on genuine `dualChol` leaf -> `false`.
   - `negctl_flat56_dualChol_tampered_vlo`: tightening `Lc0` by `+1/50` -> `false`.
   - `negctl_flat56_verifyDualChol_bad_vlo`: direct `verifyDualCholWitness56` rejects negative `v.lo` -> `false`.
   - `negctl_flat56_bad_sqrt_bracket`: corrupting `s0` sqrt bracket (`×2`) -> `false`.
   - `negctl_flat56_unsplit_root_and_bad_cut`: unsplit root `k2t` & out-of-range `bisect` cut -> `false`.
   - `negctl_flat56_oob_disj_and_bad_guard`: out-of-range `disj` index & non-pruned `guardPrune` -> `false`.
2. **Real End-to-End Bridged Theorem** via `checkLpTreeFlat56_single_sound` (1-word swap
   from `checkLpTreeL2Plus_single_sound`, ZERO edits to `BridgesL2Plus*`):
   - `pilot_flat56_nliLp_2390583444 : Kepler.Assembly.lpIneqStatement_021` (`13 L`, `2 dualChol`, `CosElim`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Nli.Certs.Slim.DeltaXCorners
public import Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact.NegCtlFlat56

open OxI
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Slim.DeltaXCorners
open Kepler.Assembly (lpIneqStatement_021)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-! ## 1. Six Pure-Kernel Negative Controls (`= false := by decide +kernel`) -/

def negDualBox56 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(17 : Int), 7⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩⟩

def negDualSqrts56 : List QR :=
  [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
   ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩,
   ⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
   ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩]

def negCosElimDag56 : Nat → List QR → List (NNode 6) :=
  mkCosElimAdapter 0 false ⟨(32809221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩

/-- Positive sanity check: genuine `dualChol` leaf passes under `checkLpTreeFlat56`. -/
theorem posctl_flat56_dualChol_valid :
    checkLpTreeFlat56 [negCosElimDag56] none [] negDualBox56
      (.dualChol 0 negDualSqrts56 (vec6Nat 43405 0 0 66468 0 0)) = true := by
  decide +kernel

/-- Negative Control 1: zeroing `dualChol` `lam` (`0,0,0,0,0,0`) -> `false`. -/
theorem negctl_flat56_dualChol_zero_lam :
    checkLpTreeFlat56 [negCosElimDag56] none [] negDualBox56
      (.dualChol 0 negDualSqrts56 (vec6Nat 0 0 0 0 0 0)) = false := by
  decide +kernel

/-- Negative Control 2: tightening `Lc0` by `+1/50` (insufficient `v_lo`) -> `false`. -/
def negCosElimTightDag56 : Nat → List QR → List (NNode 6) :=
  mkCosElimAdapter 0 false ⟨(33609221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩

theorem negctl_flat56_dualChol_tampered_vlo :
    checkLpTreeFlat56 [negCosElimTightDag56] none [] negDualBox56
      (.dualChol 0 negDualSqrts56 (vec6Nat 43405 0 0 66468 0 0)) = false := by
  decide +kernel

/-- Negative Control 3: direct `verifyDualCholWitness56` rejects tampered negative `root.v.lo` -> `false`. -/
def negTamperedFlatJet : FlatJet6 :=
  { (mkConstFlat6 ⟨-1, 1⟩) with isConst := false }

theorem negctl_flat56_verifyDualChol_bad_vlo :
    verifyDualCholWitness56 (mkFlatBox56 negDualBox56) negTamperedFlatJet
      (vec6Nat 1024 1024 1024 1024 1024 1024)
      (fun i j => if i == j then cholSL56 else 0) (fun _ => pS56) (fun _ => 0) = false := by
  decide +kernel

/-- Negative Control 4: corrupting `s0` sqrt bracket (`×2`) -> `false`. -/
def negBadSqrts56 : List QR :=
  [⟨(15357422783786 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩,
   ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩,
   ⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩,
   ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩]

theorem negctl_flat56_bad_sqrt_bracket :
    checkLpTreeFlat56 [negCosElimDag56] none [] negDualBox56
      (.dualChol 0 negBadSqrts56 (vec6Nat 43405 0 0 66468 0 0)) = false := by
  decide +kernel

/-- Negative Control 5: unsplit root box `k2t` & out-of-range `bisect` cut -> `false`. -/
def negUnsplitRootBox : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩⟩

theorem negctl_flat56_unsplit_root_and_bad_cut :
    (checkLpTreeFlat56 [negCosElimDag56] none [] negUnsplitRootBox (.k2t 0 negDualSqrts56) ||
     checkLpTreeFlat56 [negCosElimDag56] none [] negDualBox56
       (.bisect 0 ⟨(3 : Int), 0⟩
         (.dualChol 0 negDualSqrts56 (vec6Nat 43405 0 0 66468 0 0))
         (.dualChol 0 negDualSqrts56 (vec6Nat 43405 0 0 66468 0 0)))) = false := by
  decide +kernel

/-- Negative Control 6: out-of-range `disj` DAG index & tampered non-pruned `guardPrune` -> `false`. -/
def negDemoGuard56 : LpGuard :=
  { c0 := ⟨(-1 : Int), 0⟩
    cy := fun _ => ⟨(0 : Int), 0⟩ }

theorem negctl_flat56_oob_disj_and_bad_guard :
    (checkLpTreeFlat56 [negCosElimDag56] none [] negDualBox56
       (.disj 1 (.dualChol 0 negDualSqrts56 (vec6Nat 43405 0 0 66468 0 0))) ||
     checkLpTreeFlat56 [negCosElimDag56] (some negDemoGuard56) [] negDualBox56 .guardPrune) = false := by
  decide +kernel

/-! ## 2. Real Bridged End-to-End Pilot: `nliLp_2390583444` (`lpIneqStatement_021`, `Flat56`) -/

private theorem cosElim_pos_of_treeFlat56 (dihSlot : Fin 3) (negSign : Bool) (Lc0 : OxI.QR)
    (Ly : Fin 6 → OxI.QR) (remQ : OxI.QR)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkCosElimAdapter dihSlot negSign Lc0 Ly remQ] guard symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < cosElimTarget dihSlot negSign (qrToQ Lc0 : ℝ) (fun i => (qrToQ (Ly i) : ℝ)) (qrToQ remQ : ℝ) x := by
  refine checkLpTreeFlat56_single_sound (mkCosElimAdapter dihSlot negSign Lc0 Ly remQ) _ guard root ?_ ?_ symPairs tree hchk
  · intro _ sqrts nd h; unfold mkCosElimAdapter at h
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      unfold mkCosElimNodes at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> simp
      · exact vocab_appendAffine Ly 6 0 _ _ rfl nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hlast
        all_goals (try simp)
        cases negSign <;> simp at hlast <;> subst hlast <;> simp
      · exact vocab_ups _ _ _ _ nd h
      · exact vocab_ups _ _ _ _ nd h
      · simp only [mks, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl <;> simp
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> simp
      · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
      · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | hlast
        · simp
        · cases negSign <;> simp at hlast <;> subst hlast <;> simp
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h
  · intro _ sqrts hne; unfold mkCosElimAdapter at hne ⊢
    match sqrts with
    | [u0, u1, u2, u3, v0, v1, v2, v3] =>
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCosElimNodes dihSlot negSign Lc0 Ly remQ u0 u1 u2 u3 v0 v1 v2 v3
      exact ⟨ff, fs, hf, fun x _ => hff x⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hne

private noncomputable def p239_x0 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩⟩
private noncomputable def p239_t0 : LpTreeL2Plus :=
  .concaveSplit 5 0 [⟨(3824524058931 : Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩, ⟨(421743301003 : Int), 62499999999⟩, ⟨(8454691996867 : Int), 999999999999⟩, ⟨(3670476808263 : Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int), 499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩] (
   .k2t 0 [⟨(3670476808263 : Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int), 499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩, ⟨(3670476808263 : Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int), 499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩]) (
   .concaveSplit 2 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(3670476808263 : Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int), 499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩] (
    .quad 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(1425612884201 : Int), 199999999999⟩, ⟨(3564032210503 : Int), 499999999999⟩, ⟨(6926420012531 : Int), 999999999999⟩, ⟨(915519922213 : Int), 124999999999⟩]) (
    .bisect 3 ⟨(17 : Int), 7⟩ (
     .monoPin 1 false 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩, ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩] (
      .dualChol 0 negDualSqrts56 (vec6Nat 43405 0 0 66468 0 0))) (
     .k2t 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩, ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩])))
private theorem p239_h0 : checkLpTreeFlat56 [negCosElimDag56] none [] p239_x0 p239_t0 = true := by decide +kernel

private noncomputable def p239_x1 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩⟩
private noncomputable def p239_t1 : LpTreeL2Plus :=
  .concaveSplit 1 0 [⟨(3670476808263 : Int), 499999999999⟩, ⟨(7340953616527 : Int), 999999999999⟩, ⟨(3438223675097 : Int), 499999999999⟩, ⟨(7777767792883 : Int), 999999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩] (
   .quad 0 [⟨(1425612884201 : Int), 199999999999⟩, ⟨(3564032210503 : Int), 499999999999⟩, ⟨(6926420012531 : Int), 999999999999⟩, ⟨(915519922213 : Int), 124999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩]) (
   .bisect 3 ⟨(17 : Int), 7⟩ (
    .monoPin 2 false 0 [⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩, ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩] (
     .dualChol 0 [⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩, ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩, ⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩] (vec6Nat 43410 0 0 66470 0 0))) (
    .k2t 0 [⟨(188441492097 : Int), 24999999999⟩, ⟨(7537659683881 : Int), 999999999999⟩, ⟨(36547362569 : Int), 4999999999⟩, ⟨(3879569518323 : Int), 499999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩]))
private theorem p239_h1 : checkLpTreeFlat56 [negCosElimDag56] none [] p239_x1 p239_t1 = true := by decide +kernel

private noncomputable def p239_x2 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩⟩
private noncomputable def p239_t2 : LpTreeL2Plus :=
  .concaveSplit 2 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩] (
   .quad 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩]) (
   .bisect 3 ⟨(17 : Int), 7⟩ (
    .monoPin 3 false 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩] (
     .quad 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩])) (
    .quad 0 [⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩, ⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩]))
private theorem p239_h2 : checkLpTreeFlat56 [negCosElimDag56] none [] p239_x2 p239_t2 = true := by decide +kernel

private noncomputable def p239_x3 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(109 : Int), 49⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩⟩
private noncomputable def p239_t3 : LpTreeL2Plus :=
  .concaveSplit 2 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩] (
   .bisect 3 ⟨(17 : Int), 7⟩ (
    .monoPin 3 false 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩] (
     .quad 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩])) (
    .quad 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(7678711391893 : Int), 999999999999⟩, ⟨(3839355695947 : Int), 499999999999⟩, ⟨(7439515302759 : Int), 999999999999⟩, ⟨(7910678184581 : Int), 999999999999⟩])) (
   .quad 0 [⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩, ⟨(4079475142711 : Int), 499999999999⟩, ⟨(8158950285423 : Int), 999999999999⟩, ⟨(7899261495861 : Int), 999999999999⟩, ⟨(1051328083753 : Int), 124999999999⟩])
private theorem p239_h3 : checkLpTreeFlat56 [negCosElimDag56] none [] p239_x3 p239_t3 = true := by decide +kernel

private noncomputable def p239_x4 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩⟩
private noncomputable def p239_t4 : LpTreeL2Plus :=
  .concaveSplit 1 0 [⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩] p239_t2 p239_t3
private theorem p239_h4 : checkLpTreeFlat56 [negCosElimDag56] none [] p239_x4 p239_t4 = true :=
  checkLpTreeFlat56_concaveSplit_eq p239_x2 p239_x3 (by decide +kernel) p239_h2 p239_h3

private noncomputable def p239_x5 : CBox6 :=
  ⟨vec6 ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(2 : Int), 0⟩ ⟨(9 : Int), 3⟩ ⟨(2 : Int), 0⟩,
   vec6 ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(109 : Int), 49⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩ ⟨(9 : Int), 3⟩⟩
private noncomputable def p239_t5 : LpTreeL2Plus :=
  .concaveSplit 5 0 [⟨(3824524058931 : Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩, ⟨(421743301003 : Int), 62499999999⟩, ⟨(8454691996867 : Int), 999999999999⟩, ⟨(792622979417 : Int), 99999999999⟩, ⟨(7926229794171 : Int), 999999999999⟩, ⟨(92412646177 : Int), 12499999999⟩, ⟨(4212885459813 : Int), 499999999999⟩] p239_t1 p239_t4
private theorem p239_h5 : checkLpTreeFlat56 [negCosElimDag56] none [] p239_x5 p239_t5 = true :=
  checkLpTreeFlat56_concaveSplit_eq p239_x1 p239_x4 (by decide +kernel) p239_h1 p239_h4

private noncomputable def p239_tree : LpTreeL2Plus :=
  .concaveSplit 4 0 [⟨(3824524058931 : Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩, ⟨(421743301003 : Int), 62499999999⟩, ⟨(8454691996867 : Int), 999999999999⟩, ⟨(3824524058931 : Int), 499999999999⟩, ⟨(7649048117863 : Int), 999999999999⟩, ⟨(421743301003 : Int), 62499999999⟩, ⟨(8454691996867 : Int), 999999999999⟩] p239_t0 p239_t5
private theorem p239_cert : checkLpTreeFlat56 [negCosElimDag56] none [] negUnsplitRootBox p239_tree = true :=
  checkLpTreeFlat56_concaveSplit_eq p239_x0 p239_x5 (by decide +kernel) p239_h0 p239_h5

private theorem upsX_pos_tri56 {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < a + c) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have hfac : upsX (a * a) (b * b) (c * c) =
      (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by unfold upsX; ring
  rw [hfac]
  have p0 : 0 < a + b + c := by linarith
  have p1 : 0 < a + b - c := by linarith
  have p2 : 0 < a - b + c := by linarith
  have p3 : 0 < -a + b + c := by linarith
  positivity

private theorem deltaY_pos_239_flat56 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 109 / 50) (h2 : 2 ≤ y2 ∧ y2 ≤ 109 / 50)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 109 / 50) (h4 : 2 ≤ y4 ∧ y4 ≤ 9 / 4)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 9 / 4) (h6 : 2 ≤ y6 ∧ y6 ≤ 9 / 4) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  refine deltaX_pos_of_allCornersDeltaXZ 10000
    40000 63504 40000 63504 40000 63504 40000 63504 40000 63504 40000 63504
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    constructor <;> (try norm_num) <;> nlinarith

/-- **Real End-to-End `Flat56` Bridged Theorem**: verbatim closure of HOL `lp_ineqs` #21
(`Kepler.Assembly.lpIneqStatement_021`, `2390583444`) proved via `checkLpTreeFlat56_single_sound`
with True Standard Three (`[propext, Classical.choice, Quot.sound]`). -/
theorem pilot_flat56_nliLp_2390583444 : lpIneqStatement_021 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h1 : (2 : ℝ) ≤ y1 ∧ y1 ≤ 109 / 50 := ⟨hy1.1, by linarith [hy1.2, (show (2.18 : ℝ) = 109 / 50 by norm_num)]⟩
  have h2 : (2 : ℝ) ≤ y2 ∧ y2 ≤ 109 / 50 := ⟨hy2.1, by linarith [hy2.2, (show (2.18 : ℝ) = 109 / 50 by norm_num)]⟩
  have h3 : (2 : ℝ) ≤ y3 ∧ y3 ≤ 109 / 50 := ⟨hy3.1, by linarith [hy3.2, (show (2.18 : ℝ) = 109 / 50 by norm_num)]⟩
  have h4 : (2 : ℝ) ≤ y4 ∧ y4 ≤ 9 / 4 := ⟨hy4.1, by linarith [hy4.2, (show (2.25 : ℝ) = 9 / 4 by norm_num)]⟩
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 9 / 4 := ⟨hy5.1, by linarith [hy5.2, (show (2.25 : ℝ) = 9 / 4 by norm_num)]⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 9 / 4 := ⟨hy6.1, by linarith [hy6.2, (show (2.25 : ℝ) = 9 / 4 by norm_num)]⟩
  set x : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hxmem : (tBox negUnsplitRootBox).mem x := by
    intro i
    fin_cases i <;>
      (dsimp [x, negUnsplitRootBox, tBox, vec6]; simp only [qrToQ_def]; norm_num)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  have hpos_cert := cosElim_pos_of_treeFlat56 0 false
    ⟨(32809221 : Int), 39999999⟩
    (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩ ⟨(-99653 : Int), 499999⟩
          ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩)
    ⟨(1 : Int), 999999999999⟩
    none negUnsplitRootBox [] p239_tree p239_cert x hxmem (fun _ h => by cases h) trivial
  have hLc_cast : (qrToQ ⟨(32809221 : Int), 39999999⟩ : ℝ) = 32809221 / 40000000 := by
    simp only [qrToQ_def]; norm_num
  have hRm_cast : (qrToQ ⟨(1 : Int), 999999999999⟩ : ℝ) = 1 / 1000000000000 := by
    simp only [qrToQ_def]; norm_num
  have hLy_cast : (fun i : Fin 6 => (qrToQ (vec6 ⟨(159149 : Int), 999999⟩ ⟨(-6203 : Int), 31249⟩
      ⟨(-99653 : Int), 499999⟩ ⟨(590083 : Int), 999999⟩ ⟨(-888111 : Int), 9999999⟩ ⟨(-440923 : Int), 4999999⟩ i) : ℝ)) =
      vec6 (159149 / 1000000) (-(6203 / 31250)) (-(99653 / 500000))
           (590083 / 1000000) (-(888111 / 10000000)) (-(440923 / 5000000)) := by
    funext i
    fin_cases i <;>
      (dsimp [vec6]; simp only [qrToQ_def]; norm_num)
  rw [hLc_cast, hLy_cast, hRm_cast] at hpos_cert
  set L : ℝ := 32809221 / 40000000 +
    (y1 * (159149 / 1000000) + y2 * -(6203 / 31250) + y3 * -(99653 / 500000) +
     y4 * (590083 / 1000000) + y5 * -(888111 / 10000000) + y6 * -(440923 / 5000000))
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hL_lo : (105 / 100 : ℝ) ≤ L := by dsimp only [L]; linarith
  have hL_hi : L ≤ (135 / 100 : ℝ) := by dsimp only [L]; linarith
  have hL_abs : |L - Real.pi / 2| ≤ 53 / 100 := by
    rw [abs_le]; constructor <;> linarith
  have hrem_ok : |L - Real.pi / 2| ^ 13 / 6227020800 ≤ 1 / 1000000000000 := by
    have hpow : |L - Real.pi / 2| ^ 13 ≤ (53 / 100 : ℝ) ^ 13 :=
      pow_le_pow_left₀ (abs_nonneg _) hL_abs 13
    have hnum : (53 / 100 : ℝ) ^ 13 / 6227020800 ≤ 1 / 1000000000000 := by norm_num
    linarith
  have hcert_eq : (negSinPoly11 (L - Real.pi / 2) - 1 / 1000000000000) *
      (Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6)) * Real.sqrt (upsX (y1 * y1) (y3 * y3) (y5 * y5))) -
      deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
      cosElimTarget 0 false (32809221 / 40000000)
        (vec6 (159149 / 1000000) (-(6203 / 31250)) (-(99653 / 500000))
              (590083 / 1000000) (-(888111 / 10000000)) (-(440923 / 5000000)))
        (1 / 1000000000000) x := by
    unfold cosElimTarget
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.sum_univ_six, x, vec6, L]
  have hgt := dihY_gt_of_cosElim (y1 := y1) (y2 := y2) (y3 := y3) (y4 := y4) (y5 := y5) (y6 := y6)
    (L := L) (rem := 1 / 1000000000000)
    (by linarith) (deltaY_pos_239_flat56 h1 h2 h3 h4 h5 h6)
    (upsX_pos_tri56 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (upsX_pos_tri56 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    (by linarith) (by linarith) hrem_ok (by rw [hcert_eq]; exact hpos_cert)
  have hf1 : (0.0012 : ℝ) = 3 / 2500 := by norm_num
  have hf2 : (1.08627 : ℝ) = 108627 / 100000 := by norm_num
  have hf3 : (0.159149 : ℝ) = 159149 / 1000000 := by norm_num
  have hf4 : (0.198496 : ℝ) = 6203 / 31250 := by norm_num
  have hf5 : (2.1 : ℝ) = 21 / 10 := by norm_num
  have hf6 : (0.199306 : ℝ) = 99653 / 500000 := by norm_num
  have hf7 : (0.590083 : ℝ) = 590083 / 1000000 := by norm_num
  have hf8 : (0.0888111 : ℝ) = 888111 / 10000000 := by norm_num
  have hf9 : (2.25 : ℝ) = 9 / 4 := by norm_num
  have hf10 : (0.0881846 : ℝ) = 440923 / 5000000 := by norm_num
  rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
  dsimp only [L] at hgt
  linarith

end Kepler.Nli.Engines.LpCompact.NegCtlFlat56
