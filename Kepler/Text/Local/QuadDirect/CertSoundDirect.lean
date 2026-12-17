/-
Kepler.Text.Local.QuadDirect.CertSoundDirect — Soundness for Direct `SJet56` Evaluators.

Proves `checkQuadTreeDirect_sound`, `evalTetraGeom56_sound`, `eulerTaum_pos_direct_quad`,
and `lagrangeTaum_pos_direct_quad` directly from `FlatCoreV2Sound` + `FlatCoreSound`.

Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.Text.Local.QuadDirect.CertCoreQuad
public import Kepler.Text.Local.QuadDirect.CertSoundFolds

@[expose] public section

namespace Kepler.Text.Local.QuadDirect

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ vec6 deltaXY mk7 boxValidB boxSplitLeft boxSplitRight qrVal_le qrVal_lt)
open Kepler.Nli.Engines.OxCompact.Partial2 (partial1 partial2 coord)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

/-! ## 1. `SI` Algebraic Identities & `qMulAff0/1/2` Equivalence -/

private theorem q_siAdd_zero_l (I : SI) : siAdd .zero I = I := rfl
private theorem q_siAdd_zero_r (I : SI) : siAdd I .zero = I := by cases I <;> rfl
private theorem q_siMul56_zero_l (I : SI) : siMul56 .zero I = .zero := rfl
private theorem q_siMul56_zero_r (I : SI) : siMul56 I .zero = .zero := by cases I <;> rfl

private theorem q_max_ite_comm (x y : Nat) :
    (if x ≤ y then y else x) = (if y ≤ x then x else y) := by
  split_ifs <;> omega

private theorem q_siMul56_comm (I J : SI) : siMul56 I J = siMul56 J I := by
  cases I with
  | zero => exact (q_siMul56_zero_r J).symm
  | pos a b =>
    cases J with
    | zero => rfl
    | pos c d => simp [siMul56, siMulP56, Nat.mul_comm]
    | neg c d => simp [siMul56, siMulP56, siMulN56, Nat.mul_comm]
    | mix c d => simp [siMul56, siMulP56, siMulM56, Nat.mul_comm]
  | neg a b =>
    cases J with
    | zero => rfl
    | pos c d => simp [siMul56, siMulN56, siMulP56, Nat.mul_comm]
    | neg c d => simp [siMul56, siMulN56, Nat.mul_comm]
    | mix c d => simp [siMul56, siMulN56, siMulM56, Nat.mul_comm]
  | mix a b =>
    cases J with
    | zero => rfl
    | pos c d => simp [siMul56, siMulM56, siMulP56, Nat.mul_comm]
    | neg c d => simp [siMul56, siMulM56, siMulN56, Nat.mul_comm]
    | mix c d =>
      simp only [siMul56, siMulM56]
      rw [Nat.mul_comm a d, Nat.mul_comm b c, Nat.mul_comm a c, Nat.mul_comm b d,
        q_max_ite_comm (d * a) (c * b), q_max_ite_comm (c * a) (d * b)]

private theorem qMulAff0_eq (box : SBox56) (av s : SI) (B : SJet56) :
    qMulAff0 box av s B = sMulJetS56 box (.lin av ⟨s, .zero, .zero, .zero, .zero, .zero⟩) B := by
  cases B with
  | const bv =>
    cases bv <;> simp [qMulAff0, sMulJetS56, sMulJetK56, mulKG, q_siMul56_zero_l]
  | lin bv bg =>
    simp only [qMulAff0, sMulJetS56, sMulG56, sMulLinH, sMulELin56,
      q_siAdd_zero_r, q_siMul56_zero_l, q_siMul56_zero_r]
    simp only [q_siMul56_comm s bg.p0, q_siMul56_comm s bg.p1, q_siMul56_comm s bg.p2,
      q_siMul56_comm s bg.p3, q_siMul56_comm s bg.p4, q_siMul56_comm s bg.p5]
  | full bv bg be =>
    simp only [qMulAff0, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56, gradSum56, wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
      Nat.add_zero, q_siAdd_zero_l, q_siAdd_zero_r, q_siMul56_zero_l, q_siMul56_zero_r]
    simp only [q_siMul56_comm s (sPB56 box _).p0, q_siMul56_comm s (sPB56 box _).p1,
      q_siMul56_comm s (sPB56 box _).p2, q_siMul56_comm s (sPB56 box _).p3,
      q_siMul56_comm s (sPB56 box _).p4, q_siMul56_comm s (sPB56 box _).p5]

private theorem qMulAff1_eq (box : SBox56) (av s : SI) (B : SJet56) :
    qMulAff1 box av s B = sMulJetS56 box (.lin av ⟨.zero, s, .zero, .zero, .zero, .zero⟩) B := by
  cases B with
  | const bv =>
    cases bv <;> simp [qMulAff1, sMulJetS56, sMulJetK56, mulKG, q_siMul56_zero_l]
  | lin bv bg =>
    simp only [qMulAff1, sMulJetS56, sMulG56, sMulLinH, sMulELin56,
      q_siAdd_zero_l, q_siAdd_zero_r, q_siMul56_zero_l, q_siMul56_zero_r]
    simp only [q_siMul56_comm s bg.p0, q_siMul56_comm s bg.p1, q_siMul56_comm s bg.p2,
      q_siMul56_comm s bg.p3, q_siMul56_comm s bg.p4, q_siMul56_comm s bg.p5]
  | full bv bg be =>
    simp only [qMulAff1, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56, gradSum56, wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
      Nat.zero_add, Nat.add_zero, q_siAdd_zero_l, q_siAdd_zero_r, q_siMul56_zero_l, q_siMul56_zero_r]
    simp only [q_siMul56_comm s (sPB56 box _).p0, q_siMul56_comm s (sPB56 box _).p1,
      q_siMul56_comm s (sPB56 box _).p2, q_siMul56_comm s (sPB56 box _).p3,
      q_siMul56_comm s (sPB56 box _).p4, q_siMul56_comm s (sPB56 box _).p5]

private theorem qMulAff2_eq (box : SBox56) (av s : SI) (B : SJet56) :
    qMulAff2 box av s B = sMulJetS56 box (.lin av ⟨.zero, .zero, s, .zero, .zero, .zero⟩) B := by
  cases B with
  | const bv =>
    cases bv <;> simp [qMulAff2, sMulJetS56, sMulJetK56, mulKG, q_siMul56_zero_l]
  | lin bv bg =>
    simp only [qMulAff2, sMulJetS56, sMulG56, sMulLinH, sMulELin56,
      q_siAdd_zero_l, q_siAdd_zero_r, q_siMul56_zero_l, q_siMul56_zero_r]
    simp only [q_siMul56_comm s bg.p0, q_siMul56_comm s bg.p1, q_siMul56_comm s bg.p2,
      q_siMul56_comm s bg.p3, q_siMul56_comm s bg.p4, q_siMul56_comm s bg.p5]
  | full bv bg be =>
    simp only [qMulAff2, sMulJetS56, sMulG56, sMulFullH, sMulE56, sVB56, gradSum56, wAbs,
      sHessZero, sRow012Zero, sRow3Zero, sRow4Zero, sRow5Zero, Option.getD_none,
      Nat.zero_add, Nat.add_zero, q_siAdd_zero_l, q_siAdd_zero_r, q_siMul56_zero_l, q_siMul56_zero_r]
    simp only [q_siMul56_comm s (sPB56 box _).p0, q_siMul56_comm s (sPB56 box _).p1,
      q_siMul56_comm s (sPB56 box _).p2, q_siMul56_comm s (sPB56 box _).p3,
      q_siMul56_comm s (sPB56 box _).p4, q_siMul56_comm s (sPB56 box _).p5]

/-! ## 2. Constant Membership & `SActiveEncl → ActiveEncl` Bridge -/

private theorem q_siMem_two : V2Sound.siMem qSiTwo 2 := by
  unfold V2Sound.siMem qSiTwo pSNat56; norm_num

private theorem q_siMem_three : V2Sound.siMem qSiThree 3 := by
  unfold V2Sound.siMem qSiThree pSNat56; norm_num

private theorem q_siMem_four : V2Sound.siMem qSiFour 4 := by
  unfold V2Sound.siMem qSiFour pSNat56; norm_num

private def qDummyBox : CBox6 :=
  ⟨vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩,
   vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩⟩

theorem q_siMem_pi2 : V2Sound.siMem qSiPi2 (Real.pi / 2) :=
  (lpLit7S56_sound (box := mkSBox56 qDummyBox) (b := qDummyBox)
    (mk7 0) (.const qSiPi2) (fun _ => Real.pi / 2) rfl rfl).v_mem

theorem q_siMem_pi4 : V2Sound.siMem qSiPi4 (Real.pi / 4) :=
  (lpLit7S56_sound (box := mkSBox56 qDummyBox) (b := qDummyBox)
    (mk7 1) (.const qSiPi4) (fun _ => Real.pi / 4) rfl rfl).v_mem

theorem q_siMem_threePi4 : V2Sound.siMem qSiThreePi4 (3 * (Real.pi / 4)) :=
  V2Sound.siMem_mul56 q_siMem_three q_siMem_pi4

private theorem q_arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have hdiv : (t + 1) / (1 - t * 1) = (t + 1) * (1 - t)⁻¹ := by rw [mul_one, div_eq_mul_inv]
  rw [hdiv] at h; linarith

private theorem q_arctan_shift_hi {t : ℝ} (ht : -1 < t) :
    3 * (Real.pi / 4) + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at h
  have hdiv : (t + -1) / (1 - t * -1) = (t - 1) * (t + 1)⁻¹ := by
    have h1 : t + -1 = t - 1 := by ring
    have h2 : 1 - t * -1 = t + 1 := by ring
    rw [h1, h2, div_eq_mul_inv]
  rw [hdiv] at h; linarith

theorem q_siMem_pi : V2Sound.siMem qSiPi Real.pi :=
  (lpLit7S56_sound (box := mkSBox56 qDummyBox) (b := qDummyBox)
    (mk7 2) (.const qSiPi) (fun _ => Real.pi) rfl rfl).v_mem

theorem q_siMem_sol0 : V2Sound.siMem qSiSol0 sol0 :=
  (lpLit7S56_sound (box := mkSBox56 qDummyBox) (b := qDummyBox)
    (mk7 3) (.const qSiSol0) (fun _ => sol0) rfl rfl).v_mem

theorem q_siMem_rhoSlope : V2Sound.siMem qSiRhoSlope ((25 / 13 : ℝ) * const1) :=
  (lpLit7S56_sound (box := mkSBox56 qDummyBox) (b := qDummyBox)
    (mk7 5) (.const qSiRhoSlope) (fun _ => (25 / 13 : ℝ) * const1) rfl rfl).v_mem

theorem q_siMem_halfRhoSlope :
    V2Sound.siMem qSiHalfRhoSlope ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) := by
  have h := q_siMem_rhoSlope
  unfold V2Sound.siMem qSiRhoSlope pSNat56 at h; dsimp only at h
  unfold V2Sound.siMem qSiHalfRhoSlope pSNat56; dsimp only
  push_cast at h ⊢
  constructor <;> linarith

private theorem q_fqiMem_of_siMem {I : SI} {v : ℝ} (h : V2Sound.siMem I v) :
    fqiMem (siToFQI I) v := by
  have h1 := V2Sound.siMem_iff_fqi.mp h
  have hp : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]
  unfold fqiMem; rw [hp]; exact h1

private theorem q_packQRUpNat56_pos_of_fPack {q : OxI.QR}
    (h : (0 : Int) < fPackQRUp56 q) : 0 < packQRUpNat56 q := by
  have hnum : (0 : Int) < q.n := by
    by_contra hle; push Not at hle
    have h1 : (0 : Int) ≤ -(q.n * pS56) := by
      have : -(q.n * pS56) = (-q.n) * pS56 := by ring
      rw [this]; exact mul_nonneg (by omega) (by decide)
    have h2 : (0 : Int) ≤ Int.ediv (-(q.n * pS56)) ((q.d : Int) + 1) :=
      Int.ediv_nonneg h1 (by omega)
    unfold fPackQRUp56 at h; omega
  have hqr : (0 : ℝ) < (qrToQ q : ℝ) := by
    have hnumR : (0 : ℝ) < (q.n : ℝ) := by exact_mod_cast hnum
    have hdenR : (0 : ℝ) < (q.d : ℝ) + 1 := by positivity
    change (0 : ℝ) < (Kepler.Nli.Engines.OxCompact.qrVal q : ℝ)
    rw [Kepler.Nli.Engines.OxCompact.qrVal_toR]; exact div_pos hnumR hdenR
  have hge := V2Sound.packQRUpNat56_ge q
  have hpS : (0 : ℝ) < (pSNat56 : ℝ) := by norm_num [pSNat56]
  have hposR : (0 : ℝ) < (packQRUpNat56 q : ℝ) := by
    have hdiv : (0 : ℝ) < (packQRUpNat56 q : ℝ) / (pSNat56 : ℝ) := lt_of_lt_of_le hqr hge
    exact (div_pos_iff_of_pos_right hpS).mp hdiv
  exact_mod_cast hposR

private theorem q_qrToQ_le {a b : OxI.QR} (h : a.le b = true) : (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  exact_mod_cast (qrVal_le a b).mp h

private theorem q_qrToQ_lt {a b : OxI.QR} (h : a.lt b = true) : (qrToQ a : ℝ) < (qrToQ b : ℝ) := by
  exact_mod_cast (qrVal_lt a b).mp h

private theorem q_mkSBox_a_of_flat {b : CBox6} (i : Fin 6)
    (hi : (mkFlatBox56 b).getA i = true) : (mkSBox56 b).a.get i = true := by
  fin_cases i <;>
    (simp only [mkFlatBox56, FlatBox56.getA, decide_eq_true_eq] at hi;
     simp only [mkSBox56, SBoxA.get, decide_eq_true_eq];
     exact q_packQRUpNat56_pos_of_fPack hi)

private theorem q_sActiveEncl_to_activeEncl {b : CBox6} {ff : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (h : V2Sound.SActiveEncl (mkSBox56 b) b ff X) :
    ActiveEncl b ff (sJetToFlatJet6 X) where
  diff2 := fun x hx => h.diff2 x hx
  v_mem := by rw [V2Sound.sJetToFlatJet6_v]; exact q_fqiMem_of_siMem h.v_mem
  g_mem := fun i hi => by
    rw [V2Sound.sJetToFlatJet6_getG]
    exact q_fqiMem_of_siMem (h.g_mem i (q_mkSBox_a_of_flat i hi))
  e_mem := fun i j hi hj ξ hξ => by
    rw [V2Sound.sJetToFlatJet6_getE]
    exact q_fqiMem_of_siMem (h.e_mem i j (q_mkSBox_a_of_flat i hi) (q_mkSBox_a_of_flat j hj) ξ hξ)
  const_ok := fun hc => by rw [V2Sound.sJetToFlatJet6_isConst] at hc; cases hc

/-! ## 3. Master Cover Tree Soundness (`checkQuadTreeDirect_sound`) -/

private theorem q_boxSplitLeft_sub {b : CBox6} {dim : Fin 6} {cut : OxI.QR}
    (hc : cut.le (b.hi dim) = true) :
    ∀ x, (tBox (boxSplitLeft b dim cut)).mem x → (tBox b).mem x := by
  intro x hx i; have hxi := hx i; dsimp only [boxSplitLeft, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = dim
  · subst h; simp only [↓reduceIte] at hxi; exact ⟨hxi.1, le_trans hxi.2 (q_qrToQ_le hc)⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem q_boxSplitRight_sub {b : CBox6} {dim : Fin 6} {cut : OxI.QR}
    (hc : (b.lo dim).le cut = true) :
    ∀ x, (tBox (boxSplitRight b dim cut)).mem x → (tBox b).mem x := by
  intro x hx i; have hxi := hx i; dsimp only [boxSplitRight, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = dim
  · subst h; simp only [↓reduceIte] at hxi; exact ⟨le_trans (q_qrToQ_le hc) hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem q_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i; unfold boxPinFace tBox
  by_cases h : i = d
  · subst h; cases toHi <;> (simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact ⟨le_rfl, le_rfl⟩)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hx i

private theorem q_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (d : Fin 6) (toHi : Bool) :
    ∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x := by
  intro x hx i; have hxi := hx i; dsimp only [boxPinFace, tBox] at hxi; dsimp only [tBox]
  by_cases h : i = d
  · subst h
    have hle : (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
      have h1 := hv
      simp only [boxValidB, List.all_eq_true, List.mem_finRange, true_implies] at h1
      exact q_qrToQ_le (h1 i)
    cases toHi
    · simp only [Bool.false_eq_true, ↓reduceIte] at hxi; exact ⟨hxi.1, le_trans hxi.2 hle⟩
    · simp only [↓reduceIte] at hxi; exact ⟨le_trans hle hxi.1, hxi.2⟩
  · simp only [h, ↓reduceIte] at hxi; exact hxi

private theorem q_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h1 : p.1 = d
  · subst h1; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h1]; exact hbase

private theorem q_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d),
      Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp; simp only [List.mem_filter, bne_iff_ne] at hp
  have hbase := hsym p hp.1; rw [Function.update_of_ne hp.2]
  by_cases h2 : p.2 = d
  · subst h2; simp only [Function.update_self]; linarith
  · rw [Function.update_of_ne h2]; exact hbase

theorem checkQuadTreeDirect_sound
    (ev : SBox56 → Nat → List OxI.QR → Option SJet56)
    (F : (Fin 6 → ℝ) → ℝ)
    (root : CBox6)
    (hev : ∀ (cur : CBox6) (tags : Nat) (sqrts : List OxI.QR) (R : SJet56),
      boxValidB cur.lo cur.hi = true →
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      ev (mkSBox56 cur) tags sqrts = some R →
      ∃ ff : (Fin 6 → ℝ) → ℝ,
        V2Sound.SActiveEncl (mkSBox56 cur) cur ff R ∧
        (∀ x, (tBox cur).mem x → ff x = F x)) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkQuadTreeDirect ev symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
        0 < F x := by
  intro tree
  induction tree with
  | k2t tags sqrts =>
    intro symPairs cur hsub hchk x hx _
    unfold checkQuadTreeDirect checkQuadLeafDirect at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      cases hr : ev (mkSBox56 cur) tags sqrts with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        obtain ⟨ff, hAE, hff⟩ := hev cur tags sqrts r hv hsub hr
        rw [← hff x hx]
        exact V2Sound.sSlackOk56_pos (V2Sound.mkSBox56_ok hv) hAE hchk x hx
    · cases hchk
  | quad tags sqrts =>
    intro symPairs cur hsub hchk x hx _
    unfold checkQuadTreeDirect checkQuadLeafDirect at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      cases hr : ev (mkSBox56 cur) tags sqrts with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        obtain ⟨ff, hAE, hff⟩ := hev cur tags sqrts r hv hsub hr
        rw [← hff x hx]
        exact pCheckQuadCert56_pos hv (q_sActiveEncl_to_activeEncl hAE) hchk x hx
    · cases hchk
  | dualChol tags sqrts lam =>
    intro symPairs cur hsub hchk x hx _
    unfold checkQuadTreeDirect checkQuadLeafDirect at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      cases hr : ev (mkSBox56 cur) tags sqrts with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk
        obtain ⟨ff, hAE, hff⟩ := hev cur tags sqrts r hv hsub hr
        rw [← hff x hx]
        exact pCheckDualChol56_pos hv (q_sActiveEncl_to_activeEncl hAE) lam hchk x hx
    · cases hchk
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym
    simp only [checkQuadTreeDirect, Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hc1, hc2⟩, hL⟩, hR⟩ := hchk
    by_cases hle : x dim ≤ (qrToQ cut : ℝ)
    · have hxL : (tBox (boxSplitLeft cur dim cut)).mem x := by
        intro i; unfold boxSplitLeft tBox
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihl symPairs _ (fun y hy => hsub y (q_boxSplitLeft_sub hc2 y hy)) hL x hxL hsym
    · have hxR : (tBox (boxSplitRight cur dim cut)).mem x := by
        intro i; unfold boxSplitRight tBox
        by_cases h : i = dim
        · subst h; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
        · simp only [h, ↓reduceIte]; exact hx i
      exact ihr symPairs _ (fun y hy => hsub y (q_boxSplitRight_sub hc1 y hy)) hR x hxR hsym
  | monoPin dim toHi tags sqrts child ih =>
    intro symPairs cur hsub hchk x hx hsym
    unfold checkQuadTreeDirect at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      cases hr : ev (mkSBox56 cur) tags sqrts with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk; dsimp only at hchk
        split at hchk
        · rename_i hm
          obtain ⟨ff, hAE, hff⟩ := hev cur tags sqrts r hv hsub hr
          have hle := pCheckMonoDir56_sound hv (q_sActiveEncl_to_activeEncl hAE) dim toHi hm x hx
          let xpin := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
          have hxpin : (tBox (boxPinFace cur dim toHi)).mem xpin := q_boxPinFace_mem hx dim toHi
          have hsym' : ∀ p ∈ symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim),
              xpin p.1 ≤ xpin p.2 := by
            cases toHi
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact q_symPairs_update_lo hsym dim (hx dim).1
            · simp only [↓reduceIte]
              exact q_symPairs_update_hi hsym dim (hx dim).2
          have hpos := ih _ _ (fun y hy => hsub y (q_boxPinFace_sub hv dim toHi y hy)) hchk xpin hxpin hsym'
          have hpin_in : (tBox cur).mem xpin := q_boxPinFace_sub hv dim toHi xpin hxpin
          rw [← hff x hx]; rw [← hff xpin hpin_in] at hpos; linarith
        · cases hchk
    · cases hchk
  | concaveSplit dim tags sqrts loChild hiChild ihLo ihHi =>
    intro symPairs cur hsub hchk x hx hsym
    unfold checkQuadTreeDirect at hchk; dsimp only at hchk
    split at hchk
    · rename_i hv
      cases hr : ev (mkSBox56 cur) tags sqrts with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
        rw [hr] at hchk; dsimp only at hchk
        split at hchk
        · rename_i hc
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨hlo, hhi⟩ := hchk
          obtain ⟨ff, hAE, hff⟩ := hev cur tags sqrts r hv hsub hr
          have hmin := pCheckConcave56_sound hv (q_sActiveEncl_to_activeEncl hAE) dim hc x hx
          let xlo := Function.update x dim (qrToQ (cur.lo dim) : ℝ)
          let xhi := Function.update x dim (qrToQ (cur.hi dim) : ℝ)
          have hxlo : (tBox (boxPinFace cur dim false)).mem xlo := by
            simpa [xlo] using q_boxPinFace_mem hx dim false
          have hxhi : (tBox (boxPinFace cur dim true)).mem xhi := by
            simpa [xhi] using q_boxPinFace_mem hx dim true
          have hposLo := ihLo _ _ (fun y hy => hsub y (q_boxPinFace_sub hv dim false y hy)) hlo xlo hxlo
            (q_symPairs_update_lo hsym dim (hx dim).1)
          have hposHi := ihHi _ _ (fun y hy => hsub y (q_boxPinFace_sub hv dim true y hy)) hhi xhi hxhi
            (q_symPairs_update_hi hsym dim (hx dim).2)
          have hlo_in := q_boxPinFace_sub hv dim false xlo hxlo
          have hhi_in := q_boxPinFace_sub hv dim true xhi hxhi
          rw [← hff x hx]
          rw [← hff xlo hlo_in] at hposLo
          rw [← hff xhi hhi_in] at hposHi
          exact lt_of_lt_of_le (lt_min hposLo hposHi) hmin
        · cases hchk
    · cases hchk
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym
    simp only [checkQuadTreeDirect, Bool.and_eq_true] at hchk
    have hmem : (a, b) ∈ symPairs := by
      have := hchk.1
      unfold memSymPair at this
      rw [List.any_eq_true] at this
      obtain ⟨p, hp, hpeq⟩ := this
      simp only [Bool.and_eq_true, beq_iff_eq] at hpeq
      rcases p with ⟨p1, p2⟩; simp only at hpeq; rw [← hpeq.1, ← hpeq.2]; exact hp
    have hab : x a ≤ x b := hsym (a, b) hmem
    have hlt := q_qrToQ_lt hchk.2
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith
  | disj _ _ | guardPrune =>
    intro _ _ _ hchk; simp [checkQuadTreeDirect] at hchk

/-! ## 4. Direct Geometry & Euler/Lagrange Evaluator Soundness -/

private theorem q_mkCoord0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 0)
      (if (mkSBox56 b).a.a0 then .lin (mkSBox56 b).c.c0 ⟨siOne56, .zero, .zero, .zero, .zero, .zero⟩
       else .const (mkSBox56 b).c.c0) :=
  V2Sound.sActiveEncl_coord hb 0 rfl

private theorem q_mkCoord1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 1)
      (if (mkSBox56 b).a.a1 then .lin (mkSBox56 b).c.c1 ⟨.zero, siOne56, .zero, .zero, .zero, .zero⟩
       else .const (mkSBox56 b).c.c1) :=
  V2Sound.sActiveEncl_coord hb 1 rfl

private theorem q_mkCoord2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 2)
      (if (mkSBox56 b).a.a2 then .lin (mkSBox56 b).c.c2 ⟨.zero, .zero, siOne56, .zero, .zero, .zero⟩
       else .const (mkSBox56 b).c.c2) :=
  V2Sound.sActiveEncl_coord hb 2 rfl

private theorem q_mkCoord3_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 3)
      (if (mkSBox56 b).a.a3 then .lin (mkSBox56 b).c.c3 ⟨.zero, .zero, .zero, siOne56, .zero, .zero⟩
       else .const (mkSBox56 b).c.c3) :=
  V2Sound.sActiveEncl_coord hb 3 rfl

private theorem q_mkCoord4_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 4)
      (if (mkSBox56 b).a.a4 then .lin (mkSBox56 b).c.c4 ⟨.zero, .zero, .zero, .zero, siOne56, .zero⟩
       else .const (mkSBox56 b).c.c4) :=
  V2Sound.sActiveEncl_coord hb 4 rfl

private theorem q_mkCoord5_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 5)
      (if (mkSBox56 b).a.a5 then .lin (mkSBox56 b).c.c5 ⟨.zero, .zero, .zero, .zero, .zero, siOne56⟩
       else .const (mkSBox56 b).c.c5) :=
  V2Sound.sActiveEncl_coord hb 5 rfl

private theorem q_mulK {box : SBox56} {b : CBox6} (hb : V2Sound.SBoxOk box b)
    {fa : (Fin 6 → ℝ) → ℝ} {A : SJet56} {k : ℝ} {c : SI}
    (hA : V2Sound.SActiveEncl box b fa A) (hc : V2Sound.siMem c k) :
    V2Sound.SActiveEncl box b (fun x => fa x * k) (sMulJetK56 A c) :=
  V2Sound.sActiveEncl_mulK hb hA (V2Sound.sActiveEncl_const k hc)

private theorem q_linAff_encl {b : CBox6} (_hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (k : Fin 3) (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b ⟨k.val, by omega⟩ - 2) * slope)) :
    let box := mkSBox56 b
    let sEff : SI := match k.val with
      | 0 => if box.a.a0 then sS else .zero
      | 1 => if box.a.a1 then sS else .zero
      | _ => if box.a.a2 then sS else .zero
    let g : SVec6 := match k.val with
      | 0 => ⟨sEff, .zero, .zero, .zero, .zero, .zero⟩
      | 1 => ⟨.zero, sEff, .zero, .zero, .zero, .zero⟩
      | _ => ⟨.zero, .zero, sEff, .zero, .zero, .zero⟩
    V2Sound.SActiveEncl box b
      (fun x => offset + (x ⟨k.val, by omega⟩ - 2) * slope) (.lin vS g) := by
  let kf : Fin 6 := ⟨k.val, by omega⟩
  have hp1 : ∀ (i : Fin 6) (x : Fin 6 → ℝ),
      partial1 i (fun y => offset + (y kf - 2) * slope) x =
        if i = kf then slope else 0 := by
    intro i x
    have hproj : HasFDerivAt (fun y : Fin 6 → ℝ => y kf)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) kf) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) kf).hasFDerivAt
    have hfd : HasFDerivAt (fun y : Fin 6 → ℝ => offset + (y kf - 2) * slope)
        (slope • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) kf)) x := by
      have h1 : HasFDerivAt (fun y : Fin 6 → ℝ => y kf - 2)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) kf) x :=
        hproj.sub_const (2 : ℝ)
      have h2 : HasFDerivAt (fun y : Fin 6 → ℝ => (y kf - 2) * slope)
          (slope • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) kf)) x := by
        simpa [mul_comm] using h1.const_mul slope
      exact h2.const_add offset
    unfold partial1
    rw [hfd.fderiv]
    simp [coord, Pi.single_apply, eq_comm]
  have hp2 : ∀ (j i : Fin 6) (x : Fin 6 → ℝ),
      partial2 j i (fun y => offset + (y kf - 2) * slope) x = 0 := by
    intro j i x
    unfold partial2
    have heq : (fun y => partial1 i (fun z => offset + (z kf - 2) * slope) y) =
        fun _ => if i = kf then slope else 0 := funext (hp1 i)
    rw [heq]; simp
  refine {
    diff2 := fun x _ =>
      contDiffAt_const.add
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) kf).contDiff.contDiffAt).sub
          contDiffAt_const).mul contDiffAt_const)
    v_mem := hv
    g_mem := fun i hi => by
      rw [hp1 i]
      fin_cases k <;> fin_cases i <;>
        (simp only [kf, SJet56.getG, SVec6.get, SBoxA.get] at hi ⊢;
         first
         | (simp only [hi, ↓reduceIte]; simpa using hs)
         | simp [V2Sound.siMem])
    e_mem := fun i j _ _ ξ _ => by
      rw [hp2 j i ξ]; simp [SJet56.getE, V2Sound.siMem]
    const_ok := fun _ h => by cases h
    lin_ok := fun _ _ _ i _ x _ => by rw [hp1 i x, hp1 i (V2Sound.boxMidV2 b)]
    hess_rows := fun _ _ _ h => by cases h }

private theorem q_linCoord_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) (k : Fin 3) :
    let box := mkSBox56 b
    let sEff : SI := match k.val with
      | 0 => if box.a.a0 then siOne56 else .zero
      | 1 => if box.a.a1 then siOne56 else .zero
      | _ => if box.a.a2 then siOne56 else .zero
    let g : SVec6 := match k.val with
      | 0 => ⟨sEff, .zero, .zero, .zero, .zero, .zero⟩
      | 1 => ⟨.zero, sEff, .zero, .zero, .zero, .zero⟩
      | _ => ⟨.zero, .zero, sEff, .zero, .zero, .zero⟩
    V2Sound.SActiveEncl box b (fun x => x ⟨k.val, by omega⟩)
      (.lin (box.c.get ⟨k.val, by omega⟩) g) := by
  have h := q_linAff_encl hb k 1 2 V2Sound.siMem_one
    (by simpa [sub_add_cancel] using hb.c_mem ⟨k.val, by omega⟩)
  have hfun : (fun x : Fin 6 → ℝ => (2 : ℝ) + (x ⟨k.val, by omega⟩ - 2) * 1) =
      (fun x => x ⟨k.val, by omega⟩) := by funext x; ring
  simpa only [hfun] using h

private theorem q_mulAff0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {av s : SI} {B : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa (.lin av ⟨s, .zero, .zero, .zero, .zero, .zero⟩))
    (hB : V2Sound.SActiveEncl (mkSBox56 b) b fb B) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fa x * fb x) (qMulAff0 (mkSBox56 b) av s B) := by
  rw [qMulAff0_eq]; exact V2Sound.sActiveEncl_mulS hb hA hB

private theorem q_mulAff1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {av s : SI} {B : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa (.lin av ⟨.zero, s, .zero, .zero, .zero, .zero⟩))
    (hB : V2Sound.SActiveEncl (mkSBox56 b) b fb B) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fa x * fb x) (qMulAff1 (mkSBox56 b) av s B) := by
  rw [qMulAff1_eq]; exact V2Sound.sActiveEncl_mulS hb hA hB

private theorem q_mulAff2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fb : (Fin 6 → ℝ) → ℝ} {av s : SI} {B : SJet56}
    (hA : V2Sound.SActiveEncl (mkSBox56 b) b fa (.lin av ⟨.zero, .zero, s, .zero, .zero, .zero⟩))
    (hB : V2Sound.SActiveEncl (mkSBox56 b) b fb B) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fa x * fb x) (qMulAff2 (mkSBox56 b) av s B) := by
  rw [qMulAff2_eq]; exact V2Sound.sActiveEncl_mulS hb hA hB

private theorem q_linAff0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 0 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 0 - 2) * slope)
      (.lin vS ⟨if (mkSBox56 b).a.a0 then sS else .zero, .zero, .zero, .zero, .zero, .zero⟩) :=
  q_linAff_encl hb 0 slope offset hs hv

private theorem q_linAff1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 1 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 1 - 2) * slope)
      (.lin vS ⟨.zero, if (mkSBox56 b).a.a1 then sS else .zero, .zero, .zero, .zero, .zero⟩) :=
  q_linAff_encl hb 1 slope offset hs hv

private theorem q_linAff2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (slope offset : ℝ) {sS vS : SI}
    (hs : V2Sound.siMem sS slope)
    (hv : V2Sound.siMem vS (offset + (V2Sound.boxMidV2 b 2 - 2) * slope)) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => offset + (x 2 - 2) * slope)
      (.lin vS ⟨.zero, .zero, if (mkSBox56 b).a.a2 then sS else .zero, .zero, .zero, .zero⟩) :=
  q_linAff_encl hb 2 slope offset hs hv

private theorem q_linCoord0_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 0)
      (.lin (mkSBox56 b).c.c0 ⟨if (mkSBox56 b).a.a0 then siOne56 else .zero, .zero, .zero, .zero, .zero, .zero⟩) :=
  q_linCoord_encl hb 0

private theorem q_linCoord1_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 1)
      (.lin (mkSBox56 b).c.c1 ⟨.zero, if (mkSBox56 b).a.a1 then siOne56 else .zero, .zero, .zero, .zero, .zero⟩) :=
  q_linCoord_encl hb 1

private theorem q_linCoord2_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b) :
    V2Sound.SActiveEncl (mkSBox56 b) b (fun x => x 2)
      (.lin (mkSBox56 b).c.c2 ⟨.zero, .zero, if (mkSBox56 b).a.a2 then siOne56 else .zero, .zero, .zero, .zero⟩) :=
  q_linCoord_encl hb 2

private theorem q_sqrt_4_mul_sq {y D : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * D) = 2 * y * Real.sqrt D := by
  have h1 : 4 * (y * y) * D = (2 * y) * (2 * y) * D := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]

private theorem evalDeltaDirect56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fx0 fx1 fx2 fx3 fx4 fx5 : (Fin 6 → ℝ) → ℝ} {x0 x1 x2 x3 x4 x5 : SJet56}
    (hx0 : V2Sound.SActiveEncl (mkSBox56 b) b fx0 x0)
    (hx1 : V2Sound.SActiveEncl (mkSBox56 b) b fx1 x1)
    (hx2 : V2Sound.SActiveEncl (mkSBox56 b) b fx2 x2)
    (hx3 : V2Sound.SActiveEncl (mkSBox56 b) b fx3 x3)
    (hx4 : V2Sound.SActiveEncl (mkSBox56 b) b fx4 x4)
    (hx5 : V2Sound.SActiveEncl (mkSBox56 b) b fx5 x5) :
    let res := evalDeltaDirect56 (mkSBox56 b) x0 x1 x2 x3 x4 x5
    ∃ fDel : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 b) b fDel res.1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fx1 x + fx2 x - fx3 x) res.2.1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fx0 x + fx2 x - fx4 x) res.2.2.1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b (fun x => fx0 x + fx1 x - fx5 x) res.2.2.2 ∧
      (∀ x, fDel x = deltaX (fx0 x) (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x)) := by
  unfold evalDeltaDirect56; dsimp only
  have ha1 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hx1 hx2) hx3
  have ha2 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hx0 hx2) hx4
  have ha3 := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb hx0 hx1) hx5
  have hxa1 := V2Sound.sActiveEncl_mulS hb hx0 (V2Sound.sActiveEncl_sqr hb ha1)
  have hxa2 := V2Sound.sActiveEncl_mulS hb hx1 (V2Sound.sActiveEncl_sqr hb ha2)
  have hxa3 := V2Sound.sActiveEncl_mulS hb hx2 (V2Sound.sActiveEncl_sqr hb ha3)
  have ht4x := V2Sound.sActiveEncl_mulS hb (q_mulK hb hx0 q_siMem_four)
    (V2Sound.sActiveEncl_mulS hb hx1 hx2)
  have hta123 := V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_mulS hb ha1 ha2) ha3
  have hdel := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_add hb ht4x hta123)
    (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hxa1 hxa2) hxa3)
  exact ⟨_, hdel, ha1, ha2, ha3, fun x => by unfold deltaX; ring⟩

private theorem evalSolDirect56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fy2 fa1 fa2 fa3 fSD : (Fin 6 → ℝ) → ℝ} {y2 a1 a2 a3 sqrtD sol : SJet56}
    (hy2 : V2Sound.SActiveEncl (mkSBox56 b) b fy2 y2)
    (ha1 : V2Sound.SActiveEncl (mkSBox56 b) b fa1 a1)
    (ha2 : V2Sound.SActiveEncl (mkSBox56 b) b fa2 a2)
    (ha3 : V2Sound.SActiveEncl (mkSBox56 b) b fa3 a3)
    (hSD : V2Sound.SActiveEncl (mkSBox56 b) b fSD sqrtD)
    (hev : evalSolDirect56 (mkSBox56 b) y2 a1 a2 a3 sqrtD = some sol) :
    ∃ fSol : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 b) b fSol sol ∧
      (∀ x, fSol x = Real.arctan (fSD x * (x 0 * (x 1 * fy2 x) * 2 +
        (x 0 * fa1 x + x 1 * fa2 x + x 2 * fa3 x))⁻¹) * 2) := by
  unfold evalSolDirect56 at hev; dsimp only at hev
  have hl0 := q_linCoord0_encl hb; have hl1 := q_linCoord1_encl hb; have hl2 := q_linCoord2_encl hb
  have h12 := q_mulAff1_encl hb hl1 hy2
  have h012 := q_mulAff0_encl hb hl0 h12
  have h0a1 := q_mulAff0_encl hb hl0 ha1
  have h1a2 := q_mulAff1_encl hb hl1 ha2
  have h2a3 := q_mulAff2_encl hb hl2 ha3
  have heA2 := V2Sound.sActiveEncl_add hb (q_mulK hb h012 q_siMem_two)
    (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb h0a1 h1a2) h2a3)
  split at hev
  · cases hev
  · rename_i invEA2 hinvE
    have hinvEA2 := (V2Sound.sActiveEncl_inv hb heA2 hinvE).2
    split at hev
    · cases hev
    · rename_i atSol hatS
      injection hev with hsol; subst hsol
      have hatSol := V2Sound.sActiveEncl_atan hb (V2Sound.sActiveEncl_mulS hb hSD hinvEA2) hatS
      exact ⟨_, q_mulK hb hatSol q_siMem_two, fun _ => rfl⟩

private theorem evalDihDirect56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (tag : Nat) {fS fDen fx1 fx2 fx3 fx4 fx5 fx6 : (Fin 6 → ℝ) → ℝ}
    {S yTwoSqrtD xk xb xc xd xe xf res : SJet56}
    (hS : V2Sound.SActiveEncl (mkSBox56 b) b fS S)
    (hDen : V2Sound.SActiveEncl (mkSBox56 b) b fDen yTwoSqrtD)
    (hxk : V2Sound.SActiveEncl (mkSBox56 b) b fx1 xk)
    (hxb : V2Sound.SActiveEncl (mkSBox56 b) b fx2 xb)
    (hxc : V2Sound.SActiveEncl (mkSBox56 b) b fx3 xc)
    (hxd : V2Sound.SActiveEncl (mkSBox56 b) b fx4 xd)
    (hxe : V2Sound.SActiveEncl (mkSBox56 b) b fx5 xe)
    (hxf : V2Sound.SActiveEncl (mkSBox56 b) b fx6 xf)
    (hsum : ∀ x, fS x = fx1 x + fx2 x + fx3 x + fx4 x + fx5 x + fx6 x)
    (hev : evalDihDirect56 (mkSBox56 b) tag S yTwoSqrtD xk xb xc xd xe xf = some res) :
    ∃ fD : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 b) b fD res ∧
      (∀ x, (tBox b).mem x →
        fD x = Real.pi / 2 + Real.arctan (-deltaX4 (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x) (fx6 x) * (fDen x)⁻¹)) := by
  unfold evalDihDirect56 at hev; dsimp only at hev
  have hd4 := V2Sound.sActiveEncl_add hb
    (V2Sound.sActiveEncl_mulS hb (V2Sound.sActiveEncl_sub hb hxe hxc) (V2Sound.sActiveEncl_sub hb hxb hxf))
    (V2Sound.sActiveEncl_mulS hb hxk
      (V2Sound.sActiveEncl_sub hb
        (V2Sound.sActiveEncl_sub hb hS (q_mulK hb hxk q_siMem_two))
        (q_mulK hb hxd q_siMem_three)))
  have hd4_eq : ∀ x, (fx5 x - fx3 x) * (fx2 x - fx6 x) +
      fx1 x * (fS x - fx1 x * 2 - fx4 x * 3) =
      deltaX4 (fx1 x) (fx2 x) (fx3 x) (fx4 x) (fx5 x) (fx6 x) := fun x => by
    rw [hsum x]; unfold deltaX4; ring
  split at hev
  · cases hev
  · rename_i invDen hinvD
    have hinvDen := (V2Sound.sActiveEncl_inv hb hDen hinvD).2
    have ht := V2Sound.sActiveEncl_mulS hb
      (V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 0 V2Sound.siMem_zero) hd4) hinvDen
    cases htag0 : (tag == 0)
    · simp only [htag0, Bool.false_eq_true, ↓reduceIte] at hev
      cases htag1 : (tag == 1)
      · simp only [htag1, Bool.false_eq_true, ↓reduceIte] at hev
        split at hev
        · cases hev
        · rename_i invtp1 hinv2
          have htp1 := V2Sound.sActiveEncl_add hb ht (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)
          have ⟨hpos2, hinv2E⟩ := V2Sound.sActiveEncl_inv hb htp1 hinv2
          have hu := V2Sound.sActiveEncl_mulS hb
            (V2Sound.sActiveEncl_sub hb ht (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)) hinv2E
          split at hev
          · cases hev
          · rename_i atT hatT
            injection hev with hres; subst hres
            have hat := V2Sound.sActiveEncl_atan hb hu hatT
            refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ q_siMem_threePi4) hat, fun x hx => ?_⟩
            have hgt : -1 < (0 - ((fx5 x - fx3 x) * (fx2 x - fx6 x) +
                fx1 x * (fS x - fx1 x * 2 - fx4 x * 3))) * (fDen x)⁻¹ := by
              have hp := hpos2 rfl x hx; linarith
            rw [q_arctan_shift_hi hgt]; simp only [zero_sub, hd4_eq x]
      · simp only [htag1, ↓reduceIte] at hev
        split at hev
        · cases hev
        · rename_i inv1mt hinv1
          have h1mt := V2Sound.sActiveEncl_sub hb (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one) ht
          have ⟨hpos1, hinv1E⟩ := V2Sound.sActiveEncl_inv hb h1mt hinv1
          have hu := V2Sound.sActiveEncl_mulS hb
            (V2Sound.sActiveEncl_add hb ht (V2Sound.sActiveEncl_const 1 V2Sound.siMem_one)) hinv1E
          split at hev
          · cases hev
          · rename_i atT hatT
            injection hev with hres; subst hres
            have hat := V2Sound.sActiveEncl_atan hb hu hatT
            refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ q_siMem_pi4) hat, fun x hx => ?_⟩
            have hlt : (0 - ((fx5 x - fx3 x) * (fx2 x - fx6 x) +
                fx1 x * (fS x - fx1 x * 2 - fx4 x * 3))) * (fDen x)⁻¹ < 1 := by
              have hp := hpos1 rfl x hx; linarith
            rw [q_arctan_shift_lo hlt]; simp only [zero_sub, hd4_eq x]
    · simp only [htag0, ↓reduceIte] at hev
      split at hev
      · cases hev
      · rename_i atT hatT
        injection hev with hres; subst hres
        have hat := V2Sound.sActiveEncl_atan hb ht hatT
        refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_const _ q_siMem_pi2) hat, fun x _ => ?_⟩
        simp only [zero_sub, hd4_eq x]

theorem evalTetraGeom56_sound {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    (hpos : ∀ x, (tBox b).mem x → ∀ i : Fin 6, 0 < x i)
    (hdpos : ∀ x, (tBox b).mem x → 0 < deltaXY x)
    (hu1 : ∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox b).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox b).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox b).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    {tags : Nat} {s0 s1 s2 s3 : OxI.QR} {sol dih0 dih1 dih2 : SJet56}
    (hev : evalTetraGeom56 (mkSBox56 b) tags s0 s1 s2 s3 = some (sol, dih0, dih1, dih2)) :
    ∃ (fSol fD0 fD1 fD2 : (Fin 6 → ℝ) → ℝ),
      V2Sound.SActiveEncl (mkSBox56 b) b fSol sol ∧
      V2Sound.SActiveEncl (mkSBox56 b) b fD0 dih0 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b fD1 dih1 ∧
      V2Sound.SActiveEncl (mkSBox56 b) b fD2 dih2 ∧
      (∀ x, (tBox b).mem x → fSol x = solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) ∧
      (∀ x, (tBox b).mem x → fD0 x = cycDihY 0 x) ∧
      (∀ x, (tBox b).mem x → fD1 x = cycDihY 1 x) ∧
      (∀ x, (tBox b).mem x → fD2 x = cycDihY 2 x) := by
  unfold evalTetraGeom56 at hev; dsimp only at hev
  have hy0 := q_mkCoord0_encl hb; have hy1 := q_mkCoord1_encl hb; have hy2 := q_mkCoord2_encl hb
  have hy3 := q_mkCoord3_encl hb; have hy4 := q_mkCoord4_encl hb; have hy5 := q_mkCoord5_encl hb
  have hx0 := V2Sound.sActiveEncl_sqr hb hy0; have hx1 := V2Sound.sActiveEncl_sqr hb hy1
  have hx2 := V2Sound.sActiveEncl_sqr hb hy2; have hx3 := V2Sound.sActiveEncl_sqr hb hy3
  have hx4 := V2Sound.sActiveEncl_sqr hb hy4; have hx5 := V2Sound.sActiveEncl_sqr hb hy5
  obtain ⟨fDel, hDel, ha1, ha2, ha3, hDel_eq⟩ := evalDeltaDirect56_sound hb hx0 hx1 hx2 hx3 hx4 hx5
  split at hev
  · cases hev
  · rename_i sqrtD hsq
    have hSD := (V2Sound.sActiveEncl_sqrt hb hDel hsq).2
    have hS := V2Sound.sActiveEncl_add hb
      (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hx0 hx1) hx2)
      (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hx3 hx4) hx5)
    have h2SD := q_mulK hb hSD q_siMem_two
    split at hev
    · cases hev
    · rename_i rSol hSolEv
      obtain ⟨fSol, hSol, hSol_eq⟩ := evalSolDirect56_sound hb hy2 ha1 ha2 ha3 hSD hSolEv
      have hDen0 := q_mulAff0_encl hb (q_linCoord0_encl hb) h2SD
      have hDen1 := q_mulAff1_encl hb (q_linCoord1_encl hb) h2SD
      have hDen2 := q_mulAff2_encl hb (q_linCoord2_encl hb) h2SD
      split at hev
      · cases hev
      · rename_i rD0 hd0
        split at hev
        · cases hev
        · rename_i rD1 hd1
          split at hev
          · cases hev
          · rename_i rD2 hd2
            injection hev with hEqTup; rcases hEqTup with ⟨rfl, rfl, rfl, rfl⟩
            obtain ⟨fD0, hD0, hD0_eq⟩ := evalDihDirect56_sound hb (tags % 4) hS hDen0 hx0 hx1 hx2 hx3 hx4 hx5 (fun _ => by ring) hd0
            obtain ⟨fD1, hD1, hD1_eq⟩ := evalDihDirect56_sound hb ((tags / 4) % 4) hS hDen1 hx1 hx2 hx0 hx4 hx5 hx3 (fun _ => by ring) hd1
            obtain ⟨fD2, hD2, hD2_eq⟩ := evalDihDirect56_sound hb ((tags / 16) % 4) hS hDen2 hx2 hx0 hx1 hx5 hx3 hx4 (fun _ => by ring) hd2
            refine ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, ?_, ?_, ?_, ?_⟩
            · clear hy0 hy1 hy2 hy3 hy4 hy5 hx0 hx1 hx2 hx3 hx4 hx5 hDel ha1 ha2 ha3 hSD hS h2SD hSol hDen0 hDen1 hDen2 hD0 hD1 hD2 hd0 hd1 hd2 hsq hSolEv
              intro x hx
              have hsol_id := solY_eq_two_arctan_eulerA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
                (hpos x hx 0) (hpos x hx 1) (hpos x hx 2)
                (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hdpos x hx)
              have hea_eq : x 0 * (x 1 * x 2) * 2 +
                  (x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) +
                   x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) +
                   x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) =
                  twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
                unfold twoEulerAY; ring
              rw [hSol_eq x, hDel_eq x, hea_eq, hsol_id]; unfold deltaY; rfl
            · clear hy0 hy1 hy2 hy3 hy4 hy5 hx0 hx1 hx2 hx3 hx4 hx5 hDel ha1 ha2 ha3 hSD hS h2SD hSol hDen0 hDen1 hDen2 hD0 hD1 hD2 hd0 hd1 hd2 hsq hSolEv
              intro x hx
              rw [hD0_eq x hx, hDel_eq x]
              have hsq' : x 0 * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x 0 * x 0) * deltaXY x) := by
                rw [q_sqrt_4_mul_sq (hpos x hx 0)]; ring
              rw [cycDihY, Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos x hx 0) (hdpos x hx)]
              simp only [deltaXY] at hsq' ⊢; rw [hsq']
            · clear hy0 hy1 hy2 hy3 hy4 hy5 hx0 hx1 hx2 hx3 hx4 hx5 hDel ha1 ha2 ha3 hSD hS h2SD hSol hDen0 hDen1 hDen2 hD0 hD1 hD2 hd0 hd1 hd2 hsq hSolEv
              intro x hx
              rw [hD1_eq x hx, hDel_eq x]
              have hsym : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x := by
                unfold deltaXY deltaX; ring
              have hsq' : x 1 * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x 1 * x 1) * deltaXY x) := by
                rw [q_sqrt_4_mul_sq (hpos x hx 1)]; ring
              rw [cycDihY, Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos x hx 1) (by rw [hsym]; exact hdpos x hx), hsym]
              simp only [deltaXY] at hsq' ⊢; rw [hsq']
            · clear hy0 hy1 hy2 hy3 hy4 hy5 hx0 hx1 hx2 hx3 hx4 hx5 hDel ha1 ha2 ha3 hSD hS h2SD hSol hDen0 hDen1 hDen2 hD0 hD1 hD2 hd0 hd1 hd2 hsq hSolEv
              intro x hx
              rw [hD2_eq x hx, hDel_eq x]
              have hsym : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x := by
                unfold deltaXY deltaX; ring
              have hsq' : x 2 * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x 2 * x 2) * deltaXY x) := by
                rw [q_sqrt_4_mul_sq (hpos x hx 2)]; ring
              dsimp only [cycDihY]; rw [Kepler.Text.OxAtanBridge.dihY_eq_atn (hpos x hx 2) (by rw [hsym]; exact hdpos x hx), hsym]
              simp only [deltaXY] at hsq' ⊢; rw [hsq']

private noncomputable def qOptAddLin (acc yJ : SJet56) (cS : SI) : SJet56 :=
  match cS with
  | .zero => acc
  | _ => sAddJet56 acc (sMulJetK56 yJ cS)

private theorem q_optAddLin_encl {b : CBox6} (hb : V2Sound.SBoxOk (mkSBox56 b) b)
    {fa fy : (Fin 6 → ℝ) → ℝ} {acc yJ : SJet56} {cR : ℝ} {cS : SI}
    (hAcc : V2Sound.SActiveEncl (mkSBox56 b) b fa acc)
    (hY : V2Sound.SActiveEncl (mkSBox56 b) b fy yJ)
    (hc : V2Sound.siMem cS cR) :
    ∃ fb : (Fin 6 → ℝ) → ℝ,
      V2Sound.SActiveEncl (mkSBox56 b) b fb (qOptAddLin acc yJ cS) ∧
      (∀ x, fb x = fa x + cR * fy x) := by
  cases cS with
  | zero =>
    have hz : cR = 0 := by simpa [V2Sound.siMem] using hc
    exact ⟨fa, hAcc, fun x => by rw [hz]; ring⟩
  | pos _ _ | neg _ _ | mix _ _ =>
    exact ⟨fun x => fa x + fy x * cR,
      V2Sound.sActiveEncl_add hb hAcc (q_mulK hb hY hc),
      fun x => by ring⟩

/-- Direct `SJet56` Euler-taum soundness for `QuadDirect` (`evIneq2`, `evIneq4a`, `evIneq4b`). -/
theorem eulerTaum_pos_direct_quad (c0 cy1 cy2 cy3 : OxI.QR)
    (c0Eff cy1S cy2S cy3S : SI)
    (hc0 : V2Sound.siMem c0Eff ((qrToQ c0 : ℝ) - sol0))
    (hcy1 : V2Sound.siMem cy1S (qrToQ cy1 : ℝ))
    (hcy2 : V2Sound.siMem cy2S (qrToQ cy2 : ℝ))
    (hcy3 : V2Sound.siMem cy3S (qrToQ cy3 : ℝ))
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdpos : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkQuadTreeDirect (evalEulerDirect56 c0Eff cy1S cy2S cy3S) symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < taum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) +
          (qrToQ cy1 : ℝ) * x 1 + (qrToQ cy2 : ℝ) * x 2 + (qrToQ cy3 : ℝ) * x 3 := by
  intro x hx hsym
  refine checkQuadTreeDirect_sound (evalEulerDirect56 c0Eff cy1S cy2S cy3S)
    (fun y => taum (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + (qrToQ c0 : ℝ) +
      (qrToQ cy1 : ℝ) * y 1 + (qrToQ cy2 : ℝ) * y 2 + (qrToQ cy3 : ℝ) * y 3)
    root ?_ tree symPairs root (fun _ h => h) hchk x hx hsym
  intro cur tags sqrts R hv hsub hev
  have hb := V2Sound.mkSBox56_ok hv
  set box := mkSBox56 cur
  unfold evalEulerDirect56 at hev
  match sqrts with
  | [s0, s1, s2, s3] =>
    cases hg : evalTetraGeom56 box tags s0 s1 s2 s3 with
    | none => simp only [hg] at hev; cases hev
    | some tup =>
      rcases tup with ⟨sol, dih0, dih1, dih2⟩
      simp only [hg, Option.some.injEq] at hev; subst hev
      obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hEqS, hEq0, hEq1, hEq2⟩ :=
        evalTetraGeom56_sound hb (fun y hy => hpos y (hsub y hy)) (fun y hy => hdpos y (hsub y hy))
          (fun y hy => hu1 y (hsub y hy)) (fun y hy => hu2 y (hsub y hy))
          (fun y hy => hu3 y (hsub y hy)) (fun y hy => hea y (hsub y hy)) hg
      have hw0 := q_linAff0_encl hb ((25 / 13 : ℝ) * const1) 0 q_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) q_siMem_two) q_siMem_rhoSlope)
      have hw1 := q_linAff1_encl hb ((25 / 13 : ℝ) * const1) 0 q_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) q_siMem_two) q_siMem_rhoSlope)
      have hw2 := q_linAff2_encl hb ((25 / 13 : ℝ) * const1) 0 q_siMem_rhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) q_siMem_two) q_siMem_rhoSlope)
      have hwd0 := q_mulAff0_encl hb hw0 hD0
      have hwd1 := q_mulAff1_encl hb hw1 hD1
      have hwd2 := q_mulAff2_encl hb hw2 hD2
      have hmain := V2Sound.sActiveEncl_add hb hSol (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hwd0 hwd1) hwd2)
      have hacc0 := V2Sound.sActiveEncl_add hb hmain (V2Sound.sActiveEncl_const _ hc0)
      obtain ⟨f1, hA1, hE1⟩ := q_optAddLin_encl hb hacc0 (q_mkCoord1_encl hb) hcy1
      obtain ⟨f2, hA2, hE2⟩ := q_optAddLin_encl hb hA1 (q_mkCoord2_encl hb) hcy2
      obtain ⟨f3, hA3, hE3⟩ := q_optAddLin_encl hb hA2 (q_mkCoord3_encl hb) hcy3
      refine ⟨f3, hA3, fun y hy => ?_⟩
      rw [hE3 y, hE2 y, hE1 y]
      have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
          dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
          dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) +
          dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by
        unfold solY; ring
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      simp only [hEqS y hy, hEq0 y hy, hEq1 y hy, hEq2 y hy, cycDihY, hsol_def, htau, hrho0, hrho1, hrho2]
      ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev

/-- Direct `SJet56` Lagrange-taum soundness for `QuadDirect` (`evIneq3`, `evIneq5`). -/
theorem lagrangeTaum_pos_direct_quad (cDih r1 c0 : OxI.QR)
    (cHalfSub cTwoDih cR1 c0Eff : SI)
    (hHalf : V2Sound.siMem cHalfSub ((1 / 2 : ℝ) - (qrToQ cDih : ℝ)))
    (hTwo : V2Sound.siMem cTwoDih (2 * (qrToQ cDih : ℝ)))
    (hR1 : V2Sound.siMem cR1 (qrToQ r1 : ℝ))
    (hc0 : V2Sound.siMem c0Eff (-(sol0 * (1 / 2 : ℝ)) - Real.pi * (qrToQ cDih : ℝ) + (qrToQ c0 : ℝ)))
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdpos : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkQuadTreeDirect (evalLagrangeDirect56 cHalfSub cTwoDih cR1 c0Eff) symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeFGen (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) := by
  intro x hx hsym
  refine checkQuadTreeDirect_sound (evalLagrangeDirect56 cHalfSub cTwoDih cR1 c0Eff)
    (fun y => lagrangeFGen (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) + (qrToQ c0 : ℝ))
    root ?_ tree symPairs root (fun _ h => h) hchk x hx hsym
  intro cur tags sqrts R hv hsub hev
  have hb := V2Sound.mkSBox56_ok hv
  set box := mkSBox56 cur
  unfold evalLagrangeDirect56 at hev
  match sqrts with
  | [s0, s1, s2, s3] =>
    cases hg : evalTetraGeom56 box tags s0 s1 s2 s3 with
    | none => simp only [hg] at hev; cases hev
    | some tup =>
      rcases tup with ⟨sol, dih0, dih1, dih2⟩
      simp only [hg, Option.some.injEq] at hev; subst hev
      obtain ⟨fSol, fD0, fD1, fD2, hSol, hD0, hD1, hD2, hEqS, hEq0, hEq1, hEq2⟩ :=
        evalTetraGeom56_sound hb (fun y hy => hpos y (hsub y hy)) (fun y hy => hdpos y (hsub y hy))
          (fun y hy => hu1 y (hsub y hy)) (fun y hy => hu2 y (hsub y hy))
          (fun y hy => hu3 y (hsub y hy)) (fun y hy => hea y (hsub y hy)) hg
      have hw0 := q_linAff0_encl hb ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) (2 * (qrToQ cDih : ℝ))
        q_siMem_halfRhoSlope
        (by rw [add_comm]; exact V2Sound.siMem_add
              (V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 0) q_siMem_two) q_siMem_halfRhoSlope) hTwo)
      have hw1 := q_linAff1_encl hb ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0 q_siMem_halfRhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 1) q_siMem_two) q_siMem_halfRhoSlope)
      have hw2 := q_linAff2_encl hb ((1 / 2 : ℝ) * ((25 / 13 : ℝ) * const1)) 0 q_siMem_halfRhoSlope
        (by simpa [zero_add] using V2Sound.siMem_mul56 (V2Sound.siMem_sub (hb.c_mem 2) q_siMem_two) q_siMem_halfRhoSlope)
      have hwd0 := q_mulAff0_encl hb hw0 hD0
      have hwd1 := q_mulAff1_encl hb hw1 hD1
      have hwd2 := q_mulAff2_encl hb hw2 hD2
      have hmain := V2Sound.sActiveEncl_add hb (q_mulK hb hSol hHalf)
        (V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hwd0 hwd1) hwd2)
      have hlin := q_mulK hb
        (V2Sound.sActiveEncl_sub hb
          (q_mulK hb (q_mkCoord0_encl hb) q_siMem_two)
          (V2Sound.sActiveEncl_add hb (q_mkCoord1_encl hb) (q_mkCoord2_encl hb))) hR1
      refine ⟨_, V2Sound.sActiveEncl_add hb (V2Sound.sActiveEncl_add hb hmain (V2Sound.sActiveEncl_const _ hc0)) hlin,
        fun y hy => ?_⟩
      have hsol_def : solY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) =
          dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) +
          dihY (y 1) (y 2) (y 0) (y 4) (y 5) (y 3) +
          dihY (y 2) (y 0) (y 1) (y 5) (y 3) (y 4) - Real.pi := by
        unfold solY; ring
      have htau := taum_eq_rho_dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      have hrho0 : rho (y 0) = 1 + (y 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      have hrho1 : rho (y 1) = 1 + (y 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      have hrho2 : rho (y 2) = 1 + (y 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
      simp only [hEqS y hy, hEq0 y hy, hEq1 y hy, hEq2 y hy, cycDihY, hsol_def, lagrangeFGen,
        htau, hrho0, hrho1, hrho2]
      ring
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hev

end Kepler.Text.Local.QuadDirect
