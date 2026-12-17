/-
Kepler.Nli.LpCompact.CloseW1Tagged — Tag-aware L2+ soundness wrappers for `mkDirtyDerivAdapter`
and `mkEulerTaumAdapter` on wide boxes where `|t_k|` exceeds `1` on one side (so `shift_lo` or
`shift_hi` is only used on slots/tags where `t_k < 1` or `-1 < t_k` actually holds).

Zero modifications to landed engine files; zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.BridgesL2Plus
public import Kepler.Nli.Engines.OxCompact.ShapeBank
public import Kepler.Nli.Certs.LpCompact.Flat56Bridge

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open OxI hiding idxGetG nthOptG
open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY euler_deltaX_eq
  mk2 mkc mks mk7)
open Kepler.Nli.Engines.OxCompact (arctan_shift_lo dX4_S_eq)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.LpCompact
open scoped BigOperators

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 800000

/-! ## 1. Tag-Gating Adapter & `checkLpTreeFlat56_gate_eq` -/

noncomputable def gatedAdapter (ok : Nat → Bool) (mk : Nat → List QR → List (NNode 6)) :
    Nat → List QR → List (NNode 6) :=
  fun tags sqrts => if ok tags then mk tags sqrts else []

def treeTagsOk (ok : Nat → Bool) : LpTreeL2Plus → Bool
  | .k2t t _ => ok t
  | .quad t _ => ok t
  | .dualChol t _ _ => ok t
  | .disj _ c => treeTagsOk ok c
  | .symPrune _ _ => true
  | .guardPrune => true
  | .monoPin _ _ t _ ch => ok t && treeTagsOk ok ch
  | .concaveSplit _ t _ lo hi => ok t && treeTagsOk ok lo && treeTagsOk ok hi
  | .bisect _ _ l r => treeTagsOk ok l && treeTagsOk ok r

private theorem checkLpLeafFlat56_gate_eq (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (cur : CBox6) (leaf : LpTreeL2Plus)
    (ht : treeTagsOk ok leaf = true) :
    checkLpLeafFlat56 (gatedAdapter ok mk) cur leaf = checkLpLeafFlat56 mk cur leaf := by
  cases leaf with
  | k2t t s => simp [treeTagsOk] at ht; simp [checkLpLeafFlat56, gatedAdapter, ht]
  | quad t s => simp [treeTagsOk] at ht; simp [checkLpLeafFlat56, gatedAdapter, ht]
  | dualChol t s lam => simp [treeTagsOk] at ht; simp [checkLpLeafFlat56, gatedAdapter, ht]
  | disj _ _ | bisect _ _ _ _ | monoPin _ _ _ _ _ | concaveSplit _ _ _ _ _ | symPrune _ _ | guardPrune =>
    simp [checkLpLeafFlat56]

theorem checkLpTreeFlat56_gate_eq (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (guard : Option LpGuard) :
    ∀ (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      treeTagsOk ok tree = true →
      checkLpTreeFlat56 [gatedAdapter ok mk] guard symPairs cur tree =
        checkLpTreeFlat56 [mk] guard symPairs cur tree := by
  intro tree
  induction tree with
  | k2t t s =>
    intro sp cur ht
    simpa [checkLpTreeFlat56] using checkLpLeafFlat56_gate_eq ok mk cur (.k2t t s) ht
  | quad t s =>
    intro sp cur ht
    simpa [checkLpTreeFlat56] using checkLpLeafFlat56_gate_eq ok mk cur (.quad t s) ht
  | dualChol t s lam =>
    intro sp cur ht
    simpa [checkLpTreeFlat56] using checkLpLeafFlat56_gate_eq ok mk cur (.dualChol t s lam) ht
  | disj d c ih =>
    intro sp cur ht
    simp only [treeTagsOk] at ht
    cases d with
    | zero => simpa [checkLpTreeFlat56] using checkLpLeafFlat56_gate_eq ok mk cur c ht
    | succ _ => simp [checkLpTreeFlat56]
  | symPrune a b => intro sp cur _; rfl
  | guardPrune => intro sp cur _; rfl
  | bisect dim cut l r ihl ihr =>
    intro sp cur ht
    simp only [treeTagsOk, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, ihl _ _ ht.1, ihr _ _ ht.2]
  | monoPin dim toHi t s ch ih =>
    intro sp cur ht
    simp only [treeTagsOk, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, checkMonoStepFlat56, gatedAdapter, ht.1, ↓reduceIte, ih _ _ ht.2]
  | concaveSplit dim t s lo hi ihlo ihhi =>
    intro sp cur ht
    simp only [treeTagsOk, Bool.and_eq_true] at ht
    simp only [checkLpTreeFlat56, checkConcaveStepFlat56, gatedAdapter, ht.1.1, ↓reduceIte,
      ihlo _ _ ht.1.2, ihhi _ _ ht.2]

theorem checkLpTreeOK_gate_of (ok : Nat → Bool)
    (mk : Nat → List QR → List (NNode 6)) (guard : Option LpGuard)
    (tree : LpTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6)
    (ht : treeTagsOk ok tree = true)
    (hchk : CheckLpTreeOK [mk] guard symPairs cur tree) :
    CheckLpTreeOK [gatedAdapter ok mk] guard symPairs cur tree := by
  unfold CheckLpTreeOK at hchk ⊢
  rw [checkLpTreeFlat56_gate_eq ok mk guard tree symPairs cur ht]
  exact hchk

/-! ## 2. Tag-Aware `LpDeltaTagCond` and `fold_lpDihBlock_tagged` -/

structure LpDeltaTagCond (root : CBox6) (allowLo allowHi : Fin 3 → Prop) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_ok : ∀ (k : Fin 3), allowLo k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
  shift_hi_ok : ∀ (k : Fin 3), allowHi k → ∀ x, (tBox root).mem x →
    (let (i1, i2, i3, i4, i5, i6) := cycPerm k.val;
     let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
     -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
       (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)

private theorem sqrt_4_mul_sq_mul_w1 {y d : ℝ} (hy : 0 < y) :
    Real.sqrt (4 * (y * y) * d) = 2 * y * Real.sqrt d := by
  rw [show 4 * (y * y) * d = (2 * y) ^ 2 * d by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

private theorem cycPerm_lt_w1 (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_sumX_w1 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, sumX]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try ring
  | _ + 3 => omega

private theorem cycPerm_deltaX_w1 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) = deltaXY x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, deltaXY]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try (unfold deltaX; ring)
  | _ + 3 => omega

private theorem cycDihY_eq_w1 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

theorem fold_lpDihBlock_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (k : Nat) (hk : k < 3) (tag : Nat)
    (htagLo : tag = 1 → allowLo ⟨k, hk⟩)
    (htagHi : tag ≠ 0 ∧ tag ≠ 1 → allowHi ⟨k, hk⟩)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt_w1 k hk
  unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt ⊢
  rcases tup with ⟨i1, i2, i3, i4, i5, i6⟩
  rcases hlt with ⟨h1, h2, h3, h4, h5, h6⟩
  set base := acc.length
  have hbase : 51 ≤ base := hinv.hlen51
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) j = some (fun x => x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc j (by omega)]; exact hinv.hy ⟨j, hj⟩
  have get_x : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Nat) (hj : j < 6),
      idxGetG (m ++ acc) (6 + j) = some (fun x => x ⟨j, hj⟩ * x ⟨j, hj⟩) := fun m j hj => by
    rw [idxGetG_append m acc (6 + j) (by omega)]; exact hinv.hx ⟨j, hj⟩
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx (by omega)
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * x ⟨i1, h1⟩
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i2, h2⟩ * x ⟨i2, h2⟩
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i3, h3⟩ * x ⟨i3, h3⟩
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i4, h4⟩ * x ⟨i4, h4⟩
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i5, h5⟩ * x ⟨i5, h5⟩
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i6, h6⟩ * x ⟨i6, h6⟩
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => X5 x - X3 x
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => X2 x - X6 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => X4 x * 3
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * 2
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => sumX x - n4 x
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n5 x - n3 x
  set n7 : (Fin 6 → ℝ) → ℝ := fun x => X1 x * n6 x
  set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
  set n9 : (Fin 6 → ℝ) → ℝ := fun x => 0 - n8 x
  set n10 : (Fin 6 → ℝ) → ℝ := fun x => x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2)
  set n11 : (Fin 6 → ℝ) → ℝ := fun x => (n10 x)⁻¹
  set n12 : (Fin 6 → ℝ) → ℝ := fun x => n9 x * n11 x
  set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
  have hcore : FoldI evalLpFunI
      [mk2 3 (6 + i5) (6 + i3), mk2 3 (6 + i2) (6 + i6), mk2 4 base (base + 1),
       mk2 4 (6 + i4) 15, mk2 4 (6 + i1) 14, mk2 3 49 (base + 4), mk2 3 (base + 5) (base + 3),
       mk2 4 (6 + i1) (base + 6), mk2 2 (base + 2) (base + 7), mk2 3 12 (base + 8),
       mk2 4 i1 50, mk2 5 (base + 10) 0, mk2 4 (base + 9) (base + 11)] acc
      = some (coreOut ++ acc) := by
    have s0 : evalLpFunI acc (mk2 3 (6 + i5) (6 + i3)) = some n0 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [hinv.hx ⟨i5, h5⟩, hinv.hx ⟨i3, h3⟩]; try rfl
    have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2) (6 + i6)) = some n1 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x [n0] i2 h2, get_x [n0] i6 h6]; try rfl
    have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc,
          show base = acc.length + [].length from by simp [base], get_in_m_lp [n1] [] acc n0]; try rfl
    have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4) 15) = some n3 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i4 h4, get_old _ 15 (by omega), hinv.hc3]; try rfl
    have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) 14) = some n4 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_x _ i1 h1, get_old _ 14 (by omega), hinv.hc2]; try rfl
    have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 49 (base + 4)) = some n5 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 49 (by omega), hinv.hS, show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base],
          get_head_lp n4 [n3, n2, n1, n0] acc]; try rfl
    have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5 _ acc,
          show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] [n2, n1, n0] acc n3]; try rfl
    have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) (base + 6)) = some n7 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_x _ i1 h1, show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n6 _ acc]; try rfl
    have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) = some n8 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n7, n6, n5, n4, n3] [n1, n0] acc n2,
          show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n7 _ acc]; try rfl
    have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base + 8)) = some n9 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 12 (by omega), hinv.hc0,
          show base + 8 = acc.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n8 _ acc]; try rfl
    have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 i1 50) = some n10 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_y _ i1 h1, get_old _ 50 (by omega), hinv.h2SqrtD]; try rfl
    have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 10) 0) = some n11 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 10 = acc.length + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n10 _ acc]; try rfl
    have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 9) (base + 11)) = some n12 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [show base + 9 = acc.length + [n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_in_m_lp [n11, n10] [n8, n7, n6, n5, n4, n3, n2, n1, n0] acc n9,
          show base + 11 = acc.length + [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base],
          get_head_lp n11 _ acc]; try rfl
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
      (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7
      (fold_cons_eq s8 (fold_cons_eq s9 (fold_cons_eq s10 (fold_cons_eq s11
      (fold_cons_eq s12 rfl))))))))))))
  have hn8_eq : ∀ x, n8 x = deltaX4 (X1 x) (X2 x) (X3 x) (X4 x) (X5 x) (X6 x) := by
    intro x
    have hS := cycPerm_sumX_w1 k hk x; rw [hperm] at hS; dsimp only at hS
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hS
    simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hS]; exact dX4_S_eq _ _ _ _ _ _
  have hplain_eq : ∀ x, (tBox root).mem x → Real.pi / 2 + Real.arctan (n12 x) = cycDihY k x := by
    intro x hx
    have hDpos := hcond.delta_pos x hx
    have hypos := hcond.coord_pos x hx ⟨i1, h1⟩
    have hsym := cycPerm_deltaX_w1 k hk x; rw [hperm] at hsym; dsimp only at hsym
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsym
    have hdy := cycDihY_eq_w1 k hk x; rw [hperm] at hdy; dsimp only at hdy
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hdy
    rw [← hdy, Kepler.Nli.Engines.OxCompact.dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq : x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x) := by
      rw [sqrt_4_mul_sq_mul_w1 hypos]; ring
    simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; rw [hsq]
  have get_n12 : idxGetG (coreOut ++ acc) (base + 12) = some n12 := by
    rw [show base + 12 = acc.length + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base]]
    exact get_head_lp n12 _ acc
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
    have s13 : evalLpFunI (coreOut ++ acc) (mk2 11 (base + 12) 0) = some n13 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12]; try rfl
    have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 17 (base + 13)) = some n14 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      rw [get_old _ 17 (by omega), hinv.hPi2,
          show base + 13 = acc.length + coreOut.length from by simp [base, coreOut], get_head_lp n13 coreOut acc]; try rfl
    exact ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl, hplain_eq⟩
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 2 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 3 13 (base + 12)) = some n14 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [get_old _ 13 (by omega), hinv.hc1, List.cons_append,
            idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 18 (base + 17)) = some n18 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n17 ([n16, n15, n14, n13] ++ coreOut) acc]; try rfl
      refine ⟨n18, [n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 rfl))))),
        rfl, fun x hx => ?_⟩
      have hsh := hcond.shift_lo_ok ⟨k, hk⟩ (htagLo (beq_iff_eq.mp ht1)) x hx; rw [hperm] at hsh; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htlt : n12 x < 1 := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_lo htlt]; exact hplain_eq x hx
    · simp only [ht1, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x - 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun _ => (Real.pi / 4) * 3
      set n19 : (Fin 6 → ℝ) → ℝ := fun x => n18 x + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 3 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 (base + 12) 13) = some n14 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12,
            ← List.cons_append, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 18 15) = some n18 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4, get_old _ 15 (by omega), hinv.hc3]; try rfl
      have s19 : evalLpFunI (([n18, n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 (base + 18) (base + 17)) = some n19 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show base + 18 = acc.length + ([n17, n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n18 ([n17, n16, n15, n14, n13] ++ coreOut) acc,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_in_m_lp [n18] ([n16, n15, n14, n13] ++ coreOut) acc n17]; try rfl
      refine ⟨n19, [n18, n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19 rfl)))))),
        rfl, fun x hx => ?_⟩
      have hsh := hcond.shift_hi_ok ⟨k, hk⟩ (htagHi ⟨fun h => ht0 (beq_iff_eq.mpr h), fun h => ht1 (beq_iff_eq.mpr h)⟩) x hx; rw [hperm] at hsh; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htgt : -1 < n12 x := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n19, n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_hi htgt]; exact hplain_eq x hx

/-! ## 3. Tag-Aware `eulerTaum_pos_of_treeL2Plus_tagged` -/

theorem fold_mkEulerTaumNodes_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : QR) (cy : Fin 6 → QR) (sig : Nat) (s0 s1 s2 s3 : QR)
    (h0Lo : sig % 4 = 1 → allowLo 0) (h0Hi : sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0)
    (h1Lo : (sig / 4) % 4 = 1 → allowLo 1) (h1Hi : (sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1)
    (h2Lo : (sig / 16) % 4 = 1 → allowLo 2) (h2Hi : (sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  -- Fold the 13-node bSol block (indices 51..63)
  obtain ⟨n51, h_n51⟩ := opaque_fn (fun x => x 1 * x 2)
  obtain ⟨n52, h_n52⟩ := opaque_fn (fun x => x 0 * n51 x)
  obtain ⟨n53, h_n53⟩ := opaque_fn (fun x => n52 x * 2)
  obtain ⟨n54, h_n54⟩ := opaque_fn (fun x => x 0 * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3))
  obtain ⟨n55, h_n55⟩ := opaque_fn (fun x => x 1 * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4))
  obtain ⟨n56, h_n56⟩ := opaque_fn (fun x => n54 x + n55 x)
  obtain ⟨n57, h_n57⟩ := opaque_fn (fun x => x 2 * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5))
  obtain ⟨n58, h_n58⟩ := opaque_fn (fun x => n56 x + n57 x)
  obtain ⟨n59, h_n59⟩ := opaque_fn (fun x => n53 x + n58 x)
  obtain ⟨n60, h_n60⟩ := opaque_fn (fun x => (n59 x)⁻¹)
  obtain ⟨n61, h_n61⟩ := opaque_fn (fun x => Real.sqrt (deltaXY x) * n60 x)
  obtain ⟨n62, h_n62⟩ := opaque_fn (fun x => Real.arctan (n61 x))
  obtain ⟨n63, h_n63⟩ := opaque_fn (fun x => n62 x * 2)
  set mSol : List ((Fin 6 → ℝ) → ℝ) := [n63, n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51]
  have hfoldSol : FoldI evalLpFunI
      [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
       mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
      some (mSol ++ acc0) := by
    have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 51 →
        idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hlen0]; exact hi)
    have hd0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ acc0) (51 + q.length) = some f := fun f q _ hm => by rw [← hlen0]; exact get_head_lp f q acc0 hm
    have st0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ acc0) (51 + q.length) = some f := fun f p q _ hm => by rw [← hlen0]; exact get_in_m_lp p q acc0 f hm
    have hy0 : idxGetG acc0 0 = some (fun x => x 0) := hinv0.hy 0
    have hy1 : idxGetG acc0 1 = some (fun x => x 1) := hinv0.hy 1
    have hy2 : idxGetG acc0 2 = some (fun x => x 2) := hinv0.hy 2
    have s0 : evalLpFunI acc0 (mk2 4 1 2) = some n51 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hy1, hy2]; rw [h_n51]
    have s1 : evalLpFunI ([n51] ++ acc0) (mk2 4 0 51) = some n52 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, show (51 : Nat) = 51 + [].length from rfl, hd0 n51 []]; rw [h_n52]
    have s2 : evalLpFunI ([n52, n51] ++ acc0) (mk2 4 52 14) = some n53 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (52 : Nat) = 51 + [n51].length from rfl, hd0 n52 _, go0 _ 14 (by omega), hinv0.hc2]; rw [h_n53]
    have s3 : evalLpFunI ([n53, n52, n51] ++ acc0) (mk2 4 0 25) = some n54 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 25 (by omega), hinv0.ha1]; rw [h_n54]
    have s4 : evalLpFunI ([n54, n53, n52, n51] ++ acc0) (mk2 4 1 29) = some n55 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 1 (by omega), hy1, go0 _ 29 (by omega), hinv0.ha2]; rw [h_n55]
    have s5 : evalLpFunI ([n55, n54, n53, n52, n51] ++ acc0) (mk2 2 54 55) = some n56 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (54 : Nat) = 51 + [n53, n52, n51].length from rfl, st0 n54 [n55] _, show (55 : Nat) = 51 + [n54, n53, n52, n51].length from rfl, hd0 n55 _]; rw [h_n56]
    have s6 : evalLpFunI ([n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 2 33) = some n57 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 2 (by omega), hy2, go0 _ 33 (by omega), hinv0.ha3]; rw [h_n57]
    have s7 : evalLpFunI ([n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 56 57) = some n58 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (56 : Nat) = 51 + [n55, n54, n53, n52, n51].length from rfl, st0 n56 [n57] _, show (57 : Nat) = 51 + [n56, n55, n54, n53, n52, n51].length from rfl, hd0 n57 _]; rw [h_n58]
    have s8 : evalLpFunI ([n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 53 58) = some n59 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (53 : Nat) = 51 + [n52, n51].length from rfl, st0 n53 [n58, n57, n56, n55, n54] _, show (58 : Nat) = 51 + [n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n58 _]; rw [h_n59]
    have s9 : evalLpFunI ([n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 5 59 0) = some n60 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (59 : Nat) = 51 + [n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n59 _]; rw [h_n60]
    have s10 : evalLpFunI ([n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 45 60) = some n61 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 45 (by omega), hinv0.hsqrtD, show (60 : Nat) = 51 + [n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n60 _]; rw [h_n61]
    have s11 : evalLpFunI ([n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 11 61 0) = some n62 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (61 : Nat) = 51 + [n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n61 _]; rw [h_n62]
    have s12 : evalLpFunI ([n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 62 14) = some n63 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (62 : Nat) = 51 + [n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n62 _, go0 _ 14 (by omega), hinv0.hc2]; rw [h_n63]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 rfl))))))))))))
  set accS := mSol ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append mSol
  have hlenS : accS.length = 64 := by simp [accS, mSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = acc0.length + [n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from by rw [hlen0]; try rfl]
    exact get_head_lp n63 _ acc0
  -- Fold the 3 dihedral blocks d0, d1, d2
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64
  set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length
  set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_tagged hcond 0 (by omega) t0 h0Lo h0Hi accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 : LpDeltaInv accD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlenS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_tagged hcond 1 (by omega) t1 h1Lo h1Hi accD0 hinvD0
  rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 : LpDeltaInv accD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlenD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_tagged hcond 2 (by omega) t2 h2Lo h2Hi accD1 hinvD1
  rw [hlenD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1
  have hinvD2 : LpDeltaInv accD2 := hinvD1.append (fd2 :: md2)
  have hlenD2 : accD2.length = b := by simp only [accD2, List.length_append, hld2, hlenD1, b]; omega
  have hget_63 : idxGetG accD2 63 = some n63 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1) ++ (fd0 :: md0)) ++ accS := by
      simp [accD2, accD1, accD0, List.append_assoc]
    rw [hm, idxGetG_append _ accS 63 (by rw [hlenS]; omega), hget63]
  have hget_d0 : idxGetG accD2 (b0 + (lpDihBlock 0 t0 b0).length - 1) = some fd0 := by
    have hm : accD2 = ((fd2 :: md2) ++ (fd1 :: md1)) ++ accD0 := by simp [accD2, accD1, List.append_assoc]
    rw [hm, idxGetG_append _ accD0 _ (by rw [hlenD0]; simp only [List.length_cons] at hld0; omega)]
    have heq : b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length := by
      rw [hlenS]; simp only [List.length_cons] at hld0; omega
    rw [heq]; exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [show accD2 = (fd2 :: md2) ++ accD1 from rfl,
        idxGetG_append _ accD1 _ (by rw [hlenD1]; simp only [List.length_cons] at hld1; omega)]
    have heq : b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length := by
      rw [hlenD0]; simp only [List.length_cons] at hld1; omega
    rw [heq]; exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 := by
    have heq : b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length := by
      rw [hlenD1]; simp only [List.length_cons] at hld2; omega
    rw [heq]; exact get_head_lp fd2 md2 accD1
  -- Fold the 17-node bTail block
  set u0 : (Fin 6 → ℝ) → ℝ := fun x => x 0 - 2
  set u1 : (Fin 6 → ℝ) → ℝ := fun x => u0 x * ((25 / 13 : ℝ) * const1)
  set u2 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
  set u3 : (Fin 6 → ℝ) → ℝ := fun x => u1 x + u2 x
  set u4 : (Fin 6 → ℝ) → ℝ := fun x => x 1 - 2
  set u5 : (Fin 6 → ℝ) → ℝ := fun x => u4 x * ((25 / 13 : ℝ) * const1)
  set u6 : (Fin 6 → ℝ) → ℝ := fun x => x 2 - 2
  set u7 : (Fin 6 → ℝ) → ℝ := fun x => u6 x * ((25 / 13 : ℝ) * const1)
  set u8 : (Fin 6 → ℝ) → ℝ := fun x => fd0 x * u3 x
  set u9 : (Fin 6 → ℝ) → ℝ := fun x => fd1 x * u5 x
  set u10 : (Fin 6 → ℝ) → ℝ := fun x => u8 x + u9 x
  set u11 : (Fin 6 → ℝ) → ℝ := fun x => fd2 x * u7 x
  set u12 : (Fin 6 → ℝ) → ℝ := fun x => u10 x + u11 x
  set u13 : (Fin 6 → ℝ) → ℝ := fun x => n63 x + u12 x
  set u14 : (Fin 6 → ℝ) → ℝ := fun x => u13 x - sol0
  set u15 : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ c0 : ℝ)
  set u16 : (Fin 6 → ℝ) → ℝ := fun x => u14 x + u15 x
  set mTail : List ((Fin 6 → ℝ) → ℝ) := [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
  have hfTail : FoldI evalLpFunI
      [mk2 3 0 14, mk2 4 b 22, mkc aDih, mk2 2 (b+1) (b+2), mk2 3 1 14, mk2 4 (b+4) 22,
       mk2 3 2 14, mk2 4 (b+6) 22, mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3),
       mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5), mk2 2 (b+8) (b+9),
       mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7), mk2 2 (b+10) (b+11),
       mk2 2 63 (b+12), mk2 3 (b+13) 20, mkc c0, mk2 2 (b+14) (b+15)] accD2 =
      some (mTail ++ accD2) := by
    have goD : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b →
        idxGetG (m ++ accD2) idx = idxGetG accD2 idx := fun m idx hi => idxGetG_append m accD2 idx (by rw [hlenD2]; exact hi)
    have hdD : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ accD2) (b + q.length) = some f := fun f q _ hm => by rw [← hlenD2]; exact get_head_lp f q accD2 hm
    have stD : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ accD2) (b + q.length) = some f := fun f p q _ hm => by rw [← hlenD2]; exact get_in_m_lp p q accD2 f hm
    have hyD0 : idxGetG accD2 0 = some (fun x => x 0) := hinvD2.hy 0
    have hyD1 : idxGetG accD2 1 = some (fun x => x 1) := hinvD2.hy 1
    have hyD2 : idxGetG accD2 2 = some (fun x => x 2) := hinvD2.hy 2
    have h64b : 64 ≤ b := by simp [b, b2, b1, b0]; omega
    have r0 : evalLpFunI accD2 (mk2 3 0 14) = some u0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hyD0, hinvD2.hc2]; try rfl
    have r1 : evalLpFunI ([u0] ++ accD2) (mk2 4 b 22) = some u1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b = b + [].length from rfl, hdD u0 [], goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have r2 : evalLpFunI ([u1, u0] ++ accD2) (mkc aDih) = some u2 := rfl
    have r3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 2 (b+1) (b+2)) = some u3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+1 = b + [u0].length from rfl, stD u1 [u2] _, show b+2 = b + [u1, u0].length from rfl, hdD u2 _]; try rfl
    have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 1 14) = some u4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 1 (by omega), hyD1, goD _ 14 (by omega), hinvD2.hc2]; try rfl
    have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+4 = b + [u3, u2, u1, u0].length from rfl, hdD u4 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 2 (by omega), hyD2, goD _ 14 (by omega), hinvD2.hc2]; try rfl
    have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+6) 22) = some u7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+6 = b + [u5, u4, u3, u2, u1, u0].length from rfl, hdD u6 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have hd0_lt : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by
      simp only [List.length_cons] at hld0; simp [b, b2, b1, b0]; omega
    have hd1_lt : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by
      simp only [List.length_cons] at hld1; simp [b, b2, b1, b0]; omega
    have hd2_lt : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by
      simp only [List.length_cons] at hld2; omega
    have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3)) = some u8 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd0_lt, hget_d0, show b+3 = b + [u2, u1, u0].length from rfl, stD u3 [u7, u6, u5, u4] _]; try rfl
    have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5)) = some u9 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd1_lt, hget_d1, show b+5 = b + [u4, u3, u2, u1, u0].length from rfl, stD u5 [u8, u7, u6] _]; try rfl
    have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+8) (b+9)) = some u10 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+8 = b + [u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u8 [u9] _, show b+9 = b + [u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u9 _]; try rfl
    have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7)) = some u11 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd2_lt, hget_d2, show b+7 = b + [u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u7 [u10, u9, u8] _]; try rfl
    have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+10) (b+11)) = some u12 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+10 = b + [u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u10 [u11] _, show b+11 = b + [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u11 _]; try rfl
    have r13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 63 (b+12)) = some u13 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 63 (by omega), hget_63, show b+12 = b + [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u12 _]; try rfl
    have r14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+13) 20) = some u14 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+13 = b + [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u13 _, goD _ 20 (by omega), hinvD2.hSol0]; try rfl
    have r15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mkc c0) = some u15 := rfl
    have r16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+14) (b+15)) = some u16 := by
      simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+14 = b + [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u14 [u15] _, show b+15 = b + [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u15 _]; try rfl
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
      (fold_cons_eq r15 (fold_cons_eq r16 rfl))))))))))))))))
  -- Fold trailing affine terms
  set accT := mTail ++ accD2
  have hinvT : LpPreludeInv accT := (hinvD2.append mTail).toLpPreludeInv
  have hlenT : accT.length = b + 17 := by simp [accT, mTail, hlenD2]
  have htopT : idxGetG accT (accT.length - 1) = some u16 := by
    simp only [accT, mTail, List.cons_append, List.length_cons, Nat.add_sub_cancel]
    exact idxGetG_cons_top u16 _
  obtain ⟨fOut, mOut, hfAff, _, hfOut_eq⟩ := fold_appendAffineTerms cy 0 accT u16 hinvT htopT
  rw [hlenT, show b + 17 - 1 = b + 16 from by omega] at hfAff
  refine ⟨fOut, mOut, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail) hfAff
    unfold mkEulerTaumNodes; dsimp only
    simp only [List.append_assoc] at hall ⊢
    exact hall
  · rw [hfOut_eq x]
    have hsum0 : (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) =
        ∑ i : Fin 6, x i * (qrToQ (cy i) : ℝ) := Finset.sum_congr rfl fun i _ => by simp
    rw [hsum0]
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hcond.coord_pos x hx 0) (hcond.coord_pos x hx 1) (hcond.coord_pos x hx 2)
      (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hcond.delta_pos x hx)
    have hn59 : n59 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      unfold twoEulerAY; simp only [h_n59, h_n58, h_n57, h_n56, h_n55, h_n54, h_n53, h_n52, h_n51]; try ring
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [eulerTaumTarget, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0,
      h_n63, h_n62, h_n61, h_n60, hn59, hdxy, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx, cycDihY]
    linarith

theorem eulerTaum_pos_of_treeL2Plus_tagged (aDih c0 : QR) (cy : Fin 6 → QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ sig, ok sig = true →
      (sig % 4 = 1 → allowLo 0) ∧ (sig % 4 ≠ 0 ∧ sig % 4 ≠ 1 → allowHi 0) ∧
      ((sig / 4) % 4 = 1 → allowLo 1) ∧ ((sig / 4) % 4 ≠ 0 ∧ (sig / 4) % 4 ≠ 1 → allowHi 1) ∧
      ((sig / 16) % 4 = 1 → allowLo 2) ∧ ((sig / 16) % 4 ≠ 0 ∧ (sig / 16) % 4 ≠ 1 → allowHi 2))
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (htags : treeTagsOk ok tree = true)
    (hchk : CheckLpTreeOK [mkEulerTaumAdapter aDih c0 cy] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  have hchk' : CheckLpTreeOK [gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy)] guard symPairs root tree :=
    checkLpTreeOK_gate_of ok _ guard tree symPairs root htags hchk
  refine checkLpTreeOK_single_sound (gatedAdapter ok (mkEulerTaumAdapter aDih c0 cy)) _ guard root ?_ ?_ symPairs tree hchk'
  · intro sig sqrts nd h
    unfold gatedAdapter at h
    split_ifs at h with hs
    · unfold mkEulerTaumAdapter at h
      match sqrts with
      | [s0, s1, s2, s3] =>
        unfold mkEulerTaumNodes at h
        repeat' (first | rcases List.mem_append.mp h with h | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
          repeat' (rcases h with rfl | h; simp)
        · exact vocab_lpDih _ _ _ nd h
        · exact vocab_lpDih _ _ _ nd h
        · exact vocab_lpDih _ _ _ nd h
        · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
          repeat' (rcases h with rfl | h; simp)
        · exact vocab_appendAffine cy 6 0 _ _ rfl nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · simp at h
  · intro sig sqrts hne
    unfold gatedAdapter at hne ⊢
    split_ifs at hne ⊢ with hs
    · obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h⟩ := hok sig hs
      match sqrts with
      | [s0, s1, s2, s3] =>
        exact fold_mkEulerTaumNodes_tagged hcond hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3 h0l h0h h1l h1h h2l h2h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkEulerTaumAdapter] at hne
    · exact absurd rfl hne

/-! ## 4. Tag-Aware `dirtyDeriv_pos_of_treeL2Plus_tagged` -/

theorem fold_mkDirtyDerivNodes_tagged {root : CBox6} {allowLo allowHi : Fin 3 → Prop}
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (kDirty : Fin 3) (negate : Bool) (aDih : QR) (tag : Nat) (s0 s1 s2 s3 : QR)
    (hLo : tag = 1 → allowLo kDirty)
    (hHi : tag ≠ 0 ∧ tag ≠ 1 → allowHi kDirty) :
    ∃ ff fs, FoldI evalLpFunI (mkDirtyDerivNodes kDirty negate aDih tag s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  have hklt : kDirty.val < 3 := kDirty.isLt
  obtain ⟨fdih, mdih, hfoldDih, hlenDih, hfdih⟩ := fold_lpDihBlock_tagged hcond kDirty.val hklt tag hLo hHi acc0 hinv0
  rw [hlen0] at hfoldDih hlenDih
  set accDih := (fdih :: mdih) ++ acc0
  have hinvDih : LpDeltaInv accDih := hinv0.append (fdih :: mdih)
  have hlenDihTot : accDih.length = 51 + (lpDihBlock kDirty.val tag 51).length := by
    simp only [accDih, List.length_append, hlenDih, hlen0]; omega
  set b := 51 + (lpDihBlock kDirty.val tag 51).length
  have hdih_get : idxGetG accDih (51 + (lpDihBlock kDirty.val tag 51).length - 1) = some fdih := by
    have heq : 51 + (lpDihBlock kDirty.val tag 51).length - 1 = (mdih ++ acc0).length := by
      simp only [List.length_append, hlen0]; simp only [List.length_cons] at hlenDih; omega
    rw [heq]; exact idxGetG_cons_top fdih (mdih ++ acc0)
  set fAtan : (Fin 6 → ℝ) → ℝ := fun x => fdih x * ((25 / 13 : ℝ) * const1)
  have hfoldAtan : FoldI evalLpFunI [mk2 4 (51 + (lpDihBlock kDirty.val tag 51).length - 1) 22] accDih =
      some (fAtan :: accDih) := by
    refine fold_cons_eq ?_ rfl
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [hdih_get, hinvDih.hRhoSlope]; try rfl
  -- Proceed by `fin_cases kDirty` so all 6 indices `(i1..i6)` are concrete `Fin 6` literals
  have hstep_k : ∀ (i1 i2 i3 i4 i5 i6 : Fin 6) (acc1 : List ((Fin 6 → ℝ) → ℝ))
      (hinv1 : LpDeltaInv acc1) (hb1 : acc1.length = b + 1)
      (hAtan1 : idxGetG acc1 b = some fAtan)
      (hpermS : ∀ x : Fin 6 → ℝ, x i1 * x i1 + x i2 * x i2 + x i3 * x i3 + x i4 * x i4 + x i5 * x i5 + x i6 * x i6 = sumX x)
      (hp0 : (i1.val == 0) = true ∨ (i2.val == 0) = true ∨ (i3.val == 0) = true),
      let b4 := b + 1 + 12 + 2 + 27
      let invU126 := b + 1 + 12
      let invU135 := b + 1 + 12 + 1
      let d41 := b + 1 + 12 + 2 + 8
      let d42 := b + 1 + 12 + 2 + 17
      let d43 := b + 1 + 12 + 2 + 26
      let b5 := b4 + 30
      let b6 := b5 + 9
      let b7 := b6 + 2
      let r1 := b5 + 2
      let r2 := b5 + 5
      let r3 := b5 + 8
      let e1 := if i1.val == 0 then b6 + 1 else r1
      let e2 := if i2.val == 0 then b6 + 1 else r2
      let e3 := if i3.val == 0 then b6 + 1 else r3
      ∃ ff fs,
        FoldI evalLpFunI
          (upsBlock (6 + i1.val) (6 + i2.val) (6 + i6.val) (b + 1) ++
           upsBlock (6 + i1.val) (6 + i3.val) (6 + i5.val) (b + 1 + 6) ++
           [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] ++
           d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6 + i6.val) 49 (b + 1 + 12 + 2) ++
           d4Block (6 + i2.val) (6 + i3.val) (6 + i1.val) (6 + i5.val) (6 + i6.val) (6 + i4.val) 49 (b + 1 + 12 + 2 + 9) ++
           d4Block (6 + i3.val) (6 + i1.val) (6 + i2.val) (6 + i6.val) (6 + i4.val) (6 + i5.val) 49 (b + 1 + 12 + 2 + 18) ++
           [mk2 4 (6 + i1.val) 15, mk2 4 (6 + i4.val) 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
            mk2 3 12 (b4+3), mk2 2 (6 + i2.val) (6 + i6.val), mk2 3 (b4+5) (6 + i1.val),
            mk2 4 (b4+6) invU126, mk2 2 (6 + i3.val) (6 + i5.val), mk2 3 (b4+8) (6 + i1.val),
            mk2 4 (b4+9) invU135, mk2 2 (b4+7) (b4+10), mk2 4 d41 (b4+11), mk2 2 (b4+4) (b4+12),
            mk2 5 i2.val 0, mk2 4 i1.val (b4+14), mk2 3 (6 + i2.val) (6 + i3.val),
            mk2 2 (b4+16) (6 + i4.val), mk2 3 12 (b4+17), mk2 4 d42 (b4+7), mk2 2 (b4+18) (b4+19),
            mk2 4 (b4+15) (b4+20), mk2 5 i3.val 0, mk2 4 i1.val (b4+22),
            mk2 3 (6 + i3.val) (6 + i2.val), mk2 2 (b4+24) (6 + i4.val), mk2 3 12 (b4+25),
            mk2 4 d43 (b4+10), mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] ++
           rhoBlock i1.val b5 ++
           rhoBlock i2.val (b5 + 3) ++
           rhoBlock i3.val (b5 + 6) ++
           [mkc aDih, mk2 2 (if i1.val == 0 then r1 else if i2.val == 0 then r2 else r3) b6] ++
           [mk2 4 e1 (b4 + 13), mk2 4 e2 (b4 + 21),
            mk2 2 b7 (b7+1), mk2 4 e3 (b4 + 29), mk2 2 (b7+2) (b7+3),
            mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)] ++
           (if negate then [mk2 3 12 (b7+7)] else [])) acc1 = some (ff :: fs) ∧
        (∀ x, (tBox root).mem x →
          let e1v := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
          let e2v := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
          let e3v := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
          let x1 := x i1 * x i1; let x2 := x i2 * x i2; let x3 := x i3 * x i3
          let x4 := x i4 * x i4; let x5 := x i5 * x i5; let x6 := x i6 * x i6
          let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
          let d41 := deltaX4 x1 x2 x3 x4 x5 x6
          let d42 := deltaX4 x2 x3 x1 x5 x6 x4
          let d43 := deltaX4 x3 x1 x2 x6 x4 x5
          let g1 := -(-2*x1 + x2 + x3 - 2*x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
          let g2 := (x i1 * (x i2)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
          let g3 := (x i1 * (x i3)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
          let raw := fdih x * ((25 / 13 : ℝ) * const1) + (e1v * g1 + e2v * g2 + e3v * g3) * (Real.sqrt (deltaXY x))⁻¹
          ff x = if negate then -raw else raw) := by
    intro i1 i2 i3 i4 i5 i6 acc1 hinv1 hb1 hAtan1 hpermS hp0
    have hbase51 : 51 ≤ acc1.length := hinv1.hlen51
    -- u126 and u135
    obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock i1 i2 i6 acc1 hinv1.toLpPreludeInv
    rw [hb1] at hfu1
    set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i2 * x i2) (x i6 * x i6)
    set accU1 := (fu1 :: mu1) ++ acc1
    have hinvU1 : LpDeltaInv accU1 := hinv1.append (fu1 :: mu1)
    have hlenU1 : accU1.length = b + 1 + 6 := by simp [accU1, hlu1, hb1]; omega
    obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock i1 i3 i5 accU1 hinvU1.toLpPreludeInv
    rw [hlenU1] at hfu2
    set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x i1 * x i1) (x i3 * x i3) (x i5 * x i5)
    set accU2 := (fu2 :: mu2) ++ accU1
    have hinvU2 : LpDeltaInv accU2 := hinvU1.append (fu2 :: mu2)
    have hlenU2 : accU2.length = b + 1 + 12 := by simp [accU2, hlu2, hlenU1]; omega
    -- inv(u126), inv(u135)
    set finv1 : (Fin 6 → ℝ) → ℝ := fun x => (fu1 x)⁻¹
    set finv2 : (Fin 6 → ℝ) → ℝ := fun x => (fu2 x)⁻¹
    have hgu1 : idxGetG accU2 (b + 1 + 5) = some fu1 := by
      rw [show accU2 = (fu2 :: mu2) ++ accU1 from rfl,
          idxGetG_append (fu2 :: mu2) accU1 (b + 1 + 5) (by rw [hlenU1]; omega),
          show b + 1 + 5 = acc1.length + mu1.length from by rw [hb1, hlu1], get_head_lp fu1 mu1 acc1]
    have hgu2 : idxGetG accU2 (b + 1 + 11) = some fu2 := by
      rw [show b + 1 + 11 = accU1.length + mu2.length from by rw [hlenU1, hlu2], get_head_lp fu2 mu2 accU1]
    have hfinv : FoldI evalLpFunI [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] accU2 =
        some (finv2 :: finv1 :: accU2) := by
      refine fold_cons_eq ?_ (fold_cons_eq ?_ rfl)
      · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgu1]; try rfl
      · simp only [evalLpFunI, evalLpFun, mk2]
        rw [idxGetG_cons_old _ _ _ (by rw [hlenU2]; omega), hgu2]; try rfl
    set accInv := finv2 :: finv1 :: accU2
    have hinvInv : LpDeltaInv accInv := hinvU2.append [finv2, finv1]
    have hlenInv : accInv.length = b + 1 + 12 + 2 := by simp [accInv, hlenU2]
    -- d4_1, d4_2, d4_3
    have hpermS2 : ∀ x : Fin 6 → ℝ, x i2 * x i2 + x i3 * x i3 + x i1 * x i1 + x i5 * x i5 + x i6 * x i6 + x i4 * x i4 = sumX x :=
      fun x => by linarith [hpermS x]
    have hpermS3 : ∀ x : Fin 6 → ℝ, x i3 * x i3 + x i1 * x i1 + x i2 * x i2 + x i6 * x i6 + x i4 * x i4 + x i5 * x i5 = sumX x :=
      fun x => by linarith [hpermS x]
    obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block i1 i2 i3 i4 i5 i6 49 accInv hinvInv.toLpPreludeInv hinvInv.hS (by have := hinvInv.hlen51; omega) hpermS
    rw [hlenInv] at hfd41
    set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i1 * x i1) (x i2 * x i2) (x i3 * x i3) (x i4 * x i4) (x i5 * x i5) (x i6 * x i6)
    set accD41 := (fd41 :: md41) ++ accInv
    have hinvD41 : LpDeltaInv accD41 := hinvInv.append (fd41 :: md41)
    have hlenD41 : accD41.length = b + 1 + 12 + 2 + 9 := by simp [accD41, hld41, hlenInv]; omega
    obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block i2 i3 i1 i5 i6 i4 49 accD41 hinvD41.toLpPreludeInv hinvD41.hS (by have := hinvD41.hlen51; omega) hpermS2
    rw [hlenD41] at hfd42
    set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i2 * x i2) (x i3 * x i3) (x i1 * x i1) (x i5 * x i5) (x i6 * x i6) (x i4 * x i4)
    set accD42 := (fd42 :: md42) ++ accD41
    have hinvD42 : LpDeltaInv accD42 := hinvD41.append (fd42 :: md42)
    have hlenD42 : accD42.length = b + 1 + 12 + 2 + 18 := by simp [accD42, hld42, hlenD41]; omega
    obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block i3 i1 i2 i6 i4 i5 49 accD42 hinvD42.toLpPreludeInv hinvD42.hS (by have := hinvD42.hlen51; omega) hpermS3
    rw [hlenD42] at hfd43
    set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x i3 * x i3) (x i1 * x i1) (x i2 * x i2) (x i6 * x i6) (x i4 * x i4) (x i5 * x i5)
    set accD43 := (fd43 :: md43) ++ accD42
    have hinvD43 : LpDeltaInv accD43 := hinvD42.append (fd43 :: md43)
    have hlenD43 : accD43.length = b + 1 + 12 + 2 + 27 := by simp [accD43, hld43, hlenD42]; omega
    -- Lookups in accD43
    have hget_inv1 : idxGetG accD43 (b + 1 + 12) = some finv1 := by
      have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by
        simp [accD43, accD42, accD41, List.append_assoc]
      rw [hm, idxGetG_append _ accInv _ (by rw [hlenInv]; omega)]
      rw [show b + 1 + 12 = accU2.length + [].length from by rw [hlenU2]; rfl]
      exact get_in_m_lp [finv2] [] accU2 finv1
    have hget_inv2 : idxGetG accD43 (b + 1 + 12 + 1) = some finv2 := by
      have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by
        simp [accD43, accD42, accD41, List.append_assoc]
      rw [hm, idxGetG_append _ accInv _ (by rw [hlenInv]; omega)]
      rw [show b + 1 + 12 + 1 = accU2.length + [finv1].length from by rw [hlenU2]; rfl]
      exact get_head_lp finv2 [finv1] accU2
    have hget_d41 : idxGetG accD43 (b + 1 + 12 + 2 + 8) = some fd41 := by
      have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42)) ++ accD41 := by
        simp [accD43, accD42, List.append_assoc]
      rw [hm, idxGetG_append _ accD41 _ (by rw [hlenD41]; omega),
          show b + 1 + 12 + 2 + 8 = accInv.length + md41.length from by rw [hlenInv, hld41]]
      exact get_head_lp fd41 md41 accInv
    have hget_d42 : idxGetG accD43 (b + 1 + 12 + 2 + 17) = some fd42 := by
      rw [show accD43 = (fd43 :: md43) ++ accD42 from rfl,
          idxGetG_append _ accD42 _ (by rw [hlenD42]; omega),
          show b + 1 + 12 + 2 + 17 = accD41.length + md42.length from by rw [hlenD41, hld42]]
      exact get_head_lp fd42 md42 accD41
    have hget_d43 : idxGetG accD43 (b + 1 + 12 + 2 + 26) = some fd43 := by
      rw [show b + 1 + 12 + 2 + 26 = accD42.length + md43.length from by rw [hlenD42, hld43]]
      exact get_head_lp fd43 md43 accD42
    -- Fold the 30-node bG block
    set b4 := b + 1 + 12 + 2 + 27
    have hb4_eq : accD43.length = b4 := hlenD43
    have hgo : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b4 →
        idxGetG (m ++ accD43) idx = idxGetG accD43 idx := fun m idx hi =>
      idxGetG_append m accD43 idx (by rw [hb4_eq]; exact hi)
    have hgx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
        idxGetG (m ++ accD43) (6 + j.val) = some (fun x => x j * x j) := fun m j => by
      rw [hgo m (6 + j.val) (by have := hinvD43.hlen51; omega)]; exact hinvD43.hx j
    have hgy : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
        idxGetG (m ++ accD43) j.val = some (fun x => x j) := fun m j => by
      rw [hgo m j.val (by have := hinvD43.hlen51; omega)]; exact hinvD43.hy j
    set X1 : (Fin 6 → ℝ) → ℝ := fun x => x i1 * x i1
    set X2 : (Fin 6 → ℝ) → ℝ := fun x => x i2 * x i2
    set X3 : (Fin 6 → ℝ) → ℝ := fun x => x i3 * x i3
    set X4 : (Fin 6 → ℝ) → ℝ := fun x => x i4 * x i4
    set X5 : (Fin 6 → ℝ) → ℝ := fun x => x i5 * x i5
    set X6 : (Fin 6 → ℝ) → ℝ := fun x => x i6 * x i6
    obtain ⟨g0, h_g0⟩ := opaque_fn (fun x => X1 x * 3)
    obtain ⟨g1, h_g1⟩ := opaque_fn (fun x => X4 x * 3)
    obtain ⟨g2, h_g2⟩ := opaque_fn (fun x => sumX x - g0 x)
    obtain ⟨g3, h_g3⟩ := opaque_fn (fun x => g2 x - g1 x)
    obtain ⟨g4, h_g4⟩ := opaque_fn (fun x => 0 - g3 x)
    obtain ⟨g5, h_g5⟩ := opaque_fn (fun x => X2 x + X6 x)
    obtain ⟨g6, h_g6⟩ := opaque_fn (fun x => g5 x - X1 x)
    obtain ⟨g7, h_g7⟩ := opaque_fn (fun x => g6 x * finv1 x)
    obtain ⟨g8, h_g8⟩ := opaque_fn (fun x => X3 x + X5 x)
    obtain ⟨g9, h_g9⟩ := opaque_fn (fun x => g8 x - X1 x)
    obtain ⟨g10, h_g10⟩ := opaque_fn (fun x => g9 x * finv2 x)
    obtain ⟨g11, h_g11⟩ := opaque_fn (fun x => g7 x + g10 x)
    obtain ⟨g12, h_g12⟩ := opaque_fn (fun x => fd41 x * g11 x)
    obtain ⟨g13, h_g13⟩ := opaque_fn (fun x => g4 x + g12 x)
    obtain ⟨g14, h_g14⟩ := opaque_fn (fun x => (x i2)⁻¹)
    obtain ⟨g15, h_g15⟩ := opaque_fn (fun x => x i1 * g14 x)
    obtain ⟨g16, h_g16⟩ := opaque_fn (fun x => X2 x - X3 x)
    obtain ⟨g17, h_g17⟩ := opaque_fn (fun x => g16 x + X4 x)
    obtain ⟨g18, h_g18⟩ := opaque_fn (fun x => 0 - g17 x)
    obtain ⟨g19, h_g19⟩ := opaque_fn (fun x => fd42 x * g7 x)
    obtain ⟨g20, h_g20⟩ := opaque_fn (fun x => g18 x + g19 x)
    obtain ⟨g21, h_g21⟩ := opaque_fn (fun x => g15 x * g20 x)
    obtain ⟨g22, h_g22⟩ := opaque_fn (fun x => (x i3)⁻¹)
    obtain ⟨g23, h_g23⟩ := opaque_fn (fun x => x i1 * g22 x)
    obtain ⟨g24, h_g24⟩ := opaque_fn (fun x => X3 x - X2 x)
    obtain ⟨g25, h_g25⟩ := opaque_fn (fun x => g24 x + X4 x)
    obtain ⟨g26, h_g26⟩ := opaque_fn (fun x => 0 - g25 x)
    obtain ⟨g27, h_g27⟩ := opaque_fn (fun x => fd43 x * g10 x)
    obtain ⟨g28, h_g28⟩ := opaque_fn (fun x => g26 x + g27 x)
    obtain ⟨g29, h_g29⟩ := opaque_fn (fun x => g23 x * g28 x)
    set mG : List ((Fin 6 → ℝ) → ℝ) :=
      [g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14,
       g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0]
    have hfG : FoldI evalLpFunI
        [mk2 4 (6 + i1.val) 15, mk2 4 (6 + i4.val) 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
         mk2 3 12 (b4+3), mk2 2 (6 + i2.val) (6 + i6.val), mk2 3 (b4+5) (6 + i1.val),
         mk2 4 (b4+6) (b + 1 + 12), mk2 2 (6 + i3.val) (6 + i5.val), mk2 3 (b4+8) (6 + i1.val),
         mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2 (b4+7) (b4+10), mk2 4 (b + 1 + 12 + 2 + 8) (b4+11),
         mk2 2 (b4+4) (b4+12), mk2 5 i2.val 0, mk2 4 i1.val (b4+14), mk2 3 (6 + i2.val) (6 + i3.val),
         mk2 2 (b4+16) (6 + i4.val), mk2 3 12 (b4+17), mk2 4 (b + 1 + 12 + 2 + 17) (b4+7),
         mk2 2 (b4+18) (b4+19), mk2 4 (b4+15) (b4+20), mk2 5 i3.val 0, mk2 4 i1.val (b4+22),
         mk2 3 (6 + i3.val) (6 + i2.val), mk2 2 (b4+24) (6 + i4.val), mk2 3 12 (b4+25),
         mk2 4 (b + 1 + 12 + 2 + 26) (b4+10), mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] accD43 =
        some (mG ++ accD43) := by
      have step : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
          (hm : m = p ++ f :: q := by rfl) →
          idxGetG (m ++ accD43) (b4 + q.length) = some f := fun f p q _ hm => by
        rw [← hb4_eq]; exact get_in_m_lp p q accD43 f hm
      have hd : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
          (hm : m = f :: q := by rfl) →
          idxGetG (m ++ accD43) (b4 + q.length) = some f := fun f q _ hm => by
        rw [← hb4_eq]; exact get_head_lp f q accD43 hm
      have c0 : evalLpFunI accD43 (mk2 4 (6 + i1.val) 15) = some g0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hinvD43.hx i1, hinvD43.hc3]; rw [h_g0]
      have c1 : evalLpFunI ([g0] ++ accD43) (mk2 4 (6 + i4.val) 15) = some g1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ i4, hgo _ 15 (by omega), hinvD43.hc3]; rw [h_g1]
      have c2 : evalLpFunI ([g1, g0] ++ accD43) (mk2 3 49 b4) = some g2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 49 (by omega), hinvD43.hS, show b4 = b4 + [].length from rfl, step g0 [g1] []]; rw [h_g2]
      have c3 : evalLpFunI ([g2, g1, g0] ++ accD43) (mk2 3 (b4+2) (b4+1)) = some g3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+2 = b4 + [g1, g0].length from rfl, hd g2 _, show b4+1 = b4 + [g0].length from rfl, step g1 [g2] [g0]]; rw [h_g3]
      have c4 : evalLpFunI ([g3, g2, g1, g0] ++ accD43) (mk2 3 12 (b4+3)) = some g4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show b4+3 = b4 + [g2, g1, g0].length from rfl, hd g3 _]; rw [h_g4]
      have c5 : evalLpFunI ([g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (6 + i2.val) (6 + i6.val)) = some g5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ i2, hgx _ i6]; rw [h_g5]
      have c6 : evalLpFunI ([g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (b4+5) (6 + i1.val)) = some g6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+5 = b4 + [g4, g3, g2, g1, g0].length from rfl, hd g5 _, hgx _ i1]; rw [h_g6]
      have c7 : evalLpFunI ([g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+6) (b + 1 + 12)) = some g7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+6 = b4 + [g5, g4, g3, g2, g1, g0].length from rfl, hd g6 _, hgo _ _ (by omega), hget_inv1]; rw [h_g7]
      have c8 : evalLpFunI ([g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (6 + i3.val) (6 + i5.val)) = some g8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ i3, hgx _ i5]; rw [h_g8]
      have c9 : evalLpFunI ([g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (b4+8) (6 + i1.val)) = some g9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+8 = b4 + [g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g8 _, hgx _ i1]; rw [h_g9]
      have c10 : evalLpFunI ([g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+9) (b + 1 + 12 + 1)) = some g10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+9 = b4 + [g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g9 _, hgo _ _ (by omega), hget_inv2]; rw [h_g10]
      have c11 : evalLpFunI ([g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+7) (b4+10)) = some g11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+7 = b4 + [g6, g5, g4, g3, g2, g1, g0].length from rfl, step g7 [g10, g9, g8] _, show b4+10 = b4 + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g10 _]; rw [h_g11]
      have c12 : evalLpFunI ([g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b + 1 + 12 + 2 + 8) (b4+11)) = some g12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ _ (by omega), hget_d41, show b4+11 = b4 + [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g11 _]; rw [h_g12]
      have c13 : evalLpFunI ([g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+4) (b4+12)) = some g13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+4 = b4 + [g3, g2, g1, g0].length from rfl, step g4 [g12, g11, g10, g9, g8, g7, g6, g5] _, show b4+12 = b4 + [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g12 _]; rw [h_g13]
      have c14 : evalLpFunI ([g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 5 i2.val 0) = some g14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ i2]; rw [h_g14]
      have c15 : evalLpFunI ([g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 i1.val (b4+14)) = some g15 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ i1, show b4+14 = b4 + [g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g14 _]; rw [h_g15]
      have c16 : evalLpFunI ([g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (6 + i2.val) (6 + i3.val)) = some g16 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ i2, hgx _ i3]; rw [h_g16]
      have c17 : evalLpFunI ([g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+16) (6 + i4.val)) = some g17 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+16 = b4 + [g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g16 _, hgx _ i4]; rw [h_g17]
      have c18 : evalLpFunI ([g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 12 (b4+17)) = some g18 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show b4+17 = b4 + [g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g17 _]; rw [h_g18]
      have c19 : evalLpFunI ([g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b + 1 + 12 + 2 + 17) (b4+7)) = some g19 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ _ (by omega), hget_d42, show b4+7 = b4 + [g6, g5, g4, g3, g2, g1, g0].length from rfl, step g7 [g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8] _]; rw [h_g19]
      have c20 : evalLpFunI ([g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+18) (b4+19)) = some g20 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+18 = b4 + [g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g18 [g19] _, show b4+19 = b4 + [g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g19 _]; rw [h_g20]
      have c21 : evalLpFunI ([g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+15) (b4+20)) = some g21 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+15 = b4 + [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g15 [g20, g19, g18, g17, g16] _, show b4+20 = b4 + [g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g20 _]; rw [h_g21]
      have c22 : evalLpFunI ([g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 5 i3.val 0) = some g22 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ i3]; rw [h_g22]
      have c23 : evalLpFunI ([g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 i1.val (b4+22)) = some g23 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ i1, show b4+22 = b4 + [g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g22 _]; rw [h_g23]
      have c24 : evalLpFunI ([g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (6 + i3.val) (6 + i2.val)) = some g24 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ i3, hgx _ i2]; rw [h_g24]
      have c25 : evalLpFunI ([g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+24) (6 + i4.val)) = some g25 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+24 = b4 + [g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g24 _, hgx _ i4]; rw [h_g25]
      have c26 : evalLpFunI ([g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 12 (b4+25)) = some g26 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show b4+25 = b4 + [g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g25 _]; rw [h_g26]
      have c27 : evalLpFunI ([g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b + 1 + 12 + 2 + 26) (b4+10)) = some g27 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ _ (by omega), hget_d43, show b4+10 = b4 + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g10 [g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11] _]; rw [h_g27]
      have c28 : evalLpFunI ([g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+26) (b4+27)) = some g28 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+26 = b4 + [g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g26 [g27] _, show b4+27 = b4 + [g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g27 _]; rw [h_g28]
      have c29 : evalLpFunI ([g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+23) (b4+28)) = some g29 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+23 = b4 + [g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g23 [g28, g27, g26, g25, g24] _, show b4+28 = b4 + [g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g28 _]; rw [h_g29]
      exact fold_cons_eq c0 (fold_cons_eq c1 (fold_cons_eq c2 (fold_cons_eq c3 (fold_cons_eq c4
        (fold_cons_eq c5 (fold_cons_eq c6 (fold_cons_eq c7 (fold_cons_eq c8 (fold_cons_eq c9
        (fold_cons_eq c10 (fold_cons_eq c11 (fold_cons_eq c12 (fold_cons_eq c13 (fold_cons_eq c14
        (fold_cons_eq c15 (fold_cons_eq c16 (fold_cons_eq c17 (fold_cons_eq c18 (fold_cons_eq c19
        (fold_cons_eq c20 (fold_cons_eq c21 (fold_cons_eq c22 (fold_cons_eq c23 (fold_cons_eq c24
        (fold_cons_eq c25 (fold_cons_eq c26 (fold_cons_eq c27 (fold_cons_eq c28 (fold_cons_eq c29 rfl)))))))))))))))))))))))))))))
    -- Now fold rho1, rho2, rho3
    set accG := mG ++ accD43
    have hinvG : LpDeltaInv accG := hinvD43.append mG
    have hlenG : accG.length = b4 + 30 := by simp [accG, mG, hb4_eq]
    obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock i1 accG hinvG.toLpPreludeInv
    rw [hlenG] at hfr1
    set accR1 := ((fun x => rho (x i1)) :: mr1) ++ accG
    have hinvR1 : LpDeltaInv accR1 := hinvG.append ((fun x => rho (x i1)) :: mr1)
    have hlenR1 : accR1.length = b4 + 30 + 3 := by simp [accR1, hlr1, hlenG]; omega
    obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock i2 accR1 hinvR1.toLpPreludeInv
    rw [hlenR1] at hfr2
    set accR2 := ((fun x => rho (x i2)) :: mr2) ++ accR1
    have hinvR2 : LpDeltaInv accR2 := hinvR1.append ((fun x => rho (x i2)) :: mr2)
    have hlenR2 : accR2.length = b4 + 30 + 6 := by simp [accR2, hlr2, hlenR1]; omega
    obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock i3 accR2 hinvR2.toLpPreludeInv
    rw [hlenR2] at hfr3
    set accR3 := ((fun x => rho (x i3)) :: mr3) ++ accR2
    have hinvR3 : LpDeltaInv accR3 := hinvR2.append ((fun x => rho (x i3)) :: mr3)
    have hlenR3 : accR3.length = b4 + 30 + 9 := by simp [accR3, hlr3, hlenR2]; omega
    -- Lookups for r1, r2, r3, g13, g21, g29, fAtan in accR3
    set b5 := b4 + 30; set b6 := b5 + 9; set b7 := b6 + 2
    have hget_r1 : idxGetG accR3 (b5 + 2) = some (fun x => rho (x i1)) := by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2)) ++ accR1 := by
        simp [accR3, accR2, List.append_assoc]
      rw [hm, idxGetG_append _ accR1 _ (by rw [hlenR1]; omega),
          show b5 + 2 = accG.length + mr1.length from by rw [hlenG, hlr1]]
      exact get_head_lp _ mr1 accG
    have hget_r2 : idxGetG accR3 (b5 + 5) = some (fun x => rho (x i2)) := by
      rw [show accR3 = ((fun x => rho (x i3)) :: mr3) ++ accR2 from rfl,
          idxGetG_append _ accR2 _ (by rw [hlenR2]; omega),
          show b5 + 5 = accR1.length + mr2.length from by rw [hlenR1, hlr2]]
      exact get_head_lp _ mr2 accR1
    have hget_r3 : idxGetG accR3 (b5 + 8) = some (fun x => rho (x i3)) := by
      rw [show b5 + 8 = accR2.length + mr3.length from by rw [hlenR2, hlr3]]
      exact get_head_lp _ mr3 accR2
    have hR3_to_G : ∀ idx < b5, idxGetG accR3 idx = idxGetG accG idx := fun idx hi => by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
          ((fun x => rho (x i1)) :: mr1)) ++ accG := by simp [accR3, accR2, accR1, List.append_assoc]
      rw [hm, idxGetG_append _ accG idx (by rw [hlenG]; exact hi)]
    have hget_g13 : idxGetG accR3 (b4 + 13) = some g13 := by
      rw [hR3_to_G _ (by omega), show b4 + 13 = accD43.length + [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hb4_eq]; try rfl]
      exact get_in_m_lp [g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14] _ accD43 g13
    have hget_g21 : idxGetG accR3 (b4 + 21) = some g21 := by
      rw [hR3_to_G _ (by omega), show b4 + 21 = accD43.length + [g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hb4_eq]; try rfl]
      exact get_in_m_lp [g29, g28, g27, g26, g25, g24, g23, g22] _ accD43 g21
    have hget_g29 : idxGetG accR3 (b4 + 29) = some g29 := by
      rw [hR3_to_G _ (by omega), show b4 + 29 = accD43.length + [g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hb4_eq]; try rfl]
      exact get_head_lp g29 _ accD43
    have hget_atan : idxGetG accR3 b = some fAtan := by
      have hm : accR3 = (((fun x => rho (x i3)) :: mr3) ++ ((fun x => rho (x i2)) :: mr2) ++
          ((fun x => rho (x i1)) :: mr1) ++ mG ++ (fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41) ++
          [finv2, finv1] ++ (fu2 :: mu2) ++ (fu1 :: mu1)) ++ acc1 := by
        simp [accR3, accR2, accR1, accG, accD43, accD42, accD41, accInv, accU2, accU1, List.append_assoc]
      rw [hm, idxGetG_append _ acc1 b (by rw [hb1]; omega), hAtan1]
    -- Fold `ba` + `bFin` + `tail`
    set faC : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
    set fRho0 : (Fin 6 → ℝ) → ℝ := fun x =>
      (if i1.val == 0 then rho (x i1) else if i2.val == 0 then rho (x i2) else rho (x i3)) + faC x
    have hba0 : evalLpFunI accR3 (mkc aDih) = some faC := rfl
    have hba1 : evalLpFunI (faC :: accR3)
        (mk2 2 (if i1.val == 0 then b5 + 2 else if i2.val == 0 then b5 + 5 else b5 + 8) b6) = some fRho0 := by
      simp only [evalLpFunI, evalLpFun, mk2]
      have htopC : idxGetG (faC :: accR3) b6 = some faC := by rw [← hlenR3]; exact idxGetG_cons_top faC accR3
      rw [htopC]
      by_cases h1 : (i1.val == 0) = true
      · simp only [h1, ↓reduceIte]; rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r1]
        exact some_eq_some_of_fun_lp fun x => by simp [fRho0, h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (i2.val == 0) = true
        · simp only [h2, ↓reduceIte]; rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r2]
          exact some_eq_some_of_fun_lp fun x => by simp [fRho0, h1, h2]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r3]
          exact some_eq_some_of_fun_lp fun x => by simp [fRho0, h1, h2]
    set accA := fRho0 :: faC :: accR3
    have hinvA : LpDeltaInv accA := hinvR3.append [fRho0, faC]
    have hlenA : accA.length = b7 := by simp [accA, hlenR3, b7, b6, b5]
    set fe1 : (Fin 6 → ℝ) → ℝ := fun x => if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
    set fe2 : (Fin 6 → ℝ) → ℝ := fun x => if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
    set fe3 : (Fin 6 → ℝ) → ℝ := fun x => if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
    have hge1 : idxGetG accA (if i1.val == 0 then b6 + 1 else b5 + 2) = some fe1 := by
      by_cases h1 : (i1.val == 0) = true
      · simp only [h1, ↓reduceIte]
        have : idxGetG accA (b6 + 1) = some fRho0 := by
          rw [show b6 + 1 = accR3.length + [faC].length from by rw [hlenR3]; simp [b6, b5]]
          exact get_head_lp fRho0 [faC] accR3
        rw [this]; exact some_eq_some_of_fun_lp fun x => by simp [fRho0, fe1, faC, h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _ (by rw [hlenR3]; omega), hget_r1]
        exact some_eq_some_of_fun_lp fun x => by simp [fe1, h1]
    have hge2 : idxGetG accA (if i2.val == 0 then b6 + 1 else b5 + 5) = some fe2 := by
      by_cases h2 : (i2.val == 0) = true
      · simp only [h2, ↓reduceIte]
        have h1f : (i1.val == 0) = false ∨ i1 = i2 := by
          by_cases h1 : (i1.val == 0) = true
          · right; exact Fin.ext ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm)
          · left; exact Bool.eq_false_iff.mpr h1
        have : idxGetG accA (b6 + 1) = some fRho0 := by
          rw [show b6 + 1 = accR3.length + [faC].length from by rw [hlenR3]; simp [b6, b5]]
          exact get_head_lp fRho0 [faC] accR3
        rw [this]; exact some_eq_some_of_fun_lp fun x => by
          rcases h1f with h1f | rfl
          · simp [fRho0, fe2, faC, h2, h1f]
          · simp [fRho0, fe2, faC, h2]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _ (by rw [hlenR3]; omega), hget_r2]
        exact some_eq_some_of_fun_lp fun x => by simp [fe2, h2]
    have hge3 : idxGetG accA (if i3.val == 0 then b6 + 1 else b5 + 8) = some fe3 := by
      by_cases h3 : (i3.val == 0) = true
      · simp only [h3, ↓reduceIte]
        have : idxGetG accA (b6 + 1) = some fRho0 := by
          rw [show b6 + 1 = accR3.length + [faC].length from by rw [hlenR3]; simp [b6, b5]]
          exact get_head_lp fRho0 [faC] accR3
        rw [this]; exact some_eq_some_of_fun_lp fun x => by
          by_cases h1 : (i1.val == 0) = true
          · have : i1 = i3 := Fin.ext ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h3).symm)
            subst this; simp [fRho0, fe3, faC, h1]
          · by_cases h2 : (i2.val == 0) = true
            · have : i2 = i3 := Fin.ext ((beq_iff_eq.mp h2).trans (beq_iff_eq.mp h3).symm)
              subst this; simp [fRho0, fe3, faC, h1, h2]
            · simp [fRho0, fe3, faC, h1, h2, h3]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _ (by rw [hlenR3]; omega), hget_r3]
        exact some_eq_some_of_fun_lp fun x => by simp [fe3, h3]
    obtain ⟨t0, h_t0⟩ := opaque_fn (fun x => fe1 x * g13 x)
    obtain ⟨t1, h_t1⟩ := opaque_fn (fun x => fe2 x * g21 x)
    obtain ⟨t2, h_t2⟩ := opaque_fn (fun x => t0 x + t1 x)
    obtain ⟨t3, h_t3⟩ := opaque_fn (fun x => fe3 x * g29 x)
    obtain ⟨t4, h_t4⟩ := opaque_fn (fun x => t2 x + t3 x)
    obtain ⟨t5, h_t5⟩ := opaque_fn (fun x => (Real.sqrt (deltaXY x))⁻¹)
    obtain ⟨t6, h_t6⟩ := opaque_fn (fun x => t4 x * t5 x)
    obtain ⟨t7, h_t7⟩ := opaque_fn (fun x => fAtan x + t6 x)
    have hfFin : FoldI evalLpFunI
        [mk2 4 (if i1.val == 0 then b6 + 1 else b5 + 2) (b4 + 13),
         mk2 4 (if i2.val == 0 then b6 + 1 else b5 + 5) (b4 + 21),
         mk2 2 b7 (b7+1),
         mk2 4 (if i3.val == 0 then b6 + 1 else b5 + 8) (b4 + 29),
         mk2 2 (b7+2) (b7+3), mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)] accA =
        some ([t7, t6, t5, t4, t3, t2, t1, t0] ++ accA) := by
      have ha_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b7 →
          idxGetG (m ++ accA) idx = idxGetG accA idx := fun m idx hi =>
        idxGetG_append m accA idx (by rw [hlenA]; exact hi)
      have ha_r3 : ∀ (idx : Nat), idx < b6 → idxGetG accA idx = idxGetG accR3 idx := fun idx hi => by
        rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _ (by rw [hlenR3]; exact hi)]
      have hdA : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
          (hm : m = f :: q := by rfl) →
          idxGetG (m ++ accA) (b7 + q.length) = some f := fun f q _ hm => by rw [← hlenA]; exact get_head_lp f q accA hm
      have stA : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
          (hm : m = p ++ f :: q := by rfl) →
          idxGetG (m ++ accA) (b7 + q.length) = some f := fun f p q _ hm => by rw [← hlenA]; exact get_in_m_lp p q accA f hm
      have q0 : evalLpFunI accA (mk2 4 (if i1.val == 0 then b6 + 1 else b5 + 2) (b4 + 13)) = some t0 := by
        simp only [evalLpFunI, evalLpFun, mk2]; rw [hge1, ha_r3 _ (by omega), hget_g13]; rw [h_t0]
      have q1 : evalLpFunI ([t0] ++ accA) (mk2 4 (if i2.val == 0 then b6 + 1 else b5 + 5) (b4 + 21)) = some t1 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [ha_old _ _ (by split <;> omega), hge2, ha_old _ _ (by omega), ha_r3 _ (by omega), hget_g21]; rw [h_t1]
      have q2 : evalLpFunI ([t1, t0] ++ accA) (mk2 2 b7 (b7+1)) = some t2 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show b7+1 = b7 + [t0].length from rfl, hdA t1 [t0], show b7 = b7 + [].length from rfl, stA t0 [t1] []]; rw [h_t2]
      have q3 : evalLpFunI ([t2, t1, t0] ++ accA) (mk2 4 (if i3.val == 0 then b6 + 1 else b5 + 8) (b4 + 29)) = some t3 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [ha_old _ _ (by split <;> omega), hge3, ha_old _ _ (by omega), ha_r3 _ (by omega), hget_g29]; rw [h_t3]
      have q4 : evalLpFunI ([t3, t2, t1, t0] ++ accA) (mk2 2 (b7+2) (b7+3)) = some t4 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show b7+2 = b7 + [t1, t0].length from rfl, stA t2 [t3] [t1, t0], show b7+3 = b7 + [t2, t1, t0].length from rfl, hdA t3 _]; rw [h_t4]
      have q5 : evalLpFunI ([t4, t3, t2, t1, t0] ++ accA) (mk2 5 45 0) = some t5 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [ha_old _ 45 (by omega), hinvA.hsqrtD]; rw [h_t5]
      have q6 : evalLpFunI ([t5, t4, t3, t2, t1, t0] ++ accA) (mk2 4 (b7+4) (b7+5)) = some t6 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [show b7+4 = b7 + [t3, t2, t1, t0].length from rfl, stA t4 [t5] _, show b7+5 = b7 + [t4, t3, t2, t1, t0].length from rfl, hdA t5 _]; rw [h_t6]
      have q7 : evalLpFunI ([t6, t5, t4, t3, t2, t1, t0] ++ accA) (mk2 2 b (b7+6)) = some t7 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [ha_old _ b (by omega), ha_r3 b (by omega), hget_atan,
            show b7+6 = b7 + [t5, t4, t3, t2, t1, t0].length from rfl, hdA t6 _]; rw [h_t7]
      exact fold_cons_eq q0 (fold_cons_eq q1 (fold_cons_eq q2 (fold_cons_eq q3
        (fold_cons_eq q4 (fold_cons_eq q5 (fold_cons_eq q6 (fold_cons_eq q7 rfl)))))))
    have ht7_eq : ∀ x, t7 x =
        let e1v := if i1.val == 0 then rho (x i1) + (qrToQ aDih : ℝ) else rho (x i1)
        let e2v := if i2.val == 0 then rho (x i2) + (qrToQ aDih : ℝ) else rho (x i2)
        let e3v := if i3.val == 0 then rho (x i3) + (qrToQ aDih : ℝ) else rho (x i3)
        let x1 := x i1 * x i1; let x2 := x i2 * x i2; let x3 := x i3 * x i3
        let x4 := x i4 * x i4; let x5 := x i5 * x i5; let x6 := x i6 * x i6
        let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
        let d41 := deltaX4 x1 x2 x3 x4 x5 x6
        let d42 := deltaX4 x2 x3 x1 x5 x6 x4
        let d43 := deltaX4 x3 x1 x2 x6 x4 x5
        let g1 := -(-2*x1 + x2 + x3 - 2*x4 + x5 + x6) + d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
        let g2 := (x i1 * (x i2)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
        let g3 := (x i1 * (x i3)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
        fdih x * ((25 / 13 : ℝ) * const1) + (e1v * g1 + e2v * g2 + e3v * g3) * (Real.sqrt (deltaXY x))⁻¹ := by
      intro x
      simp only [h_t7, h_t6, h_t5, h_t4, h_t3, h_t2, h_t1, h_t0, fAtan, fe1, fe2, fe3,
        h_g29, h_g28, h_g27, h_g26, h_g25, h_g24, h_g23, h_g22, h_g21, h_g20, h_g19, h_g18, h_g17, h_g16, h_g15, h_g14, h_g13, h_g12, h_g11, h_g10, h_g9, h_g8, h_g7, h_g6, h_g5, h_g4, h_g3, h_g2, h_g1, h_g0,
        finv1, finv2, fu1, fu2, fd41, fd42, fd43, X1, X2, X3, X4, X5, X6]
      rw [← hpermS x]; ring
    have hchain_main : FoldI evalLpFunI
        (upsBlock (6 + i1.val) (6 + i2.val) (6 + i6.val) (b + 1) ++
         upsBlock (6 + i1.val) (6 + i3.val) (6 + i5.val) (b + 1 + 6) ++
         [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] ++
         d4Block (6 + i1.val) (6 + i2.val) (6 + i3.val) (6 + i4.val) (6 + i5.val) (6 + i6.val) 49 (b + 1 + 12 + 2) ++
         d4Block (6 + i2.val) (6 + i3.val) (6 + i1.val) (6 + i5.val) (6 + i6.val) (6 + i4.val) 49 (b + 1 + 12 + 2 + 9) ++
         d4Block (6 + i3.val) (6 + i1.val) (6 + i2.val) (6 + i6.val) (6 + i4.val) (6 + i5.val) 49 (b + 1 + 12 + 2 + 18) ++
         [mk2 4 (6 + i1.val) 15, mk2 4 (6 + i4.val) 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
          mk2 3 12 (b4+3), mk2 2 (6 + i2.val) (6 + i6.val), mk2 3 (b4+5) (6 + i1.val),
          mk2 4 (b4+6) (b + 1 + 12), mk2 2 (6 + i3.val) (6 + i5.val), mk2 3 (b4+8) (6 + i1.val),
          mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2 (b4+7) (b4+10), mk2 4 (b + 1 + 12 + 2 + 8) (b4+11),
          mk2 2 (b4+4) (b4+12), mk2 5 i2.val 0, mk2 4 i1.val (b4+14), mk2 3 (6 + i2.val) (6 + i3.val),
          mk2 2 (b4+16) (6 + i4.val), mk2 3 12 (b4+17), mk2 4 (b + 1 + 12 + 2 + 17) (b4+7),
          mk2 2 (b4+18) (b4+19), mk2 4 (b4+15) (b4+20), mk2 5 i3.val 0, mk2 4 i1.val (b4+22),
          mk2 3 (6 + i3.val) (6 + i2.val), mk2 2 (b4+24) (6 + i4.val), mk2 3 12 (b4+25),
          mk2 4 (b + 1 + 12 + 2 + 26) (b4+10), mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] ++
         rhoBlock i1.val b5 ++ rhoBlock i2.val (b5 + 3) ++ rhoBlock i3.val (b5 + 6) ++
         [mkc aDih, mk2 2 (if i1.val == 0 then b5 + 2 else if i2.val == 0 then b5 + 5 else b5 + 8) b6] ++
         [mk2 4 (if i1.val == 0 then b6 + 1 else b5 + 2) (b4 + 13),
          mk2 4 (if i2.val == 0 then b6 + 1 else b5 + 5) (b4 + 21),
          mk2 2 b7 (b7+1),
          mk2 4 (if i3.val == 0 then b6 + 1 else b5 + 8) (b4 + 29),
          mk2 2 (b7+2) (b7+3), mk2 5 45 0, mk2 4 (b7+4) (b7+5), mk2 2 b (b7+6)]) acc1 =
        some ([t7, t6, t5, t4, t3, t2, t1, t0] ++ accA) := by
      have hfBa : FoldI evalLpFunI
          [mkc aDih, mk2 2 (if i1.val == 0 then b5 + 2 else if i2.val == 0 then b5 + 5 else b5 + 8) b6] accR3 =
          some accA := fold_cons_eq hba0 (fold_cons_eq hba1 rfl)
      have hraw := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
        (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
        (fold_append_chain (fold_append_chain (fold_append_chain hfu1 hfu2) hfinv)
          hfd41) hfd42) hfd43) hfG) hfr1) hfr2) hfr3) hfBa) hfFin
      simp only [List.append_assoc] at hraw ⊢
      exact hraw
    cases negate
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      refine ⟨t7, [t6, t5, t4, t3, t2, t1, t0] ++ accA, ?_, fun x _ => ht7_eq x⟩
      simp only [List.append_assoc] at hchain_main ⊢
      exact hchain_main
    · simp only [↓reduceIte]
      set t8 : (Fin 6 → ℝ) → ℝ := fun x => 0 - t7 x
      have q8 : evalLpFunI ([t7, t6, t5, t4, t3, t2, t1, t0] ++ accA) (mk2 3 12 (b7 + 7)) = some t8 := by
        simp only [evalLpFunI, evalLpFun, mk2]
        rw [idxGetG_append _ accA 12 (by rw [hlenA]; omega), hinvA.hc0,
            show b7 + 7 = accA.length + [t6, t5, t4, t3, t2, t1, t0].length from by rw [hlenA]; try rfl,
            get_head_lp t7 _ accA]; try rfl
      have hq8 : FoldI evalLpFunI [mk2 3 12 (b7 + 7)] ([t7, t6, t5, t4, t3, t2, t1, t0] ++ accA) =
          some (t8 :: ([t7, t6, t5, t4, t3, t2, t1, t0] ++ accA)) := fold_cons_eq q8 rfl
      have hneg := fold_append_chain hchain_main hq8
      refine ⟨t8, [t7, t6, t5, t4, t3, t2, t1, t0] ++ accA, ?_, fun x _ => ?_⟩
      · simp only [List.append_assoc] at hneg ⊢
        exact hneg
      · simp only [t8, zero_sub, ht7_eq x]
  have hpre : FoldI evalLpFunI (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++
      lpDihBlock kDirty.val tag 51 ++ [mk2 4 (51 + (lpDihBlock kDirty.val tag 51).length - 1) 22]) [] =
      some (fAtan :: accDih) := by
    have hraw := fold_append_chain (fold_append_chain hfold0 hfoldDih) hfoldAtan
    simp only [List.append_assoc] at hraw ⊢
    exact hraw
  have hinv1 : LpDeltaInv (fAtan :: accDih) := hinvDih.append [fAtan]
  have hb1 : (fAtan :: accDih).length = b + 1 := by simp [hlenDihTot, b]
  have hAtan1 : idxGetG (fAtan :: accDih) b = some fAtan := by
    rw [show b = accDih.length from hlenDihTot.symm]; exact idxGetG_cons_top fAtan accDih
  fin_cases kDirty
  · obtain ⟨ff, fs, htail, hff⟩ := hstep_k 0 1 2 3 4 5 (fAtan :: accDih) hinv1 hb1 hAtan1
      (fun x => by unfold sumX; ring) (Or.inl rfl)
    refine ⟨ff, fs, ?_, fun x hx => ?_⟩
    · have hall := fold_append_chain hpre htail
      unfold mkDirtyDerivNodes cycPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x hx]; simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx, cycDihY]
      have hdeq : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
      rw [hdeq]; try rfl
  · obtain ⟨ff, fs, htail, hff⟩ := hstep_k 1 2 0 4 5 3 (fAtan :: accDih) hinv1 hb1 hAtan1
      (fun x => by unfold sumX; ring) (Or.inr (Or.inr rfl))
    refine ⟨ff, fs, ?_, fun x hx => ?_⟩
    · have hall := fold_append_chain hpre htail
      unfold mkDirtyDerivNodes cycPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x hx]; simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx, cycDihY]
      have hdeq : deltaXY x = deltaY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) := by unfold deltaXY deltaY deltaX; ring
      rw [hdeq]; try rfl
  · obtain ⟨ff, fs, htail, hff⟩ := hstep_k 2 0 1 5 3 4 (fAtan :: accDih) hinv1 hb1 hAtan1
      (fun x => by unfold sumX; ring) (Or.inr (Or.inl rfl))
    refine ⟨ff, fs, ?_, fun x hx => ?_⟩
    · have hall := fold_append_chain hpre htail
      unfold mkDirtyDerivNodes cycPerm; dsimp only
      simp only [List.append_assoc] at hall ⊢
      exact hall
    · rw [hff x hx]; simp only [dirtyDerivTarget, dirtyDerivSlot, dirtyDerivCore, hfdih x hx, cycDihY]
      have hdeq : deltaXY x = deltaY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) := by unfold deltaXY deltaY deltaX; ring
      rw [hdeq]; try rfl

theorem dirtyDeriv_pos_of_treeL2Plus_tagged (kDirty : Fin 3) (negate : Bool) (aDih : QR)
    (ok : Nat → Bool) (allowLo allowHi : Fin 3 → Prop)
    (guard : Option LpGuard) (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaTagCond root allowLo allowHi)
    (hok : ∀ tag, ok tag = true → (tag = 1 → allowLo kDirty) ∧ (tag ≠ 0 ∧ tag ≠ 1 → allowHi kDirty))
    (htags : treeTagsOk ok tree = true)
    (hchk : CheckLpTreeOK [mkDirtyDerivAdapter kDirty negate aDih] guard symPairs root tree) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
      0 < dirtyDerivTarget kDirty negate (qrToQ aDih : ℝ) x := by
  have hchk' : CheckLpTreeOK [gatedAdapter ok (mkDirtyDerivAdapter kDirty negate aDih)] guard symPairs root tree :=
    checkLpTreeOK_gate_of ok _ guard tree symPairs root htags hchk
  refine checkLpTreeOK_single_sound (gatedAdapter ok (mkDirtyDerivAdapter kDirty negate aDih)) _ guard root ?_ ?_ symPairs tree hchk'
  · intro tag sqrts nd h
    unfold gatedAdapter at h
    split_ifs at h with hs
    · unfold mkDirtyDerivAdapter at h
      match sqrts with
      | [s0, s1, s2, s3] =>
        unfold mkDirtyDerivNodes at h
        repeat' (first | rcases List.mem_append.mp h with h | h)
        · exact vocab_lpPrelude nd h
        · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
        · exact vocab_lpDih _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
        · exact vocab_ups _ _ _ _ nd h
        · exact vocab_ups _ _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl <;> simp
        · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
        · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
        · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
          repeat' (rcases h with rfl | h; simp)
        · exact vocab_rho _ _ nd h
        · exact vocab_rho _ _ nd h
        · exact vocab_rho _ _ nd h
        · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl|rfl <;> simp
        · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
          repeat' (rcases h with rfl | h; simp)
        · cases negate
          · simp at h
          · simp only [↓reduceIte, mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · simp at h
  · intro tag sqrts hne
    unfold gatedAdapter at hne ⊢
    split_ifs at hne ⊢ with hs
    · obtain ⟨hl, hh⟩ := hok tag hs
      match sqrts with
      | [s0, s1, s2, s3] =>
        exact fold_mkDirtyDerivNodes_tagged hcond kDirty negate aDih tag s0 s1 s2 s3 hl hh
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [mkDirtyDerivAdapter] at hne
    · exact absurd rfl hne

end Kepler.Nli.LpCompact.CloseW1
