/-
Kepler.Nli.Tier1Diet.W64b5b.LpDihWeak — Pointwise Weak Dihedral & Leaf-Local `Delta > 0` Bridges.

Provides:
1. `fold_lpDihBlock_pt`: pointwise fold of `lpDihBlock k tag` requiring only the single Möbius
   shift inequality for the actual `tag` used (`tag = 1 → t_k < 1`, `tag ≥ 2 → -1 < t_k`), so
   boxes where unused tags are out of range (`BOX_B`, `b350_y4`, `b829_5d`) work cleanly.
2. `pEvalRoot_lpDelta_pos`: if `pEvalRoot` succeeds on any DAG starting with
   `lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3`, then `0 < deltaXY x` holds on the leaf box
   (directly from `dSqrtOK` on node 45).
3. `fold_mkEulerTaumNodes_pt`: pointwise fold of `mkEulerTaumNodes` via `fold_lpDihBlock_pt`.
4. `fold_mkDirtyDeriv0_pt`: pointwise fold of `mkDirtyDerivNodes 0 false` via `fold_lpDihBlock_pt`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import Kepler.Nli.Engines.LpCompact.BridgesFold

public import Kepler.Nli.Engines.LpCompact.BridgesEulerCos

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI (idxGetG)
open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrVal qrVal_le qrVal_lt FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain boxValidB deltaXY sumX
  arctan_shift_lo mk2 mkc mks)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2000000

private theorem cycPerm_lt_w (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_sumX_w (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 => change x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 = sumX x; unfold sumX; ring
  | 1 => change x 1 * x 1 + x 2 * x 2 + x 0 * x 0 + x 4 * x 4 + x 5 * x 5 + x 3 * x 3 = sumX x; unfold sumX; ring
  | 2 => change x 2 * x 2 + x 0 * x 0 + x 1 * x 1 + x 5 * x 5 + x 3 * x 3 + x 4 * x 4 = sumX x; unfold sumX; ring
  | _ + 3 => omega

private theorem cycPerm_deltaX_w (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) = deltaXY x := by
  match k with
  | 0 => change deltaX (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) = deltaXY x; rfl
  | 1 => change deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = deltaXY x; unfold deltaXY deltaX; ring
  | 2 => change deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) = deltaXY x; unfold deltaXY deltaX; ring
  | _ + 3 => omega

private theorem cycDihY_eq_w (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

/-- Dihedral tangent ratio `t_k(x) = -deltaX4(perm_k(x)) / (2 * y_{i1} * sqrt(deltaXY x))`. -/
noncomputable def cycDihTan (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  let (i1, i2, i3, i4, i5, i6) := cycPerm k
  let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
  -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
    (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹

/-- Pointwise weak fold of `lpDihBlock`: requires ONLY the shift condition for the actual `tag`. -/
theorem fold_lpDihBlock_pt
    (k : Nat) (hk : k < 3) (tag : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x : Fin 6 → ℝ,
        (∀ i : Fin 6, 0 < x i) →
        0 < deltaXY x →
        (tag = 1 → cycDihTan k x < 1) →
        (tag ≠ 0 → tag ≠ 1 → -1 < cycDihTan k x) →
        f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt_w k hk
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
    have hS := cycPerm_sumX_w k hk x; rw [hperm] at hS; dsimp only at hS
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hS
    simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hS]; unfold deltaX4; ring
  have hn12_eq : ∀ x, n12 x = cycDihTan k x := by
    intro x; unfold cycDihTan; rw [hperm]; dsimp only
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6]
    simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]
  have hplain_eq : ∀ x, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
      Real.pi / 2 + Real.arctan (n12 x) = cycDihY k x := by
    intro x hcoord hDpos
    have hypos := hcoord ⟨i1, h1⟩
    have hsym := cycPerm_deltaX_w k hk x; rw [hperm] at hsym; dsimp only at hsym
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsym
    have hdy := cycDihY_eq_w k hk x; rw [hperm] at hdy; dsimp only at hdy
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hdy
    rw [← hdy, Kepler.Nli.Engines.OxCompact.dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq : x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x) := by
      have h4 : (4 : ℝ) * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) = (2 * x ⟨i1, h1⟩) * (2 * x ⟨i1, h1⟩) := by ring
      rw [h4, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by linarith)]; ring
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
    exact ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl,
      fun x hc hd _ _ => hplain_eq x hc hd⟩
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
        rfl, fun x hc hd hlo _ => ?_⟩
      have ht1eq : tag = 1 := by simpa using ht1
      have htlt : n12 x < 1 := by rw [hn12_eq]; exact hlo ht1eq
      simp only [n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_lo htlt]; exact hplain_eq x hc hd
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
        rfl, fun x hc hd _ hhi => ?_⟩
      have ht0ne : tag ≠ 0 := by simpa using ht0
      have ht1ne : tag ≠ 1 := by simpa using ht1
      have htgt : -1 < n12 x := by rw [hn12_eq]; exact hhi ht0ne ht1ne
      simp only [n19, n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_hi htgt]; exact hplain_eq x hc hd

/-! ## 2. Leaf-Local `0 < deltaXY x` Extraction from `pEvalRoot` on `lpPreludeDelta` -/

private theorem pFuseNodesSymK2S_append {lit : OxI.NNode 6 → Option (OxI.PJet 6)}
    {wp : Fin 6 → OxI.PInt} {cert : OxI.NLICert 6} :
    ∀ (a b : List (OxI.NNode 6)) (pre out : List (OxI.PJet 6)),
      Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lit wp cert (a ++ b) pre = some out →
      ∃ mid,
        Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lit wp cert a pre = some mid ∧
        Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lit wp cert b mid = some out
  | [], b, pre, out, h => ⟨pre, rfl, h⟩
  | nd :: rest, b, pre, out, h => by
      simp only [List.cons_append, Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at h ⊢
      by_cases hk : OxI.pKidsOK pre.length nd = true
      · simp only [hk, ↓reduceIte] at h ⊢
        cases hr : Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 lit wp cert pre nd with
        | none => rw [hr] at h; cases h
        | some R =>
          rw [hr] at h
          exact pFuseNodesSymK2S_append rest b (R :: pre) out h
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
        cases h

private theorem pFuseNodesSymK2S_length {lit : OxI.NNode 6 → Option (OxI.PJet 6)}
    {wp : Fin 6 → OxI.PInt} {cert : OxI.NLICert 6} :
    ∀ (nodes : List (OxI.NNode 6)) (pre out : List (OxI.PJet 6)),
      Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lit wp cert nodes pre = some out →
      out.length = nodes.length + pre.length
  | [], pre, out, h => by
      simp only [Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S, Option.some.injEq] at h
      subst h; simp
  | nd :: rest, pre, out, h => by
      simp only [Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at h
      split at h
      · cases hr : Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 lit wp cert pre nd with
        | none => rw [hr] at h; cases h
        | some R =>
          rw [hr] at h
          have ih := pFuseNodesSymK2S_length rest (R :: pre) out h
          simp only [List.length_cons] at ih ⊢; omega
      · cases h

private theorem pFuseNodesSymK2S_nodes_indep {lit : OxI.NNode 6 → Option (OxI.PJet 6)}
    {wp : Fin 6 → OxI.PInt} {b : CBox6} {ns1 ns2 : List (OxI.NNode 6)} :
    ∀ (nodes : List (OxI.NNode 6)) (pre : List (OxI.PJet 6)),
      Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lit wp (mkLpCert b ns1) nodes pre =
      Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lit wp (mkLpCert b ns2) nodes pre
  | [], _ => rfl
  | nd :: rest, pre => by
      simp only [Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S]
      split
      · have hrule : Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 lit wp (mkLpCert b ns1) pre nd =
            Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 lit wp (mkLpCert b ns2) pre nd := by
          unfold Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 OxI.pRuleXWith OxI.pRuleWith mkLpCert
          rfl
        rw [hrule]
        cases Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 lit wp (mkLpCert b ns2) pre nd with
        | none => rfl
        | some R => exact pFuseNodesSymK2S_nodes_indep rest (R :: pre)
      · rfl

/-- If `pEvalRoot` succeeds on any DAG beginning with `lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3`,
then `0 < deltaXY x` holds at EVERY point `x` of the leaf box `cur`. -/
theorem pEvalRoot_lpDelta_pos {cur : CBox6} (hv : boxValidB cur.lo cur.hi = true)
    {s0 s1 s2 s3 : OxI.QR} {tail : List (OxI.NNode 6)} {root : OxI.PJet 6}
    (heval : pEvalRoot (wpOfBox cur) (mkLpCert cur (lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++ tail)) = some root) :
    ∀ x, (tBox cur).mem x → 0 < deltaXY x := by
  set allNodes : List (OxI.NNode 6) := lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++ tail
  set pref45 : List (OxI.NNode 6) := lpPreludeNodes ++ (lpDeltaBlock s0 s1 s2 s3 24).take 21
  have hsplit : allNodes = pref45 ++ (mks 44 s0 s1 s2 s3 :: ((lpDeltaBlock s0 s1 s2 s3 24).drop 22 ++ tail)) := by
    simp [allNodes, pref45, lpDeltaBlock, List.append_assoc]
  unfold pEvalRoot at heval
  have heval' : (match Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lpLit7P (wpOfBox cur)
      (mkLpCert cur allNodes) allNodes [] with | some (r :: _) => some r | _ => none) = some root := heval
  cases hwalk : Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lpLit7P (wpOfBox cur)
      (mkLpCert cur allNodes) allNodes [] with
  | none => rw [hwalk] at heval'; cases heval'
  | some out =>
    have hwalk2 : Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lpLit7P (wpOfBox cur)
        (mkLpCert cur allNodes) (pref45 ++ (mks 44 s0 s1 s2 s3 :: ((lpDeltaBlock s0 s1 s2 s3 24).drop 22 ++ tail))) [] = some out := by
      rwa [← hsplit]
    obtain ⟨mid, hmid, hstep⟩ := pFuseNodesSymK2S_append pref45 _ [] out hwalk2
    have hlenMid : mid.length = 45 := by
      have := pFuseNodesSymK2S_length pref45 [] mid hmid
      simpa [pref45, lpPreludeNodes, lpDeltaBlock] using this
    cases mid with
    | nil => simp at hlenMid
    | cons r44 rest44 =>
      -- Step at node 45 (`mks 44 s0 s1 s2 s3`) must succeed, so `dSqrtOK (pVB wp r44).toQI ⟨s2, s3⟩ = true`
      simp only [Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S] at hstep
      split at hstep
      · cases hrule : Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 lpLit7P (wpOfBox cur)
            (mkLpCert cur allNodes) (r44 :: rest44) (mks 44 s0 s1 s2 s3) with
        | none => rw [hrule] at hstep; cases hstep
        | some r45 =>
          unfold Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 at hrule
          have htop : OxI.idxGetG (r44 :: rest44) 44 = some r44 := by
            unfold OxI.idxGetG
            have : (r44 :: rest44).length - 1 - 44 = 0 := by omega
            rw [this]; rfl
          simp only [mks, htop, show (6 : Nat) ≠ 11 by decide, ↓reduceIte] at hrule
          by_cases hok : (OxI.dSqrtOK r44.toJet.v { lo := s0, hi := s1 } &&
              OxI.dSqrtOK (OxI.pVB (wpOfBox cur) r44).toQI { lo := s2, hi := s3 }) = true
          · rw [Bool.and_eq_true] at hok
            have hsqrtVB : OxI.dSqrtOK (OxI.pVB (wpOfBox cur) r44).toQI ⟨s2, s3⟩ = true := hok.2
            -- Also `pEvalRoot` on `pref45` returns `some r44` with `f44` having `Real.sqrt (f44 x) = Real.sqrt (deltaXY x)`
            have heval45 : pEvalRoot (wpOfBox cur) (mkLpCert cur pref45) = some r44 := by
              unfold pEvalRoot
              have hmid2 := pFuseNodesSymK2S_nodes_indep (lit := lpLit7P) (wp := wpOfBox cur)
                (b := cur) (ns1 := allNodes) (ns2 := pref45) pref45 []
              rw [hmid] at hmid2
              show (match Kepler.Nli.Engines.OxCompact.SymK2.pFuseNodesSymK2S lpLit7P (wpOfBox cur)
                (mkLpCert cur pref45) pref45 [] with | some (r :: _) => some r | _ => none) = some r44
              rw [← hmid2]
            have hvoc45 : ∀ nd ∈ pref45, nd.op ≤ 7 ∨ nd.op = 11 := by
              intro nd hnd
              have : nd ∈ lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 := by
                simp only [pref45, List.mem_append] at hnd ⊢
                rcases hnd with h | h
                · exact Or.inl h
                · exact Or.inr (List.mem_of_mem_take h)
              exact vocab_list vocab_lpPrelude (vocab_lpDelta s0 s1 s2 s3 24) nd this
            have hfold45 : ∃ f44 fs45, FoldI evalLpFunI pref45 [] = some (f44 :: fs45) ∧
                (∀ x, Real.sqrt (f44 x) = Real.sqrt (deltaXY x)) := by
              obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
              have hsplit0 : lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 =
                  pref45 ++ (mks 44 s0 s1 s2 s3 :: (lpDeltaBlock s0 s1 s2 s3 24).drop 22) := by
                simp [pref45, lpDeltaBlock, List.append_assoc]
              rw [hsplit0, fold_append] at hfold0
              cases hf45 : FoldI evalLpFunI pref45 [] with
              | none => rw [hf45] at hfold0; cases hfold0
              | some acc45 =>
                rw [hf45] at hfold0
                have hlen45 : acc45.length = 45 := by
                  have hfl : ∀ (ns : List (OxI.NNode 6)) (p o : List ((Fin 6 → ℝ) → ℝ)),
                      FoldI evalLpFunI ns p = some o → o.length = ns.length + p.length := by
                    intro ns; induction ns with
                    | nil => intro p o h; simp only [FoldI, Option.some.injEq] at h; subst h; simp
                    | cons n r ih =>
                      intro p o h; simp only [FoldI] at h
                      cases hs : evalLpFunI p n with
                      | none => rw [hs] at h; cases h
                      | some v => rw [hs] at h; have := ih (v :: p) o h; simp only [List.length_cons] at this ⊢; omega
                  simpa [pref45, lpPreludeNodes, lpDeltaBlock] using hfl pref45 [] acc45 hf45
                cases acc45 with
                | nil => simp at hlen45
                | cons f44 restF =>
                  simp only [Option.bind_some, FoldI] at hfold0
                  have htopF : idxGetG (f44 :: restF) 44 = some f44 := by
                    rw [show (44 : Nat) = restF.length by simp at hlen45; omega]
                    exact get_head_lp f44 [] restF
                  have hstep45 : evalLpFunI (f44 :: restF) (mks 44 s0 s1 s2 s3) =
                      some (fun x => Real.sqrt (f44 x)) := by
                    simp only [evalLpFunI, evalLpFun, mks]; rw [htopF]
                  rw [hstep45] at hfold0
                  have hdrop_eq : ∃ more, acc0 = more ++ ((fun x => Real.sqrt (f44 x)) :: f44 :: restF) := by
                    have hfl : ∀ (ns : List (OxI.NNode 6)) (p o : List ((Fin 6 → ℝ) → ℝ)),
                        FoldI evalLpFunI ns p = some o → ∃ m, o = m ++ p := by
                      intro ns; induction ns with
                      | nil => intro p o h; simp only [FoldI, Option.some.injEq] at h; subst h; exact ⟨[], rfl⟩
                      | cons n r ih =>
                        intro p o h; simp only [FoldI] at h
                        cases hs : evalLpFunI p n with
                        | none => rw [hs] at h; cases h
                        | some v => rw [hs] at h; obtain ⟨m, hm⟩ := ih (v :: p) o h; exact ⟨m ++ [v], by simpa [List.append_assoc] using hm⟩
                    exact hfl _ _ _ hfold0
                  obtain ⟨more, hmore⟩ := hdrop_eq
                  have hg45 : idxGetG acc0 45 = some (fun x => Real.sqrt (f44 x)) := by
                    rw [hmore, idxGetG_append more ((fun x => Real.sqrt (f44 x)) :: f44 :: restF) 45 (by simp only [List.length_cons] at hlen45 ⊢; omega)]
                    rw [show (45 : Nat) = (f44 :: restF).length by simp only [List.length_cons] at hlen45 ⊢; omega]
                    exact get_head_lp _ [] (f44 :: restF)
                  have hsq := hinv0.hsqrtD
                  rw [hg45, Option.some.injEq] at hsq
                  exact ⟨f44, restF, rfl, fun x => congrFun hsq x⟩
            obtain ⟨f44, fs45, hf45, hsqrt_eq⟩ := hfold45
            obtain ⟨hE44⟩ := pEvalRoot_sound hv hvoc45 hf45 heval45
            intro x hx
            have hVB := Kepler.Nli.Engines.OxCompact.PJet96.pVB_mem
              (boxRadR_nonneg hv) (boxRadR_le_wp cur) hE44 (inBox_iff_tBox_mem.mpr hx)
            have hf44_pos : 0 < f44 x :=
              (Kepler.Nli.Engines.OxCompact.PJet96.sqrt_sound hsqrtVB
                ((Kepler.Nli.Engines.OxCompact.PJet96.pqiMem_iff_qiMem_toQI _ _).mp hVB)).1
            have hsq_pos : 0 < Real.sqrt (deltaXY x) := by
              rw [← hsqrt_eq x]; exact Real.sqrt_pos.mpr hf44_pos
            by_contra hle
            push_neg at hle
            rw [Real.sqrt_eq_zero_of_nonpos hle] at hsq_pos
            linarith
          · simp only [show (6 : Nat) ≠ 4 by decide, show (6 : Nat) ≠ 5 by decide, ↓reduceIte, hok] at hrule
            cases hrule
      · cases hstep

/-! ## 3. Pointwise Weak Fold of `mkEulerTaumNodes` & `mkDirtyDerivNodes 0 false` -/

theorem fold_mkEulerTaumNodes_pt
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ,
        (∀ i : Fin 6, 0 < x i) →
        0 < deltaXY x →
        0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) →
        0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) →
        0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) →
        0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
        (sig % 4 = 1 → cycDihTan 0 x < 1) →
        (sig % 4 ≠ 0 → sig % 4 ≠ 1 → -1 < cycDihTan 0 x) →
        ((sig / 4) % 4 = 1 → cycDihTan 1 x < 1) →
        ((sig / 4) % 4 ≠ 0 → (sig / 4) % 4 ≠ 1 → -1 < cycDihTan 1 x) →
        ((sig / 16) % 4 = 1 → cycDihTan 2 x < 1) →
        ((sig / 16) % 4 ≠ 0 → (sig / 16) % 4 ≠ 1 → -1 < cycDihTan 2 x) →
        ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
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
    have s0 : evalLpFunI acc0 (mk2 4 1 2) = some n51 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hy1, hy2, h_n51]
    have s1 : evalLpFunI ([n51] ++ acc0) (mk2 4 0 51) = some n52 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, show (51 : Nat) = 51 + [].length from rfl, hd0 n51 [], h_n52]
    have s2 : evalLpFunI ([n52, n51] ++ acc0) (mk2 4 52 14) = some n53 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (52 : Nat) = 51 + [n51].length from rfl, hd0 n52 _, go0 _ 14 (by omega), hinv0.hc2, h_n53]
    have s3 : evalLpFunI ([n53, n52, n51] ++ acc0) (mk2 4 0 25) = some n54 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 25 (by omega), hinv0.ha1, h_n54]
    have s4 : evalLpFunI ([n54, n53, n52, n51] ++ acc0) (mk2 4 1 29) = some n55 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 1 (by omega), hy1, go0 _ 29 (by omega), hinv0.ha2, h_n55]
    have s5 : evalLpFunI ([n55, n54, n53, n52, n51] ++ acc0) (mk2 2 54 55) = some n56 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (54 : Nat) = 51 + [n53, n52, n51].length from rfl, st0 n54 [n55] _, show (55 : Nat) = 51 + [n54, n53, n52, n51].length from rfl, hd0 n55 _, h_n56]
    have s6 : evalLpFunI ([n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 2 33) = some n57 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 2 (by omega), hy2, go0 _ 33 (by omega), hinv0.ha3, h_n57]
    have s7 : evalLpFunI ([n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 56 57) = some n58 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (56 : Nat) = 51 + [n55, n54, n53, n52, n51].length from rfl, st0 n56 [n57] _, show (57 : Nat) = 51 + [n56, n55, n54, n53, n52, n51].length from rfl, hd0 n57 _, h_n58]
    have s8 : evalLpFunI ([n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 53 58) = some n59 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (53 : Nat) = 51 + [n52, n51].length from rfl, st0 n53 [n58, n57, n56, n55, n54] _, show (58 : Nat) = 51 + [n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n58 _, h_n59]
    have s9 : evalLpFunI ([n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 5 59 0) = some n60 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (59 : Nat) = 51 + [n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n59 _, h_n60]
    have s10 : evalLpFunI ([n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 45 60) = some n61 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [go0 _ 45 (by omega), hinv0.hsqrtD, show (60 : Nat) = 51 + [n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n60 _, h_n61]
    have s11 : evalLpFunI ([n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 11 61 0) = some n62 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (61 : Nat) = 51 + [n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n61 _, h_n62]
    have s12 : evalLpFunI ([n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 62 14) = some n63 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (62 : Nat) = 51 + [n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n62 _, go0 _ 14 (by omega), hinv0.hc2, h_n63]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 rfl))))))))))))
  set accS := mSol ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append mSol
  have hlenS : accS.length = 64 := by simp [accS, mSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = acc0.length + [n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from by rw [hlen0]; rfl]
    exact get_head_lp n63 _ acc0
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
    rw [show b0 + (lpDihBlock 0 t0 b0).length - 1 = accS.length + md0.length from by rw [hlenS]; simp only [List.length_cons] at hld0; omega]
    exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accD2 (b1 + (lpDihBlock 1 t1 b1).length - 1) = some fd1 := by
    rw [show accD2 = (fd2 :: md2) ++ accD1 from rfl,
        idxGetG_append _ accD1 _ (by rw [hlenD1]; simp only [List.length_cons] at hld1; omega)]
    rw [show b1 + (lpDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length from by rw [hlenD0]; simp only [List.length_cons] at hld1; omega]
    exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accD2 (b2 + (lpDihBlock 2 t2 b2).length - 1) = some fd2 := by
    rw [show b2 + (lpDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length from by rw [hlenD1]; simp only [List.length_cons] at hld2; omega]
    exact get_head_lp fd2 md2 accD1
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
    have h64b : 64 ≤ b := by simp [b, b2, b1, b0]; omega
    have hd0_lt : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by simp only [List.length_cons] at hld0; simp [b, b2, b1, b0]; omega
    have hd1_lt : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by simp only [List.length_cons] at hld1; simp [b, b2, b1, b0]; omega
    have hd2_lt : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by simp only [List.length_cons] at hld2; omega
    have hyD0 : idxGetG accD2 0 = some (fun x => x 0) := hinvD2.hy 0
    have hyD1 : idxGetG accD2 1 = some (fun x => x 1) := hinvD2.hy 1
    have hyD2 : idxGetG accD2 2 = some (fun x => x 2) := hinvD2.hy 2
    have r0 : evalLpFunI accD2 (mk2 3 0 14) = some u0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hyD0, hinvD2.hc2]
    have r1 : evalLpFunI ([u0] ++ accD2) (mk2 4 b 22) = some u1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b = b + [].length from rfl, hdD u0 [], goD _ 22 (by omega), hinvD2.hRhoSlope]
    have r2 : evalLpFunI ([u1, u0] ++ accD2) (mkc aDih) = some u2 := rfl
    have r3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 2 (b+1) (b+2)) = some u3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+1 = b + [u0].length from rfl, stD u1 [u2] _, show b+2 = b + [u1, u0].length from rfl, hdD u2 _]
    have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 1 14) = some u4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 1 (by omega), hyD1, goD _ 14 (by omega), hinvD2.hc2]
    have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+4 = b + [u3, u2, u1, u0].length from rfl, hdD u4 _, goD _ 22 (by omega), hinvD2.hRhoSlope]
    have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 2 (by omega), hyD2, goD _ 14 (by omega), hinvD2.hc2]
    have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+6) 22) = some u7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+6 = b + [u5, u4, u3, u2, u1, u0].length from rfl, hdD u6 _, goD _ 22 (by omega), hinvD2.hRhoSlope]
    have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3)) = some u8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd0_lt, hget_d0, show b+3 = b + [u2, u1, u0].length from rfl, stD u3 [u7, u6, u5, u4] _]
    have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5)) = some u9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd1_lt, hget_d1, show b+5 = b + [u4, u3, u2, u1, u0].length from rfl, stD u5 [u8, u7, u6] _]
    have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+8) (b+9)) = some u10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+8 = b + [u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u8 [u9] _, show b+9 = b + [u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u9 _]
    have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7)) = some u11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ _ hd2_lt, hget_d2, show b+7 = b + [u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u7 [u10, u9, u8] _]
    have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+10) (b+11)) = some u12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+10 = b + [u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u10 [u11] _, show b+11 = b + [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u11 _]
    have r13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 63 (b+12)) = some u13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [goD _ 63 (by omega), hget_63, show b+12 = b + [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u12 _]
    have r14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+13) 20) = some u14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+13 = b + [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u13 _, goD _ 20 (by omega), hinvD2.hSol0]
    have r15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mkc c0) = some u15 := rfl
    have r16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+14) (b+15)) = some u16 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b+14 = b + [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u14 [u15] _, show b+15 = b + [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u15 _]
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
      (fold_cons_eq r15 (fold_cons_eq r16 rfl))))))))))))))))
  set accT := mTail ++ accD2
  have hinvT : LpPreludeInv accT := (hinvD2.append mTail).toLpPreludeInv
  have hlenT : accT.length = b + 17 := by simp [accT, mTail, hlenD2]
  have htopT : idxGetG accT (accT.length - 1) = some u16 := by
    simp only [accT, mTail, List.cons_append, List.length_cons, Nat.add_sub_cancel]
    exact idxGetG_cons_top u16 _
  obtain ⟨fOut, mOut, hfAff, _, hfOut_eq⟩ := fold_appendAffineTerms cy 0 accT u16 hinvT htopT
  rw [hlenT, show b + 17 - 1 = b + 16 from by omega] at hfAff
  refine ⟨fOut, mOut, ?_, fun x hc hd hu1 hu2 hu3 hea hlo0 hhi0 hlo1 hhi1 hlo2 hhi2 => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail) hfAff
    unfold mkEulerTaumNodes; dsimp only; simp only [List.append_assoc] at hall ⊢; exact hall
  · rw [hfOut_eq x]
    have hsum0 : (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) =
        ∑ i : Fin 6, x i * (qrToQ (cy i) : ℝ) := Finset.sum_congr rfl fun i _ => by simp
    rw [hsum0]
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hc 0) (hc 1) (hc 2) hu1 hu2 hu3 hea hd
    have hn59 : n59 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      unfold twoEulerAY; simp only [h_n59, h_n58, h_n57, h_n56, h_n55, h_n54, h_n53, h_n52, h_n51]
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [eulerTaumTarget, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0,
      h_n63, h_n62, h_n61, h_n60, hn59, hdxy,
      hfd0_eq x hc hd hlo0 hhi0, hfd1_eq x hc hd hlo1 hhi1, hfd2_eq x hc hd hlo2 hhi2, cycDihY]
    linarith

/-- Pointwise weak fold of `mkDirtyDerivNodes 0 false aDih tag s0 s1 s2 s3` (for `W5b_3508342905` `d1Pin`). -/
theorem fold_mkDirtyDeriv0_pt (aDih : OxI.QR) (tag : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkDirtyDerivNodes 0 false aDih tag s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ,
        (∀ i : Fin 6, 0 < x i) →
        0 < deltaXY x →
        (tag = 1 → cycDihTan 0 x < 1) →
        (tag ≠ 0 → tag ≠ 1 → -1 < cycDihTan 0 x) →
        ff x = dirtyDerivTarget 0 false (qrToQ aDih : ℝ) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨fdih, mdih, hfoldDih, hlenDih, hfdih⟩ := fold_lpDihBlock_pt 0 (by omega) tag acc0 hinv0
  rw [hlen0] at hfoldDih hlenDih
  set accDih := (fdih :: mdih) ++ acc0
  have hinvDih : LpDeltaInv accDih := hinv0.append (fdih :: mdih)
  set b := 51 + (lpDihBlock 0 tag 51).length
  have hlenDihTot : accDih.length = b := by simp only [accDih, List.length_append, hlenDih, hlen0, b]; omega
  have hdih_get : idxGetG accDih (b - 1) = some fdih := by
    have heq : b - 1 = (mdih ++ acc0).length := by simp only [List.length_append, hlen0, b]; simp only [List.length_cons] at hlenDih; omega
    rw [heq]; exact idxGetG_cons_top fdih (mdih ++ acc0)
  set fAtan : (Fin 6 → ℝ) → ℝ := fun x => fdih x * ((25 / 13 : ℝ) * const1)
  have hfoldAtan : FoldI evalLpFunI [mk2 4 (b - 1) 22] accDih = some (fAtan :: accDih) := by
    refine fold_cons_eq ?_ rfl
    simp only [evalLpFunI, evalLpFun, mk2]; rw [hdih_get, hinvDih.hRhoSlope]
  set acc1 := fAtan :: accDih
  have hinv1 : LpDeltaInv acc1 := hinvDih.append [fAtan]
  have hb1 : acc1.length = b + 1 := by simp [acc1, hlenDihTot]
  have hAtan1 : idxGetG acc1 b = some fAtan := by rw [← hlenDihTot]; exact idxGetG_cons_top fAtan accDih
  have hbase51 : 51 ≤ acc1.length := hinv1.hlen51
  -- u126, u135
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock 0 1 5 acc1 hinv1.toLpPreludeInv
  rw [hb1] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  set accU1 := (fu1 :: mu1) ++ acc1
  have hinvU1 : LpDeltaInv accU1 := hinv1.append (fu1 :: mu1)
  have hlenU1 : accU1.length = b + 1 + 6 := by simp [accU1, hlu1, hb1]; omega
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock 0 2 4 accU1 hinvU1.toLpPreludeInv
  rw [hlenU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
  set accU2 := (fu2 :: mu2) ++ accU1
  have hinvU2 : LpDeltaInv accU2 := hinvU1.append (fu2 :: mu2)
  have hlenU2 : accU2.length = b + 1 + 12 := by simp [accU2, hlu2, hlenU1]; omega
  set finv1 : (Fin 6 → ℝ) → ℝ := fun x => (fu1 x)⁻¹
  set finv2 : (Fin 6 → ℝ) → ℝ := fun x => (fu2 x)⁻¹
  have hgu1 : idxGetG accU2 (b + 1 + 5) = some fu1 := by
    rw [show accU2 = (fu2 :: mu2) ++ accU1 from rfl,
        idxGetG_append (fu2 :: mu2) accU1 (b + 1 + 5) (by rw [hlenU1]; omega),
        show b + 1 + 5 = acc1.length + mu1.length from by rw [hb1, hlu1], get_head_lp fu1 mu1 acc1]
  have hgu2 : idxGetG accU2 (b + 1 + 11) = some fu2 := by
    rw [show b + 1 + 11 = accU1.length + mu2.length from by rw [hlenU1, hlu2], get_head_lp fu2 mu2 accU1]
  have hfinv : FoldI evalLpFunI [mk2 5 (b + 1 + 5) 0, mk2 5 (b + 1 + 11) 0] accU2 = some (finv2 :: finv1 :: accU2) := by
    refine fold_cons_eq ?_ (fold_cons_eq ?_ rfl)
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgu1]
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_cons_old _ _ _ (by rw [hlenU2]; omega), hgu2]
  set accInv := finv2 :: finv1 :: accU2
  have hinvInv : LpDeltaInv accInv := hinvU2.append [finv2, finv1]
  have hlenInv : accInv.length = b + 1 + 12 + 2 := by simp [accInv, hlenU2]
  have hpermS1 : ∀ x : Fin 6 → ℝ, x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 = sumX x := fun _ => by unfold sumX; ring
  have hpermS2 : ∀ x : Fin 6 → ℝ, x 1 * x 1 + x 2 * x 2 + x 0 * x 0 + x 4 * x 4 + x 5 * x 5 + x 3 * x 3 = sumX x := fun _ => by unfold sumX; ring
  have hpermS3 : ∀ x : Fin 6 → ℝ, x 2 * x 2 + x 0 * x 0 + x 1 * x 1 + x 5 * x 5 + x 3 * x 3 + x 4 * x 4 = sumX x := fun _ => by unfold sumX; ring
  obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block 0 1 2 3 4 5 49 accInv hinvInv.toLpPreludeInv hinvInv.hS (by have := hinvInv.hlen51; omega) hpermS1
  rw [hlenInv] at hfd41
  set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  set accD41 := (fd41 :: md41) ++ accInv
  have hinvD41 : LpDeltaInv accD41 := hinvInv.append (fd41 :: md41)
  have hlenD41 : accD41.length = b + 1 + 12 + 2 + 9 := by simp [accD41, hld41, hlenInv]; omega
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block 1 2 0 4 5 3 49 accD41 hinvD41.toLpPreludeInv hinvD41.hS (by have := hinvD41.hlen51; omega) hpermS2
  rw [hlenD41] at hfd42
  set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
  set accD42 := (fd42 :: md42) ++ accD41
  have hinvD42 : LpDeltaInv accD42 := hinvD41.append (fd42 :: md42)
  have hlenD42 : accD42.length = b + 1 + 12 + 2 + 18 := by simp [accD42, hld42, hlenD41]; omega
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block 2 0 1 5 3 4 49 accD42 hinvD42.toLpPreludeInv hinvD42.hS (by have := hinvD42.hlen51; omega) hpermS3
  rw [hlenD42] at hfd43
  set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)
  set accD43 := (fd43 :: md43) ++ accD42
  have hinvD43 : LpDeltaInv accD43 := hinvD42.append (fd43 :: md43)
  set b4 := b + 1 + 12 + 2 + 27
  have hb4_eq : accD43.length = b4 := by simp [accD43, hld43, hlenD42, b4]; omega
  have hget_inv1 : idxGetG accD43 (b + 1 + 12) = some finv1 := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by simp [accD43, accD42, accD41, List.append_assoc]
    rw [hm, idxGetG_append _ accInv _ (by rw [hlenInv]; omega), show b + 1 + 12 = accU2.length + [].length from by rw [hlenU2]; rfl]
    exact get_in_m_lp [finv2] [] accU2 finv1
  have hget_inv2 : idxGetG accD43 (b + 1 + 12 + 1) = some finv2 := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by simp [accD43, accD42, accD41, List.append_assoc]
    rw [hm, idxGetG_append _ accInv _ (by rw [hlenInv]; omega), show b + 1 + 12 + 1 = accU2.length + [finv1].length from by rw [hlenU2]; rfl]
    exact get_head_lp finv2 [finv1] accU2
  have hget_d41 : idxGetG accD43 (b + 1 + 12 + 2 + 8) = some fd41 := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42)) ++ accD41 := by simp [accD43, accD42, List.append_assoc]
    rw [hm, idxGetG_append _ accD41 _ (by rw [hlenD41]; omega), show b + 1 + 12 + 2 + 8 = accInv.length + md41.length from by rw [hlenInv, hld41]]
    exact get_head_lp fd41 md41 accInv
  have hget_d42 : idxGetG accD43 (b + 1 + 12 + 2 + 17) = some fd42 := by
    rw [show accD43 = (fd43 :: md43) ++ accD42 from rfl, idxGetG_append _ accD42 _ (by rw [hlenD42]; omega),
        show b + 1 + 12 + 2 + 17 = accD41.length + md42.length from by rw [hlenD41, hld42]]
    exact get_head_lp fd42 md42 accD41
  have hget_d43 : idxGetG accD43 (b + 1 + 12 + 2 + 26) = some fd43 := by
    rw [show b + 1 + 12 + 2 + 26 = accD42.length + md43.length from by rw [hlenD42, hld43]]
    exact get_head_lp fd43 md43 accD42
  have hgo : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b4 →
      idxGetG (m ++ accD43) idx = idxGetG accD43 idx := fun m idx hi => idxGetG_append m accD43 idx (by rw [hb4_eq]; exact hi)
  have hgx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ accD43) (6 + j.val) = some (fun x => x j * x j) := fun m j => by
    rw [hgo m (6 + j.val) (by have := hinvD43.hlen51; omega)]; exact hinvD43.hx j
  have hgy : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ accD43) j.val = some (fun x => x j) := fun m j => by
    rw [hgo m j.val (by have := hinvD43.hlen51; omega)]; exact hinvD43.hy j
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x 4 * x 4
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5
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
  obtain ⟨g14, h_g14⟩ := opaque_fn (fun x => (x 1)⁻¹)
  obtain ⟨g15, h_g15⟩ := opaque_fn (fun x => x 0 * g14 x)
  obtain ⟨g16, h_g16⟩ := opaque_fn (fun x => X2 x - X3 x)
  obtain ⟨g17, h_g17⟩ := opaque_fn (fun x => g16 x + X4 x)
  obtain ⟨g18, h_g18⟩ := opaque_fn (fun x => 0 - g17 x)
  obtain ⟨g19, h_g19⟩ := opaque_fn (fun x => fd42 x * g7 x)
  obtain ⟨g20, h_g20⟩ := opaque_fn (fun x => g18 x + g19 x)
  obtain ⟨g21, h_g21⟩ := opaque_fn (fun x => g15 x * g20 x)
  obtain ⟨g22, h_g22⟩ := opaque_fn (fun x => (x 2)⁻¹)
  obtain ⟨g23, h_g23⟩ := opaque_fn (fun x => x 0 * g22 x)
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
      [mk2 4 6 15, mk2 4 9 15, mk2 3 49 b4, mk2 3 (b4+2) (b4+1),
       mk2 3 12 (b4+3), mk2 2 7 11, mk2 3 (b4+5) 6,
       mk2 4 (b4+6) (b + 1 + 12), mk2 2 8 10, mk2 3 (b4+8) 6,
       mk2 4 (b4+9) (b + 1 + 12 + 1), mk2 2 (b4+7) (b4+10), mk2 4 (b + 1 + 12 + 2 + 8) (b4+11),
       mk2 2 (b4+4) (b4+12), mk2 5 1 0, mk2 4 0 (b4+14), mk2 3 7 8,
       mk2 2 (b4+16) 9, mk2 3 12 (b4+17), mk2 4 (b + 1 + 12 + 2 + 17) (b4+7),
       mk2 2 (b4+18) (b4+19), mk2 4 (b4+15) (b4+20), mk2 5 2 0, mk2 4 0 (b4+22),
       mk2 3 8 7, mk2 2 (b4+24) 9, mk2 3 12 (b4+25),
       mk2 4 (b + 1 + 12 + 2 + 26) (b4+10), mk2 2 (b4+26) (b4+27), mk2 4 (b4+23) (b4+28)] accD43 =
      some (mG ++ accD43) := by
    have step : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ accD43) (b4 + q.length) = some f := fun f p q _ hm => by rw [← hb4_eq]; exact get_in_m_lp p q accD43 f hm
    have hd : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ accD43) (b4 + q.length) = some f := fun f q _ hm => by rw [← hb4_eq]; exact get_head_lp f q accD43 hm
    have hgx0 : ∀ m, idxGetG (m ++ accD43) 6 = some X1 := fun m => hgx m 0
    have hgx1 : ∀ m, idxGetG (m ++ accD43) 7 = some X2 := fun m => hgx m 1
    have hgx2 : ∀ m, idxGetG (m ++ accD43) 8 = some X3 := fun m => hgx m 2
    have hgx3 : ∀ m, idxGetG (m ++ accD43) 9 = some X4 := fun m => hgx m 3
    have hgx4 : ∀ m, idxGetG (m ++ accD43) 10 = some X5 := fun m => hgx m 4
    have hgx5 : ∀ m, idxGetG (m ++ accD43) 11 = some X6 := fun m => hgx m 5
    have hgy0 : ∀ m, idxGetG (m ++ accD43) 0 = some (fun x => x 0) := fun m => hgy m 0
    have hgy1 : ∀ m, idxGetG (m ++ accD43) 1 = some (fun x => x 1) := fun m => hgy m 1
    have hgy2 : ∀ m, idxGetG (m ++ accD43) 2 = some (fun x => x 2) := fun m => hgy m 2
    have c0 : evalLpFunI accD43 (mk2 4 6 15) = some g0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show idxGetG accD43 6 = some X1 from hinvD43.hx 0, hinvD43.hc3, h_g0]
    have c1 : evalLpFunI ([g0] ++ accD43) (mk2 4 9 15) = some g1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx3 _, hgo _ 15 (by omega), hinvD43.hc3, h_g1]
    have c2 : evalLpFunI ([g1, g0] ++ accD43) (mk2 3 49 b4) = some g2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 49 (by omega), hinvD43.hS, show b4 = b4 + [].length from rfl, step g0 [g1] [], h_g2]
    have c3 : evalLpFunI ([g2, g1, g0] ++ accD43) (mk2 3 (b4+2) (b4+1)) = some g3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+2 = b4 + [g1, g0].length from rfl, hd g2 _, show b4+1 = b4 + [g0].length from rfl, step g1 [g2] [g0], h_g3]
    have c4 : evalLpFunI ([g3, g2, g1, g0] ++ accD43) (mk2 3 12 (b4+3)) = some g4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show b4+3 = b4 + [g2, g1, g0].length from rfl, hd g3 _, h_g4]
    have c5 : evalLpFunI ([g4, g3, g2, g1, g0] ++ accD43) (mk2 2 7 11) = some g5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx1 _, hgx5 _, h_g5]
    have c6 : evalLpFunI ([g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (b4+5) 6) = some g6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+5 = b4 + [g4, g3, g2, g1, g0].length from rfl, hd g5 _, hgx0 _, h_g6]
    have c7 : evalLpFunI ([g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+6) (b + 1 + 12)) = some g7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+6 = b4 + [g5, g4, g3, g2, g1, g0].length from rfl, hd g6 _, hgo _ _ (by omega), hget_inv1, h_g7]
    have c8 : evalLpFunI ([g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 8 10) = some g8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx2 _, hgx4 _, h_g8]
    have c9 : evalLpFunI ([g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 (b4+8) 6) = some g9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+8 = b4 + [g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g8 _, hgx0 _, h_g9]
    have c10 : evalLpFunI ([g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+9) (b + 1 + 12 + 1)) = some g10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+9 = b4 + [g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g9 _, hgo _ _ (by omega), hget_inv2, h_g10]
    have c11 : evalLpFunI ([g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+7) (b4+10)) = some g11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+7 = b4 + [g6, g5, g4, g3, g2, g1, g0].length from rfl, step g7 [g10, g9, g8] _, show b4+10 = b4 + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g10 _, h_g11]
    have c12 : evalLpFunI ([g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b + 1 + 12 + 2 + 8) (b4+11)) = some g12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ _ (by omega), hget_d41, show b4+11 = b4 + [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g11 _, h_g12]
    have c13 : evalLpFunI ([g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+4) (b4+12)) = some g13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+4 = b4 + [g3, g2, g1, g0].length from rfl, step g4 [g12, g11, g10, g9, g8, g7, g6, g5] _, show b4+12 = b4 + [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g12 _, h_g13]
    have c14 : evalLpFunI ([g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 5 1 0) = some g14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy1 _, h_g14]
    have c15 : evalLpFunI ([g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 0 (b4+14)) = some g15 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy0 _, show b4+14 = b4 + [g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g14 _, h_g15]
    have c16 : evalLpFunI ([g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 7 8) = some g16 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx1 _, hgx2 _, h_g16]
    have c17 : evalLpFunI ([g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+16) 9) = some g17 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+16 = b4 + [g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g16 _, hgx3 _, h_g17]
    have c18 : evalLpFunI ([g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 12 (b4+17)) = some g18 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show b4+17 = b4 + [g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g17 _, h_g18]
    have c19 : evalLpFunI ([g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b + 1 + 12 + 2 + 17) (b4+7)) = some g19 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ _ (by omega), hget_d42, show b4+7 = b4 + [g6, g5, g4, g3, g2, g1, g0].length from rfl, step g7 [g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8] _, h_g19]
    have c20 : evalLpFunI ([g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+18) (b4+19)) = some g20 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+18 = b4 + [g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g18 [g19] _, show b4+19 = b4 + [g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g19 _, h_g20]
    have c21 : evalLpFunI ([g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+15) (b4+20)) = some g21 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+15 = b4 + [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g15 [g20, g19, g18, g17, g16] _, show b4+20 = b4 + [g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g20 _, h_g21]
    have c22 : evalLpFunI ([g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 5 2 0) = some g22 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy2 _, h_g22]
    have c23 : evalLpFunI ([g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 0 (b4+22)) = some g23 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy0 _, show b4+22 = b4 + [g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g22 _, h_g23]
    have c24 : evalLpFunI ([g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 8 7) = some g24 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx2 _, hgx1 _, h_g24]
    have c25 : evalLpFunI ([g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+24) 9) = some g25 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+24 = b4 + [g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g24 _, hgx3 _, h_g25]
    have c26 : evalLpFunI ([g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 12 (b4+25)) = some g26 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show b4+25 = b4 + [g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g25 _, h_g26]
    have c27 : evalLpFunI ([g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b + 1 + 12 + 2 + 26) (b4+10)) = some g27 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ _ (by omega), hget_d43, show b4+10 = b4 + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g10 [g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11] _, h_g27]
    have c28 : evalLpFunI ([g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 (b4+26) (b4+27)) = some g28 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+26 = b4 + [g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g26 [g27] _, show b4+27 = b4 + [g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g27 _, h_g28]
    have c29 : evalLpFunI ([g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 (b4+23) (b4+28)) = some g29 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b4+23 = b4 + [g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g23 [g28, g27, g26, g25, g24] _, show b4+28 = b4 + [g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g28 _, h_g29]
    exact fold_cons_eq c0 (fold_cons_eq c1 (fold_cons_eq c2 (fold_cons_eq c3 (fold_cons_eq c4
      (fold_cons_eq c5 (fold_cons_eq c6 (fold_cons_eq c7 (fold_cons_eq c8 (fold_cons_eq c9
      (fold_cons_eq c10 (fold_cons_eq c11 (fold_cons_eq c12 (fold_cons_eq c13 (fold_cons_eq c14
      (fold_cons_eq c15 (fold_cons_eq c16 (fold_cons_eq c17 (fold_cons_eq c18 (fold_cons_eq c19
      (fold_cons_eq c20 (fold_cons_eq c21 (fold_cons_eq c22 (fold_cons_eq c23 (fold_cons_eq c24
      (fold_cons_eq c25 (fold_cons_eq c26 (fold_cons_eq c27 (fold_cons_eq c28 (fold_cons_eq c29 rfl)))))))))))))))))))))))))))))
  set accG := mG ++ accD43
  have hinvG : LpDeltaInv accG := hinvD43.append mG
  have hlenG : accG.length = b4 + 30 := by simp [accG, mG, hb4_eq]
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock 0 accG hinvG.toLpPreludeInv
  rw [hlenG] at hfr1
  set accR1 := ((fun x => rho (x 0)) :: mr1) ++ accG
  have hinvR1 : LpDeltaInv accR1 := hinvG.append ((fun x => rho (x 0)) :: mr1)
  have hlenR1 : accR1.length = b4 + 30 + 3 := by simp [accR1, hlr1, hlenG]; omega
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock 1 accR1 hinvR1.toLpPreludeInv
  rw [hlenR1] at hfr2
  set accR2 := ((fun x => rho (x 1)) :: mr2) ++ accR1
  have hinvR2 : LpDeltaInv accR2 := hinvR1.append ((fun x => rho (x 1)) :: mr2)
  have hlenR2 : accR2.length = b4 + 30 + 6 := by simp [accR2, hlr2, hlenR1]; omega
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock 2 accR2 hinvR2.toLpPreludeInv
  rw [hlenR2] at hfr3
  set accR3 := ((fun x => rho (x 2)) :: mr3) ++ accR2
  have hinvR3 : LpDeltaInv accR3 := hinvR2.append ((fun x => rho (x 2)) :: mr3)
  set b5 := b4 + 30; set b6 := b5 + 9; set b7 := b6 + 2
  have hlenR3 : accR3.length = b6 := by simp [accR3, hlr3, hlenR2, b6, b5]; omega
  have hget_r1 : idxGetG accR3 (b5 + 2) = some (fun x => rho (x 0)) := by
    have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2)) ++ accR1 := by simp [accR3, accR2, List.append_assoc]
    rw [hm, idxGetG_append _ accR1 _ (by rw [hlenR1]; omega), show b5 + 2 = accG.length + mr1.length from by rw [hlenG, hlr1]]
    exact get_head_lp _ mr1 accG
  have hget_r2 : idxGetG accR3 (b5 + 5) = some (fun x => rho (x 1)) := by
    rw [show accR3 = ((fun x => rho (x 2)) :: mr3) ++ accR2 from rfl, idxGetG_append _ accR2 _ (by rw [hlenR2]; omega),
        show b5 + 5 = accR1.length + mr2.length from by rw [hlenR1, hlr2]]
    exact get_head_lp _ mr2 accR1
  have hget_r3 : idxGetG accR3 (b5 + 8) = some (fun x => rho (x 2)) := by
    rw [show b5 + 8 = accR2.length + mr3.length from by rw [hlenR2, hlr3]]
    exact get_head_lp _ mr3 accR2
  have hR3_to_G : ∀ idx < b5, idxGetG accR3 idx = idxGetG accG idx := fun idx hi => by
    have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++ ((fun x => rho (x 0)) :: mr1)) ++ accG := by
      simp [accR3, accR2, accR1, List.append_assoc]
    rw [hm, idxGetG_append _ accG idx (by rw [hlenG]; exact hi)]
  have hget_g13 : idxGetG accR3 (b4 + 13) = some g13 := by
    rw [hR3_to_G _ (by omega), show b4 + 13 = accD43.length + [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hb4_eq]; rfl]
    exact get_in_m_lp [g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14] _ accD43 g13
  have hget_g21 : idxGetG accR3 (b4 + 21) = some g21 := by
    rw [hR3_to_G _ (by omega), show b4 + 21 = accD43.length + [g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hb4_eq]; rfl]
    exact get_in_m_lp [g29, g28, g27, g26, g25, g24, g23, g22] _ accD43 g21
  have hget_g29 : idxGetG accR3 (b4 + 29) = some g29 := by
    rw [hR3_to_G _ (by omega), show b4 + 29 = accD43.length + [g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hb4_eq]; rfl]
    exact get_head_lp g29 _ accD43
  have hget_atan : idxGetG accR3 b = some fAtan := by
    have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++
        ((fun x => rho (x 0)) :: mr1) ++ mG ++ (fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41) ++
        [finv2, finv1] ++ (fu2 :: mu2) ++ (fu1 :: mu1)) ++ acc1 := by
      simp [accR3, accR2, accR1, accG, accD43, accD42, accD41, accInv, accU2, accU1, List.append_assoc]
    rw [hm, idxGetG_append _ acc1 b (by rw [hb1]; omega), hAtan1]
  set faC : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
  set fRho0 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 0) + faC x
  have hba0 : evalLpFunI accR3 (mkc aDih) = some faC := rfl
  have hba1 : evalLpFunI (faC :: accR3) (mk2 2 (b5 + 2) b6) = some fRho0 := by
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r1, ← hlenR3, idxGetG_cons_top faC accR3]
  set accA := fRho0 :: faC :: accR3
  have hinvA : LpDeltaInv accA := hinvR3.append [fRho0, faC]
  have hlenA : accA.length = b7 := by simp [accA, hlenR3, b7, b6, b5]
  obtain ⟨t0, h_t0⟩ := opaque_fn (fun x => fRho0 x * g13 x)
  obtain ⟨t1, h_t1⟩ := opaque_fn (fun x => rho (x 1) * g21 x)
  obtain ⟨t2, h_t2⟩ := opaque_fn (fun x => t0 x + t1 x)
  obtain ⟨t3, h_t3⟩ := opaque_fn (fun x => rho (x 2) * g29 x)
  obtain ⟨t4, h_t4⟩ := opaque_fn (fun x => t2 x + t3 x)
  obtain ⟨t5, h_t5⟩ := opaque_fn (fun x => (Real.sqrt (deltaXY x))⁻¹)
  obtain ⟨t6, h_t6⟩ := opaque_fn (fun x => t4 x * t5 x)
  obtain ⟨t7, h_t7⟩ := opaque_fn (fun x => fAtan x + t6 x)
  have hfFin : FoldI evalLpFunI
      [mk2 4 (b6 + 1) (b4 + 13), mk2 4 (b5 + 5) (b4 + 21), mk2 2 b7 (b7+1),
       mk2 4 (b5 + 8) (b4 + 29), mk2 2 (b7+2) (b7+3), mk2 5 45 0, mk2 4 (b7+4) (b7+5),
       mk2 2 b (b7+6)] accA = some ([t7, t6, t5, t4, t3, t2, t1, t0] ++ accA) := by
    have ha_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b7 →
        idxGetG (m ++ accA) idx = idxGetG accA idx := fun m idx hi => idxGetG_append m accA idx (by rw [hlenA]; exact hi)
    have ha_r3 : ∀ (idx : Nat), idx < b6 → idxGetG accA idx = idxGetG accR3 idx := fun idx hi => by
      rw [show accA = [fRho0, faC] ++ accR3 from rfl, idxGetG_append _ _ _ (by rw [hlenR3]; exact hi)]
    have hdA : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) →
        idxGetG (m ++ accA) (b7 + q.length) = some f := fun f q _ hm => by rw [← hlenA]; exact get_head_lp f q accA hm
    have stA : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) →
        idxGetG (m ++ accA) (b7 + q.length) = some f := fun f p q _ hm => by rw [← hlenA]; exact get_in_m_lp p q accA f hm
    have hge1 : idxGetG accA (b6 + 1) = some fRho0 := by
      rw [show b6 + 1 = accR3.length + [faC].length from by rw [hlenR3]; simp [b6, b5]]
      exact get_head_lp fRho0 [faC] accR3
    have q0 : evalLpFunI accA (mk2 4 (b6 + 1) (b4 + 13)) = some t0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hge1, ha_r3 _ (by omega), hget_g13, h_t0]
    have q1 : evalLpFunI ([t0] ++ accA) (mk2 4 (b5 + 5) (b4 + 21)) = some t1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [ha_old _ _ (by omega), ha_r3 _ (by omega), hget_r2, ha_old _ _ (by omega), ha_r3 _ (by omega), hget_g21, h_t1]
    have q2 : evalLpFunI ([t1, t0] ++ accA) (mk2 2 b7 (b7+1)) = some t2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b7+1 = b7 + [t0].length from rfl, hdA t1 [t0], show b7 = b7 + [].length from rfl, stA t0 [t1] [], h_t2]
    have q3 : evalLpFunI ([t2, t1, t0] ++ accA) (mk2 4 (b5 + 8) (b4 + 29)) = some t3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [ha_old _ _ (by omega), ha_r3 _ (by omega), hget_r3, ha_old _ _ (by omega), ha_r3 _ (by omega), hget_g29, h_t3]
    have q4 : evalLpFunI ([t3, t2, t1, t0] ++ accA) (mk2 2 (b7+2) (b7+3)) = some t4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b7+2 = b7 + [t1, t0].length from rfl, stA t2 [t3] [t1, t0], show b7+3 = b7 + [t2, t1, t0].length from rfl, hdA t3 _, h_t4]
    have q5 : evalLpFunI ([t4, t3, t2, t1, t0] ++ accA) (mk2 5 45 0) = some t5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [ha_old _ 45 (by omega), hinvA.hsqrtD, h_t5]
    have q6 : evalLpFunI ([t5, t4, t3, t2, t1, t0] ++ accA) (mk2 4 (b7+4) (b7+5)) = some t6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show b7+4 = b7 + [t3, t2, t1, t0].length from rfl, stA t4 [t5] _, show b7+5 = b7 + [t4, t3, t2, t1, t0].length from rfl, hdA t5 _, h_t6]
    have q7 : evalLpFunI ([t6, t5, t4, t3, t2, t1, t0] ++ accA) (mk2 2 b (b7+6)) = some t7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [ha_old _ b (by omega), ha_r3 b (by omega), hget_atan, show b7+6 = b7 + [t5, t4, t3, t2, t1, t0].length from rfl, hdA t6 _, h_t7]
    exact fold_cons_eq q0 (fold_cons_eq q1 (fold_cons_eq q2 (fold_cons_eq q3
      (fold_cons_eq q4 (fold_cons_eq q5 (fold_cons_eq q6 (fold_cons_eq q7 rfl)))))))
  refine ⟨t7, [t6, t5, t4, t3, t2, t1, t0] ++ accA, ?_, fun x hc hd hlo hhi => ?_⟩
  · have hba : FoldI evalLpFunI [mkc aDih, mk2 2 (b5 + 2) b6] accR3 = some accA :=
      fold_cons_eq hba0 (fold_cons_eq hba1 rfl)
    have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfoldDih) hfoldAtan) hfu1) hfu2) hfinv)
      hfd41) hfd42) hfd43) hfG) hfr1) hfr2) hfr3) hba) hfFin
    unfold mkDirtyDerivNodes; dsimp only [cycPerm]
    simp only [List.append_assoc] at hall ⊢
    exact hall
  · unfold dirtyDerivTarget dirtyDerivSlot; dsimp only [Fin.val_zero]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold dirtyDerivCore deltaY
    have hfd := hfdih x hc hd hlo hhi
    simp only [cycDihY] at hfd
    simp only [h_t7, h_t6, h_t5, h_t4, h_t3, h_t2, h_t1, h_t0, fAtan, fRho0, faC, hfd,
      h_g29, h_g28, h_g27, h_g26, h_g25, h_g24, h_g23, h_g22, h_g21, h_g20, h_g19, h_g18, h_g17, h_g16, h_g15, h_g14,
      h_g13, h_g12, h_g11, h_g10, h_g9, h_g8, h_g7, h_g6, h_g5, h_g4, h_g3, h_g2, h_g1, h_g0,
      finv1, finv2, fu1, fu2, fd41, fd42, fd43, X1, X2, X3, X4, X5, X6]
    unfold deltaXY; rw [← hpermS1 x]; simp only [div_eq_mul_inv]; ring

end Kepler.Nli.Tier1Diet.W64b5b
