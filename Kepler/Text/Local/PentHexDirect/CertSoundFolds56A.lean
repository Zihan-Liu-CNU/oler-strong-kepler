/-
  Kepler.Text.Local.PentHexDirect.CertSoundFolds56A

  Tag-Guarded DAG Fold & Single-DAG `Flat56` Soundness Wrappers for `JEJTVGB_std5_concl`!
  Contents:
  1. `LpDeltaCondQuad5` (`t0 ∈ {0, 2}`, `t1, t2 ∈ {0, 1}`) and `LpDeltaCondSigLe1` (`t0 ∈ {0, 1}`, `t1 = t2 = 0`).
  2. Compositional `FoldI evalLpFunI` soundness for:
     - `mkEulerTaumNodes` (both `tagsOkEar56` and `sig ≤ 1` variants),
     - `mkLagrangeNum1Nodes`,
     - `mkLagrangeTaumNodes` (`tagsOkEar56`),
     - `mkCornerB3DeltaNodes` (zero-`atan`, zero-`sqrt` polynomial `deltaY` DAG).
  3. Single-DAG `checkLpTreeFlat56_single_sound` wrappers for all 6 certificate families.

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertCore56
public import Kepler.Text.Local.PentHexDirect.CertSoundAnalytic56
public import Kepler.Nli.Engines.LpCompact.FlatCoreSound
public import Kepler.Nli.Engines.LpCompact.Bridges
public import Kepler.Nli.Engines.LpCompact.BridgesEulerCos

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6 (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Kepler.OxIslandBridge (tNNode tQR)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. Tag-Guarded Preconditions & `lpDihBlock` Fold -/

/-- Guarded dihedral preconditions matching `tagsOkEar56`:
`k = 0`: `tag ∈ {0, 2}` (`shift_hi`: `-1 < t0`); `k = 1, 2`: `tag ∈ {0, 1}` (`shift_lo`: `t1, t2 < 1`). -/
structure LpDeltaCondQuad5 (root : CBox6) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_hi_0 : ∀ x, (tBox root).mem x →
    -1 < -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹
  shift_lo_1 : ∀ x, (tBox root).mem x →
    -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
      (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1
  shift_lo_2 : ∀ x, (tBox root).mem x →
    -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
      (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1

/-- Guarded dihedral preconditions matching `tags ≤ 1` (`1A_mid`, `5T1_mid`):
`k = 0`: `tag ∈ {0, 1}` (`shift_lo`: `t0 < 1`); `k = 1, 2`: `tag = 0` (plain `arctan`, no shift). -/
structure LpDeltaCondSigLe1 (root : CBox6) : Prop where
  coord_pos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i
  delta_pos : ∀ x, (tBox root).mem x → 0 < deltaXY x
  shift_lo_0 : ∀ x, (tBox root).mem x →
    -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
      (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1

private theorem arctan_shift_lo_5 {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have harg : (t + 1) * (1 - t)⁻¹ = (t + 1) / (1 - t * 1) := by
    rw [div_eq_mul_inv]; congr 1; ring
  rw [harg, ← h]; ring

private theorem dX4_S_eq_5 (x1 x2 x3 x4 x5 x6 : ℝ) :
    (x5 - x3) * (x2 - x6) + x1 * ((x1 + x2 + x3 + x4 + x5 + x6) - x1 * 2 - x4 * 3) =
      deltaX4 x1 x2 x3 x4 x5 x6 := by
  unfold deltaX4; ring

private theorem cycPerm_lt_5 (k : Nat) (hk : k < 3) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    i1 < 6 ∧ i2 < 6 ∧ i3 < 6 ∧ i4 < 6 ∧ i5 < 6 ∧ i6 < 6 := by
  match k with | 0 | 1 | 2 => simp [cycPerm] | _ + 3 => omega

private theorem cycPerm_sumX_5 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    p i1 * p i1 + p i2 * p i2 + p i3 * p i3 + p i4 * p i4 + p i5 * p i5 + p i6 * p i6 = sumX x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, sumX]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try ring
  | _ + 3 => omega

private theorem cycPerm_deltaX_5 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    deltaX (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6) = deltaXY x := by
  match k with
  | 0 | 1 | 2 => dsimp [cycPerm, deltaXY]; simp only [fin6_0, fin6_1, fin6_2, fin6_3, fin6_4, fin6_5]; try (unfold deltaX; ring)
  | _ + 3 => omega

private theorem cycDihY_eq_5 (k : Nat) (hk : k < 3) (x : Fin 6 → ℝ) :
    let (i1, i2, i3, i4, i5, i6) := cycPerm k
    let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0
    dihY (p i1) (p i2) (p i3) (p i4) (p i5) (p i6) = cycDihY k x := by
  match k with | 0 | 1 | 2 => rfl | _ + 3 => omega

/-- Guarded compositional fold of `lpDihBlock`: requires ONLY the shift condition for the actual `tag` used. -/
theorem fold_lpDihBlock_guarded5 {root : CBox6}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdpos : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (k : Nat) (hk : k < 3) (tag : Nat)
    (hlo : (tag == 1) = true → ∀ x, (tBox root).mem x →
      let (i1, i2, i3, i4, i5, i6) := cycPerm k;
      let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
      -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
        (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (hhi : (tag == 0) = false → (tag == 1) = false → ∀ x, (tBox root).mem x →
      let (i1, i2, i3, i4, i5, i6) := cycPerm k;
      let p : Nat → ℝ := fun j => if h : j < 6 then x ⟨j, h⟩ else 0;
      -1 < -(deltaX4 (p i1 * p i1) (p i2 * p i2) (p i3 * p i3) (p i4 * p i4) (p i5 * p i5) (p i6 * p i6)) *
        (p i1 * (Real.sqrt (deltaXY x) * 2))⁻¹)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpDeltaInv acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lpDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lpDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = cycDihY k x) := by
  have hlt := cycPerm_lt_5 k hk
  unfold lpDihBlock
  generalize hperm : cycPerm k = tup at hlt hlo hhi ⊢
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
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hx ⟨i5, h5⟩, hinv.hx ⟨i3, h3⟩]; try rfl
    have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 (6 + i2) (6 + i6)) = some n1 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x [n0] i2 h2, get_x [n0] i6 h6]; try rfl
    have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 [n0] acc,
          show base = acc.length + [].length from by simp [base], get_in_m_lp [n1] [] acc n0]; try rfl
    have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (6 + i4) 15) = some n3 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x _ i4 h4, get_old _ 15 (by omega), hinv.hc3]; try rfl
    have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) 14) = some n4 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_x _ i1 h1, get_old _ 14 (by omega), hinv.hc2]; try rfl
    have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 3 49 (base + 4)) = some n5 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_old _ 49 (by omega), hinv.hS, show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base],
          get_head_lp n4 [n3, n2, n1, n0] acc]; try rfl
    have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base + 5) (base + 3)) = some n6 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5 _ acc,
          show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] [n2, n1, n0] acc n3]; try rfl
    have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (6 + i1) (base + 6)) = some n7 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_x _ i1 h1, show base + 6 = acc.length + [n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n6 _ acc]; try rfl
    have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 2) (base + 7)) = some n8 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_in_m_lp [n7, n6, n5, n4, n3] [n1, n0] acc n2,
          show base + 7 = acc.length + [n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n7 _ acc]; try rfl
    have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base + 8)) = some n9 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_old _ 12 (by omega), hinv.hc0,
          show base + 8 = acc.length + [n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n8 _ acc]; try rfl
    have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 i1 50) = some n10 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_y _ i1 h1, get_old _ 50 (by omega), hinv.h2SqrtD]; try rfl
    have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 10) 0) = some n11 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [show base + 10 = acc.length + [n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n10 _ acc]; try rfl
    have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 9) (base + 11)) = some n12 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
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
    have hS := cycPerm_sumX_5 k hk x; rw [hperm] at hS; dsimp only at hS
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hS
    simp only [n8, n2, n0, n1, n7, n6, n5, n4, n3]; rw [← hS]; exact dX4_S_eq_5 _ _ _ _ _ _
  have hplain_eq : ∀ x, (tBox root).mem x → Real.pi / 2 + Real.arctan (n12 x) = cycDihY k x := by
    intro x hx
    have hDpos := hdpos x hx
    have hypos := hpos x hx ⟨i1, h1⟩
    have hsym := cycPerm_deltaX_5 k hk x; rw [hperm] at hsym; dsimp only at hsym
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsym
    have hdy := cycDihY_eq_5 k hk x; rw [hperm] at hdy; dsimp only at hdy
    simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hdy
    rw [← hdy, Kepler.Text.OxAtanBridge.dihY_eq_atn hypos (by rw [hsym]; exact hDpos), hsym]
    have hsq : x ⟨i1, h1⟩ * (Real.sqrt (deltaXY x) * 2) = Real.sqrt (4 * (x ⟨i1, h1⟩ * x ⟨i1, h1⟩) * deltaXY x) := by
      rw [sqrt_4_mul_sq_mul_5 hypos]; ring
    simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; rw [hsq]
  have get_n12 : idxGetG (coreOut ++ acc) (base + 12) = some n12 := by
    rw [show base + 12 = acc.length + [n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0].length from by simp [base]]
    exact get_head_lp n12 _ acc
  by_cases ht0 : (tag == 0) = true
  · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]
    set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
    set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
    have s13 : evalLpFunI (coreOut ++ acc) (mk2 11 (base + 12) 0) = some n13 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12]; try rfl
    have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 17 (base + 13)) = some n14 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]
      rw [get_old _ 17 (by omega), hinv.hPi2,
          show base + 13 = acc.length + coreOut.length from by simp [base, coreOut], get_head_lp n13 coreOut acc]; try rfl
    exact ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl, hplain_eq⟩
  · have ht0f : (tag == 0) = false := Bool.eq_false_iff.mpr ht0
    simp only [ht0f, Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : (tag == 1) = true
    · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 2 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 3 13 (base + 12)) = some n14 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [get_old _ 13 (by omega), hinv.hc1, List.cons_append,
            idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 18 (base + 17)) = some n18 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n17 ([n16, n15, n14, n13] ++ coreOut) acc]; try rfl
      refine ⟨n18, [n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 rfl))))),
        rfl, fun x hx => ?_⟩
      have hsh := hlo ht1 x hx; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htlt : n12 x < 1 := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_lo_5 htlt]; exact hplain_eq x hx
    · have ht1f : (tag == 1) = false := Bool.eq_false_iff.mpr ht1
      simp only [ht1f, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x - 1
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
      set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
      set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
      set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
      set n18 : (Fin 6 → ℝ) → ℝ := fun _ => (Real.pi / 4) * 3
      set n19 : (Fin 6 → ℝ) → ℝ := fun x => n18 x + n17 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 3 (base + 12) 13) = some n13 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 (base + 12) 13) = some n14 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12,
            ← List.cons_append, get_old _ 13 (by omega), hinv.hc1]; try rfl
      have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base + 14) 0) = some n15 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 14 = acc.length + (n13 :: coreOut).length from by simp [base, coreOut],
            get_head_lp n14 (n13 :: coreOut) acc]; try rfl
      have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base + 13) (base + 15)) = some n16 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 13 = acc.length + coreOut.length from by simp [base, coreOut],
            get_in_m_lp [n15, n14] coreOut acc n13,
            show base + 15 = acc.length + ([n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n15 ([n14, n13] ++ coreOut) acc]; try rfl
      have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base + 16) 0) = some n17 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 16 = acc.length + ([n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n16 ([n15, n14, n13] ++ coreOut) acc]; try rfl
      have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 18 15) = some n18 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [get_old _ 18 (by omega), hinv.hPi4, get_old _ 15 (by omega), hinv.hc3]; try rfl
      have s19 : evalLpFunI (([n18, n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 (base + 18) (base + 17)) = some n19 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [show base + 18 = acc.length + ([n17, n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_head_lp n18 ([n17, n16, n15, n14, n13] ++ coreOut) acc,
            show base + 17 = acc.length + ([n16, n15, n14, n13] ++ coreOut).length from by simp [base, coreOut],
            get_in_m_lp [n18] ([n16, n15, n14, n13] ++ coreOut) acc n17]; try rfl
      refine ⟨n19, [n18, n17, n16, n15, n14, n13] ++ coreOut,
        fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19 rfl)))))),
        rfl, fun x hx => ?_⟩
      have hsh := hhi ht0f ht1f x hx; dsimp only at hsh
      simp only [dif_pos h1, dif_pos h2, dif_pos h3, dif_pos h4, dif_pos h5, dif_pos h6] at hsh
      have htgt : -1 < n12 x := by simp only [n12, n9, n11, n10, hn8_eq x, zero_sub, X1, X2, X3, X4, X5, X6]; exact hsh
      simp only [n19, n18, n17, n16, n15, n14, n13]
      rw [arctan_shift_hi htgt]; exact hplain_eq x hx

private theorem fold_bSol_5 (acc0 : List ((Fin 6 → ℝ) → ℝ)) (hlen0 : acc0.length = 51) (hinv0 : LpDeltaInv acc0) :
    ∃ (n63 : (Fin 6 → ℝ) → ℝ) (mSol : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI
        [mk2 4 1 2, mk2 4 0 51, mk2 4 52 14, mk2 4 0 25, mk2 4 1 29, mk2 2 54 55, mk2 4 2 33,
         mk2 2 56 57, mk2 2 53 58, mk2 5 59 0, mk2 4 45 60, mk2 11 61 0, mk2 4 62 14] acc0 =
        some (n63 :: mSol ++ acc0) ∧
      mSol.length = 12 ∧
      (∀ x, n63 x = Real.arctan (Real.sqrt (deltaXY x) * (twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))⁻¹) * 2) := by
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
  have s0 : evalLpFunI acc0 (mk2 4 1 2) = some n51 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hy1, hy2]; rw [h_n51]
  have s1 : evalLpFunI ([n51] ++ acc0) (mk2 4 0 51) = some n52 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 0 (by omega), hy0, show (51 : Nat) = 51 + [].length from rfl, hd0 n51 []]; rw [h_n52]
  have s2 : evalLpFunI ([n52, n51] ++ acc0) (mk2 4 52 14) = some n53 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (52 : Nat) = 51 + [n51].length from rfl, hd0 n52 _, go0 _ 14 (by omega), hinv0.hc2]; rw [h_n53]
  have s3 : evalLpFunI ([n53, n52, n51] ++ acc0) (mk2 4 0 25) = some n54 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 25 (by omega), hinv0.ha1]; rw [h_n54]
  have s4 : evalLpFunI ([n54, n53, n52, n51] ++ acc0) (mk2 4 1 29) = some n55 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 1 (by omega), hy1, go0 _ 29 (by omega), hinv0.ha2]; rw [h_n55]
  have s5 : evalLpFunI ([n55, n54, n53, n52, n51] ++ acc0) (mk2 2 54 55) = some n56 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (54 : Nat) = 51 + [n53, n52, n51].length from rfl, st0 n54 [n55] _, show (55 : Nat) = 51 + [n54, n53, n52, n51].length from rfl, hd0 n55 _]; rw [h_n56]
  have s6 : evalLpFunI ([n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 2 33) = some n57 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 2 (by omega), hy2, go0 _ 33 (by omega), hinv0.ha3]; rw [h_n57]
  have s7 : evalLpFunI ([n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 56 57) = some n58 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (56 : Nat) = 51 + [n55, n54, n53, n52, n51].length from rfl, st0 n56 [n57] _, show (57 : Nat) = 51 + [n56, n55, n54, n53, n52, n51].length from rfl, hd0 n57 _]; rw [h_n58]
  have s8 : evalLpFunI ([n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 2 53 58) = some n59 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (53 : Nat) = 51 + [n52, n51].length from rfl, st0 n53 [n58, n57, n56, n55, n54] _, show (58 : Nat) = 51 + [n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n58 _]; rw [h_n59]
  have s9 : evalLpFunI ([n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 5 59 0) = some n60 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (59 : Nat) = 51 + [n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n59 _]; rw [h_n60]
  have s10 : evalLpFunI ([n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 45 60) = some n61 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 45 (by omega), hinv0.hsqrtD, show (60 : Nat) = 51 + [n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n60 _]; rw [h_n61]
  have s11 : evalLpFunI ([n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 11 61 0) = some n62 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (61 : Nat) = 51 + [n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n61 _]; rw [h_n62]
  have s12 : evalLpFunI ([n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51] ++ acc0) (mk2 4 62 14) = some n63 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (62 : Nat) = 51 + [n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51].length from rfl, hd0 n62 _, go0 _ 14 (by omega), hinv0.hc2]; rw [h_n63]
  refine ⟨n63, [n62, n61, n60, n59, n58, n57, n56, n55, n54, n53, n52, n51],
    fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
      (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 rfl)))))))))))), rfl, fun x => ?_⟩
  have hn59 : n59 x = twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    unfold twoEulerAY; simp only [h_n59, h_n58, h_n57, h_n56, h_n55, h_n54, h_n53, h_n52, h_n51]
  simp only [h_n63, h_n62, h_n61, h_n60, hn59]

private theorem tagsOkEar56_parts {sig : Nat} (h : tagsOkEar56 sig = true) :
    ((sig % 4 == 0) = true ∨ (sig % 4 == 2) = true) ∧
    (((sig / 4) % 4 == 0) = true ∨ ((sig / 4) % 4 == 1) = true) ∧
    (((sig / 16) % 4 == 0) = true ∨ ((sig / 16) % 4 == 1) = true) := by
  unfold tagsOkEar56 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · have h1 := h.1.2; simp only [beq_iff_eq]; omega
  · have h2 := h.2; simp only [beq_iff_eq]; omega

/-! ## 2. Compositional Folds for `mkEulerTaumNodes` (Both Tag Regimes) -/

/-- Shared tail fold for `mkEulerTaumNodes` given the 3 folded dihedral blocks. -/
private theorem fold_mkEulerTaumNodes_core {root : CBox6}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hdpos : ∀ x, (tBox root).mem x → 0 < deltaXY x)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (s0 s1 s2 s3 : OxI.QR)
    (ht0_lo : (sig % 4 == 1) = true → ∀ x, (tBox root).mem x →
      -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (ht0_hi : (sig % 4 == 0) = false → (sig % 4 == 1) = false → ∀ x, (tBox root).mem x →
      -1 < -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
        (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹)
    (ht1_lo : ((sig / 4) % 4 == 1) = true → ∀ x, (tBox root).mem x →
      -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
        (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (ht1_hi : ((sig / 4) % 4 == 0) = false → ((sig / 4) % 4 == 1) = false → ∀ x, (tBox root).mem x →
      -1 < -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
        (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹)
    (ht2_lo : ((sig / 16) % 4 == 1) = true → ∀ x, (tBox root).mem x →
      -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
        (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1)
    (ht2_hi : ((sig / 16) % 4 == 0) = false → ((sig / 16) % 4 == 1) = false → ∀ x, (tBox root).mem x →
      -1 < -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
        (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨n63, mSol, hfoldSol, hlenSol, hn63_eq⟩ := fold_bSol_5 acc0 hlen0 hinv0
  set accS := (n63 :: mSol) ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append (n63 :: mSol)
  have hlenS : accS.length = 64 := by simp [accS, hlenSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = acc0.length + mSol.length from by rw [hlen0, hlenSol]]
    exact get_head_lp n63 mSol acc0
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64
  set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length
  set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_guarded5 hpos hdpos 0 (by omega) t0
    (fun h1 x hx => by dsimp [cycPerm]; exact ht0_lo h1 x hx)
    (fun h0 h1 x hx => by dsimp [cycPerm]; exact ht0_hi h0 h1 x hx) accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 : LpDeltaInv accD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlenS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_guarded5 hpos hdpos 1 (by omega) t1
    (fun h1 x hx => by dsimp [cycPerm]; exact ht1_lo h1 x hx)
    (fun h0 h1 x hx => by dsimp [cycPerm]; exact ht1_hi h0 h1 x hx) accD0 hinvD0
  rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 : LpDeltaInv accD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlenD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_guarded5 hpos hdpos 2 (by omega) t2
    (fun h1 x hx => by dsimp [cycPerm]; exact ht2_lo h1 x hx)
    (fun h0 h1 x hx => by dsimp [cycPerm]; exact ht2_hi h0 h1 x hx) accD1 hinvD1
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
    have r0 : evalLpFunI accD2 (mk2 3 0 14) = some u0 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hyD0, hinvD2.hc2]; try rfl
    have r1 : evalLpFunI ([u0] ++ accD2) (mk2 4 b 22) = some u1 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b = b + [].length from rfl, hdD u0 [], goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have r2 : evalLpFunI ([u1, u0] ++ accD2) (mkc aDih) = some u2 := rfl
    have r3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 2 (b+1) (b+2)) = some u3 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+1 = b + [u0].length from rfl, stD u1 [u2] _, show b+2 = b + [u1, u0].length from rfl, hdD u2 _]; try rfl
    have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 1 14) = some u4 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 1 (by omega), hyD1, goD _ 14 (by omega), hinvD2.hc2]; try rfl
    have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+4 = b + [u3, u2, u1, u0].length from rfl, hdD u4 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u6 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 2 (by omega), hyD2, goD _ 14 (by omega), hinvD2.hc2]; try rfl
    have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+6) 22) = some u7 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+6 = b + [u5, u4, u3, u2, u1, u0].length from rfl, hdD u6 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; try rfl
    have hd0_lt : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by simp only [List.length_cons] at hld0; simp [b, b2, b1, b0]; omega
    have hd1_lt : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by simp only [List.length_cons] at hld1; simp [b, b2, b1, b0]; omega
    have hd2_lt : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by simp only [List.length_cons] at hld2; omega
    have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+3)) = some u8 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ _ hd0_lt, hget_d0, show b+3 = b + [u2, u1, u0].length from rfl, stD u3 [u7, u6, u5, u4] _]; try rfl
    have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+5)) = some u9 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ _ hd1_lt, hget_d1, show b+5 = b + [u4, u3, u2, u1, u0].length from rfl, stD u5 [u8, u7, u6] _]; try rfl
    have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+8) (b+9)) = some u10 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+8 = b + [u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u8 [u9] _, show b+9 = b + [u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u9 _]; try rfl
    have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+7)) = some u11 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ _ hd2_lt, hget_d2, show b+7 = b + [u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u7 [u10, u9, u8] _]; try rfl
    have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+10) (b+11)) = some u12 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+10 = b + [u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u10 [u11] _, show b+11 = b + [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u11 _]; try rfl
    have r13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 63 (b+12)) = some u13 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 63 (by omega), hget_63, show b+12 = b + [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u12 _]; try rfl
    have r14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+13) 20) = some u14 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+13 = b + [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u13 _, goD _ 20 (by omega), hinvD2.hSol0]; try rfl
    have r15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mkc c0) = some u15 := rfl
    have r16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+14) (b+15)) = some u16 := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+14 = b + [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u14 [u15] _, show b+15 = b + [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u15 _]; try rfl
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
  refine ⟨fOut, mOut, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail) hfAff
    unfold mkEulerTaumNodes; dsimp only
    simp only [List.append_assoc] at hall ⊢; exact hall
  · rw [hfOut_eq x]
    have hsum0 : (∑ i : Fin 6, if 0 ≤ i.val then x i * (qrToQ (cy i) : ℝ) else 0) =
        ∑ i : Fin 6, x i * (qrToQ (cy i) : ℝ) := Finset.sum_congr rfl fun i _ => by simp
    rw [hsum0]
    have ht_eq := taumCombo_eq_eulerTaum (qrToQ aDih : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hpos x hx 0) (hpos x hx 1) (hpos x hx 2)
      (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hdpos x hx)
    have hdxy : deltaXY x = deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := rfl
    simp only [eulerTaumTarget, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0,
      hn63_eq x, hdxy, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx, cycDihY]
    linarith

/-- Guarded fold of `mkEulerTaumNodes` under `LpDeltaCondQuad5` + `tagsOkEar56`. -/
theorem fold_mkEulerTaumNodes_quad5 {root : CBox6} (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (htag : tagsOkEar56 sig = true)
    (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  obtain ⟨ht0_ok, ht1_ok, ht2_ok⟩ := tagsOkEar56_parts htag
  exact fold_mkEulerTaumNodes_core hcond.coord_pos hcond.delta_pos hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3
    (fun h1 => by exfalso; rcases ht0_ok with h | h <;> (simp only [beq_iff_eq] at h h1; omega))
    (fun _ _ x hx => hcond.shift_hi_0 x hx)
    (fun _ x hx => hcond.shift_lo_1 x hx)
    (fun h0 h1 => by exfalso; rcases ht1_ok with ha | hb <;> simp_all)
    (fun _ x hx => hcond.shift_lo_2 x hx)
    (fun h0 h1 => by exfalso; rcases ht2_ok with ha | hb <;> simp_all)

/-- Guarded fold of `mkEulerTaumNodes` under `LpDeltaCondSigLe1` + `sig ≤ 1`. -/
theorem fold_mkEulerTaumNodes_sigLe1 {root : CBox6} (hcond : LpDeltaCondSigLe1 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR) (sig : Nat) (htag : tagsOkMid5 sig = true)
    (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkEulerTaumNodes aDih c0 cy sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x = eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x) := by
  exact fold_mkEulerTaumNodes_core hcond.coord_pos hcond.delta_pos hu1 hu2 hu3 hea aDih c0 cy sig s0 s1 s2 s3
    (fun _ x hx => hcond.shift_lo_0 x hx)
    (fun h0 h1 => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_eq_false_iff_ne] at h0 h1; omega)
    (fun h1 => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_iff_eq] at h1; omega)
    (fun h0 _ => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_eq_false_iff_ne] at h0; omega)
    (fun h1 => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_iff_eq] at h1; omega)
    (fun h0 _ => by exfalso; unfold tagsOkMid5 at htag; simp only [decide_eq_true_eq] at htag; simp only [beq_eq_false_iff_ne] at h0; omega)

/-! ## 3. Folds for `mkLagrangeNum1Nodes`, `mkLagrangeTaumNodes`, `mkCornerB3DeltaNodes` -/

/-- Exact `num1` target matching `mkLagrangeNum1Nodes cDih`. -/
noncomputable def lagrangeNum1Target5 (cDih : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  num1 ((1 / 2 : ℝ) * rho (x 0) + cDih) ((1 / 2 : ℝ) * rho (x 1) - cDih)
    ((1 / 2 : ℝ) * rho (x 2) - cDih)
    (xrr (x 1) (x 2) (x 3)) (xrr (x 0) (x 2) (x 4)) (xrr (x 0) (x 1) (x 5))

private theorem fold_xrrBlock_5 (a b c : Fin 6) (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : LpPreludeInv acc) :
    ∃ more : List ((Fin 6 → ℝ) → ℝ),
      FoldI evalLpFunI (xrrBlock a.val b.val c.val acc.length) acc =
        some ((fun x => (x c * x c - (x a - x b) * (x a - x b)) * 4 * (x a * x b)⁻¹) :: more ++ acc) ∧
      more.length = 6 := by
  set base := acc.length
  have hbase : 24 ≤ base := hinv.hlen
  have get_y : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6),
      idxGetG (m ++ acc) j.val = some (fun x => x j) := fun m j => by
    rw [idxGetG_append m acc j.val (by omega)]; exact hinv.hy j
  set n0 : (Fin 6 → ℝ) → ℝ := fun x => x a - x b
  set n1 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n0 x
  set n2 : (Fin 6 → ℝ) → ℝ := fun x => x c * x c - n1 x
  set n3 : (Fin 6 → ℝ) → ℝ := fun x => n2 x * 4
  set n4 : (Fin 6 → ℝ) → ℝ := fun x => x a * x b
  set n5 : (Fin 6 → ℝ) → ℝ := fun x => (n4 x)⁻¹
  set n6 : (Fin 6 → ℝ) → ℝ := fun x => n3 x * n5 x
  have s0 : evalLpFunI acc (mk2 3 a.val b.val) = some n0 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hinv.hy a, hinv.hy b]; try rfl
  have s1 : evalLpFunI ([n0] ++ acc) (mk2 4 base base) = some n1 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base = acc.length + [].length from by simp [base], get_head_lp n0 [] acc]; try rfl
  have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 3 (6 + c.val) (base + 1)) = some n2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [idxGetG_append [n1, n0] acc (6 + c.val) (by omega), hinv.hx c,
        show base + 1 = acc.length + [n0].length from by simp [base], get_head_lp n1 _ acc]; try rfl
  have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 (base + 2) 16) = some n3 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 2 = acc.length + [n1, n0].length from by simp [base], get_head_lp n2 _ acc,
        idxGetG_append _ acc 16 (by omega), hinv.hc4]; try rfl
  have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 a.val b.val) = some n4 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_y _ a, get_y _ b]; try rfl
  have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base + 4) 0) = some n5 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 4 = acc.length + [n3, n2, n1, n0].length from by simp [base], get_head_lp n4 _ acc]; try rfl
  have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base + 3) (base + 5)) = some n6 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]
    rw [show base + 3 = acc.length + [n2, n1, n0].length from by simp [base], get_in_m_lp [n5, n4] _ acc n3,
        show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from by simp [base], get_head_lp n5 _ acc]; try rfl
  refine ⟨[n5, n4, n3, n2, n1, n0], ?_, rfl⟩
  unfold xrrBlock
  exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3
    (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl))))))

theorem fold_mkLagrangeNum1Nodes5 (cDih : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkLagrangeNum1Nodes cDih) [] = some (ff :: fs) ∧
      (∀ x, (∀ i : Fin 6, 0 < x i) → ff x = lagrangeNum1Target5 (qrToQ cDih : ℝ) x) := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  obtain ⟨mu, hfu, hlu⟩ := fold_xrrBlock_5 1 2 3 acc0 hinv0
  rw [hl0] at hfu
  set fu : (Fin 6 → ℝ) → ℝ := fun x => (x 3 * x 3 - (x 1 - x 2) * (x 1 - x 2)) * 4 * (x 1 * x 2)⁻¹
  set acc1 := (fu :: mu) ++ acc0
  have hl1 : acc1.length = 31 := by simp [acc1, hlu, hl0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append (fu :: mu)
  obtain ⟨mv, hfv, hlv⟩ := fold_xrrBlock_5 0 2 4 acc1 hinv1
  rw [hl1] at hfv
  set fv : (Fin 6 → ℝ) → ℝ := fun x => (x 4 * x 4 - (x 0 - x 2) * (x 0 - x 2)) * 4 * (x 0 * x 2)⁻¹
  set acc2 := (fv :: mv) ++ acc1
  have hl2 : acc2.length = 38 := by simp [acc2, hlv, hl1]
  have hinv2 : LpPreludeInv acc2 := hinv1.append (fv :: mv)
  obtain ⟨mw, hfw, hlw⟩ := fold_xrrBlock_5 0 1 5 acc2 hinv2
  rw [hl2] at hfw
  set fw : (Fin 6 → ℝ) → ℝ := fun x => (x 5 * x 5 - (x 0 - x 1) * (x 0 - x 1)) * 4 * (x 0 * x 1)⁻¹
  set acc3 := (fw :: mw) ++ acc2
  have hl3 : acc3.length = 45 := by simp [acc3, hlw, hl2]
  have hinv3 : LpPreludeInv acc3 := hinv2.append (fw :: mw)
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock_pre 0 acc3 hinv3
  rw [hl3] at hfr1
  set fr1 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 0)
  set acc4 := (fr1 :: mr1) ++ acc3
  have hl4 : acc4.length = 48 := by simp [acc4, hlr1, hl3]
  have hinv4 : LpPreludeInv acc4 := hinv3.append (fr1 :: mr1)
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock_pre 1 acc4 hinv4
  rw [hl4] at hfr2
  set fr2 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 1)
  set acc5 := (fr2 :: mr2) ++ acc4
  have hl5 : acc5.length = 51 := by simp [acc5, hlr2, hl4]
  have hinv5 : LpPreludeInv acc5 := hinv4.append (fr2 :: mr2)
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock_pre 2 acc5 hinv5
  rw [hl5] at hfr3
  set fr3 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 2)
  set acc6 := (fr3 :: mr3) ++ acc5
  have hl6 : acc6.length = 54 := by simp [acc6, hlr3, hl5]
  have hinv6 : LpPreludeInv acc6 := hinv5.append (fr3 :: mr3)
  have hgu : idxGetG acc6 30 = some fu := by
    have hm : acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1) ++ (fw :: mw) ++ (fv :: mv)) ++ acc1 := by
      simp [acc6, acc5, acc4, acc3, acc2, List.append_assoc]
    rw [hm, idxGetG_append _ acc1 30 (by rw [hl1]; omega), show (30 : Nat) = acc0.length + mu.length from by rw [hl0, hlu]]
    exact get_head_lp fu mu acc0
  have hgv : idxGetG acc6 37 = some fv := by
    have hm : acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1) ++ (fw :: mw)) ++ acc2 := by
      simp [acc6, acc5, acc4, acc3, List.append_assoc]
    rw [hm, idxGetG_append _ acc2 37 (by rw [hl2]; omega), show (37 : Nat) = acc1.length + mv.length from by rw [hl1, hlv]]
    exact get_head_lp fv mv acc1
  have hgw : idxGetG acc6 44 = some fw := by
    have hm : acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2) ++ (fr1 :: mr1)) ++ acc3 := by
      simp [acc6, acc5, acc4, List.append_assoc]
    rw [hm, idxGetG_append _ acc3 44 (by rw [hl3]; omega), show (44 : Nat) = acc2.length + mw.length from by rw [hl2, hlw]]
    exact get_head_lp fw mw acc2
  have hgr1 : idxGetG acc6 47 = some fr1 := by
    have hm : acc6 = ((fr3 :: mr3) ++ (fr2 :: mr2)) ++ acc4 := by simp [acc6, acc5, List.append_assoc]
    rw [hm, idxGetG_append _ acc4 47 (by rw [hl4]; omega), show (47 : Nat) = acc3.length + mr1.length from by rw [hl3, hlr1]]
    exact get_head_lp fr1 mr1 acc3
  have hgr2 : idxGetG acc6 50 = some fr2 := by
    rw [show acc6 = (fr3 :: mr3) ++ acc5 from rfl, idxGetG_append _ acc5 50 (by rw [hl5]; omega),
        show (50 : Nat) = acc4.length + mr2.length from by rw [hl4, hlr2]]
    exact get_head_lp fr2 mr2 acc4
  have hgr3 : idxGetG acc6 53 = some fr3 := by
    rw [show (53 : Nat) = acc5.length + mr3.length from by rw [hl5, hlr3]]
    exact get_head_lp fr3 mr3 acc5
  have go6 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 54 →
      idxGetG (m ++ acc6) idx = idxGetG acc6 idx := fun m idx hi => idxGetG_append m acc6 idx (by rw [hl6]; exact hi)
  have hd6 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ acc6) (54 + q.length) = some f :=
    fun f q _ hm => by rw [← hl6]; exact get_head_lp f q acc6 hm
  have st6 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc6) (54 + q.length) = some f :=
    fun f p q _ hm => by rw [← hl6]; exact get_in_m_lp p q acc6 f hm
  have hhalf : (qrToQ (mkQ 1 2) : ℝ) = 1 / 2 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have h8 : (qrToQ (mkQ 8 1) : ℝ) = 8 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have h16 : (qrToQ (mkQ 16 1) : ℝ) = 16 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  obtain ⟨k54, hk54⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ (mkQ 1 2) : ℝ))
  obtain ⟨k55, hk55⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cDih : ℝ))
  obtain ⟨k56, hk56⟩ := opaque_fn (fun x => fr1 x * k54 x)
  obtain ⟨k57, hk57⟩ := opaque_fn (fun x => k56 x + k55 x)
  obtain ⟨k58, hk58⟩ := opaque_fn (fun x => fr2 x * k54 x)
  obtain ⟨k59, hk59⟩ := opaque_fn (fun x => k58 x - k55 x)
  obtain ⟨k60, hk60⟩ := opaque_fn (fun x => fr3 x * k54 x)
  obtain ⟨k61, hk61⟩ := opaque_fn (fun x => k60 x - k55 x)
  obtain ⟨k62, hk62⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ (mkQ 8 1) : ℝ))
  obtain ⟨k63, hk63⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ (mkQ 16 1) : ℝ))
  obtain ⟨k64, hk64⟩ := opaque_fn (fun x => k63 x - fu x)
  obtain ⟨k65, hk65⟩ := opaque_fn (fun x => k62 x - fv x)
  obtain ⟨k66, hk66⟩ := opaque_fn (fun x => k62 x - fw x)
  obtain ⟨k67, hk67⟩ := opaque_fn (fun x => k64 x * k57 x)
  obtain ⟨k68, hk68⟩ := opaque_fn (fun x => k65 x * k59 x)
  obtain ⟨k69, hk69⟩ := opaque_fn (fun x => k66 x * k61 x)
  obtain ⟨k70, hk70⟩ := opaque_fn (fun x => k67 x - k68 x)
  obtain ⟨k71, hk71⟩ := opaque_fn (fun x => k70 x - k69 x)
  obtain ⟨k72, hk72⟩ := opaque_fn (fun x => fu x * k71 x)
  obtain ⟨k73, hk73⟩ := opaque_fn (fun x => fv x - fw x)
  obtain ⟨k74, hk74⟩ := opaque_fn (fun x => k59 x - k61 x)
  obtain ⟨k75, hk75⟩ := opaque_fn (fun x => k73 x * k74 x)
  obtain ⟨k76, hk76⟩ := opaque_fn (fun x => k75 x * k62 x)
  obtain ⟨k77, hk77⟩ := opaque_fn (fun x => k72 x - k76 x)
  obtain ⟨k78, hk78⟩ := opaque_fn (fun x => k77 x * 4)
  have e54 : evalLpFunI acc6 (mkc (mkQ 1 2)) = some k54 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk54]
  have e55 : evalLpFunI ([k54] ++ acc6) (mkc cDih) = some k55 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk55]
  have e56 : evalLpFunI ([k55, k54] ++ acc6) (mk2 4 47 54) = some k56 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go6 _ 47 (by omega), hgr1, show (54 : Nat) = 54 + [].length from rfl, st6 k54 [k55] _]; rw [hk56]
  have e57 : evalLpFunI ([k56, k55, k54] ++ acc6) (mk2 2 56 55) = some k57 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (56 : Nat) = 54 + [k55, k54].length from rfl, hd6 k56 _, show (55 : Nat) = 54 + [k54].length from rfl, st6 k55 [k56] _]; rw [hk57]
  have e58 : evalLpFunI ([k57, k56, k55, k54] ++ acc6) (mk2 4 50 54) = some k58 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go6 _ 50 (by omega), hgr2, show (54 : Nat) = 54 + [].length from rfl, st6 k54 [k57, k56, k55] _]; rw [hk58]
  have e59 : evalLpFunI ([k58, k57, k56, k55, k54] ++ acc6) (mk2 3 58 55) = some k59 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (58 : Nat) = 54 + [k57, k56, k55, k54].length from rfl, hd6 k58 _, show (55 : Nat) = 54 + [k54].length from rfl, st6 k55 [k58, k57, k56] _]; rw [hk59]
  have e60 : evalLpFunI ([k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 53 54) = some k60 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go6 _ 53 (by omega), hgr3, show (54 : Nat) = 54 + [].length from rfl, st6 k54 [k59, k58, k57, k56, k55] _]; rw [hk60]
  have e61 : evalLpFunI ([k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 60 55) = some k61 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (60 : Nat) = 54 + [k59, k58, k57, k56, k55, k54].length from rfl, hd6 k60 _, show (55 : Nat) = 54 + [k54].length from rfl, st6 k55 [k60, k59, k58, k57, k56] _]; rw [hk61]
  have e62 : evalLpFunI ([k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mkc (mkQ 8 1)) = some k62 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk62]
  have e63 : evalLpFunI ([k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mkc (mkQ 16 1)) = some k63 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk63]
  have e64 : evalLpFunI ([k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 63 30) = some k64 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (63 : Nat) = 54 + [k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, hd6 k63 _, go6 _ 30 (by omega), hgu]; rw [hk64]
  have e65 : evalLpFunI ([k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 62 37) = some k65 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (62 : Nat) = 54 + [k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k62 [k64, k63] _, go6 _ 37 (by omega), hgv]; rw [hk65]
  have e66 : evalLpFunI ([k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 62 44) = some k66 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (62 : Nat) = 54 + [k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k62 [k65, k64, k63] _, go6 _ 44 (by omega), hgw]; rw [hk66]
  have e67 : evalLpFunI ([k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 64 57) = some k67 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (64 : Nat) = 54 + [k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k64 [k66, k65] _, show (57 : Nat) = 54 + [k56, k55, k54].length from rfl, st6 k57 [k66, k65, k64, k63, k62, k61, k60, k59, k58] _]; rw [hk67]
  have e68 : evalLpFunI ([k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 65 59) = some k68 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (65 : Nat) = 54 + [k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k65 [k67, k66] _, show (59 : Nat) = 54 + [k58, k57, k56, k55, k54].length from rfl, st6 k59 [k67, k66, k65, k64, k63, k62, k61, k60] _]; rw [hk68]
  have e69 : evalLpFunI ([k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 66 61) = some k69 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (66 : Nat) = 54 + [k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k66 [k68, k67] _, show (61 : Nat) = 54 + [k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k61 [k68, k67, k66, k65, k64, k63, k62] _]; rw [hk69]
  have e70 : evalLpFunI ([k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 67 68) = some k70 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (67 : Nat) = 54 + [k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k67 [k69, k68] _, show (68 : Nat) = 54 + [k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k68 [k69] _]; rw [hk70]
  have e71 : evalLpFunI ([k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 70 69) = some k71 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (70 : Nat) = 54 + [k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, hd6 k70 _, show (69 : Nat) = 54 + [k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k69 [k70] _]; rw [hk71]
  have e72 : evalLpFunI ([k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 30 71) = some k72 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go6 _ 30 (by omega), hgu, show (71 : Nat) = 54 + [k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, hd6 k71 _]; rw [hk72]
  have e73 : evalLpFunI ([k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 37 44) = some k73 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go6 _ 37 (by omega), hgv, go6 _ 44 (by omega), hgw]; rw [hk73]
  have e74 : evalLpFunI ([k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 59 61) = some k74 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (59 : Nat) = 54 + [k58, k57, k56, k55, k54].length from rfl, st6 k59 [k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60] _, show (61 : Nat) = 54 + [k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k61 [k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62] _]; rw [hk74]
  have e75 : evalLpFunI ([k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 73 74) = some k75 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (73 : Nat) = 54 + [k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k73 [k74] _, show (74 : Nat) = 54 + [k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, hd6 k74 _]; rw [hk75]
  have e76 : evalLpFunI ([k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 75 62) = some k76 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (75 : Nat) = 54 + [k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, hd6 k75 _, show (62 : Nat) = 54 + [k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k62 [k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63] _]; rw [hk76]
  have e77 : evalLpFunI ([k76, k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 3 72 76) = some k77 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (72 : Nat) = 54 + [k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, st6 k72 [k76, k75, k74, k73] _, show (76 : Nat) = 54 + [k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, hd6 k76 _]; rw [hk77]
  have e78 : evalLpFunI ([k77, k76, k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) (mk2 4 77 16) = some k78 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (77 : Nat) = 54 + [k76, k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54].length from rfl, hd6 k77 _, go6 _ 16 (by omega), hinv6.hc4]; rw [hk78]
  have hfRest : FoldI evalLpFunI
      ([mkc (mkQ 1 2), mkc cDih, mk2 4 47 54, mk2 2 56 55, mk2 4 50 54, mk2 3 58 55, mk2 4 53 54, mk2 3 60 55] ++
       [mkc (mkQ 8 1), mkc (mkQ 16 1), mk2 3 63 30, mk2 3 62 37, mk2 3 62 44, mk2 4 64 57, mk2 4 65 59, mk2 4 66 61,
        mk2 3 67 68, mk2 3 70 69, mk2 4 30 71, mk2 3 37 44, mk2 3 59 61, mk2 4 73 74, mk2 4 75 62,
        mk2 3 72 76, mk2 4 77 16]) acc6 =
      some (k78 :: [k77, k76, k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6) := by
    exact fold_cons_eq e54 (fold_cons_eq e55 (fold_cons_eq e56 (fold_cons_eq e57 (fold_cons_eq e58
      (fold_cons_eq e59 (fold_cons_eq e60 (fold_cons_eq e61 (fold_cons_eq e62 (fold_cons_eq e63
      (fold_cons_eq e64 (fold_cons_eq e65 (fold_cons_eq e66 (fold_cons_eq e67 (fold_cons_eq e68
      (fold_cons_eq e69 (fold_cons_eq e70 (fold_cons_eq e71 (fold_cons_eq e72 (fold_cons_eq e73
      (fold_cons_eq e74 (fold_cons_eq e75 (fold_cons_eq e76 (fold_cons_eq e77 (fold_cons_eq e78 rfl))))))))))))))))))))))))
  refine ⟨k78, [k77, k76, k75, k74, k73, k72, k71, k70, k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54] ++ acc6, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain hf0 hfu) hfv) hfw) hfr1) hfr2) hfr3) hfRest
    unfold mkLagrangeNum1Nodes; dsimp only
    simp only [List.append_assoc] at hall ⊢; exact hall
  · have hxrr_eq : ∀ a b c : ℝ, 0 < a → 0 < b →
        (c * c - (a - b) * (a - b)) * 4 * (a * b)⁻¹ = xrr a b c := by
      intro a b c ha hb; unfold xrr
      have hab : a * b ≠ 0 := mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)
      have h2ab : 2 * a * b ≠ 0 := by positivity
      field_simp [hab, h2ab]; ring
    have hu : fu x = xrr (x 1) (x 2) (x 3) := hxrr_eq _ _ _ (hx 1) (hx 2)
    have hv : fv x = xrr (x 0) (x 2) (x 4) := hxrr_eq _ _ _ (hx 0) (hx 2)
    have hw : fw x = xrr (x 0) (x 1) (x 5) := hxrr_eq _ _ _ (hx 0) (hx 1)
    simp only [hk78, hk77, hk76, hk75, hk74, hk73, hk72, hk71, hk70, hk69, hk68, hk67, hk66, hk65,
      hk64, hk63, hk62, hk61, hk60, hk59, hk58, hk57, hk56, hk55, hk54, hhalf, h8, h16, hu, hv, hw,
      fr1, fr2, fr3, lagrangeNum1Target5, num1]
    ring

theorem fold_mkLagrangeTaumNodes_quad5 {root : CBox6} (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (cDih r1c c0 : OxI.QR) (sig : Nat) (htag : tagsOkEar56 sig = true) (s0 s1 s2 s3 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkLagrangeTaumNodes cDih r1c c0 sig s0 s1 s2 s3) [] = some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x =
        lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1c : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ)) := by
  obtain ⟨ht0_ok, ht1_ok, ht2_ok⟩ := tagsOkEar56_parts htag
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeDelta s0 s1 s2 s3
  obtain ⟨n63, mSol, hfoldSol, hlenSol, hn63_eq⟩ := fold_bSol_5 acc0 hlen0 hinv0
  set accS := (n63 :: mSol) ++ acc0
  have hinvS : LpDeltaInv accS := hinv0.append (n63 :: mSol)
  have hlenS : accS.length = 64 := by simp [accS, hlenSol, hlen0]
  have hget63 : idxGetG accS 63 = some n63 := by
    rw [show (63 : Nat) = acc0.length + mSol.length from by rw [hlen0, hlenSol]]
    exact get_head_lp n63 mSol acc0
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 64
  set b1 := b0 + (lpDihBlock 0 t0 b0).length
  set b2 := b1 + (lpDihBlock 1 t1 b1).length
  set b := b2 + (lpDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lpDihBlock_guarded5 hcond.coord_pos hcond.delta_pos 0 (by omega) t0
    (fun h1 => by exfalso; rcases ht0_ok with h | h <;> (simp only [beq_iff_eq] at h h1; omega))
    (fun _ _ x hx => by dsimp [cycPerm]; exact hcond.shift_hi_0 x hx) accS hinvS
  rw [hlenS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 : LpDeltaInv accD0 := hinvS.append (fd0 :: md0)
  have hlenD0 : accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlenS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lpDihBlock_guarded5 hcond.coord_pos hcond.delta_pos 1 (by omega) t1
    (fun _ x hx => by dsimp [cycPerm]; exact hcond.shift_lo_1 x hx)
    (fun h0 h1 => by rcases ht1_ok with ha | hb <;> simp_all) accD0 hinvD0
  rw [hlenD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 : LpDeltaInv accD1 := hinvD0.append (fd1 :: md1)
  have hlenD1 : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlenD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lpDihBlock_guarded5 hcond.coord_pos hcond.delta_pos 2 (by omega) t2
    (fun _ x hx => by dsimp [cycPerm]; exact hcond.shift_lo_2 x hx)
    (fun h0 h1 => by rcases ht2_ok with ha | hb <;> simp_all) accD1 hinvD1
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
  have goD : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < b →
      idxGetG (m ++ accD2) idx = idxGetG accD2 idx := fun m idx hi => idxGetG_append m accD2 idx (by rw [hlenD2]; exact hi)
  have hdD : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ accD2) (b + q.length) = some f :=
    fun f q _ hm => by rw [← hlenD2]; exact get_head_lp f q accD2 hm
  have stD : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ accD2) (b + q.length) = some f :=
    fun f p q _ hm => by rw [← hlenD2]; exact get_in_m_lp p q accD2 f hm
  have h64b : 64 ≤ b := by simp [b, b2, b1, b0]; omega
  have hd0_lt : b0 + (lpDihBlock 0 t0 b0).length - 1 < b := by simp only [List.length_cons] at hld0; simp [b, b2, b1, b0]; omega
  have hd1_lt : b1 + (lpDihBlock 1 t1 b1).length - 1 < b := by simp only [List.length_cons] at hld1; simp [b, b2, b1, b0]; omega
  have hd2_lt : b2 + (lpDihBlock 2 t2 b2).length - 1 < b := by simp only [List.length_cons] at hld2; omega
  have hhalf : (qrToQ (mkQ 1 2) : ℝ) = 1 / 2 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  obtain ⟨u0, hu0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ (mkQ 1 2) : ℝ))
  obtain ⟨u1, hu1f⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cDih : ℝ))
  obtain ⟨u2, hu2f⟩ := opaque_fn (fun x => u0 x - u1 x)
  obtain ⟨u3, hu3f⟩ := opaque_fn (fun x => u1 x * 2)
  obtain ⟨u4, hu4f⟩ := opaque_fn (fun x => x 0 - 2)
  obtain ⟨u5, hu5f⟩ := opaque_fn (fun x => u4 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u6, hu6f⟩ := opaque_fn (fun x => u5 x * u0 x)
  obtain ⟨u7, hu7f⟩ := opaque_fn (fun x => u6 x + u3 x)
  obtain ⟨u8, hu8f⟩ := opaque_fn (fun x => x 1 - 2)
  obtain ⟨u9, hu9f⟩ := opaque_fn (fun x => u8 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u10, hu10f⟩ := opaque_fn (fun x => u9 x * u0 x)
  obtain ⟨u11, hu11f⟩ := opaque_fn (fun x => x 2 - 2)
  obtain ⟨u12, hu12f⟩ := opaque_fn (fun x => u11 x * ((25 / 13 : ℝ) * const1))
  obtain ⟨u13, hu13f⟩ := opaque_fn (fun x => u12 x * u0 x)
  obtain ⟨u14, hu14f⟩ := opaque_fn (fun x => n63 x * u2 x)
  obtain ⟨u15, hu15f⟩ := opaque_fn (fun x => fd0 x * u7 x)
  obtain ⟨u16, hu16f⟩ := opaque_fn (fun x => fd1 x * u10 x)
  obtain ⟨u17, hu17f⟩ := opaque_fn (fun x => fd2 x * u13 x)
  obtain ⟨u18, hu18f⟩ := opaque_fn (fun x => u15 x + u16 x)
  obtain ⟨u19, hu19f⟩ := opaque_fn (fun x => u18 x + u17 x)
  obtain ⟨u20, hu20f⟩ := opaque_fn (fun x => u14 x + u19 x)
  obtain ⟨u21, hu21f⟩ := opaque_fn (fun x => sol0 * u0 x)
  obtain ⟨u22, hu22f⟩ := opaque_fn (fun x => Real.pi * u1 x)
  obtain ⟨u23, hu23f⟩ := opaque_fn (fun x => u20 x - u21 x)
  obtain ⟨u24, hu24f⟩ := opaque_fn (fun x => u23 x - u22 x)
  obtain ⟨u25, hu25f⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c0 : ℝ))
  obtain ⟨u26, hu26f⟩ := opaque_fn (fun x => u24 x + u25 x)
  obtain ⟨u27, hu27f⟩ := opaque_fn (fun x => x 0 * 2)
  obtain ⟨u28, hu28f⟩ := opaque_fn (fun x => x 1 + x 2)
  obtain ⟨u29, hu29f⟩ := opaque_fn (fun x => u27 x - u28 x)
  have hyD0 : idxGetG accD2 0 = some (fun x => x 0) := hinvD2.hy 0
  have hyD1 : idxGetG accD2 1 = some (fun x => x 1) := hinvD2.hy 1
  have hyD2 : idxGetG accD2 2 = some (fun x => x 2) := hinvD2.hy 2
  obtain ⟨u30, hu30f⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ r1c : ℝ))
  obtain ⟨u31, hu31f⟩ := opaque_fn (fun x => u29 x * u30 x)
  obtain ⟨u32, hu32f⟩ := opaque_fn (fun x => u26 x + u31 x)
  have r0 : evalLpFunI accD2 (mkc (mkQ 1 2)) = some u0 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu0]
  have r1 : evalLpFunI ([u0] ++ accD2) (mkc cDih) = some u1 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu1f]
  have r2 : evalLpFunI ([u1, u0] ++ accD2) (mk2 3 b (b+1)) = some u2 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+1 = b + [u0].length from rfl, hdD u1 _, show b = b + [].length from rfl, stD u0 [u1] _]; rw [hu2f]
  have r3 : evalLpFunI ([u2, u1, u0] ++ accD2) (mk2 4 (b+1) 14) = some u3 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+1 = b + [u0].length from rfl, stD u1 [u2] _, goD _ 14 (by omega), hinvD2.hc2]; rw [hu3f]
  have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accD2) (mk2 3 0 14) = some u4 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 0 (by omega), hyD0, goD _ 14 (by omega), hinvD2.hc2]; rw [hu4f]
  have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+4) 22) = some u5 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+4 = b + [u3, u2, u1, u0].length from rfl, hdD u4 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; rw [hu5f]
  have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+5) b) = some u6 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+5 = b + [u4, u3, u2, u1, u0].length from rfl, hdD u5 _, show b = b + [].length from rfl, stD u0 [u5, u4, u3, u2, u1] _]; rw [hu6f]
  have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+6) (b+3)) = some u7 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+6 = b + [u5, u4, u3, u2, u1, u0].length from rfl, hdD u6 _, show b+3 = b + [u2, u1, u0].length from rfl, stD u3 [u6, u5, u4] _]; rw [hu7f]
  have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 1 14) = some u8 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 1 (by omega), hyD1, goD _ 14 (by omega), hinvD2.hc2]; rw [hu8f]
  have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+8) 22) = some u9 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+8 = b + [u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u8 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; rw [hu9f]
  have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+9) b) = some u10 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+9 = b + [u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u9 _, show b = b + [].length from rfl, stD u0 [u9, u8, u7, u6, u5, u4, u3, u2, u1] _]; rw [hu10f]
  have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 2 14) = some u11 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 2 (by omega), hyD2, goD _ 14 (by omega), hinvD2.hc2]; rw [hu11f]
  have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+11) 22) = some u12 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+11 = b + [u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u11 _, goD _ 22 (by omega), hinvD2.hRhoSlope]; rw [hu12f]
  have r13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+12) b) = some u13 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+12 = b + [u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u12 _, show b = b + [].length from rfl, stD u0 [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] _]; rw [hu13f]
  have r14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 63 (b+2)) = some u14 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 63 (by omega), hget_63, show b+2 = b + [u1, u0].length from rfl, stD u2 [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3] _]; rw [hu14f]
  have r15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+7)) = some u15 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ _ hd0_lt, hget_d0, show b+7 = b + [u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u7 [u14, u13, u12, u11, u10, u9, u8] _]; rw [hu15f]
  have r16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+10)) = some u16 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ _ hd1_lt, hget_d1, show b+10 = b + [u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u10 [u15, u14, u13, u12, u11] _]; rw [hu16f]
  have r17 : evalLpFunI ([u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+13)) = some u17 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ _ hd2_lt, hget_d2, show b+13 = b + [u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u13 [u16, u15, u14] _]; rw [hu17f]
  have r18 : evalLpFunI ([u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+15) (b+16)) = some u18 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+15 = b + [u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u15 [u17, u16] _, show b+16 = b + [u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u16 [u17] _]; rw [hu18f]
  have r19 : evalLpFunI ([u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+18) (b+17)) = some u19 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+18 = b + [u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u18 _, show b+17 = b + [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u17 [u18] _]; rw [hu19f]
  have r20 : evalLpFunI ([u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+14) (b+19)) = some u20 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+14 = b + [u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u14 [u19, u18, u17, u16, u15] _, show b+19 = b + [u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u19 _]; rw [hu20f]
  have r21 : evalLpFunI ([u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 20 b) = some u21 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 20 (by omega), hinvD2.hSol0, show b = b + [].length from rfl, stD u0 [u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1] _]; rw [hu21f]
  have r22 : evalLpFunI ([u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 19 (b+1)) = some u22 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 19 (by omega), hinvD2.hPi, show b+1 = b + [u0].length from rfl, stD u1 [u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2] _]; rw [hu22f]
  have r23 : evalLpFunI ([u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+20) (b+21)) = some u23 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+20 = b + [u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u20 [u22, u21] _, show b+21 = b + [u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u21 [u22] _]; rw [hu23f]
  have r24 : evalLpFunI ([u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+23) (b+22)) = some u24 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+23 = b + [u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u23 _, show b+22 = b + [u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u22 [u23] _]; rw [hu24f]
  have r25 : evalLpFunI ([u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mkc c0) = some u25 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu25f]
  have r26 : evalLpFunI ([u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+24) (b+25)) = some u26 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+24 = b + [u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u24 [u25] _, show b+25 = b + [u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u25 _]; rw [hu26f]
  have r27 : evalLpFunI ([u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 0 14) = some u27 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 0 (by omega), hyD0, goD _ 14 (by omega), hinvD2.hc2]; rw [hu27f]
  have r28 : evalLpFunI ([u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 1 2) = some u28 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goD _ 1 (by omega), hyD1, goD _ 2 (by omega), hyD2]; rw [hu28f]
  have r29 : evalLpFunI ([u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 3 (b+27) (b+28)) = some u29 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+27 = b + [u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u27 [u28] _, show b+28 = b + [u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u28 _]; rw [hu29f]
  have r30 : evalLpFunI ([u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mkc r1c) = some u30 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu30f]
  have r31 : evalLpFunI ([u30, u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 4 (b+29) (b+30)) = some u31 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+29 = b + [u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u29 [u30] _, show b+30 = b + [u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u30 _]; rw [hu31f]
  have r32 : evalLpFunI ([u31, u30, u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) (mk2 2 (b+26) (b+31)) = some u32 := by
    simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show b+26 = b + [u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, stD u26 [u31, u30, u29, u28, u27] _, show b+31 = b + [u30, u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0].length from rfl, hdD u31 _]; rw [hu32f]
  have hfTail : FoldI evalLpFunI
      [mkc (mkQ 1 2), mkc cDih, mk2 3 b (b+1), mk2 4 (b+1) 14, mk2 3 0 14, mk2 4 (b+4) 22,
       mk2 4 (b+5) b, mk2 2 (b+6) (b+3), mk2 3 1 14, mk2 4 (b+8) 22, mk2 4 (b+9) b,
       mk2 3 2 14, mk2 4 (b+11) 22, mk2 4 (b+12) b, mk2 4 63 (b+2),
       mk2 4 (b0 + (lpDihBlock 0 t0 b0).length - 1) (b+7),
       mk2 4 (b1 + (lpDihBlock 1 t1 b1).length - 1) (b+10),
       mk2 4 (b2 + (lpDihBlock 2 t2 b2).length - 1) (b+13),
       mk2 2 (b+15) (b+16), mk2 2 (b+18) (b+17), mk2 2 (b+14) (b+19),
       mk2 4 20 b, mk2 4 19 (b+1), mk2 3 (b+20) (b+21), mk2 3 (b+23) (b+22),
       mkc c0, mk2 2 (b+24) (b+25), mk2 4 0 14, mk2 2 1 2, mk2 3 (b+27) (b+28),
       mkc r1c, mk2 4 (b+29) (b+30), mk2 2 (b+26) (b+31)] accD2 =
      some (u32 :: [u31, u30, u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17,
        u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2) := by
    exact fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
      (fold_cons_eq r15 (fold_cons_eq r16 (fold_cons_eq r17 (fold_cons_eq r18 (fold_cons_eq r19
      (fold_cons_eq r20 (fold_cons_eq r21 (fold_cons_eq r22 (fold_cons_eq r23 (fold_cons_eq r24
      (fold_cons_eq r25 (fold_cons_eq r26 (fold_cons_eq r27 (fold_cons_eq r28 (fold_cons_eq r29
      (fold_cons_eq r30 (fold_cons_eq r31 (fold_cons_eq r32 rfl))))))))))))))))))))))))))))))))
  refine ⟨u32, [u31, u30, u29, u28, u27, u26, u25, u24, u23, u22, u21, u20, u19, u18, u17,
    u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accD2, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain hfold0 hfoldSol) hfd0) hfd1) hfd2) hfTail
    unfold mkLagrangeTaumNodes; dsimp only
    simp only [List.append_assoc] at hall ⊢; exact hall
  · have hsol := solY_eq_two_arctan_eulerA (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (hcond.coord_pos x hx 0) (hcond.coord_pos x hx 1) (hcond.coord_pos x hx 2)
      (hu1 x hx) (hu2 x hx) (hu3 x hx) (hea x hx) (hcond.delta_pos x hx)
    have hsol_def : solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
        dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) +
        dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) +
        dihY (x 2) (x 0) (x 1) (x 5) (x 3) (x 4) - Real.pi := by
      unfold solY; ring
    have hn63_sol : n63 x = solY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      rw [hn63_eq x, hsol]; rfl
    have htau := taum_eq_rho_dihY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
    have hrho0 : rho (x 0) = 1 + (x 0 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
    have hrho1 : rho (x 1) = 1 + (x 1 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
    have hrho2 : rho (x 2) = 1 + (x 2 - 2) * ((25 / 13 : ℝ) * const1) := by rw [rho_eq]; ring
    simp only [hu32f, hu31f, hu30f, hu29f, hu28f, hu27f, hu26f, hu25f, hu24f, hu23f, hu22f, hu21f,
      hu20f, hu19f, hu18f, hu17f, hu16f, hu15f, hu14f, hu13f, hu12f, hu11f, hu10f, hu9f, hu8f, hu7f,
      hu6f, hu5f, hu4f, hu3f, hu2f, hu1f, hu0, hhalf, hn63_sol, hsol_def,
      hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx, cycDihY, lagrangeFGen5, htau, hrho0, hrho1, hrho2]
    ring

/-! ## 4. Single-DAG `Flat56` Soundness Wrappers -/

private theorem vocab_mkCleanDerivNodes5 (slot : Fin 3) (negate : Bool) (aDih : OxI.QR) :
    ∀ nd ∈ mkCleanDerivNodes slot negate aDih, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h
  unfold mkCleanDerivNodes at h; dsimp only at h
  repeat' (first | rcases List.mem_append.mp h with h | h)
  · exact vocab_lpPrelude nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · split_ifs at h with hn
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h; subst h; simp
    · simp at h

theorem cleanDeriv_pos_flat56_5 (slot : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ t s, mk t s = mkCleanDerivNodes slot negate aDih)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < cleanDerivTarget slot negate (qrToQ aDih : ℝ) x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk (cleanDerivTarget slot negate (qrToQ aDih : ℝ)) none root
    (fun t s nd h => by rw [hmk] at h; exact vocab_mkCleanDerivNodes5 slot negate aDih nd h)
    (fun t s _ => by
      rw [hmk]; obtain ⟨ff, fs, hf, heq⟩ := fold_mkCleanDerivNodes slot negate aDih
      exact ⟨ff, fs, hf, fun y hy => heq y (hpos y hy)⟩)
    symPairs tree hchk x hx hsym trivial

private theorem vocab_mkEulerTaumNodes5 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (tags : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h
  unfold mkEulerTaumNodes at h; dsimp only at h
  repeat' (first | rcases List.mem_append.mp h with h | h)
  · exact vocab_lpPrelude nd h
  · exact vocab_lpDelta _ _ _ _ _ nd h
  · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · exact vocab_lpDih _ _ _ nd h
  · exact vocab_lpDih _ _ _ nd h
  · exact vocab_lpDih _ _ _ nd h
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · exact vocab_appendAffine cy 6 0 _ _ rfl nd h

theorem eulerTaum_pos_flat56_quad5 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkEar56 tags then
      match sqrts with | [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3 | _ => []
      else [])
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk
    (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) none root
    (fun tags sqrts nd h => by
      rw [hmk] at h
      split_ifs at h with htag
      · match sqrts with
        | [s0, s1, s2, s3] => exact vocab_mkEulerTaumNodes5 aDih c0 cy tags s0 s1 s2 s3 nd h
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
      · simp at h)
    (fun tags sqrts hne => by
      rw [hmk] at hne ⊢
      split_ifs at hne ⊢ with htag
      · match sqrts with
        | [s0, s1, s2, s3] =>
          exact fold_mkEulerTaumNodes_quad5 hcond hu1 hu2 hu3 hea aDih c0 cy tags htag s0 s1 s2 s3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
      · simp at hne)
    symPairs tree hchk x hx hsym trivial

theorem eulerTaum_pos_flat56_sigLe1 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkMid5 tags then
      match sqrts with | [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3 | _ => []
      else [])
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCondSigLe1 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ)) x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk
    (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) none root
    (fun tags sqrts nd h => by
      rw [hmk] at h
      split_ifs at h with htag
      · match sqrts with
        | [s0, s1, s2, s3] => exact vocab_mkEulerTaumNodes5 aDih c0 cy tags s0 s1 s2 s3 nd h
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
      · simp at h)
    (fun tags sqrts hne => by
      rw [hmk] at hne ⊢
      split_ifs at hne ⊢ with htag
      · match sqrts with
        | [s0, s1, s2, s3] =>
          exact fold_mkEulerTaumNodes_sigLe1 hcond hu1 hu2 hu3 hea aDih c0 cy tags htag s0 s1 s2 s3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
      · simp at hne)
    symPairs tree hchk x hx hsym trivial

theorem lagrangeNum1_pos_flat56_5 (cDih : OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ t s, mk t s = mkLagrangeNum1Nodes cDih)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 6, 0 < x i)
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeNum1Target5 (qrToQ cDih : ℝ) x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk (lagrangeNum1Target5 (qrToQ cDih : ℝ)) none root
    (fun t s nd h => by
      rw [hmk] at h; unfold mkLagrangeNum1Nodes at h; dsimp only at h
      repeat' (first | rcases List.mem_append.mp h with h | h)
      · exact vocab_lpPrelude nd h
      · exact vocab_xrr _ _ _ _ nd h
      · exact vocab_xrr _ _ _ _ nd h
      · exact vocab_xrr _ _ _ _ nd h
      · exact vocab_rho _ _ nd h
      · exact vocab_rho _ _ nd h
      · exact vocab_rho _ _ nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    (fun t s _ => by
      rw [hmk]; obtain ⟨ff, fs, hf, heq⟩ := fold_mkLagrangeNum1Nodes5 cDih
      exact ⟨ff, fs, hf, fun y hy => heq y (hpos y hy)⟩)
    symPairs tree hchk x hx hsym trivial

theorem lagrangeTaum_pos_flat56_quad5 (cDih r1 c0 : OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkEar56 tags then
      match sqrts with | [s0, s1, s2, s3] => mkLagrangeTaumNodes cDih r1 c0 tags s0 s1 s2 s3 | _ => []
      else [])
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hcond : LpDeltaCondQuad5 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ) := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk
    (fun x => lagrangeFGen5 (qrToQ cDih : ℝ) (qrToQ r1 : ℝ) (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) + (qrToQ c0 : ℝ))
    none root
    (fun tags sqrts nd h => by
      rw [hmk] at h
      split_ifs at h with htag
      · match sqrts with
        | [s0, s1, s2, s3] =>
          unfold mkLagrangeTaumNodes at h; dsimp only at h
          repeat' (first | rcases List.mem_append.mp h with h | h)
          · exact vocab_lpPrelude nd h
          · exact vocab_lpDelta _ _ _ _ _ nd h
          · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
          · exact vocab_lpDih _ _ _ nd h
          · exact vocab_lpDih _ _ _ nd h
          · exact vocab_lpDih _ _ _ nd h
          · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
      · simp at h)
    (fun tags sqrts hne => by
      rw [hmk] at hne ⊢
      split_ifs at hne ⊢ with htag
      · match sqrts with
        | [s0, s1, s2, s3] =>
          exact fold_mkLagrangeTaumNodes_quad5 hcond hu1 hu2 hu3 hea cDih r1 c0 tags htag s0 s1 s2 s3
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
      · simp at hne)
    symPairs tree hchk x hx hsym trivial


/-! ## 5. Multi-DAG `Flat56` Disjunctive Soundness Wrappers (2-DAG & 3-DAG) -/

/-- Spec bundle for a single DAG inside a multi-DAG `checkLpTreeFlat56` list. -/
def Flat56DagSpec (root : CBox6) (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (F : (Fin 6 → ℝ) → ℝ) : Prop :=
  (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
  (∀ tags sqrts, mk tags sqrts ≠ [] →
    ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
      (∀ y, (tBox root).mem y → ff y = F y))

theorem eulerTaum_spec_sigLe1 (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ tags sqrts, mk tags sqrts = if tagsOkMid5 tags then
      match sqrts with | [s0, s1, s2, s3] => mkEulerTaumNodes aDih c0 cy tags s0 s1 s2 s3 | _ => []
      else [])
    (root : CBox6) (hcond : LpDeltaCondSigLe1 root)
    (hu1 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
    (hu2 : ∀ x, (tBox root).mem x → 0 < upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))
    (hu3 : ∀ x, (tBox root).mem x → 0 < upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4))
    (hea : ∀ x, (tBox root).mem x → 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    Flat56DagSpec root mk
      (eulerTaumTarget (qrToQ aDih : ℝ) (qrToQ c0 : ℝ) (fun i => (qrToQ (cy i) : ℝ))) := by
  refine ⟨fun tags sqrts nd h => ?_, fun tags sqrts hne => ?_⟩
  · rw [hmk] at h
    split_ifs at h with htag
    · match sqrts with
      | [s0, s1, s2, s3] => exact vocab_mkEulerTaumNodes5 aDih c0 cy tags s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · simp at h
  · rw [hmk] at hne ⊢
    split_ifs at hne ⊢ with htag
    · match sqrts with
      | [s0, s1, s2, s3] =>
        exact fold_mkEulerTaumNodes_sigLe1 hcond hu1 hu2 hu3 hea aDih c0 cy tags htag s0 s1 s2 s3
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · simp at hne

theorem disj2_flat56_sound {root : CBox6}
    {mk0 mk1 : Nat → List OxI.QR → List (OxI.NNode 6)}
    {F0 F1 : (Fin 6 → ℝ) → ℝ}
    (h0 : Flat56DagSpec root mk0 F0) (h1 : Flat56DagSpec root mk1 F1)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mk0, mk1] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F0 x ∨ 0 < F1 x := by
  intro x hx hsym
  have hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (G : (Fin 6 → ℝ) → ℝ),
      [mk0, mk1][idx]? = some mk → [F0, F1][idx]? = some G → Flat56DagSpec root mk G := by
    intro idx mk G hm hF
    match idx with
    | 0 => simp at hm hF; subst hm; subst hF; exact h0
    | 1 => simp at hm hF; subst hm; subst hF; exact h1
    | _ + 2 => simp at hm
  obtain ⟨G, hGmem, hGpos⟩ :=
    checkLpTreeFlat56_sound [mk0, mk1] [F0, F1] none root rfl hspec tree symPairs root (fun _ h => h) hchk x hx hsym trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hGmem
  rcases hGmem with rfl | rfl
  · exact Or.inl hGpos
  · exact Or.inr hGpos

theorem disj3_flat56_sound {root : CBox6}
    {mk0 mk1 mk2 : Nat → List OxI.QR → List (OxI.NNode 6)}
    {F0 F1 F2 : (Fin 6 → ℝ) → ℝ}
    (h0 : Flat56DagSpec root mk0 F0) (h1 : Flat56DagSpec root mk1 F1) (h2 : Flat56DagSpec root mk2 F2)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mk0, mk1, mk2] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F0 x ∨ 0 < F1 x ∨ 0 < F2 x := by
  intro x hx hsym
  have hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (G : (Fin 6 → ℝ) → ℝ),
      [mk0, mk1, mk2][idx]? = some mk → [F0, F1, F2][idx]? = some G → Flat56DagSpec root mk G := by
    intro idx mk G hm hF
    match idx with
    | 0 => simp at hm hF; subst hm; subst hF; exact h0
    | 1 => simp at hm hF; subst hm; subst hF; exact h1
    | 2 => simp at hm hF; subst hm; subst hF; exact h2
    | _ + 3 => simp at hm
  obtain ⟨G, hGmem, hGpos⟩ :=
    checkLpTreeFlat56_sound [mk0, mk1, mk2] [F0, F1, F2] none root rfl hspec tree symPairs root (fun _ h => h) hchk x hx hsym trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hGmem
  rcases hGmem with rfl | rfl | rfl
  · exact Or.inl hGpos
  · exact Or.inr (Or.inl hGpos)
  · exact Or.inr (Or.inr hGpos)

end Kepler.Text.Local.PentHexDirect
