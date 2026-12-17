/-
Kepler.Nli.TskCell3.WkgXllClose — Unconditional True-Standard-Three Closure of
BOTH `nliTskXLLIPLS` AND `nliTskWKGUESBsym` via a single 0-`sqrt` 0-`atan` Padé `[3,2]`
derivative certificate (`QPadeAll`, 327 pure-rational `Flat56` leaves) + 2D face certs
(`Xll2DAll` 143L, `Wkg2DAll` 208L).

Retires:
- ALL 22 files of `Kepler/Text/TaylorSecond/NLI6/Wkg2D/*` (5,817 LOC / 27.2 MiB)
- `PackIneqTskXLLIPLSClose` + `SlimXLL/*` (4 files / 7,521 LOC / 25.1 MiB)

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.TskCell3.WkgXllCore
public import Kepler.Nli.Certs.TskCell3.Shards.QPadeAll
public import Kepler.Nli.Certs.TskCell3.Shards.Xll2DAll
public import Kepler.Nli.Certs.TskCell3.Shards.Wkg2DAll
public import Kepler.Nli.Certs.RestCompact.SharedW0
public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

namespace Kepler.Nli.TskCell3

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def FoldI evalOxFun evalOxFunI
  gchi0R gchi1R mem_qGchi1 qGchi1
  fold_append idxGetG_append idxGetG_cons_old idxGetG_cons_top fold_cons_eq
  fold_append_chain sumX deltaXY mk2 mkc mks mk7 dXPartY dihYPerm
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5
  cOxIdx1 cOxIdx2 cOxIdx3)
open Kepler.Nli.Engines.LpCompact (opaque_fn)
open Kepler.Nli.Engines.RestCompact
open Kepler.Nli.RestCompact.SharedW0 (two_hminus_hi_rat two_h0_rat two_hplus_rat sqrt8_le_rat
  pin_axis_down_left tBox_pos_of_ge2)
open Kepler.Nli.TskCell3.Shards

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 4000000

/-! ## 1. Analytic Padé `[3,2]` Upper Bound on `arctan t` (`t ≥ 0`) -/

private theorem arctan_le_pade32 {t : ℝ} (ht : 0 ≤ t) :
    Real.arctan t ≤ (4 / 9 : ℝ) * t + (25 / 9 : ℝ) * t / (5 + 3 * t ^ 2) := by
  let g : ℝ → ℝ := fun u => (4 / 9 : ℝ) * u + (25 / 9 : ℝ) * u / (5 + 3 * u ^ 2) - Real.arctan u
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (4 * u ^ 6 / ((1 + u ^ 2) * (5 + 3 * u ^ 2) ^ 2)) u := by
    intro u
    have hden : (5 + 3 * u ^ 2 : ℝ) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => (4 / 9 : ℝ) * x) (4 / 9 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul (4 / 9 : ℝ)
    have hnum : HasDerivAt (fun x : ℝ => (25 / 9 : ℝ) * x) (25 / 9 : ℝ) u := by
      simpa using (hasDerivAt_id u).const_mul (25 / 9 : ℝ)
    have hdenD : HasDerivAt (fun x : ℝ => 5 + 3 * x ^ 2) (6 * u) u := by
      have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hm : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * u)) u := hp.const_mul 3
      have h5 : HasDerivAt (fun x : ℝ => 5 + 3 * x ^ 2) (3 * (2 * u)) u := hm.const_add 5
      rwa [show (3 : ℝ) * (2 * u) = 6 * u by ring] at h5
    have hq : HasDerivAt (fun x : ℝ => (25 / 9 : ℝ) * x / (5 + 3 * x ^ 2))
        (((25 / 9 : ℝ) * (5 + 3 * u ^ 2) - (25 / 9 : ℝ) * u * (6 * u)) / (5 + 3 * u ^ 2) ^ 2) u :=
      hnum.div hdenD hden
    have ha : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
    have hall : HasDerivAt g
        ((4 / 9 : ℝ) + ((25 / 9 : ℝ) * (5 + 3 * u ^ 2) - (25 / 9 : ℝ) * u * (6 * u)) / (5 + 3 * u ^ 2) ^ 2 -
          1 / (1 + u ^ 2)) u :=
      (h1.add hq).sub ha
    have heq : (4 / 9 : ℝ) + ((25 / 9 : ℝ) * (5 + 3 * u ^ 2) - (25 / 9 : ℝ) * u * (6 * u)) / (5 + 3 * u ^ 2) ^ 2 -
        1 / (1 + u ^ 2) = 4 * u ^ 6 / ((1 + u ^ 2) * (5 + 3 * u ^ 2) ^ 2) := by
      have h1u : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hden, h1u]
      ring
    rwa [heq] at hall
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u _ => by rw [(hg_deriv u).deriv]; positivity)
  have h0 : g 0 ≤ g t := hmono (Set.self_mem_Ici) ht ht
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h0
  dsimp only [g] at h0
  linarith

private theorem gchi1R_pos : 0 < gchi1R := by
  have hm2 := Kepler.Nli.Engines.OxCompact.mm2_bounds_real.1
  unfold gchi1R
  exact div_pos (mul_pos (by norm_num) (div_pos (by linarith) Real.pi_pos)) (by norm_num)

private theorem sqrt_mul_dihYPerm1_le_pade {x : Fin 6 → ℝ}
    (hy1 : 0 < x 1) (hD : 0 < deltaXY x) (hd5 : 0 < dXPartY 4 x) :
    Real.sqrt (deltaXY x) * dihYPerm 1 x ≤
      (8 / 9 : ℝ) * (x 1 * deltaXY x * (dXPartY 4 x)⁻¹) +
      (50 / 9 : ℝ) * (x 1 * deltaXY x * dXPartY 4 x *
        (5 * (dXPartY 4 x * dXPartY 4 x) + 12 * (x 1 * x 1 * deltaXY x))⁻¹) := by
  set D := deltaXY x
  set d5 := dXPartY 4 x
  have hD_perm : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = D := by
    unfold D deltaXY deltaX; ring
  have hd4_perm : deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) = d5 :=
    dXPartY_eq_dX4_4 x
  have hdih : dihYPerm 1 x = Real.arctan (2 * x 1 * Real.sqrt D / d5) := by
    change dihY (x 1) (x 2) (x 0) (x 4) (x 5) (x 3) = _
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 (by rwa [hD_perm]), hD_perm, hd4_perm]
    have hsq : Real.sqrt (4 * (x 1 * x 1) * D) = 2 * x 1 * Real.sqrt D := by
      rw [show 4 * (x 1 * x 1) * D = (2 * x 1) ^ 2 * D by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsq, ← div_eq_mul_inv, neg_div, Real.arctan_neg]
    have ht_pos : 0 < 2 * x 1 * Real.sqrt D / d5 := by positivity
    have hinv := Real.arctan_inv_of_pos ht_pos
    rw [inv_div] at hinv
    linarith
  rw [hdih]
  set t := 2 * x 1 * Real.sqrt D / d5
  have ht_nn : 0 ≤ t := by positivity
  have hpade := mul_le_mul_of_nonneg_left (arctan_le_pade32 ht_nn) (Real.sqrt_nonneg D)
  refine le_trans hpade (le_of_eq ?_)
  have hsD2 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  have hd5ne : d5 ≠ 0 := ne_of_gt hd5
  have hden1 : (5 + 3 * t ^ 2 : ℝ) ≠ 0 := by positivity
  have hden2 : (5 * (d5 * d5) + 12 * (x 1 * x 1 * D) : ℝ) ≠ 0 := by positivity
  have ht2 : t ^ 2 = 4 * (x 1 * x 1) * D / (d5 * d5) := by
    dsimp only [t]; rw [div_pow, mul_pow, mul_pow, hsD2]; ring
  have h1 : Real.sqrt D * ((4 / 9 : ℝ) * t) = (8 / 9 : ℝ) * (x 1 * D * d5⁻¹) := by
    dsimp only [t]
    calc Real.sqrt D * ((4 / 9 : ℝ) * (2 * x 1 * Real.sqrt D / d5))
        = (8 / 9 : ℝ) * (x 1 * (Real.sqrt D ^ 2) * d5⁻¹) := by ring
      _ = (8 / 9 : ℝ) * (x 1 * D * d5⁻¹) := by rw [hsD2]
  have h2 : Real.sqrt D * ((25 / 9 : ℝ) * t / (5 + 3 * t ^ 2)) =
      (50 / 9 : ℝ) * (x 1 * D * d5 * (5 * (d5 * d5) + 12 * (x 1 * x 1 * D))⁻¹) := by
    rw [ht2]; dsimp only [t]
    have h53 : 5 + 3 * (4 * (x 1 * x 1) * D / (d5 * d5)) =
        (5 * (d5 * d5) + 12 * (x 1 * x 1 * D)) / (d5 * d5) := by field_simp [hd5ne]; ring
    rw [h53]
    calc Real.sqrt D * ((25 / 9 : ℝ) * (2 * x 1 * Real.sqrt D / d5) /
          ((5 * (d5 * d5) + 12 * (x 1 * x 1 * D)) / (d5 * d5)))
        = (50 / 9 : ℝ) * (x 1 * (Real.sqrt D ^ 2) * d5 *
          (5 * (d5 * d5) + 12 * (x 1 * x 1 * D))⁻¹) := by field_simp [hd5ne, hden2]; ring
      _ = (50 / 9 : ℝ) * (x 1 * D * d5 * (5 * (d5 * d5) + 12 * (x 1 * x 1 * D))⁻¹) := by rw [hsD2]
  rw [mul_add, h1, h2]

/-! ## 2. Exact Target & Fold Soundness of `mkQPadeCFNodes` -/

noncomputable def qPadeCFTarget (x : Fin 6 → ℝ) : ℝ :=
  let diffC (k : Fin 6) : ℝ := restDerivCoef cfgXll k x * x 1 - restDerivCoef cfgXll 1 x * x k
  let upsA := upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5)
  let upsB := upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3)
  let alg :=
    x 1 * dXPartY 1 x * (1 / 12 : ℝ)
    + diffC 4 * x 4 * 2
    - (diffC 0 * x 0 * dXPartY 2 x + diffC 5 * x 5 * dXPartY 3 x) * upsA⁻¹ * 2
    - (diffC 2 * x 2 * dXPartY 0 x + diffC 3 * x 3 * dXPartY 5 x) * upsB⁻¹ * 2
  let D := deltaXY x
  let d5 := dXPartY 4 x
  let pDen := 5 * (d5 * d5) + 12 * (x 1 * x 1 * D)
  alg - gchi1R * ((8 / 9 : ℝ) * (x 1 * D * d5⁻¹) + (50 / 9 : ℝ) * (x 1 * D * d5 * pDen⁻¹))

theorem qPadeCFTarget_le_restDerivTarget {x : Fin 6 → ℝ}
    (hy1 : 0 < x 1) (hD : 0 < deltaXY x) (hd5 : 0 < dXPartY 4 x) :
    qPadeCFTarget x ≤ restDerivTarget 1 cfgXll x := by
  have hp := sqrt_mul_dihYPerm1_le_pade hy1 hD hd5
  have hg := gchi1R_pos
  have hmul := mul_le_mul_of_nonneg_left hp hg.le
  have htab : schlafliAxisTable 1 = (4, 0, 5, 2, 3, 2, 3, 0, 5) := rfl
  have h1v : ((1 : Fin 6) : Nat) = 1 := rfl
  have hf0 : fin6Of 0 = 0 := rfl
  have hf2 : fin6Of 2 = 2 := rfl
  have hf3 : fin6Of 3 = 3 := rfl
  have hf4 : fin6Of 4 = 4 := rfl
  have hf5 : fin6Of 5 = 5 := rfl
  have hgQ : (qrToQ cfgXll.gQ : ℝ) = 1 := by unfold cfgXll; simp only [qrToQ_def]; norm_num
  have hlm1 : cfgXll.lmMask 1 = true := rfl
  have hhb : cfgXll.hasBump = false := rfl
  unfold qPadeCFTarget restDerivTarget
  rw [htab]
  dsimp only
  rw [h1v, hf0, hf2, hf3, hf4, hf5, hgQ, hlm1, hhb]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]
  linarith

private theorem nthOptG_append_left {α : Type} : ∀ (m a : List α) (i : Nat),
    i < m.length → nthOptG (m ++ a) i = nthOptG m i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, a, i + 1, hi => nthOptG_append_left xs a i (Nat.lt_of_succ_lt_succ hi)

private theorem idxGetG_append_hi {α : Type} (m a : List α) (k : Nat)
    (hlo : a.length ≤ k) (hhi : k < m.length + a.length) :
    idxGetG (m ++ a) k = nthOptG m (m.length + a.length - 1 - k) := by
  unfold idxGetG
  rw [List.length_append]
  exact nthOptG_append_left m a _ (by omega)

private theorem get_head_ox {α : Type} (v : α) (m acc : List α) :
    idxGetG (v :: m ++ acc) (acc.length + m.length) = some v := by
  simp only [idxGetG, List.length_cons, List.length_append]
  rw [show m.length + 1 + acc.length - 1 - (acc.length + m.length) = 0 by omega]
  rfl

private theorem fold_qPadePrelude :
    ∃ (acc0 : List ((Fin 6 → ℝ) → ℝ)) (fS fD : (Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI qPadePreludeNodes [] = some acc0 ∧
      acc0.length = 50 ∧
      (∀ i : Fin 6, idxGetG acc0 i.val = some (fun x => x i)) ∧
      (∀ i : Fin 6, idxGetG acc0 (6 + i.val) = some (fun x => x i * x i)) ∧
      idxGetG acc0 14 = some (fun _ => (2 : ℝ)) ∧
      idxGetG acc0 15 = some (fun _ => (3 : ℝ)) ∧
      idxGetG acc0 16 = some (fun _ => (4 : ℝ)) ∧
      idxGetG acc0 21 = some (fun _ => gchi0R) ∧
      idxGetG acc0 22 = some (fun _ => gchi1R) ∧
      idxGetG acc0 27 = some fS ∧
      idxGetG acc0 47 = some fD ∧
      (∀ x, fS x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5) ∧
      (∀ x, fD x = deltaXY x) := by
  let yf : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i
  let xf : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i * x i
  obtain ⟨n23, h23⟩ := opaque_fn (fun x => xf 0 x + xf 1 x)
  obtain ⟨n24, h24⟩ := opaque_fn (fun x => n23 x + xf 2 x)
  obtain ⟨n25, h25⟩ := opaque_fn (fun x => xf 3 x + xf 4 x)
  obtain ⟨n26, h26⟩ := opaque_fn (fun x => n25 x + xf 5 x)
  obtain ⟨n27, h27⟩ := opaque_fn (fun x => n24 x + n26 x)
  obtain ⟨n28, h28⟩ := opaque_fn (fun x => xf 1 x + xf 2 x)
  obtain ⟨n29, h29⟩ := opaque_fn (fun x => n28 x - xf 3 x)
  obtain ⟨n30, h30⟩ := opaque_fn (fun x => xf 0 x + xf 2 x)
  obtain ⟨n31, h31⟩ := opaque_fn (fun x => n30 x - xf 4 x)
  obtain ⟨n32, h32⟩ := opaque_fn (fun x => n23 x - xf 5 x)
  obtain ⟨n33, h33⟩ := opaque_fn (fun x => xf 0 x * (4 : ℝ))
  obtain ⟨n34, h34⟩ := opaque_fn (fun x => xf 1 x * xf 2 x)
  obtain ⟨n35, h35⟩ := opaque_fn (fun x => n33 x * n34 x)
  obtain ⟨n36, h36⟩ := opaque_fn (fun x => n29 x * n29 x)
  obtain ⟨n37, h37⟩ := opaque_fn (fun x => xf 0 x * n36 x)
  obtain ⟨n38, h38⟩ := opaque_fn (fun x => n35 x - n37 x)
  obtain ⟨n39, h39⟩ := opaque_fn (fun x => n31 x * n31 x)
  obtain ⟨n40, h40⟩ := opaque_fn (fun x => xf 1 x * n39 x)
  obtain ⟨n41, h41⟩ := opaque_fn (fun x => n38 x - n40 x)
  obtain ⟨n42, h42⟩ := opaque_fn (fun x => n32 x * n32 x)
  obtain ⟨n43, h43⟩ := opaque_fn (fun x => xf 2 x * n42 x)
  obtain ⟨n44, h44⟩ := opaque_fn (fun x => n41 x - n43 x)
  obtain ⟨n45, h45⟩ := opaque_fn (fun x => n29 x * n31 x)
  obtain ⟨n46, h46⟩ := opaque_fn (fun x => n45 x * n32 x)
  obtain ⟨n47, h47⟩ := opaque_fn (fun x => n44 x + n46 x)
  set headAcc : List ((Fin 6 → ℝ) → ℝ) :=
    [n27, n26, n25, n24, n23,
     fun _ => gchi1R, fun _ => gchi0R, fun _ => 4 * mm1 / Real.pi, fun _ => 8 * mm1,
     fun _ => Real.pi / 4, fun _ => Real.pi / 2,
     fun _ => (4 : ℝ), fun _ => (3 : ℝ), fun _ => (2 : ℝ), fun _ => (1 : ℝ), fun _ => (0 : ℝ),
     xf 5, xf 4, xf 3, xf 2, xf 1, xf 0,
     yf 5, yf 4, yf 3, yf 2, yf 1, yf 0]
  set mDel : List ((Fin 6 → ℝ) → ℝ) :=
    [n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28]
  set acc0 : List ((Fin 6 → ℝ) → ℝ) := [fun _ => (0 : ℝ), fun _ => (0 : ℝ)] ++ (mDel ++ headAcc)
  have c0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have c1 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by simp only [qrToQ_def]; norm_num
  have c2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
  have c3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
  have c4 : (qrToQ ⟨4, 0⟩ : ℝ) = 4 := by simp only [qrToQ_def]; norm_num
  have hhead : FoldI evalOxFunI (qPadePreludeNodes.take 28) [] = some headAcc := by
    simp only [qPadePreludeNodes, List.take, FoldI, evalOxFunI, evalOxFun, mk2, mkc, mk7,
      idxGetG, nthOptG, List.length_cons, List.length_nil, c0, c1, c2, c3, c4, yf, xf,
      h23, h24, h25, h26, h27, headAcc]
    rfl
  have hdel : FoldI evalOxFunI ((qPadePreludeNodes.drop 28).take 20) headAcc = some (mDel ++ headAcc) := by
    have step1 := fun {nd : OxI.NNode 6} {a : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ}
      {ns : List (OxI.NNode 6)} {out}
      (hs : evalOxFunI a nd = some v) (hr : FoldI evalOxFunI ns (v :: a) = some out) => fold_cons_eq hs hr
    dsimp only [qPadePreludeNodes, List.drop, List.take]
    refine step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h28.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h29.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h30.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h31.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h32.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h33.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h34.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h35.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h36.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h37.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h38.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h39.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h40.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h41.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h42.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h43.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h44.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h45.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h46.symm)
      (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, headAcc]; exact congrArg some h47.symm)
        rfl)))))))))))))))))))
  have htail : FoldI evalOxFunI (qPadePreludeNodes.drop 48) (mDel ++ headAcc) = some acc0 := by
    dsimp only [qPadePreludeNodes, List.drop]
    simp only [FoldI, evalOxFunI, evalOxFun, mkc, c0, acc0]; rfl
  have hsplit : qPadePreludeNodes =
      qPadePreludeNodes.take 28 ++ ((qPadePreludeNodes.drop 28).take 20 ++ qPadePreludeNodes.drop 48) := by
    rfl
  have hfull : FoldI evalOxFunI qPadePreludeNodes [] = some acc0 := by
    rw [hsplit]
    exact fold_append_chain hhead (fold_append_chain hdel htail)
  have hS : ∀ x, n27 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 := by
    intro x; simp only [h27, h26, h25, h24, h23, xf]; ring
  have hD : ∀ x, n47 x = deltaXY x := by
    intro x
    simp only [h47, h46, h45, h44, h43, h42, h41, h40, h39, h38, h37, h36, h35, h34, h33,
      h32, h31, h30, h29, h28, h23, xf]
    unfold deltaXY deltaX; ring
  refine ⟨acc0, n27, n47, hfull, rfl,
    fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS, hD⟩

theorem mkQPadeCFNodes_vocab (tags : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkQPadeCFNodes tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  have h : ∀ nd ∈ mkQPadeCFNodes 0 [], nd.op ≤ 7 ∨ nd.op = 11 := by decide
  intro nd hnd
  exact h nd hnd

theorem fold_mkQPadeCFNodes (tags : Nat) (sqrts : List OxI.QR) :
    ∃ ff fs, FoldI evalOxFunI (mkQPadeCFNodes tags sqrts) [] = some (ff :: fs) ∧
      ∀ x, ff x = qPadeCFTarget x := by
  obtain ⟨acc0, fS, fD, hpre, hlen0, hy, hx, h14, h15, h16, h21, h22, h27, h47, hfS, hfD⟩ :=
    fold_qPadePrelude
  have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < 50 → idxGetG (m ++ acc0) idx = idxGetG acc0 idx :=
    fun m idx hi => idxGetG_append m acc0 idx (by omega)
  -- Fold dx0..dx5 (50..103) via `fold_restDx4Block`
  obtain ⟨fdx0, m0, hdx0, hl0, hf0⟩ := fold_restDx4Block acc0 (hx 3) (hx 2) (hx 4) (hx 0) (hx 5) (hx 1)
    h27 h14 h15 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a1 := fdx0 :: m0 ++ acc0
  have hla1 : a1.length = 59 := by simp [a1, hlen0]; simp at hl0; omega
  have go1 : ∀ idx < 50, idxGetG a1 idx = idxGetG acc0 idx := fun idx hi => go0 (fdx0 :: m0) idx hi
  obtain ⟨fdx1, m1, hdx1, hl1, hf1⟩ := fold_restDx4Block a1
    (by rw [go1 10 (by omega)]; exact hx 4) (by rw [go1 6 (by omega)]; exact hx 0)
    (by rw [go1 11 (by omega)]; exact hx 5) (by rw [go1 7 (by omega)]; exact hx 1)
    (by rw [go1 9 (by omega)]; exact hx 3) (by rw [go1 8 (by omega)]; exact hx 2)
    (by rw [go1 27 (by omega)]; exact h27) (by rw [go1 14 (by omega)]; exact h14)
    (by rw [go1 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a2 := fdx1 :: m1 ++ a1
  have hla2 : a2.length = 68 := by simp [a2, hla1]; simp at hl1; omega
  have go2 : ∀ idx < 59, idxGetG a2 idx = idxGetG a1 idx := fun idx hi => idxGetG_append (fdx1 :: m1) a1 idx (by omega)
  obtain ⟨fdx2, m2, hdx2, hl2, hf2⟩ := fold_restDx4Block a2
    (by rw [go2 11 (by omega), go1 11 (by omega)]; exact hx 5)
    (by rw [go2 6 (by omega), go1 6 (by omega)]; exact hx 0)
    (by rw [go2 10 (by omega), go1 10 (by omega)]; exact hx 4)
    (by rw [go2 8 (by omega), go1 8 (by omega)]; exact hx 2)
    (by rw [go2 9 (by omega), go1 9 (by omega)]; exact hx 3)
    (by rw [go2 7 (by omega), go1 7 (by omega)]; exact hx 1)
    (by rw [go2 27 (by omega), go1 27 (by omega)]; exact h27)
    (by rw [go2 14 (by omega), go1 14 (by omega)]; exact h14)
    (by rw [go2 15 (by omega), go1 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a3 := fdx2 :: m2 ++ a2
  have hla3 : a3.length = 77 := by simp [a3, hla2]; simp at hl2; omega
  have go3 : ∀ idx < 68, idxGetG a3 idx = idxGetG a2 idx := fun idx hi => idxGetG_append (fdx2 :: m2) a2 idx (by omega)
  obtain ⟨fdx3, m3, hdx3, hl3, hf3⟩ := fold_restDx4Block a3
    (by rw [go3 6 (by omega), go2 6 (by omega), go1 6 (by omega)]; exact hx 0)
    (by rw [go3 7 (by omega), go2 7 (by omega), go1 7 (by omega)]; exact hx 1)
    (by rw [go3 8 (by omega), go2 8 (by omega), go1 8 (by omega)]; exact hx 2)
    (by rw [go3 9 (by omega), go2 9 (by omega), go1 9 (by omega)]; exact hx 3)
    (by rw [go3 10 (by omega), go2 10 (by omega), go1 10 (by omega)]; exact hx 4)
    (by rw [go3 11 (by omega), go2 11 (by omega), go1 11 (by omega)]; exact hx 5)
    (by rw [go3 27 (by omega), go2 27 (by omega), go1 27 (by omega)]; exact h27)
    (by rw [go3 14 (by omega), go2 14 (by omega), go1 14 (by omega)]; exact h14)
    (by rw [go3 15 (by omega), go2 15 (by omega), go1 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a4 := fdx3 :: m3 ++ a3
  have hla4 : a4.length = 86 := by simp [a4, hla3]; simp at hl3; omega
  have go4 : ∀ idx < 77, idxGetG a4 idx = idxGetG a3 idx := fun idx hi => idxGetG_append (fdx3 :: m3) a3 idx (by omega)
  obtain ⟨fdx4, m4, hdx4, hl4, hf4⟩ := fold_restDx4Block a4
    (by rw [go4 7 (by omega), go3 7 (by omega), go2 7 (by omega), go1 7 (by omega)]; exact hx 1)
    (by rw [go4 8 (by omega), go3 8 (by omega), go2 8 (by omega), go1 8 (by omega)]; exact hx 2)
    (by rw [go4 6 (by omega), go3 6 (by omega), go2 6 (by omega), go1 6 (by omega)]; exact hx 0)
    (by rw [go4 10 (by omega), go3 10 (by omega), go2 10 (by omega), go1 10 (by omega)]; exact hx 4)
    (by rw [go4 11 (by omega), go3 11 (by omega), go2 11 (by omega), go1 11 (by omega)]; exact hx 5)
    (by rw [go4 9 (by omega), go3 9 (by omega), go2 9 (by omega), go1 9 (by omega)]; exact hx 3)
    (by rw [go4 27 (by omega), go3 27 (by omega), go2 27 (by omega), go1 27 (by omega)]; exact h27)
    (by rw [go4 14 (by omega), go3 14 (by omega), go2 14 (by omega), go1 14 (by omega)]; exact h14)
    (by rw [go4 15 (by omega), go3 15 (by omega), go2 15 (by omega), go1 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a5 := fdx4 :: m4 ++ a4
  have hla5 : a5.length = 95 := by simp [a5, hla4]; simp at hl4; omega
  have go5 : ∀ idx < 86, idxGetG a5 idx = idxGetG a4 idx := fun idx hi => idxGetG_append (fdx4 :: m4) a4 idx (by omega)
  obtain ⟨fdx5, m5, hdx5, hl5, hf5⟩ := fold_restDx4Block a5
    (by rw [go5 8 (by omega), go4 8 (by omega), go3 8 (by omega), go2 8 (by omega), go1 8 (by omega)]; exact hx 2)
    (by rw [go5 6 (by omega), go4 6 (by omega), go3 6 (by omega), go2 6 (by omega), go1 6 (by omega)]; exact hx 0)
    (by rw [go5 7 (by omega), go4 7 (by omega), go3 7 (by omega), go2 7 (by omega), go1 7 (by omega)]; exact hx 1)
    (by rw [go5 11 (by omega), go4 11 (by omega), go3 11 (by omega), go2 11 (by omega), go1 11 (by omega)]; exact hx 5)
    (by rw [go5 9 (by omega), go4 9 (by omega), go3 9 (by omega), go2 9 (by omega), go1 9 (by omega)]; exact hx 3)
    (by rw [go5 10 (by omega), go4 10 (by omega), go3 10 (by omega), go2 10 (by omega), go1 10 (by omega)]; exact hx 4)
    (by rw [go5 27 (by omega), go4 27 (by omega), go3 27 (by omega), go2 27 (by omega), go1 27 (by omega)]; exact h27)
    (by rw [go5 14 (by omega), go4 14 (by omega), go3 14 (by omega), go2 14 (by omega), go1 14 (by omega)]; exact h14)
    (by rw [go5 15 (by omega), go4 15 (by omega), go3 15 (by omega), go2 15 (by omega), go1 15 (by omega)]; exact h15)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set a6 := fdx5 :: m5 ++ a5
  have hla6 : a6.length = 104 := by simp [a6, hla5]; simp at hl5; omega
  have go6 : ∀ idx < 95, idxGetG a6 idx = idxGetG a5 idx := fun idx hi => idxGetG_append (fdx5 :: m5) a5 idx (by omega)
  have ga6_0 : ∀ idx < 50, idxGetG a6 idx = idxGetG acc0 idx := fun idx hi => by
    rw [go6 idx (by omega), go5 idx (by omega), go4 idx (by omega), go3 idx (by omega),
        go2 idx (by omega), go1 idx (by omega)]
  have gdx0 : idxGetG a6 58 = some fdx0 := by
    rw [go6 58 (by omega), go5 58 (by omega), go4 58 (by omega), go3 58 (by omega), go2 58 (by omega)]
    have : 58 = acc0.length + m0.length := by simp at hl0; omega
    rw [this]; exact get_head_ox fdx0 m0 acc0
  have gdx1 : idxGetG a6 67 = some fdx1 := by
    rw [go6 67 (by omega), go5 67 (by omega), go4 67 (by omega), go3 67 (by omega)]
    have : 67 = a1.length + m1.length := by simp at hl1; omega
    rw [this]; exact get_head_ox fdx1 m1 a1
  have gdx2 : idxGetG a6 76 = some fdx2 := by
    rw [go6 76 (by omega), go5 76 (by omega), go4 76 (by omega)]
    have : 76 = a2.length + m2.length := by simp at hl2; omega
    rw [this]; exact get_head_ox fdx2 m2 a2
  have gdx3 : idxGetG a6 85 = some fdx3 := by
    rw [go6 85 (by omega), go5 85 (by omega)]
    have : 85 = a3.length + m3.length := by simp at hl3; omega
    rw [this]; exact get_head_ox fdx3 m3 a3
  have gdx4 : idxGetG a6 94 = some fdx4 := by
    rw [go6 94 (by omega)]
    have : 94 = a4.length + m4.length := by simp at hl4; omega
    rw [this]; exact get_head_ox fdx4 m4 a4
  have gdx5 : idxGetG a6 103 = some fdx5 := by
    have : 103 = a5.length + m5.length := by simp at hl5; omega
    rw [this]; exact get_head_ox fdx5 m5 a5
  -- Fold csts (104..107) + 5 diffC blocks (108..130) = 27 concrete nodes
  have hq1 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by simp only [qrToQ_def]; norm_num
  have hq63 : (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 := by simp only [qrToQ_def]; norm_num
  have hq0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have hq12 : (qrToQ ⟨1, 11⟩ : ℝ) = 1 / 12 := by simp only [qrToQ_def]; norm_num
  have hq5 : (qrToQ ⟨5, 0⟩ : ℝ) = 5 := by simp only [qrToQ_def]; norm_num
  have hq12i : (qrToQ ⟨12, 0⟩ : ℝ) = 12 := by simp only [qrToQ_def]; norm_num
  have hq89 : (qrToQ ⟨8, 8⟩ : ℝ) = 8 / 9 := by simp only [qrToQ_def]; norm_num
  have hq509 : (qrToQ ⟨50, 8⟩ : ℝ) = 50 / 9 := by simp only [qrToQ_def]; norm_num
  -- Use `opaque_fn` for the 5 diffC outputs and fold midBlock (27 nodes) cleanly
  let midNodes : List (OxI.NNode 6) :=
    [mkc ⟨1, 0⟩, mkc ⟨63, 24⟩, mkc ⟨0, 0⟩, mkc ⟨1, 11⟩] ++
    (diffCBlock cfgXll 1 4 104 105 106 108).1 ++
    (diffCBlock cfgXll 1 0 104 105 106 111).1 ++
    (diffCBlock cfgXll 1 5 104 105 106 118).1 ++
    (diffCBlock cfgXll 1 2 104 105 106 121).1 ++
    (diffCBlock cfgXll 1 3 104 105 106 124).1
  have hmid_step : ∀ (a : List ((Fin 6 → ℝ) → ℝ)),
      a.length = 104 →
      (∀ i : Fin 6, idxGetG a i.val = some (fun x => x i)) →
      idxGetG a 21 = some (fun _ => gchi0R) →
      idxGetG a 22 = some (fun _ => gchi1R) →
      ∃ (mMid : List ((Fin 6 → ℝ) → ℝ)) (fd4 fd0 fd5 fd2 fd3 : (Fin 6 → ℝ) → ℝ),
        FoldI evalOxFunI midNodes a = some (mMid ++ a) ∧
        mMid.length = 27 ∧
        idxGetG (mMid ++ a) 107 = some (fun _ => (1 / 12 : ℝ)) ∧
        idxGetG (mMid ++ a) 110 = some fd4 ∧
        idxGetG (mMid ++ a) 117 = some fd0 ∧
        idxGetG (mMid ++ a) 120 = some fd5 ∧
        idxGetG (mMid ++ a) 123 = some fd2 ∧
        idxGetG (mMid ++ a) 130 = some fd3 ∧
        (∀ x, fd4 x = gchi0R * 1 * (x 4 - x 1)) ∧
        (∀ x, fd0 x = 1 * (gchi0R * (x 0 - x 1) + gchi1R * x 1 * (x 0 - 63 / 25))) ∧
        (∀ x, fd5 x = gchi0R * 1 * (x 5 - x 1)) ∧
        (∀ x, fd2 x = gchi0R * 1 * (x 2 - x 1)) ∧
        (∀ x, fd3 x = 1 * (gchi0R * (x 3 - x 1) + gchi1R * x 1 * (x 3 - 63 / 25))) := by
    intro a hla hya h21a h22a
    have hidx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), k < 104 → idxGetG (m ++ a) k = idxGetG a k :=
      fun m k hk => idxGetG_append m a k (by omega)
    have hidx_fin : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (i : Fin 6),
        idxGetG (m ++ a) i.val = some (fun x => x i) := fun m i => by
      rw [hidx m i.val (by omega), hya i]
    have hget : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), 104 ≤ k → k < m.length + 104 →
        idxGetG (m ++ a) k = nthOptG m (m.length + 104 - 1 - k) := fun m k h1 h2 => by
      rw [← hla]; exact idxGetG_append_hi m a k (by omega) (by omega)
    -- Evaluate all 27 nodes symbolically!
    let c104 : (Fin 6 → ℝ) → ℝ := fun _ => (1 : ℝ)
    let c105 : (Fin 6 → ℝ) → ℝ := fun _ => (63 / 25 : ℝ)
    let c106 : (Fin 6 → ℝ) → ℝ := fun _ => (0 : ℝ)
    let c107 : (Fin 6 → ℝ) → ℝ := fun _ => (1 / 12 : ℝ)
    let n108 : (Fin 6 → ℝ) → ℝ := fun _ => gchi0R * 1
    let n109 : (Fin 6 → ℝ) → ℝ := fun x => x 4 - x 1
    let n110 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R * 1 * (x 4 - x 1)
    let n111 : (Fin 6 → ℝ) → ℝ := fun x => x 0 - x 1
    let n112 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R * (x 0 - x 1)
    let n113 : (Fin 6 → ℝ) → ℝ := fun x => gchi1R * x 1
    let n114 : (Fin 6 → ℝ) → ℝ := fun x => x 0 - 63 / 25
    let n115 : (Fin 6 → ℝ) → ℝ := fun x => gchi1R * x 1 * (x 0 - 63 / 25)
    let n116 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R * (x 0 - x 1) + gchi1R * x 1 * (x 0 - 63 / 25)
    let n117 : (Fin 6 → ℝ) → ℝ := fun x => 1 * (gchi0R * (x 0 - x 1) + gchi1R * x 1 * (x 0 - 63 / 25))
    let n118 : (Fin 6 → ℝ) → ℝ := fun _ => gchi0R * 1
    let n119 : (Fin 6 → ℝ) → ℝ := fun x => x 5 - x 1
    let n120 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R * 1 * (x 5 - x 1)
    let n121 : (Fin 6 → ℝ) → ℝ := fun _ => gchi0R * 1
    let n122 : (Fin 6 → ℝ) → ℝ := fun x => x 2 - x 1
    let n123 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R * 1 * (x 2 - x 1)
    let n124 : (Fin 6 → ℝ) → ℝ := fun x => x 3 - x 1
    let n125 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R * (x 3 - x 1)
    let n126 : (Fin 6 → ℝ) → ℝ := fun x => gchi1R * x 1
    let n127 : (Fin 6 → ℝ) → ℝ := fun x => x 3 - 63 / 25
    let n128 : (Fin 6 → ℝ) → ℝ := fun x => gchi1R * x 1 * (x 3 - 63 / 25)
    let n129 : (Fin 6 → ℝ) → ℝ := fun x => gchi0R * (x 3 - x 1) + gchi1R * x 1 * (x 3 - 63 / 25)
    let n130 : (Fin 6 → ℝ) → ℝ := fun x => 1 * (gchi0R * (x 3 - x 1) + gchi1R * x 1 * (x 3 - 63 / 25))
    let mMid : List ((Fin 6 → ℝ) → ℝ) :=
      [n130, n129, n128, n127, n126, n125, n124,
       n123, n122, n121, n120, n119, n118,
       n117, n116, n115, n114, n113, n112, n111,
       n110, n109, n108, c107, c106, c105, c104]
    have hfold : FoldI evalOxFunI midNodes a = some (mMid ++ a) := by
      have step : ∀ {nd : OxI.NNode 6} {m : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ}
          {ns : List (OxI.NNode 6)} {out},
          evalOxFunI (m ++ a) nd = some v →
          FoldI evalOxFunI ns ((v :: m) ++ a) = some out →
          FoldI evalOxFunI (nd :: ns) (m ++ a) = some out :=
        fun hs hr => fold_cons_eq hs hr
      dsimp only [midNodes, diffCBlock, cfgXll, vec6]
      norm_num only
      simp only [List.cons_append, List.nil_append, Bool.and_true, Bool.not_false, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_iff_ne, ne_eq,
        not_true_eq_false, Bool.and_false]
      rw [show a = [] ++ a from rfl]
      -- Step through all 27 nodes
      refine step (by simp [evalOxFunI, evalOxFun, mkc, c104])
        (step (by simp only [evalOxFunI, evalOxFun, mkc, c105]; congr 1; funext _; norm_num [qrToQ_def])
        (step (by simp [evalOxFunI, evalOxFun, mkc, c106])
        (step (by simp only [evalOxFunI, evalOxFun, mkc, c107]; congr 1; funext _; norm_num [qrToQ_def])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx _ 21 (by decide), h21a, hget _ 104 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx_fin _ 4, hidx_fin _ 1])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 108 (by decide) (by simp), hget _ 109 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx_fin _ 0, hidx_fin _ 1])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx _ 21 (by decide), h21a, hget _ 111 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx _ 22 (by decide), h22a, hidx_fin _ 1])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx_fin _ 0, hget _ 105 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 113 (by decide) (by simp), hget _ 114 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 112 (by decide) (by simp), hget _ 115 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 104 (by decide) (by simp), hget _ 116 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx _ 21 (by decide), h21a, hget _ 104 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx_fin _ 5, hidx_fin _ 1])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 118 (by decide) (by simp), hget _ 119 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx _ 21 (by decide), h21a, hget _ 104 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx_fin _ 2, hidx_fin _ 1])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 121 (by decide) (by simp), hget _ 122 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx_fin _ 3, hidx_fin _ 1])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx _ 21 (by decide), h21a, hget _ 124 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx _ 22 (by decide), h22a, hidx_fin _ 1])
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hidx_fin _ 3, hget _ 105 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 126 (by decide) (by simp), hget _ 127 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 125 (by decide) (by simp), hget _ 128 (by decide) (by simp)]; rfl)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]
                  rw [hget _ 104 (by decide) (by simp), hget _ 129 (by decide) (by simp)]; rfl)
          rfl))))))))))))))))))))))))))
    refine ⟨mMid, n110, n117, n120, n123, n130, hfold, rfl,
      by rw [hget _ 107 (by decide) (by simp [mMid])]; rfl,
      by rw [hget _ 110 (by decide) (by simp [mMid])]; rfl,
      by rw [hget _ 117 (by decide) (by simp [mMid])]; rfl,
      by rw [hget _ 120 (by decide) (by simp [mMid])]; rfl,
      by rw [hget _ 123 (by decide) (by simp [mMid])]; rfl,
      by rw [hget _ 130 (by decide) (by simp [mMid])]; rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨mMid, fd4, fd0, fd5, fd2, fd3, hmid, hlMid, g107, g110, g117, g120, g123, g130,
          hfd4, hfd0, hfd5, hfd2, hfd3⟩ :=
    hmid_step a6 hla6 (fun i => by rw [ga6_0 i.val (by omega)]; exact hy i)
      (by rw [ga6_0 21 (by omega)]; exact h21) (by rw [ga6_0 22 (by omega)]; exact h22)
  set a7 := mMid ++ a6
  have hla7 : a7.length = 131 := by simp [a7, hlMid, hla6]
  have go7 : ∀ idx < 104, idxGetG a7 idx = idxGetG a6 idx := fun idx hi => idxGetG_append mMid a6 idx (by omega)
  -- Fold upsA (131..136) and upsB (137..142) via `fold_restUpsBlock`
  obtain ⟨fuA, muA, huA, hluA, hfuA⟩ := fold_restUpsBlock a7
    (by rw [go7 7 (by omega), ga6_0 7 (by omega)]; exact hx 1)
    (by rw [go7 6 (by omega), ga6_0 6 (by omega)]; exact hx 0)
    (by rw [go7 11 (by omega), ga6_0 11 (by omega)]; exact hx 5)
    (by rw [go7 16 (by omega), ga6_0 16 (by omega)]; exact h16)
    (by omega) (by omega) (by omega) (by omega)
  set a8 := fuA :: muA ++ a7
  have hla8 : a8.length = 137 := by simp [a8, hla7]; simp at hluA; omega
  have go8 : ∀ idx < 131, idxGetG a8 idx = idxGetG a7 idx := fun idx hi => idxGetG_append (fuA :: muA) a7 idx (by omega)
  obtain ⟨fuB, muB, huB, hluB, hfuB⟩ := fold_restUpsBlock a8
    (by rw [go8 7 (by omega), go7 7 (by omega), ga6_0 7 (by omega)]; exact hx 1)
    (by rw [go8 8 (by omega), go7 8 (by omega), ga6_0 8 (by omega)]; exact hx 2)
    (by rw [go8 9 (by omega), go7 9 (by omega), ga6_0 9 (by omega)]; exact hx 3)
    (by rw [go8 16 (by omega), go7 16 (by omega), ga6_0 16 (by omega)]; exact h16)
    (by omega) (by omega) (by omega) (by omega)
  set a9 := fuB :: muB ++ a8
  have hla9 : a9.length = 143 := by simp [a9, hla8]; simp at hluB; omega
  have go9 : ∀ idx < 137, idxGetG a9 idx = idxGetG a8 idx := fun idx hi => idxGetG_append (fuB :: muB) a8 idx (by omega)
  have ga9_6 : ∀ idx < 104, idxGetG a9 idx = idxGetG a6 idx := fun idx hi => by
    rw [go9 idx (by omega), go8 idx (by omega), go7 idx (by omega)]
  have ga9_7 : ∀ idx < 131, idxGetG a9 idx = idxGetG a7 idx := fun idx hi => by
    rw [go9 idx (by omega), go8 idx (by omega)]
  have guA : idxGetG a9 136 = some fuA := by
    rw [go9 136 (by omega)]
    have : 136 = a7.length + muA.length := by simp at hluA; omega
    rw [this]; exact get_head_ox fuA muA a7
  have guB : idxGetG a9 142 = some fuB := by
    have : 142 = a8.length + muB.length := by simp at hluB; omega
    rw [this]; exact get_head_ox fuB muB a8
  -- Fold algBlk (143..165) + padeBlk (166..185) = 43 nodes
  let tailNodes : List (OxI.NNode 6) :=
    [ mk2 4 1 67, mk2 4 143 107, mk2 4 110 4, mk2 4 145 14, mk2 2 144 146,
      mk2 4 117 0, mk2 4 148 76, mk2 4 120 5, mk2 4 150 85, mk2 2 149 151,
      mk2 5 136 0, mk2 4 152 153, mk2 4 154 14, mk2 3 147 155,
      mk2 4 123 2, mk2 4 157 58, mk2 4 130 3, mk2 4 159 103, mk2 2 158 160,
      mk2 5 142 0, mk2 4 161 162, mk2 4 163 14, mk2 3 156 164,
      mk2 5 94 0, mk2 4 94 94, mkc ⟨5, 0⟩, mk2 4 168 167, mk2 4 7 47,
      mkc ⟨12, 0⟩, mk2 4 171 170, mk2 2 169 172, mk2 5 173 0,
      mk2 4 1 47, mk2 4 175 166, mkc ⟨8, 8⟩, mk2 4 177 176,
      mk2 4 175 94, mk2 4 179 174, mkc ⟨50, 8⟩, mk2 4 181 180,
      mk2 2 178 182, mk2 4 22 183, mk2 3 165 184 ]
  have htail_step : ∃ ff mTail,
      FoldI evalOxFunI tailNodes a9 = some (ff :: mTail ++ a9) ∧
      ∀ x, ff x =
        (x 1 * fdx1 x * (1 / 12 : ℝ) + fd4 x * x 4 * 2
          - (fd0 x * x 0 * fdx2 x + fd5 x * x 5 * fdx3 x) * (fuA x)⁻¹ * 2
          - (fd2 x * x 2 * fdx0 x + fd3 x * x 3 * fdx5 x) * (fuB x)⁻¹ * 2) -
        gchi1R * ((8 / 9 : ℝ) * (x 1 * fD x * (fdx4 x)⁻¹) +
          (50 / 9 : ℝ) * (x 1 * fD x * fdx4 x * (5 * (fdx4 x * fdx4 x) + 12 * (x 1 * x 1 * fD x))⁻¹)) := by
    have hidx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), k < 143 → idxGetG (m ++ a9) k = idxGetG a9 k :=
      fun m k hk => idxGetG_append m a9 k (by omega)
    have hget : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (k : Nat), 143 ≤ k → k < m.length + 143 →
        idxGetG (m ++ a9) k = nthOptG m (m.length + 143 - 1 - k) := fun m k h1 h2 => by
      rw [← hla9]; exact idxGetG_append_hi m a9 k (by omega) (by omega)
    have gy : ∀ i : Fin 6, idxGetG a9 i.val = some (fun x => x i) := fun i => by
      rw [ga9_6 i.val (by omega), ga6_0 i.val (by omega)]; exact hy i
    have gy0 : idxGetG a9 0 = some (fun x => x 0) := gy 0
    have gy1 : idxGetG a9 1 = some (fun x => x 1) := gy 1
    have gy2 : idxGetG a9 2 = some (fun x => x 2) := gy 2
    have gy3 : idxGetG a9 3 = some (fun x => x 3) := gy 3
    have gy4 : idxGetG a9 4 = some (fun x => x 4) := gy 4
    have gy5 : idxGetG a9 5 = some (fun x => x 5) := gy 5
    have gx1 : idxGetG a9 7 = some (fun x => x 1 * x 1) := by
      rw [ga9_6 7 (by omega), ga6_0 7 (by omega)]; exact hx 1
    have g14 : idxGetG a9 14 = some (fun _ => (2 : ℝ)) := by
      rw [ga9_6 14 (by omega), ga6_0 14 (by omega)]; exact h14
    have g22 : idxGetG a9 22 = some (fun _ => gchi1R) := by
      rw [ga9_6 22 (by omega), ga6_0 22 (by omega)]; exact h22
    have g47 : idxGetG a9 47 = some fD := by
      rw [ga9_6 47 (by omega), ga6_0 47 (by omega)]; exact h47
    have gd0 : idxGetG a9 58 = some fdx0 := by rw [ga9_6 58 (by omega)]; exact gdx0
    have gd1 : idxGetG a9 67 = some fdx1 := by rw [ga9_6 67 (by omega)]; exact gdx1
    have gd2 : idxGetG a9 76 = some fdx2 := by rw [ga9_6 76 (by omega)]; exact gdx2
    have gd3 : idxGetG a9 85 = some fdx3 := by rw [ga9_6 85 (by omega)]; exact gdx3
    have gd4 : idxGetG a9 94 = some fdx4 := by rw [ga9_6 94 (by omega)]; exact gdx4
    have gd5 : idxGetG a9 103 = some fdx5 := by rw [ga9_6 103 (by omega)]; exact gdx5
    have g107' : idxGetG a9 107 = some (fun _ => (1 / 12 : ℝ)) := by rw [ga9_7 107 (by omega)]; exact g107
    have g110' : idxGetG a9 110 = some fd4 := by rw [ga9_7 110 (by omega)]; exact g110
    have g117' : idxGetG a9 117 = some fd0 := by rw [ga9_7 117 (by omega)]; exact g117
    have g120' : idxGetG a9 120 = some fd5 := by rw [ga9_7 120 (by omega)]; exact g120
    have g123' : idxGetG a9 123 = some fd2 := by rw [ga9_7 123 (by omega)]; exact g123
    have g130' : idxGetG a9 130 = some fd3 := by rw [ga9_7 130 (by omega)]; exact g130
    obtain ⟨n143, h143⟩ := opaque_fn (fun x => x 1 * fdx1 x)
    obtain ⟨n144, h144⟩ := opaque_fn (fun x => n143 x * (1 / 12 : ℝ))
    obtain ⟨n145, h145⟩ := opaque_fn (fun x => fd4 x * x 4)
    obtain ⟨n146, h146⟩ := opaque_fn (fun x => n145 x * 2)
    obtain ⟨n147, h147⟩ := opaque_fn (fun x => n144 x + n146 x)
    obtain ⟨n148, h148⟩ := opaque_fn (fun x => fd0 x * x 0)
    obtain ⟨n149, h149⟩ := opaque_fn (fun x => n148 x * fdx2 x)
    obtain ⟨n150, h150⟩ := opaque_fn (fun x => fd5 x * x 5)
    obtain ⟨n151, h151⟩ := opaque_fn (fun x => n150 x * fdx3 x)
    obtain ⟨n152, h152⟩ := opaque_fn (fun x => n149 x + n151 x)
    obtain ⟨n153, h153⟩ := opaque_fn (fun x => (fuA x)⁻¹)
    obtain ⟨n154, h154⟩ := opaque_fn (fun x => n152 x * n153 x)
    obtain ⟨n155, h155⟩ := opaque_fn (fun x => n154 x * 2)
    obtain ⟨n156, h156⟩ := opaque_fn (fun x => n147 x - n155 x)
    obtain ⟨n157, h157⟩ := opaque_fn (fun x => fd2 x * x 2)
    obtain ⟨n158, h158⟩ := opaque_fn (fun x => n157 x * fdx0 x)
    obtain ⟨n159, h159⟩ := opaque_fn (fun x => fd3 x * x 3)
    obtain ⟨n160, h160⟩ := opaque_fn (fun x => n159 x * fdx5 x)
    obtain ⟨n161, h161⟩ := opaque_fn (fun x => n158 x + n160 x)
    obtain ⟨n162, h162⟩ := opaque_fn (fun x => (fuB x)⁻¹)
    obtain ⟨n163, h163⟩ := opaque_fn (fun x => n161 x * n162 x)
    obtain ⟨n164, h164⟩ := opaque_fn (fun x => n163 x * 2)
    obtain ⟨n165, h165⟩ := opaque_fn (fun x => n156 x - n164 x)
    obtain ⟨n166, h166⟩ := opaque_fn (fun x => (fdx4 x)⁻¹)
    obtain ⟨n167, h167⟩ := opaque_fn (fun x => fdx4 x * fdx4 x)
    obtain ⟨n168, h168⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (5 : ℝ))
    obtain ⟨n169, h169⟩ := opaque_fn (fun x => n168 x * n167 x)
    obtain ⟨n170, h170⟩ := opaque_fn (fun x => x 1 * x 1 * fD x)
    obtain ⟨n171, h171⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (12 : ℝ))
    obtain ⟨n172, h172⟩ := opaque_fn (fun x => n171 x * n170 x)
    obtain ⟨n173, h173⟩ := opaque_fn (fun x => n169 x + n172 x)
    obtain ⟨n174, h174⟩ := opaque_fn (fun x => (n173 x)⁻¹)
    obtain ⟨n175, h175⟩ := opaque_fn (fun x => x 1 * fD x)
    obtain ⟨n176, h176⟩ := opaque_fn (fun x => n175 x * n166 x)
    obtain ⟨n177, h177⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (8 / 9 : ℝ))
    obtain ⟨n178, h178⟩ := opaque_fn (fun x => n177 x * n176 x)
    obtain ⟨n179, h179⟩ := opaque_fn (fun x => n175 x * fdx4 x)
    obtain ⟨n180, h180⟩ := opaque_fn (fun x => n179 x * n174 x)
    obtain ⟨n181, h181⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (50 / 9 : ℝ))
    obtain ⟨n182, h182⟩ := opaque_fn (fun x => n181 x * n180 x)
    obtain ⟨n183, h183⟩ := opaque_fn (fun x => n178 x + n182 x)
    obtain ⟨n184, h184⟩ := opaque_fn (fun x => gchi1R * n183 x)
    obtain ⟨n185, h185⟩ := opaque_fn (fun x => n165 x - n184 x)
    have step : ∀ {nd : OxI.NNode 6} {m : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ}
        {ns : List (OxI.NNode 6)} {out},
        evalOxFunI (m ++ a9) nd = some v →
        FoldI evalOxFunI ns ((v :: m) ++ a9) = some out →
        FoldI evalOxFunI (nd :: ns) (m ++ a9) = some out :=
      fun hs hr => fold_cons_eq hs hr
    refine ⟨n185, [n184, n183, n182, n181, n180, n179, n178, n177, n176, n175, n174, n173, n172,
      n171, n170, n169, n168, n167, n166, n165, n164, n163, n162, n161, n160, n159, n158, n157,
      n156, n155, n154, n153, n152, n151, n150, n149, n148, n147, n146, n145, n144, n143], ?_, ?_⟩
    · dsimp only [tailNodes]
      rw [show a9 = [] ++ a9 from rfl]
      refine step (by simp only [evalOxFunI, evalOxFun, mk2, List.nil_append]; rw [gy1, gd1]; exact congrArg some h143.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 143 (by decide) (by simp), hidx _ 107 (by decide), g107']; exact congrArg some h144.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 110 (by decide), g110', hidx _ 4 (by decide), gy4]; exact congrArg some h145.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 145 (by decide) (by simp), hidx _ 14 (by decide), g14]; exact congrArg some h146.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 144 (by decide) (by simp), hget _ 146 (by decide) (by simp)]; exact congrArg some h147.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 117 (by decide), g117', hidx _ 0 (by decide), gy0]; exact congrArg some h148.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 148 (by decide) (by simp), hidx _ 76 (by decide), gd2]; exact congrArg some h149.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 120 (by decide), g120', hidx _ 5 (by decide), gy5]; exact congrArg some h150.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 150 (by decide) (by simp), hidx _ 85 (by decide), gd3]; exact congrArg some h151.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 149 (by decide) (by simp), hget _ 151 (by decide) (by simp)]; exact congrArg some h152.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 136 (by decide), guA]; exact congrArg some h153.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 152 (by decide) (by simp), hget _ 153 (by decide) (by simp)]; exact congrArg some h154.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 154 (by decide) (by simp), hidx _ 14 (by decide), g14]; exact congrArg some h155.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 147 (by decide) (by simp), hget _ 155 (by decide) (by simp)]; exact congrArg some h156.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 123 (by decide), g123', hidx _ 2 (by decide), gy2]; exact congrArg some h157.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 157 (by decide) (by simp), hidx _ 58 (by decide), gd0]; exact congrArg some h158.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 130 (by decide), g130', hidx _ 3 (by decide), gy3]; exact congrArg some h159.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 159 (by decide) (by simp), hidx _ 103 (by decide), gd5]; exact congrArg some h160.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 158 (by decide) (by simp), hget _ 160 (by decide) (by simp)]; exact congrArg some h161.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 142 (by decide), guB]; exact congrArg some h162.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 161 (by decide) (by simp), hget _ 162 (by decide) (by simp)]; exact congrArg some h163.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 163 (by decide) (by simp), hidx _ 14 (by decide), g14]; exact congrArg some h164.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 156 (by decide) (by simp), hget _ 164 (by decide) (by simp)]; exact congrArg some h165.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 94 (by decide), gd4]; exact congrArg some h166.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 94 (by decide), gd4]; exact congrArg some h167.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mkc, hq5]; exact congrArg some h168.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 168 (by decide) (by simp), hget _ 167 (by decide) (by simp)]; exact congrArg some h169.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 7 (by decide), gx1, hidx _ 47 (by decide), g47]; exact congrArg some h170.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mkc, hq12i]; exact congrArg some h171.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 171 (by decide) (by simp), hget _ 170 (by decide) (by simp)]; exact congrArg some h172.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 169 (by decide) (by simp), hget _ 172 (by decide) (by simp)]; exact congrArg some h173.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 173 (by decide) (by simp)]; exact congrArg some h174.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 1 (by decide), gy1, hidx _ 47 (by decide), g47]; exact congrArg some h175.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 175 (by decide) (by simp), hget _ 166 (by decide) (by simp)]; exact congrArg some h176.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mkc, hq89]; exact congrArg some h177.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 177 (by decide) (by simp), hget _ 176 (by decide) (by simp)]; exact congrArg some h178.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 175 (by decide) (by simp), hidx _ 94 (by decide), gd4]; exact congrArg some h179.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 179 (by decide) (by simp), hget _ 174 (by decide) (by simp)]; exact congrArg some h180.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mkc, hq509]; exact congrArg some h181.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 181 (by decide) (by simp), hget _ 180 (by decide) (by simp)]; exact congrArg some h182.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 178 (by decide) (by simp), hget _ 182 (by decide) (by simp)]; exact congrArg some h183.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hidx _ 22 (by decide), g22, hget _ 183 (by decide) (by simp)]; exact congrArg some h184.symm)
        (step (by simp only [evalOxFunI, evalOxFun, mk2]; rw [hget _ 165 (by decide) (by simp), hget _ 184 (by decide) (by simp)]; exact congrArg some h185.symm)
          rfl))))))))))))))))))))))))))))))))))))))))))
    · intro x
      simp only [h185, h184, h183, h182, h181, h180, h179, h178, h177, h176, h175, h174, h173,
        h172, h171, h170, h169, h168, h167, h166, h165, h164, h163, h162, h161, h160, h159, h158,
        h157, h156, h155, h154, h153, h152, h151, h150, h149, h148, h147, h146, h145, h144, h143]
  obtain ⟨ff, mTail, htail, hff_eq⟩ := htail_step
  have hnodes_eq : mkQPadeCFNodes tags sqrts =
      qPadePreludeNodes ++
      restDx4Block 9 8 10 6 11 7 27 14 15 acc0.length ++
      restDx4Block 10 6 11 7 9 8 27 14 15 a1.length ++
      restDx4Block 11 6 10 8 9 7 27 14 15 a2.length ++
      restDx4Block 6 7 8 9 10 11 27 14 15 a3.length ++
      restDx4Block 7 8 6 10 11 9 27 14 15 a4.length ++
      restDx4Block 8 6 7 11 9 10 27 14 15 a5.length ++
      midNodes ++
      restUpsBlock 7 6 11 16 a7.length ++
      restUpsBlock 7 8 9 16 a8.length ++
      tailNodes := by
    rw [hlen0, hla1, hla2, hla3, hla4, hla5, hla7, hla8]
    simp only [mkQPadeCFNodes, midNodes, tailNodes, List.append_assoc]; rfl
  have hfull : FoldI evalOxFunI (mkQPadeCFNodes tags sqrts) [] = some (ff :: (mTail ++ a9)) := by
    rw [hnodes_eq]
    have h1 := fold_append_chain hpre hdx0
    have h2 := fold_append_chain h1 hdx1
    have h3 := fold_append_chain h2 hdx2
    have h4 := fold_append_chain h3 hdx3
    have h5 := fold_append_chain h4 hdx4
    have h6 := fold_append_chain h5 hdx5
    have h7 := fold_append_chain h6 hmid
    have h8 := fold_append_chain h7 huA
    have h9 := fold_append_chain h8 huB
    exact fold_append_chain h9 htail
  refine ⟨ff, mTail ++ a9, hfull, fun x => ?_⟩
  rw [hff_eq x, hfD x, hfuA x, hfuB x, hfd4 x, hfd0 x, hfd5 x, hfd2 x, hfd3 x]
  have e0 : fdx0 x = dXPartY 0 x := by rw [hf0 x (by rw [hfS]; ring), dXPartY_eq_dX4_0]
  have e1 : fdx1 x = dXPartY 1 x := by rw [hf1 x (by rw [hfS]; ring), dXPartY_eq_dX4_1]
  have e2 : fdx2 x = dXPartY 2 x := by rw [hf2 x (by rw [hfS]; ring), dXPartY_eq_dX4_2]
  have e3 : fdx3 x = dXPartY 3 x := by rw [hf3 x (hfS x), dXPartY_eq_dX4_3]
  have e4 : fdx4 x = dXPartY 4 x := by rw [hf4 x (by rw [hfS]; ring), dXPartY_eq_dX4_4]
  have e5 : fdx5 x = dXPartY 5 x := by rw [hf5 x (by rw [hfS]; ring), dXPartY_eq_dX4_5]
  rw [e0, e1, e2, e3, e4, e5]
  have h4mm1 : 4 * mm1 / Real.pi = gchi0R + (63 / 25 : ℝ) * gchi1R := by
    unfold gchi0R gchi1R; ring
  have h1q : (qrToQ cfgXll.gQ : ℝ) = 1 := by unfold cfgXll; simp only [qrToQ_def]; norm_num
  have h0B : (qrToQ cfgXll.cB : ℝ) = 0 := by unfold cfgXll; simp only [qrToQ_def]; norm_num
  unfold qPadeCFTarget restDerivCoef
  rw [h1q, h0B]
  dsimp only
  simp only [cfgXll, vec6, Bool.false_eq_true, ↓reduceIte,
    show ((1 : Fin 6) = 0) = False by decide,
    show ((2 : Fin 6) = 0) = False by decide,
    show ((3 : Fin 6) = 0) = False by decide,
    show ((4 : Fin 6) = 0) = False by decide,
    show ((5 : Fin 6) = 0) = False by decide,
    show ((0 : Fin 6) = 0) = True by decide]
  rw [h4mm1]
  ring

/-! ## 3. Positivity of `d5` (`dXPartY 4`), `deltaXY`, and `restDerivTarget k` for all 4 wings -/

private theorem d5_pos_xll_wkg {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250)
    (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) :
    0 < dXPartY 4 x := by
  rw [← dXPartY_eq_dX4_4]
  unfold deltaX4
  set x0 := x 0 * x 0; set x1 := x 1 * x 1; set x2 := x 2 * x 2
  set x3 := x 3 * x 3; set x4 := x 4 * x 4; set x5 := x 5 * x 5
  have bx0 : (7 : ℝ) ≤ x0 := by nlinarith
  have bx1 : (4 : ℝ) ≤ x1 ∧ x1 ≤ 6.07 := ⟨by nlinarith, by nlinarith⟩
  have bx2 : (4 : ℝ) ≤ x2 ∧ x2 ≤ 6.07 := ⟨by nlinarith, by nlinarith⟩
  have bx3 : (7 : ℝ) ≤ x3 := by nlinarith
  have bx4 : (4 : ℝ) ≤ x4 ∧ x4 ≤ 6.07 := ⟨by nlinarith, by nlinarith⟩
  have bx5 : (4 : ℝ) ≤ x5 ∧ x5 ≤ 6.07 := ⟨by nlinarith, by nlinarith⟩
  have hid : -x2 * x0 - x1 * x4 + x2 * x5 + x0 * x3 - x5 * x3 + x1 * (-x1 + x2 + x0 - x4 + x5 + x3) =
      (x0 - x5) * (x3 - x2) + x1 * (x0 + x2 + x3 + x5 - x1 - 2 * x4) := by ring
  rw [hid]
  nlinarith

private theorem deltaX_concave_1 (x2 x3 x4 x5 x6 a b x : ℝ)
    (hx4 : 0 ≤ x4) (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX x x2 x3 x4 x5 x6 := by
  have hid : (b - a) * deltaX x x2 x3 x4 x5 x6 -
      (b - x) * deltaX a x2 x3 x4 x5 x6 -
      (x - a) * deltaX b x2 x3 x4 x5 x6 =
      x4 * (b - a) * (x - a) * (b - x) := by unfold deltaX; ring
  have hnn : 0 ≤ x4 * (b - a) * (x - a) * (b - x) := by
    have h1 : 0 ≤ b - a := le_of_lt (sub_pos.mpr hab)
    have h2 : 0 ≤ x - a := sub_nonneg.mpr hax
    have h3 : 0 ≤ b - x := sub_nonneg.mpr hxb
    positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX a x2 x3 x4 x5 x6 := min_le_left _ _
  have h2 : min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX b x2 x3 x4 x5 x6 := min_le_right _ _
  nlinarith

private theorem deltaX_pos_of_corners {l1 u1 l2 u2 l3 u3 l4 u4 l5 u5 l6 u6 x1 x2 x3 x4 x5 x6 : ℝ}
    (h10 : 0 ≤ l1) (h20 : 0 ≤ l2) (h30 : 0 ≤ l3) (h40 : 0 ≤ l4) (h50 : 0 ≤ l5) (h60 : 0 ≤ l6)
    (h1lt : l1 < u1) (h2lt : l2 < u2) (h3lt : l3 < u3) (h4lt : l4 < u4) (h5lt : l5 < u5) (h6lt : l6 < u6)
    (h1l : l1 ≤ x1) (h1h : x1 ≤ u1) (h2l : l2 ≤ x2) (h2h : x2 ≤ u2)
    (h3l : l3 ≤ x3) (h3h : x3 ≤ u3) (h4l : l4 ≤ x4) (h4h : x4 ≤ u4)
    (h5l : l5 ≤ x5) (h5h : x5 ≤ u5) (h6l : l6 ≤ x6) (h6h : x6 ≤ u6)
    (hcor : ∀ a1 a2 a3 a4 a5 a6 : ℝ, (a1 = l1 ∨ a1 = u1) → (a2 = l2 ∨ a2 = u2) →
      (a3 = l3 ∨ a3 = u3) → (a4 = l4 ∨ a4 = u4) → (a5 = l5 ∨ a5 = u5) → (a6 = l6 ∨ a6 = u6) →
      0 < deltaX a1 a2 a3 a4 a5 a6) :
    0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hs2 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a2 a3 a1 a5 a6 a4 := by intros; unfold deltaX; ring
  have hs3 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a3 a1 a2 a6 a4 a5 := by intros; unfold deltaX; ring
  have hs4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a4 a3 a5 a1 a6 a2 := by intros; unfold deltaX; ring
  have hs5 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a5 a1 a6 a2 a4 a3 := by intros; unfold deltaX; ring
  have hs6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a6 a2 a4 a3 a5 a1 := by intros; unfold deltaX; ring
  have c6 : ∀ a1 a2 a3 a4 a5, (a1 = l1 ∨ a1 = u1) → (a2 = l2 ∨ a2 = u2) → (a3 = l3 ∨ a3 = u3) →
      (a4 = l4 ∨ a4 = u4) → (a5 = l5 ∨ a5 = u5) → 0 < deltaX a1 a2 a3 a4 a5 x6 := fun a1 a2 a3 a4 a5 h1 h2 h3 h4 h5 => by
    rw [hs6]
    have ha3 : 0 ≤ a3 := by rcases h3 with rfl | rfl <;> linarith
    exact lt_of_lt_of_le (lt_min (by rw [← hs6]; exact hcor _ _ _ _ _ _ h1 h2 h3 h4 h5 (Or.inl rfl))
                                 (by rw [← hs6]; exact hcor _ _ _ _ _ _ h1 h2 h3 h4 h5 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l6 u6 x6 ha3 h6l h6h h6lt)
  have c5 : ∀ a1 a2 a3 a4, (a1 = l1 ∨ a1 = u1) → (a2 = l2 ∨ a2 = u2) → (a3 = l3 ∨ a3 = u3) →
      (a4 = l4 ∨ a4 = u4) → 0 < deltaX a1 a2 a3 a4 x5 x6 := fun a1 a2 a3 a4 h1 h2 h3 h4 => by
    rw [hs5]
    have ha2 : 0 ≤ a2 := by rcases h2 with rfl | rfl <;> linarith
    exact lt_of_lt_of_le (lt_min (by rw [← hs5]; exact c6 _ _ _ _ _ h1 h2 h3 h4 (Or.inl rfl))
                                 (by rw [← hs5]; exact c6 _ _ _ _ _ h1 h2 h3 h4 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l5 u5 x5 ha2 h5l h5h h5lt)
  have c4 : ∀ a1 a2 a3, (a1 = l1 ∨ a1 = u1) → (a2 = l2 ∨ a2 = u2) → (a3 = l3 ∨ a3 = u3) →
      0 < deltaX a1 a2 a3 x4 x5 x6 := fun a1 a2 a3 h1 h2 h3 => by
    rw [hs4]
    have ha1 : 0 ≤ a1 := by rcases h1 with rfl | rfl <;> linarith
    exact lt_of_lt_of_le (lt_min (by rw [← hs4]; exact c5 _ _ _ _ h1 h2 h3 (Or.inl rfl))
                                 (by rw [← hs4]; exact c5 _ _ _ _ h1 h2 h3 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l4 u4 x4 ha1 h4l h4h h4lt)
  have c3 : ∀ a1 a2, (a1 = l1 ∨ a1 = u1) → (a2 = l2 ∨ a2 = u2) → 0 < deltaX a1 a2 x3 x4 x5 x6 := fun a1 a2 h1 h2 => by
    rw [hs3]
    exact lt_of_lt_of_le (lt_min (by rw [← hs3]; exact c4 _ _ _ h1 h2 (Or.inl rfl))
                                 (by rw [← hs3]; exact c4 _ _ _ h1 h2 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l3 u3 x3 (by linarith) h3l h3h h3lt)
  have c2 : ∀ a1, (a1 = l1 ∨ a1 = u1) → 0 < deltaX a1 x2 x3 x4 x5 x6 := fun a1 h1 => by
    rw [hs2]
    exact lt_of_lt_of_le (lt_min (by rw [← hs2]; exact c3 _ _ h1 (Or.inl rfl))
                                 (by rw [← hs2]; exact c3 _ _ h1 (Or.inr rfl)))
      (deltaX_concave_1 _ _ _ _ _ l2 u2 x2 (by linarith) h2l h2h h2lt)
  exact lt_of_lt_of_le (lt_min (c2 l1 (Or.inl rfl)) (c2 u1 (Or.inr rfl)))
    (deltaX_concave_1 _ _ _ _ _ l1 u1 x1 (by linarith) h1l h1h h1lt)

private theorem dX_pos_xll {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 2.01) (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 2.01)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 2.8)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 2.01) (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 2.01) :
    0 < deltaXY x := by
  unfold deltaXY
  refine deltaX_pos_of_corners
    (l1 := 7) (u1 := 8.001) (l2 := 4) (u2 := 4.0401) (l3 := 4) (u3 := 4.0401)
    (l4 := 7) (u4 := 7.84) (l5 := 4) (u5 := 4.0401) (l6 := 4) (u6 := 4.0401)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) ?_
  intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;>
    (unfold deltaX; norm_num)

private theorem dX_pos_wkg {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : (2.01 : ℝ) ≤ x 1) (h1h : x 1 ≤ 15397 / 6250)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250)
    (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) :
    0 < deltaXY x := by
  unfold deltaXY
  refine deltaX_pos_of_corners
    (l1 := 7) (u1 := 8.001) (l2 := 4.0401) (u2 := 6.07) (l3 := 4) (u3 := 6.07)
    (l4 := 7) (u4 := 8.001) (l5 := 4) (u5 := 6.07) (l6 := 4) (u6 := 6.07)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) ?_
  intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;>
    (unfold deltaX; norm_num)

/-- Master 6D wing derivative positivity from the 327-leaf 0-`sqrt` 0-`atan` `QPadeAll` cert:
on `[2h+, √8] × [2, 2h-]² × [2h+, √8] × [2, 2h-]²`, `0 < qPadeCFTarget x` everywhere! -/
theorem qpade_pos_6d {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250)
    (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250) :
    0 < qPadeCFTarget x := by
  have hgoal := checkRestTreeFlat56_sound [mkQPadeCFNodes] [qPadeCFTarget] [] [] .id
    box_QPadeAll rfl (by trivial) (restCornerDom_symInv_all .id)
    (fun idx mk F hmk hF => by
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨fun tags sqrts => mkQPadeCFNodes_vocab tags sqrts, fun tags sqrts _ => ?_⟩
        obtain ⟨ff, fs, hfold, hfeq⟩ := fold_mkQPadeCFNodes tags sqrts
        exact ⟨ff, fs, hfold, fun z _ _ _ => hfeq z⟩
      | succ _ => simp at hmk)
    tree_QPadeAll box_QPadeAll (fun _ h => h) (fun h => absurd rfl h) ok_QPadeAll x
    (fun i => by
      fin_cases i
      · change _ ≤ x 0 ∧ x 0 ≤ _; simp only [tBox, box_QPadeAll, box_QPadeAll_n0, vec6]; norm_num; exact ⟨by linarith, by linarith⟩
      · change _ ≤ x 1 ∧ x 1 ≤ _; simp only [tBox, box_QPadeAll, box_QPadeAll_n0, vec6]; norm_num; exact ⟨by linarith, by linarith⟩
      · change _ ≤ x 2 ∧ x 2 ≤ _; simp only [tBox, box_QPadeAll, box_QPadeAll_n0, vec6]; norm_num; exact ⟨by linarith, by linarith⟩
      · change _ ≤ x 3 ∧ x 3 ≤ _; simp only [tBox, box_QPadeAll, box_QPadeAll_n0, vec6]; norm_num; exact ⟨by linarith, by linarith⟩
      · change _ ≤ x 4 ∧ x 4 ≤ _; simp only [tBox, box_QPadeAll, box_QPadeAll_n0, vec6]; norm_num; exact ⟨by linarith, by linarith⟩
      · change _ ≤ x 5 ∧ x 5 ≤ _; simp only [tBox, box_QPadeAll, box_QPadeAll_n0, vec6]; norm_num; exact ⟨by linarith, by linarith⟩)
    (fun h => absurd rfl h)
  rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hpos
  · cases hcg
  · cases hp

/-- Via `V4` symmetry (`cOxIdx1/2/3`), `QPadeAll` gives `0 < restDerivTarget k cfgXll x`
for ALL 4 wing coordinates `k ∈ {1, 2, 4, 5}` whenever `0 < deltaXY x`! -/
theorem wing_deriv_pos_6d (k : Fin 6) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) {x : Fin 6 → ℝ}
    (h0l : (6627 / 2500 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 15397 / 6250)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 15397 / 6250)
    (h3l : (6627 / 2500 : ℝ) ≤ x 3) (h3h : x 3 ≤ 22627417 / 8000000)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 15397 / 6250)
    (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 15397 / 6250)
    (hdel : 0 < deltaXY x) :
    0 < restDerivTarget k cfgXll x := by
  have h1_of : ∀ z : Fin 6 → ℝ,
      (6627 / 2500 : ℝ) ≤ z 0 → z 0 ≤ 22627417 / 8000000 →
      2 ≤ z 1 → z 1 ≤ 15397 / 6250 → 2 ≤ z 2 → z 2 ≤ 15397 / 6250 →
      (6627 / 2500 : ℝ) ≤ z 3 → z 3 ≤ 22627417 / 8000000 →
      2 ≤ z 4 → z 4 ≤ 15397 / 6250 → 2 ≤ z 5 → z 5 ≤ 15397 / 6250 →
      0 < deltaXY z → 0 < restDerivTarget 1 cfgXll z := fun z b0l b0h b1l b1h b2l b2h b3l b3h b4l b4h b5l b5h hdz =>
    lt_of_lt_of_le (qpade_pos_6d b0l b0h b1l b1h b2l b2h b3l b3h b4l b4h b5l b5h)
      (qPadeCFTarget_le_restDerivTarget (by linarith) hdz
        (d5_pos_xll_wkg b0l b1l b1h b2l b2h b3l b4l b4h b5l b5h))
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfgXll.lmMask (p i) = cfgXll.lmMask i := fun p hp i => by
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
  rcases hk with rfl | rfl | rfl | rfl
  · exact h1_of x h0l h0h h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h hdel
  · have h := h1_of (permAct cOxIdx1 x) h0l h0h h2l h2h h1l h1h h3l h3h h5l h5h h4l h4h
      (by change 0 < yOfX deltaX (permAct cOxIdx1 x 0) (permAct cOxIdx1 x 1) (permAct cOxIdx1 x 2)
            (permAct cOxIdx1 x 3) (permAct cOxIdx1 x 4) (permAct cOxIdx1 x 5)
          rw [(v4_perm_invariants cOxIdx1 (Or.inl rfl) x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx1 (Or.inl rfl) (hlm_p cOxIdx1 (Or.inl rfl)) x] at h
  · have h := h1_of (permAct cOxIdx2 x) h0l h0h h4l h4h h5l h5h h3l h3h h1l h1h h2l h2h
      (by change 0 < yOfX deltaX (permAct cOxIdx2 x 0) (permAct cOxIdx2 x 1) (permAct cOxIdx2 x 2)
            (permAct cOxIdx2 x 3) (permAct cOxIdx2 x 4) (permAct cOxIdx2 x 5)
          rw [(v4_perm_invariants cOxIdx2 (Or.inr (Or.inl rfl)) x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx2 (Or.inr (Or.inl rfl)) (hlm_p cOxIdx2 (Or.inr (Or.inl rfl))) x] at h
  · have h := h1_of (permAct cOxIdx3 x) h0l h0h h5l h5h h4l h4h h3l h3h h2l h2h h1l h1h
      (by change 0 < yOfX deltaX (permAct cOxIdx3 x 0) (permAct cOxIdx3 x 1) (permAct cOxIdx3 x 2)
            (permAct cOxIdx3 x 3) (permAct cOxIdx3 x 4) (permAct cOxIdx3 x 5)
          rw [(v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) x).1]; exact hdel)
    rwa [restDerivTarget_perm_V4_all 1 cfgXll cOxIdx3 (Or.inr (Or.inr rfl)) (hlm_p cOxIdx3 (Or.inr (Or.inr rfl))) x] at h

private theorem restGamma4F_cfgXll_eq (x : Fin 6 → ℝ) :
    restGamma4F cfgXll x = gamma4fgcy (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) lmfun := by
  unfold restGamma4F cfgXll
  simp only [Bool.false_eq_true, ↓reduceIte, qrToQ_def]
  norm_num

/-! ## 4. Closure of `nliTskXLLIPLS` (143 2D leaves) & `nliTskWKGUESBsym` (208 2D leaves) -/

/-- **Unconditional True-Standard-Three closure of `bank_TSKAJXYXLLIPLS`**,
retiring `PackIneqTskXLLIPLSClose` + `SlimXLL/*` (6,612 legacy leaves / 25.1 MiB → 143 leaves!). -/
theorem nliTskXLLIPLS : bank_TSKAJXYXLLIPLS := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hhp := two_hplus_rat
  have hh0 := two_h0_rat
  have hs8 := sqrt8_le_rat
  -- 2D base face: `0 < restGamma4F cfgXll (vec6 y1 2 2 y4 2 2)` from `Xll2DAll` (143 leaves)
  have hbase : 0 < restGamma4F cfgXll (vec6 y1 2 2 y4 2 2) := by
    have hgoal := restGamma4_tree_sound_flat56 cfgXll [] [] .id box_Xll2DAll tree_Xll2DAll ok_Xll2DAll
      (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (fun i => by
        fin_cases i <;> simp only [box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] <;> norm_num))
      (fun z hz => dX_pos_xll
        (by have := (hz 0).1; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 0).2; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 1).1; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 1).2; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 2).1; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 2).2; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 3).1; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 3).2; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 4).1; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 4).2; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 5).1; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 5).2; simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith))
      (fun z hz i => by
        have hzi := hz i
        fin_cases i <;>
          (simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, cfgXll, vec6, qrToQ_def, Bool.false_eq_true, ↓reduceIte] at hzi ⊢; norm_num at hzi ⊢; linarith))
      (by trivial) (vec6 y1 2 2 y4 2 2)
      (fun i => by
        fin_cases i <;> simp only [tBox, box_Xll2DAll, box_Xll2DAll_n0, box_Xll2DS00, vec6, qrToQ_def] <;> norm_num <;>
          exact ⟨by linarith, by linarith⟩)
      (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
    · simp only [List.mem_singleton] at hF; subst hF; exact hpos
    · cases hcg
    · cases hp
  -- Sequential downward pinning along wings `k = 5, 4, 2, 1` (`y6, y5, y3, y2 ↓ 2`)
  have pin_wing : ∀ (k : Fin 6) (_ : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) (a b : Fin 6 → ℝ),
      a 0 = y1 → b 0 = y1 → a 3 = y4 → b 3 = y4 →
      (∀ i : Fin 6, i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 → 2 ≤ a i ∧ b i ≤ 2.01) →
      (∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → z k = a k → 0 < restGamma4F cfgXll z) →
      ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → 0 < restGamma4F cfgXll z := by
    intro k hk a b ha0 hb0 ha3 hb3 hwb hface z hz
    have hres := pin_axis_down_left k cfgXll (G := fun _ => False) (c_const := 0) (a := a) (b := b)
      (fun u hu i => by
        fin_cases i
        · change 0 < u 0; linarith [(hu 0).1, ha0]
        · change 0 < u 1; linarith [(hu 1).1, (hwb 1 (Or.inl rfl)).1]
        · change 0 < u 2; linarith [(hu 2).1, (hwb 2 (Or.inr (Or.inl rfl))).1]
        · change 0 < u 3; linarith [(hu 3).1, ha3]
        · change 0 < u 4; linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).1]
        · change 0 < u 5; linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).1])
      (fun u hu => dX_pos_xll
        (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0])
        (by linarith [(hu 1).1, (hwb 1 (Or.inl rfl)).1]) (by linarith [(hu 1).2, (hwb 1 (Or.inl rfl)).2])
        (by linarith [(hu 2).1, (hwb 2 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inr (Or.inl rfl))).2])
        (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
        (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).1]) (by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).2])
        (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).1]) (by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).2]))
      (fun u hu i => by
        fin_cases i
        · simp [cfgXll, vec6]; linarith [(hu 0).1, ha0]
        · simp [cfgXll, vec6]; linarith [(hu 1).2, (hwb 1 (Or.inl rfl)).2]
        · simp [cfgXll, vec6]; linarith [(hu 2).2, (hwb 2 (Or.inr (Or.inl rfl))).2]
        · simp [cfgXll, vec6]; linarith [(hu 3).1, ha3]
        · simp [cfgXll, vec6]; linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).2]
        · simp [cfgXll, vec6]; linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).2])
      (fun _ _ _ hlm => by rcases hk with rfl | rfl | rfl | rfl <;> simp [cfgXll, vec6] at hlm)
      (fun _ _ _ _ _ h => h)
      (fun u hu huk => Or.inl (by rw [add_zero]; exact hface u hu huk))
      (fun u hu _ => Or.inr (Or.inr (wing_deriv_pos_6d k hk
        (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0])
        (by linarith [(hu 1).1, (hwb 1 (Or.inl rfl)).1]) (by linarith [(hu 1).2, (hwb 1 (Or.inl rfl)).2])
        (by linarith [(hu 2).1, (hwb 2 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inr (Or.inl rfl))).2])
        (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
        (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).1]) (by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).2])
        (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).1]) (by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).2])
        (dX_pos_xll
          (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0])
          (by linarith [(hu 1).1, (hwb 1 (Or.inl rfl)).1]) (by linarith [(hu 1).2, (hwb 1 (Or.inl rfl)).2])
          (by linarith [(hu 2).1, (hwb 2 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inr (Or.inl rfl))).2])
          (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
          (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).1]) (by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inr (Or.inl rfl)))).2])
          (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).1]) (by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr (Or.inr rfl)))).2])))))
      z hz
    rcases hres with hpos | hF
    · simpa using hpos
    · exact False.elim hF
  have s5 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 2 2 y4 2 2.01 i) → 0 < restGamma4F cfgXll z :=
    pin_wing 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 2 2 y4 2 2) (vec6 y1 2 2 y4 2 2.01) rfl rfl rfl rfl
      (fun i hi => by rcases hi with rfl | rfl | rfl | rfl <;> norm_num [vec6])
      (fun z hz hz5 => by
        have hEq : z = vec6 y1 2 2 y4 2 2 := by
          have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4
          simp only [vec6] at h0 h1 h2 h3 h4
          funext i; fin_cases i
          · change z 0 = y1; linarith
          · change z 1 = 2; linarith
          · change z 2 = 2; linarith
          · change z 3 = y4; linarith
          · change z 4 = 2; linarith
          · exact hz5
        rw [hEq]; exact hbase)
  have s4 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 2 2 y4 2.01 2.01 i) → 0 < restGamma4F cfgXll z :=
    pin_wing 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 2 2 y4 2 2) (vec6 y1 2 2 y4 2.01 2.01) rfl rfl rfl rfl
      (fun i hi => by rcases hi with rfl | rfl | rfl | rfl <;> norm_num [vec6])
      (fun z hz hz4 => s5 z (fun i => by
        by_cases h : i = 4
        · subst h; simp only [vec6] at hz4 ⊢; exact ⟨by linarith, by linarith⟩
        · have hi := hz i
          fin_cases i <;> first | exact absurd rfl h | (simp only [vec6] at hi ⊢; exact hi)))
  have s2 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 2 2.01 y4 2.01 2.01 i) → 0 < restGamma4F cfgXll z :=
    pin_wing 2 (Or.inr (Or.inl rfl)) (vec6 y1 2 2 y4 2 2) (vec6 y1 2 2.01 y4 2.01 2.01) rfl rfl rfl rfl
      (fun i hi => by rcases hi with rfl | rfl | rfl | rfl <;> norm_num [vec6])
      (fun z hz hz2 => s4 z (fun i => by
        by_cases h : i = 2
        · subst h; simp only [vec6] at hz2 ⊢; exact ⟨by linarith, by linarith⟩
        · have hi := hz i
          fin_cases i <;> first | exact absurd rfl h | (simp only [vec6] at hi ⊢; exact hi)))
  have s1 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 2.01 2.01 y4 2.01 2.01 i) → 0 < restGamma4F cfgXll z :=
    pin_wing 1 (Or.inl rfl) (vec6 y1 2 2 y4 2 2) (vec6 y1 2.01 2.01 y4 2.01 2.01) rfl rfl rfl rfl
      (fun i hi => by rcases hi with rfl | rfl | rfl | rfl <;> norm_num [vec6])
      (fun z hz hz1 => s2 z (fun i => by
        by_cases h : i = 1
        · subst h; simp only [vec6] at hz1 ⊢; exact ⟨by linarith, by linarith⟩
        · have hi := hz i
          fin_cases i <;> first | exact absurd rfl h | (simp only [vec6] at hi ⊢; exact hi)))
  have hfin := s1 (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6] <;> exact ⟨by linarith, by linarith⟩)
  rwa [restGamma4F_cfgXll_eq] at hfin

/-- **Unconditional True-Standard-Three closure of `bank_TSKAJXYWKGUESBsym`**,
retiring ALL 22 files of `Kepler/Text/TaylorSecond/NLI6/Wkg2D/*` (5,817 LOC / 27.2 MiB)! -/
theorem nliTskWKGUESBsym : bank_TSKAJXYWKGUESBsym := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases h14 : y1 < y4
  · exact Or.inr (Or.inr (Or.inr (Or.inr h14)))
  left
  have h41 : y4 ≤ y1 := not_lt.mp h14
  have hhp := two_hplus_rat
  have hhm := two_hminus_hi_rat
  have hh0 := two_h0_rat
  have hs8 := sqrt8_le_rat
  -- 2D base face: `0 < restGamma4F cfgXll (vec6 y1 2.01 2 y4 2 2)` from `Wkg2DAll` (208 leaves, `ords = [(0,3)]`)
  have hbase : 0 < restGamma4F cfgXll (vec6 y1 2.01 2 y4 2 2) := by
    have hgoal := restGamma4_tree_sound_flat56 cfgXll [] [(⟨0, by decide⟩, ⟨3, by decide⟩)] .id
      box_Wkg2DAll tree_Wkg2DAll ok_Wkg2DAll
      (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (fun i => by
        fin_cases i <;> simp only [box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] <;> norm_num))
      (fun z hz => dX_pos_wkg
        (by have := (hz 0).1; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 0).2; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 1).1; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 1).2; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 2).1; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 2).2; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 3).1; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 3).2; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 4).1; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 4).2; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 5).1; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith)
        (by have := (hz 5).2; simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] at this; norm_num at this; linarith))
      (fun z hz i => by
        have hzi := hz i
        fin_cases i <;>
          (simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, cfgXll, vec6, qrToQ_def, Bool.false_eq_true, ↓reduceIte] at hzi ⊢; norm_num at hzi ⊢; linarith))
      (by trivial) (vec6 y1 2.01 2 y4 2 2)
      (fun i => by
        fin_cases i <;> simp only [tBox, box_Wkg2DAll, box_Wkg2DAll_n0, box_Wkg2DS00, vec6, qrToQ_def] <;> norm_num <;>
          exact ⟨by linarith, by linarith⟩)
      (fun h => absurd rfl h)
    rcases hgoal with ⟨F, hF, hpos⟩ | ⟨_, hcg, _⟩ | ⟨p, hp, hlt⟩
    · simp only [List.mem_singleton] at hF; subst hF; exact hpos
    · cases hcg
    · simp only [List.mem_singleton] at hp; subst hp
      simp only [vec6] at hlt; linarith
  -- Sequential downward pinning keeping `z 1 ≥ 2.01` throughout: `k = 5, 4, 2` (to `2`), then `k = 1` (to `2.01`)!
  have pin_wing : ∀ (k : Fin 6) (_ : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) (a b : Fin 6 → ℝ),
      a 0 = y1 → b 0 = y1 → a 3 = y4 → b 3 = y4 →
      (2.01 : ℝ) ≤ a 1 → b 1 ≤ 15397 / 6250 →
      (∀ i : Fin 6, i = 2 ∨ i = 4 ∨ i = 5 → 2 ≤ a i ∧ b i ≤ 15397 / 6250) →
      (∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → z k = a k → 0 < restGamma4F cfgXll z) →
      ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → 0 < restGamma4F cfgXll z := by
    intro k hk a b ha0 hb0 ha3 hb3 ha1 hb1 hwb hface z hz
    have hres := pin_axis_down_left k cfgXll (G := fun _ => False) (c_const := 0) (a := a) (b := b)
      (fun u hu i => by
        fin_cases i
        · change 0 < u 0; linarith [(hu 0).1, ha0]
        · change 0 < u 1; linarith [(hu 1).1, ha1]
        · change 0 < u 2; linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]
        · change 0 < u 3; linarith [(hu 3).1, ha3]
        · change 0 < u 4; linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]
        · change 0 < u 5; linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1])
      (fun u hu => dX_pos_wkg
        (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0])
        (by linarith [(hu 1).1, ha1]) (by linarith [(hu 1).2, hb1])
        (by linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2])
        (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
        (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2])
        (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1]) (by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2]))
      (fun u hu i => by
        fin_cases i
        · simp [cfgXll, vec6]; linarith [(hu 0).1, ha0]
        · simp [cfgXll, vec6]; linarith [(hu 1).2, hb1]
        · simp [cfgXll, vec6]; linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2]
        · simp [cfgXll, vec6]; linarith [(hu 3).1, ha3]
        · simp [cfgXll, vec6]; linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2]
        · simp [cfgXll, vec6]; linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2])
      (fun _ _ _ hlm => by rcases hk with rfl | rfl | rfl | rfl <;> simp [cfgXll, vec6] at hlm)
      (fun _ _ _ _ _ h => h)
      (fun u hu huk => Or.inl (by rw [add_zero]; exact hface u hu huk))
      (fun u hu _ => Or.inr (Or.inr (wing_deriv_pos_6d k hk
        (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0])
        (by linarith [(hu 1).1, ha1]) (by linarith [(hu 1).2, hb1])
        (by linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2])
        (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
        (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2])
        (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1]) (by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2])
        (dX_pos_wkg
          (by linarith [(hu 0).1, ha0]) (by linarith [(hu 0).2, hb0])
          (by linarith [(hu 1).1, ha1]) (by linarith [(hu 1).2, hb1])
          (by linarith [(hu 2).1, (hwb 2 (Or.inl rfl)).1]) (by linarith [(hu 2).2, (hwb 2 (Or.inl rfl)).2])
          (by linarith [(hu 3).1, ha3]) (by linarith [(hu 3).2, hb3])
          (by linarith [(hu 4).1, (hwb 4 (Or.inr (Or.inl rfl))).1]) (by linarith [(hu 4).2, (hwb 4 (Or.inr (Or.inl rfl))).2])
          (by linarith [(hu 5).1, (hwb 5 (Or.inr (Or.inr rfl))).1]) (by linarith [(hu 5).2, (hwb 5 (Or.inr (Or.inr rfl))).2])))))
      z hz
    rcases hres with hpos | hF
    · simpa using hpos
    · exact False.elim hF
  set hm : ℝ := 15397 / 6250
  have s5 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2.01 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 2.01 2 y4 2 hm i) → 0 < restGamma4F cfgXll z :=
    pin_wing 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 2.01 2 y4 2 2) (vec6 y1 2.01 2 y4 2 hm) rfl rfl rfl rfl
      (by norm_num [vec6]) (by norm_num [vec6, hm])
      (fun i hi => by rcases hi with rfl | rfl | rfl <;> norm_num [vec6, hm])
      (fun z hz hz5 => by
        have hEq : z = vec6 y1 2.01 2 y4 2 2 := by
          have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3; have h4 := hz 4
          simp only [vec6] at h0 h1 h2 h3 h4
          funext i; fin_cases i
          · change z 0 = y1; linarith
          · change z 1 = 2.01; linarith
          · change z 2 = 2; linarith
          · change z 3 = y4; linarith
          · change z 4 = 2; linarith
          · exact hz5
        rw [hEq]; exact hbase)
  have s4 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2.01 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 2.01 2 y4 hm hm i) → 0 < restGamma4F cfgXll z :=
    pin_wing 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 2.01 2 y4 2 2) (vec6 y1 2.01 2 y4 hm hm) rfl rfl rfl rfl
      (by norm_num [vec6]) (by norm_num [vec6, hm])
      (fun i hi => by rcases hi with rfl | rfl | rfl <;> norm_num [vec6, hm])
      (fun z hz hz4 => s5 z (fun i => by
        by_cases h : i = 4
        · subst h; simp only [vec6] at hz4 ⊢; exact ⟨by linarith, by linarith⟩
        · have hi := hz i
          fin_cases i <;> first | exact absurd rfl h | (simp only [vec6] at hi ⊢; exact hi)))
  have s2 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2.01 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 2.01 hm y4 hm hm i) → 0 < restGamma4F cfgXll z :=
    pin_wing 2 (Or.inr (Or.inl rfl)) (vec6 y1 2.01 2 y4 2 2) (vec6 y1 2.01 hm y4 hm hm) rfl rfl rfl rfl
      (by norm_num [vec6]) (by norm_num [vec6, hm])
      (fun i hi => by rcases hi with rfl | rfl | rfl <;> norm_num [vec6, hm])
      (fun z hz hz2 => s4 z (fun i => by
        by_cases h : i = 2
        · subst h; simp only [vec6] at hz2 ⊢; exact ⟨by linarith, by linarith⟩
        · have hi := hz i
          fin_cases i <;> first | exact absurd rfl h | (simp only [vec6] at hi ⊢; exact hi)))
  have s1 : ∀ z : Fin 6 → ℝ, (∀ i, vec6 y1 2.01 2 y4 2 2 i ≤ z i ∧ z i ≤ vec6 y1 hm hm y4 hm hm i) → 0 < restGamma4F cfgXll z :=
    pin_wing 1 (Or.inl rfl) (vec6 y1 2.01 2 y4 2 2) (vec6 y1 hm hm y4 hm hm) rfl rfl rfl rfl
      (by norm_num [vec6]) (by norm_num [vec6, hm])
      (fun i hi => by rcases hi with rfl | rfl | rfl <;> norm_num [vec6, hm])
      (fun z hz hz1 => s2 z (fun i => by
        by_cases h : i = 1
        · subst h; simp only [vec6] at hz1 ⊢; exact ⟨by linarith, by linarith⟩
        · have hi := hz i
          fin_cases i <;> first | exact absurd rfl h | (simp only [vec6] at hi ⊢; exact hi)))
  have hfin := s1 (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp only [vec6] <;> exact ⟨by linarith, by linarith⟩)
  rwa [restGamma4F_cfgXll_eq] at hfin

end Kepler.Nli.TskCell3
