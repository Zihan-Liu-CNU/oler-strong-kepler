/-
Kepler.Nli.Engines.RestCompact.DagSoundBase — Mathlib-side Fold Soundness for
`mkRestGamma4Nodes` and `mkRestDerivNodes` (ALL 6 axes `0..5`).

Proves:
1. `restPreludeNodes_vocab`, `fold_restPreludeNodes` (handling both `needSqrt = true` & `false`).
2. `mkRestGamma4Nodes_vocab`, `fold_mkRestGamma4Nodes` → `restGamma4Target cfg x`.
3. `mkRestDerivNodes_vocab`, `fold_mkRestDerivNodes` → `restDerivTarget axis cfg x`
   for EVERY `axis : Fin 6`, reusing `fold_restDx4Block`, `fold_restDihFromDx4Block`,
   and `fold_restUpsBlock`, discharging Möbius shifts unconditionally from `InvPosCond`!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.Gamma3fSound
public import Kepler.Nli.Engines.OxCompact.Y4Mono

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (qrToQ qrToQ_def FoldI evalOxFun evalOxFunI gchi0R gchi1R
  fold_append idxGetG_append idxGetG_cons_old idxGetG_cons_top fold_cons_eq
  fold_append_chain sumX deltaXY mk2 mkc mks mk7 dXPartY dihYPerm
  dXPartY_eq_dX4_0 dXPartY_eq_dX4_1 dXPartY_eq_dX4_2
  dXPartY_eq_dX4_3 dXPartY_eq_dX4_4 dXPartY_eq_dX4_5)
open Kepler.Nli.Engines.LpCompact (opaque_fn)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. Targets (`restGamma4Target` & `restDerivTarget`) -/

/-- Weight coefficient `c_k(x) = -(gR * w_k(x k)) + [cB if k = 0]`. -/
noncomputable def restDerivCoef (cfg : RestFormulaCfg) (k : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let wk : ℝ :=
    if cfg.lmMask k then (gchi0R + x k * gchi1R) * (-gR)
    else (4 * mm1 / Real.pi) * (-gR)
  if k = 0 then wk + (qrToQ cfg.cB : ℝ) else wk

/-- Exact real target of `mkRestGamma4Nodes cfg sig sqrts`. -/
noncomputable def restGamma4Target (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let sD := Real.sqrt (deltaXY x)
  sD * (gR / 12) + (8 * mm1) * gR
    + dihYPerm 0 x * restDerivCoef cfg 0 x
    + dihYPerm 1 x * restDerivCoef cfg 1 x
    + dihYPerm 2 x * restDerivCoef cfg 2 x
    + dihYPerm 3 x * restDerivCoef cfg 3 x
    + dihYPerm 4 x * restDerivCoef cfg 4 x
    + dihYPerm 5 x * restDerivCoef cfg 5 x
    + (if cfg.hasBump then
        ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
         (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ)
      else 0)
    + (qrToQ cfg.cC : ℝ)

def fin6Of (k : Nat) : Fin 6 := ⟨k % 6, Nat.mod_lt k (by decide)⟩

/-- Exact real target `sqrt(Delta) * ∂F/∂y_axis` of `mkRestDerivNodes axis cfg dihShift sqrts`
for ALL 6 axes `axis : Fin 6`! -/
noncomputable def restDerivTarget (axis : Fin 6) (cfg : RestFormulaCfg) (x : Fin 6 → ℝ) : ℝ :=
  let gR : ℝ := (qrToQ cfg.gQ : ℝ)
  let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
  let fOpp := fin6Of opp
  let fA1 := fin6Of a1; let fA2 := fin6Of a2
  let fB1 := fin6Of b1; let fB2 := fin6Of b2
  let diffC (k : Fin 6) : ℝ := restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x * x k
  let upsA := upsX (x axis * x axis) (x fA1 * x fA1) (x fA2 * x fA2)
  let upsB := upsX (x axis * x axis) (x fB1 * x fB1) (x fB2 * x fB2)
  let alg :=
    x axis * dXPartY axis.val x * (gR / 12)
    + diffC fOpp * x fOpp * 2
    - (diffC fA1 * x fA1 * dXPartY da1 x + diffC fA2 * x fA2 * dXPartY da2 x) * upsA⁻¹ * 2
    - (diffC fB1 * x fB1 * dXPartY db1 x + diffC fB2 * x fB2 * dXPartY db2 x) * upsB⁻¹ * 2
  let dihTerm :=
    if cfg.lmMask axis then
      Real.sqrt (deltaXY x) * dihYPerm axis.val x * (gchi1R * (-gR))
    else 0
  let bumpTerm :=
    if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
      let coef : ℝ := if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ)
      Real.sqrt (deltaXY x) * ((x axis * (1 / 2) - 63 / 50) * coef)
    else 0
  alg + dihTerm + bumpTerm

/-! ## 2. Prelude Vocabulary & Fold (`restPreludeNodes`) -/

theorem restPreludeNodes_vocab (needSqrt : Bool) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ restPreludeNodes needSqrt s0 s1 s2 s3, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold restPreludeNodes at hnd
  simp only [List.mem_append] at hnd
  rcases hnd with (h | h) | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])
  · cases needSqrt
    · simp only [Bool.not_false, ↓reduceIte, List.mem_replicate] at h
      rcases h with ⟨_, rfl⟩; left; decide
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])
  · cases needSqrt <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])

/-- Fold soundness of `restPreludeNodes needSqrt s0 s1 s2 s3`: produces `acc0` of length 50
with exact entries for `y_i`, `x_i`, constants `0..4`, tag-7 constants, `S`, `sqrt(Delta)`, `2*sqrt(Delta)`. -/
theorem fold_restPreludeNodes (needSqrt : Bool) (s0 s1 s2 s3 : OxI.QR) :
    ∃ (acc0 : List ((Fin 6 → ℝ) → ℝ)) (fS fsD f2sD : (Fin 6 → ℝ) → ℝ),
      FoldI evalOxFunI (restPreludeNodes needSqrt s0 s1 s2 s3) [] = some acc0 ∧
      acc0.length = 50 ∧
      (∀ i : Fin 6, idxGetG acc0 i.val = some (fun x => x i)) ∧
      (∀ i : Fin 6, idxGetG acc0 (6 + i.val) = some (fun x => x i * x i)) ∧
      idxGetG acc0 12 = some (fun _ => (0 : ℝ)) ∧
      idxGetG acc0 13 = some (fun _ => (1 : ℝ)) ∧
      idxGetG acc0 14 = some (fun _ => (2 : ℝ)) ∧
      idxGetG acc0 15 = some (fun _ => (3 : ℝ)) ∧
      idxGetG acc0 16 = some (fun _ => (4 : ℝ)) ∧
      idxGetG acc0 17 = some (fun _ => Real.pi / 2) ∧
      idxGetG acc0 18 = some (fun _ => Real.pi / 4) ∧
      idxGetG acc0 19 = some (fun _ => 8 * mm1) ∧
      idxGetG acc0 20 = some (fun _ => 4 * mm1 / Real.pi) ∧
      idxGetG acc0 21 = some (fun _ => gchi0R) ∧
      idxGetG acc0 22 = some (fun _ => gchi1R) ∧
      idxGetG acc0 27 = some fS ∧
      idxGetG acc0 48 = some fsD ∧
      idxGetG acc0 49 = some f2sD ∧
      (∀ x, fS x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5) ∧
      (needSqrt = true → ∀ x, fsD x = Real.sqrt (deltaXY x) ∧ f2sD x = Real.sqrt (deltaXY x) * 2) := by
  let yf : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i
  let xf : Fin 6 → (Fin 6 → ℝ) → ℝ := fun i x => x i * x i
  obtain ⟨n23, h23⟩ := opaque_fn (fun x => xf 0 x + xf 1 x)
  obtain ⟨n24, h24⟩ := opaque_fn (fun x => n23 x + xf 2 x)
  obtain ⟨n25, h25⟩ := opaque_fn (fun x => xf 3 x + xf 4 x)
  obtain ⟨n26, h26⟩ := opaque_fn (fun x => n25 x + xf 5 x)
  obtain ⟨n27, h27⟩ := opaque_fn (fun x => n24 x + n26 x)
  set headAcc : List ((Fin 6 → ℝ) → ℝ) :=
    [n27, n26, n25, n24, n23,
     fun _ => gchi1R, fun _ => gchi0R, fun _ => 4 * mm1 / Real.pi, fun _ => 8 * mm1,
     fun _ => Real.pi / 4, fun _ => Real.pi / 2,
     fun _ => (4 : ℝ), fun _ => (3 : ℝ), fun _ => (2 : ℝ), fun _ => (1 : ℝ), fun _ => (0 : ℝ),
     xf 5, xf 4, xf 3, xf 2, xf 1, xf 0,
     yf 5, yf 4, yf 3, yf 2, yf 1, yf 0]
  have c0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
  have c1 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by simp only [qrToQ_def]; norm_num
  have c2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
  have c3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
  have c4 : (qrToQ ⟨4, 0⟩ : ℝ) = 4 := by simp only [qrToQ_def]; norm_num
  have hhead : FoldI evalOxFunI
      [mk2 1 0 0, mk2 1 1 0, mk2 1 2 0, mk2 1 3 0, mk2 1 4 0, mk2 1 5 0,
       mk2 4 0 0, mk2 4 1 1, mk2 4 2 2, mk2 4 3 3, mk2 4 4 4, mk2 4 5 5,
       mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
       mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5,
       mk2 2 6 7, mk2 2 23 8, mk2 2 9 10, mk2 2 25 11, mk2 2 24 26] [] = some headAcc := by
    simp only [FoldI, evalOxFunI, evalOxFun, mk2, mkc, mk7, idxGetG, nthOptG,
      List.length_cons, List.length_nil, c0, c1, c2, c3, c4, yf, xf, h23, h24, h25, h26, h27, headAcc]
    rfl
  have hheadLen : headAcc.length = 28 := rfl
  have hS : ∀ x, n27 x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 := by
    intro x; simp only [h27, h26, h25, h24, h23, xf]; ring
  cases needSqrt
  · -- `needSqrt = false`: 20 zero constants + 0 + 0*2
    set z20 : List ((Fin 6 → ℝ) → ℝ) := List.replicate 20 (fun _ => (0 : ℝ))
    have hz20 : FoldI evalOxFunI (List.replicate 20 (mkc ⟨0, 0⟩)) headAcc = some (z20 ++ headAcc) := by
      have hrep : ∀ k (acc : List ((Fin 6 → ℝ) → ℝ)),
          FoldI evalOxFunI (List.replicate k (mkc ⟨0, 0⟩)) acc =
            some (List.replicate k (fun _ => (0 : ℝ)) ++ acc) := by
        intro k
        induction k with
        | zero => intro acc; rfl
        | succ k ih =>
          intro acc
          rw [List.replicate_succ, FoldI,
            show evalOxFunI acc (mkc ⟨0, 0⟩) = some (fun _ => (0 : ℝ)) by
              simp only [evalOxFunI, evalOxFun, mkc, c0]]
          dsimp only; rw [ih]; simp [List.replicate_succ']
      exact hrep 20 headAcc
    obtain ⟨n48, h48⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (0 : ℝ))
    obtain ⟨n49, h49⟩ := opaque_fn (fun x => n48 x * (2 : ℝ))
    set acc0 := [n49, n48] ++ (z20 ++ headAcc)
    have htail : FoldI evalOxFunI [mkc ⟨0, 0⟩, mk2 4 48 14] (z20 ++ headAcc) = some acc0 := by
      have s48 : evalOxFunI (z20 ++ headAcc) (mkc ⟨0, 0⟩) = some n48 := by
        simp only [evalOxFunI, evalOxFun, mkc, c0, h48]
      have s49 : evalOxFunI ([n48] ++ (z20 ++ headAcc)) (mk2 4 48 14) = some n49 := by
        have hl : (z20 ++ headAcc).length = 48 := by simp [z20, hheadLen]
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show (48 : Nat) = (z20 ++ headAcc).length + [].length from by rw [hl]; rfl,
            get_head_ox n48 [] (z20 ++ headAcc),
            idxGetG_append [n48] (z20 ++ headAcc) 14 (by omega),
            idxGetG_append z20 headAcc 14 (by omega), h49]; rfl
      exact fold_cons_eq s48 (fold_cons_eq s49 rfl)
    have hfull : FoldI evalOxFunI (restPreludeNodes false s0 s1 s2 s3) [] = some acc0 := by
      unfold restPreludeNodes; simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact fold_append_chain (fold_append_chain hhead hz20) htail
    have goH : ∀ idx < 28, idxGetG acc0 idx = idxGetG headAcc idx := fun idx hi => by
      rw [show acc0 = ([n49, n48] ++ z20) ++ headAcc by simp [acc0, List.append_assoc]]
      exact idxGetG_append _ headAcc idx (by omega)
    refine ⟨acc0, n27, n48, n49, hfull, by simp [acc0, z20, hheadLen],
      fun i => by rw [goH i.val (by omega)]; fin_cases i <;> rfl,
      fun i => by rw [goH (6 + i.val) (by omega)]; fin_cases i <;> rfl,
      by rw [goH 12 (by decide)]; rfl, by rw [goH 13 (by decide)]; rfl,
      by rw [goH 14 (by decide)]; rfl, by rw [goH 15 (by decide)]; rfl,
      by rw [goH 16 (by decide)]; rfl, by rw [goH 17 (by decide)]; rfl,
      by rw [goH 18 (by decide)]; rfl, by rw [goH 19 (by decide)]; rfl,
      by rw [goH 20 (by decide)]; rfl, by rw [goH 21 (by decide)]; rfl,
      by rw [goH 22 (by decide)]; rfl, by rw [goH 27 (by decide)]; rfl,
      ?_, ?_, hS, fun h => by cases h⟩
    · rw [show (48 : Nat) = (z20 ++ headAcc).length + [].length from by simp [z20, hheadLen]]
      exact get_in_m_ox [n49] [] (z20 ++ headAcc) n48
    · rw [show (49 : Nat) = (z20 ++ headAcc).length + [n48].length from by simp [z20, hheadLen]]
      exact get_head_ox n49 [n48] (z20 ++ headAcc)
  · -- `needSqrt = true`: full Euler Delta + sqrt(Delta) + 2*sqrt(Delta)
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
    obtain ⟨n48, h48⟩ := opaque_fn (fun x => Real.sqrt (n47 x))
    obtain ⟨n49, h49⟩ := opaque_fn (fun x => n48 x * (2 : ℝ))
    set mDel : List ((Fin 6 → ℝ) → ℝ) :=
      [n47, n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28]
    set acc0 := [n49, n48] ++ (mDel ++ headAcc)
    have hdel_fold : FoldI evalOxFunI
        [mk2 2 7 8, mk2 3 28 9, mk2 2 6 8, mk2 3 30 10, mk2 3 23 11,
         mk2 4 6 16, mk2 4 7 8, mk2 4 33 34, mk2 4 29 29, mk2 4 6 36,
         mk2 3 35 37, mk2 4 31 31, mk2 4 7 39, mk2 3 38 40, mk2 4 32 32,
         mk2 4 8 42, mk2 3 41 43, mk2 4 29 31, mk2 4 45 32, mk2 2 44 46] headAcc =
        some (mDel ++ headAcc) := by
      have step1 := fun {nd : OxI.NNode 6} {a : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ} {ns : List (OxI.NNode 6)} {out}
        (hs : evalOxFunI a nd = some v) (hr : FoldI evalOxFunI ns (v :: a) = some out) => fold_cons_eq hs hr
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
    have htail : FoldI evalOxFunI [mks 47 s0 s1 s2 s3, mk2 4 48 14] (mDel ++ headAcc) = some acc0 := by
      have hl : (mDel ++ headAcc).length = 48 := rfl
      have s48 : evalOxFunI (mDel ++ headAcc) (mks 47 s0 s1 s2 s3) = some n48 := by
        simp only [evalOxFunI, evalOxFun, mks]
        rw [show (47 : Nat) = headAcc.length + [n46, n45, n44, n43, n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28].length from rfl,
            get_head_ox n47 _ headAcc, h48]
      have s49 : evalOxFunI ([n48] ++ (mDel ++ headAcc)) (mk2 4 48 14) = some n49 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show (48 : Nat) = (mDel ++ headAcc).length + [].length from by rw [hl]; rfl,
            get_head_ox n48 [] (mDel ++ headAcc),
            idxGetG_append [n48] (mDel ++ headAcc) 14 (by omega),
            idxGetG_append mDel headAcc 14 (by omega), h49]; rfl
      exact fold_cons_eq s48 (fold_cons_eq s49 rfl)
    have hfull : FoldI evalOxFunI (restPreludeNodes true s0 s1 s2 s3) [] = some acc0 := by
      unfold restPreludeNodes; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact fold_append_chain (fold_append_chain hhead hdel_fold) htail
    have goH : ∀ idx < 28, idxGetG acc0 idx = idxGetG headAcc idx := fun idx hi => by
      rw [show acc0 = ([n49, n48] ++ mDel) ++ headAcc by simp [acc0, List.append_assoc]]
      exact idxGetG_append _ headAcc idx (by omega)
    have hD_eq : ∀ x, n47 x = deltaXY x := by
      intro x
      simp only [h47, h46, h45, h44, h43, h42, h41, h40, h39, h38, h37, h36, h35, h34, h33,
        h32, h31, h30, h29, h28, h23, xf]
      unfold deltaXY deltaX; ring
    refine ⟨acc0, n27, n48, n49, hfull, rfl,
      fun i => by rw [goH i.val (by omega)]; fin_cases i <;> rfl,
      fun i => by rw [goH (6 + i.val) (by omega)]; fin_cases i <;> rfl,
      by rw [goH 12 (by decide)]; rfl, by rw [goH 13 (by decide)]; rfl,
      by rw [goH 14 (by decide)]; rfl, by rw [goH 15 (by decide)]; rfl,
      by rw [goH 16 (by decide)]; rfl, by rw [goH 17 (by decide)]; rfl,
      by rw [goH 18 (by decide)]; rfl, by rw [goH 19 (by decide)]; rfl,
      by rw [goH 20 (by decide)]; rfl, by rw [goH 21 (by decide)]; rfl,
      by rw [goH 22 (by decide)]; rfl, by rw [goH 27 (by decide)]; rfl,
      ?_, ?_, hS, fun _ x => ⟨by simp only [h48, hD_eq], by simp only [h49, h48, hD_eq]⟩⟩
    · rw [show (48 : Nat) = (mDel ++ headAcc).length + [].length from rfl]
      exact get_in_m_ox [n49] [] (mDel ++ headAcc) n48
    · rw [show (49 : Nat) = (mDel ++ headAcc).length + [n48].length from rfl]
      exact get_head_ox n49 [n48] (mDel ++ headAcc)

/-! ## 3. `mkRestGamma4Nodes` Vocabulary & Fold Soundness -/

namespace DagSoundAux
theorem fst_ite_vocab {α : Type} {c : Bool} {l1 l2 : List (OxI.NNode 6)} {a1 a2 : α}
    (h1 : ∀ nd ∈ l1, nd.op ≤ 7 ∨ nd.op = 11) (h2 : ∀ nd ∈ l2, nd.op ≤ 7 ∨ nd.op = 11) :
    ∀ nd ∈ (if c = true then (l1, a1) else (l2, a2)).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  cases c <;> assumption
end DagSoundAux
open DagSoundAux

private def g4OneDih (sig k base : Nat) : List (OxI.NNode 6) × Nat :=
  let (i1, i2, i3, i4, i5, i6) := restDihPerm k
  let dxB := restDx4Block (6 + i1) (6 + i2) (6 + i3) (6 + i4) (6 + i5) (6 + i6) 27 14 15 base
  let dxIdx := base + 8
  let sm := (sig / (Nat.pow 4 k)) % 4
  let dB := restDihFromDx4Block i1 dxIdx 49 12 13 17 18 sm (base + 9)
  (dxB ++ dB, base + 9 + dB.length - 1)

private def g4AddDihTerm (cfg : RestFormulaCfg) (idxNegG : Nat) (k : Fin 6)
    (dIdx accIdx base : Nat) : List (OxI.NNode 6) × Nat :=
  let wBlk : List (OxI.NNode 6) :=
    if !cfg.lmMask k then
      [mk2 4 20 idxNegG]
    else
      [mk2 4 k.val 22, mk2 2 21 base, mk2 4 (base + 1) idxNegG]
  let wIdx0 := base + wBlk.length - 1
  let bB := base + wBlk.length
  let (bBlk, wIdx) : List (OxI.NNode 6) × Nat :=
    if k.val == 0 && cfg.cB.n != 0 then
      ([mkc cfg.cB, mk2 2 wIdx0 bB], bB + 1)
    else
      ([], wIdx0)
  let bM := bB + bBlk.length
  let mBlk : List (OxI.NNode 6) := [mk2 4 dIdx wIdx, mk2 2 accIdx bM]
  (wBlk ++ bBlk ++ mBlk, bM + 1)

private theorem g4AddDihTerm_vocab (cfg : RestFormulaCfg) (idxNegG : Nat) (k : Fin 6)
    (dIdx accIdx base : Nat) :
    ∀ nd ∈ (g4AddDihTerm cfg idxNegG k dIdx accIdx base).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold g4AddDihTerm
  refine vocab_app (vocab_app ?_ ?_) ?_
  · intro nd h; cases hlm : cfg.lmMask k <;> simp only [hlm, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; left; simp [mk2]
    · rcases h with rfl | rfl | rfl <;> (left; simp [mk2])
  · intro nd h; cases hb : (k.val == 0 && cfg.cB.n != 0) <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc])
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> (left; simp [mk2])

theorem mkRestGamma4Nodes_vocab (cfg : RestFormulaCfg) (sig : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkRestGamma4Nodes cfg sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkRestGamma4Nodes
  refine vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app
    (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact restPreludeNodes_vocab _ _ _ _ _
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc])
  · exact g4AddDihTerm_vocab cfg _ 0 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 1 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 2 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 3 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 4 _ _ _
  · exact g4AddDihTerm_vocab cfg _ 5 _ _ _
  · exact fst_ite_vocab (fun _ h => nomatch h) (fun nd h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc]))
  · intro nd h; cases hc : (cfg.cC.n == 0) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc])
    · cases h

private theorem fold_g4_oneDih (acc : List ((Fin 6 → ℝ) → ℝ))
    {k sm : Nat} {fS f2SD : (Fin 6 → ℝ) → ℝ}
    (hy : ∀ i : Fin 6, idxGetG acc i.val = some (fun x => x i))
    (hx : ∀ i : Fin 6, idxGetG acc (6 + i.val) = some (fun x => x i * x i))
    (hS : idxGetG acc 27 = some fS)
    (hc0 : idxGetG acc 12 = some (fun _ => (0 : ℝ)))
    (hc1 : idxGetG acc 13 = some (fun _ => (1 : ℝ)))
    (hc2 : idxGetG acc 14 = some (fun _ => (2 : ℝ)))
    (hc3 : idxGetG acc 15 = some (fun _ => (3 : ℝ)))
    (hPi2 : idxGetG acc 17 = some (fun _ => Real.pi / 2))
    (hPi4 : idxGetG acc 18 = some (fun _ => Real.pi / 4))
    (h2SD : idxGetG acc 49 = some f2SD)
    (hlen : 50 ≤ acc.length) :
    ∃ (fd : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      let (i1, i2, i3, i4, i5, i6) := restDihPerm k
      let dxB := restDx4Block (6 + i1) (6 + i2) (6 + i3) (6 + i4) (6 + i5) (6 + i6) 27 14 15 acc.length
      let dB := restDihFromDx4Block i1 (acc.length + 8) 49 12 13 17 18 sm (acc.length + 9)
      FoldI evalOxFunI (dxB ++ dB) acc = some (fd :: more ++ acc) ∧
      (fd :: more).length = (dxB ++ dB).length ∧
      (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
        (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        fS x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5 →
        f2SD x = Real.sqrt (deltaXY x) * 2 →
        (∀ nd ∈ dxB ++ dB, nd.op = 5 →
          ∀ f, idxGetG (tail ++ (fd :: more ++ acc)) nd.a = some f → 0 < f x) →
        fd x = dihYPerm k x) := by
  have helper : ∀ (j1 j2 j3 j4 j5 j6 : Fin 6),
      ∃ (fd : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
        let dxB := restDx4Block (6 + j1.val) (6 + j2.val) (6 + j3.val) (6 + j4.val) (6 + j5.val) (6 + j6.val) 27 14 15 acc.length
        let dB := restDihFromDx4Block j1.val (acc.length + 8) 49 12 13 17 18 sm (acc.length + 9)
        FoldI evalOxFunI (dxB ++ dB) acc = some (fd :: more ++ acc) ∧
        (fd :: more).length = (dxB ++ dB).length ∧
        (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
          fS x = x j1 * x j1 + x j2 * x j2 + x j3 * x j3 + x j4 * x j4 + x j5 * x j5 + x j6 * x j6 →
          (∀ nd ∈ dxB ++ dB, nd.op = 5 →
            ∀ f, idxGetG (tail ++ (fd :: more ++ acc)) nd.a = some f → 0 < f x) →
          fd x = Real.pi / 2 + Real.arctan (-(deltaX4 (x j1 * x j1) (x j2 * x j2) (x j3 * x j3)
            (x j4 * x j4) (x j5 * x j5) (x j6 * x j6)) * (x j1 * f2SD x)⁻¹)) := by
    intro j1 j2 j3 j4 j5 j6
    obtain ⟨fdx, mdx, hfdx, hldx, hfdx_eq⟩ := fold_restDx4Block acc
      (hx j1) (hx j2) (hx j3) (hx j4) (hx j5) (hx j6) hS hc2 hc3
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    set acc1 := (fdx :: mdx) ++ acc
    have hlen1 : acc1.length = acc.length + 9 := by simp only [acc1, List.length_append, hldx]; omega
    have go : ∀ idx, idx < acc.length → idxGetG acc1 idx = idxGetG acc idx := fun idx hi =>
      idxGetG_append (fdx :: mdx) acc idx hi
    have hgetDx : idxGetG acc1 (acc.length + 8) = some fdx := by
      rw [show acc.length + 8 = acc.length + mdx.length from by simp only [List.length_cons] at hldx; omega]
      exact get_head_ox fdx mdx acc
    obtain ⟨fd, md, hfd, hld, hfd_eq⟩ := fold_restDihFromDx4Block acc1
      (yEdge := j1.val) (dx4Idx := acc.length + 8) (twoSD := 49)
      (c0 := 12) (c1 := 13) (pPi2 := 17) (pPi4 := 18) (sm := sm)
      (by rw [go _ (by omega), hy j1]) hgetDx (by rw [go 49 (by omega), h2SD])
      (by rw [go 12 (by omega), hc0]) (by rw [go 13 (by omega), hc1])
      (by rw [go 17 (by omega), hPi2]) (by rw [go 18 (by omega), hPi4])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hlen1] at hfd hld hfd_eq
    refine ⟨fd, md ++ (fdx :: mdx), ?_, ?_, ?_⟩
    · simpa [acc1, List.cons_append, List.append_assoc] using fold_append_chain hfdx hfd
    · simp only [List.length_cons, List.length_append] at hldx hld ⊢
      have : (restDx4Block (6 + j1.val) (6 + j2.val) (6 + j3.val) (6 + j4.val) (6 + j5.val) (6 + j6.val) 27 14 15 acc.length).length = 9 := rfl
      omega
    · intro tail x hSx hinv
      have hinv' : ∀ nd ∈ restDihFromDx4Block j1.val (acc.length + 8) 49 12 13 17 18 sm (acc.length + 9),
          nd.op = 5 → ∀ f, idxGetG (tail ++ (fd :: md ++ acc1)) nd.a = some f → 0 < f x := by
        intro nd hnd hop f hf
        refine hinv nd (List.mem_append_right _ hnd) hop f ?_
        simpa [acc1, List.cons_append, List.append_assoc] using hf
      rw [hfd_eq tail x hinv', hfdx_eq x hSx]
  have finish : ∀ {y1 y2 y3 y4 y5 y6 : ℝ} {x : Fin 6 → ℝ},
      0 < y1 → 0 < deltaXY x →
      deltaXY x = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
      Real.pi / 2 + Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
        (y1 * (Real.sqrt (deltaXY x) * 2))⁻¹) = dihY y1 y2 y3 y4 y5 y6 := by
    intro y1 y2 y3 y4 y5 y6 x hy1 hdel hdeq
    rw [hdeq]; rw [hdeq] at hdel
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hdel]
    rw [show Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
        y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2) by
      rw [sqrt_4_mul_sq_mul hy1 (le_of_lt hdel)]; ring]
  match k with
  | 0 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 0 1 2 3 4 5
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]) hinv, h2]
    exact finish (hpos 0) hdel rfl
  | 1 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 1 2 0 4 5 3
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 1) hdel (by unfold deltaXY deltaX; ring)
  | 2 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 2 0 1 5 3 4
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 2) hdel (by unfold deltaXY deltaX; ring)
  | 3 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 3 2 4 0 5 1
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 3) hdel (by unfold deltaXY deltaX; ring)
  | 4 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 4 0 5 1 3 2
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    exact finish (hpos 4) hdel (by unfold deltaXY deltaX; ring)
  | k' + 5 =>
    obtain ⟨fd, more, hf, hl, heq⟩ := helper 5 0 4 2 3 1
    refine ⟨fd, more, hf, hl, fun tail x hpos hdel hSx h2 hinv => ?_⟩
    rw [heq tail x (by rw [hSx]; ring) hinv, h2]
    have hdp : dihYPerm (k' + 5) x = dihY (x 5) (x 0) (x 4) (x 2) (x 3) (x 1) := by
      unfold dihYPerm; rfl
    rw [hdp]; exact finish (hpos 5) hdel (by unfold deltaXY deltaX; ring)

private theorem fold_g4_addDihTerm (cfg : RestFormulaCfg) (k : Fin 6)
    (dIdx accIdx idxNegG : Nat) (acc : List ((Fin 6 → ℝ) → ℝ))
    {fD fAcc : (Fin 6 → ℝ) → ℝ}
    (hYk : idxGetG acc k.val = some (fun x => x k))
    (h20 : idxGetG acc 20 = some (fun _ => 4 * mm1 / Real.pi))
    (h21 : idxGetG acc 21 = some (fun _ => gchi0R))
    (h22 : idxGetG acc 22 = some (fun _ => gchi1R))
    (hNegG : idxGetG acc idxNegG = some (fun _ => -(qrToQ cfg.gQ : ℝ)))
    (hD : idxGetG acc dIdx = some fD)
    (hAcc : idxGetG acc accIdx = some fAcc)
    (hlen : 23 ≤ acc.length) (hlNeg : idxNegG < acc.length)
    (hlD : dIdx < acc.length) (hlAcc : accIdx < acc.length) :
    let res := g4AddDihTerm cfg idxNegG k dIdx accIdx acc.length
    ∃ (fNew : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI res.1 acc = some (fNew :: more ++ acc) ∧
      (fNew :: more).length = res.1.length ∧
      idxGetG (fNew :: more ++ acc) res.2 = some fNew ∧
      res.2 = acc.length + res.1.length - 1 ∧
      0 < res.1.length ∧
      (∀ x, fNew x = fAcc x + fD x * restDerivCoef cfg k x) := by
  set base := acc.length
  set wBlk : List (OxI.NNode 6) :=
    if !cfg.lmMask k then [mk2 4 20 idxNegG]
    else [mk2 4 k.val 22, mk2 2 21 base, mk2 4 (base + 1) idxNegG]
  have hwPos : 0 < wBlk.length := by cases hlm : cfg.lmMask k <;> simp [wBlk, hlm]
  have hwFold : ∃ (fw0 : (Fin 6 → ℝ) → ℝ) (mw0 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI wBlk acc = some (fw0 :: mw0 ++ acc) ∧
      (fw0 :: mw0).length = wBlk.length ∧
      (∀ x, fw0 x = if cfg.lmMask k then (gchi0R + x k * gchi1R) * (-(qrToQ cfg.gQ : ℝ))
                    else (4 * mm1 / Real.pi) * (-(qrToQ cfg.gQ : ℝ))) := by
    cases hlm : cfg.lmMask k
    · simp only [wBlk, hlm, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨w0, hw0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (4 * mm1 / Real.pi) * (-(qrToQ cfg.gQ : ℝ)))
      have s0 : evalOxFunI acc (mk2 4 20 idxNegG) = some w0 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [h20, hNegG, hw0]
      exact ⟨w0, [], fold_cons_eq s0 rfl, rfl, fun x => by simp [hw0]⟩
    · simp only [wBlk, hlm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w0, hw0⟩ := opaque_fn (fun x => x k * gchi1R)
      obtain ⟨w1, hw1⟩ := opaque_fn (fun x => gchi0R + w0 x)
      obtain ⟨w2, hw2⟩ := opaque_fn (fun x => w1 x * (-(qrToQ cfg.gQ : ℝ)))
      have s0 : evalOxFunI acc (mk2 4 k.val 22) = some w0 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [hYk, h22, hw0]
      have s1 : evalOxFunI ([w0] ++ acc) (mk2 2 21 base) = some w1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [w0] acc 21 (by omega), h21,
            show base = acc.length + [].length from rfl, get_head_ox w0 [] acc, hw1]
      have s2 : evalOxFunI ([w1, w0] ++ acc) (mk2 4 (base + 1) idxNegG) = some w2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 1 = acc.length + [w0].length from rfl, get_head_ox w1 [w0] acc,
            idxGetG_append [w1, w0] acc idxNegG (by omega), hNegG, hw2]
      exact ⟨w2, [w1, w0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl,
        fun x => by simp [hw2, hw1, hw0]⟩
  obtain ⟨fw0, mw0, hfw0, hlw0, hfw0_eq⟩ := hwFold
  set acc1 := (fw0 :: mw0) ++ acc
  have hl1 : acc1.length = base + wBlk.length := by simp only [acc1, List.length_append, hlw0, base]; omega
  have hgetW0 : idxGetG acc1 (base + wBlk.length - 1) = some fw0 := by
    rw [show base + wBlk.length - 1 = acc.length + mw0.length from by simp only [List.length_cons] at hlw0; omega]
    exact get_head_ox fw0 mw0 acc
  set bBlk : List (OxI.NNode 6) :=
    if k.val == 0 && cfg.cB.n != 0 then [mkc cfg.cB, mk2 2 (base + wBlk.length - 1) (base + wBlk.length)]
    else []
  set wIdx : Nat := if k.val == 0 && cfg.cB.n != 0 then base + wBlk.length + 1 else base + wBlk.length - 1
  have hbFold : ∃ (fw : (Fin 6 → ℝ) → ℝ) (mb : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bBlk acc1 = some (mb ++ acc1) ∧
      mb.length = bBlk.length ∧
      idxGetG (mb ++ acc1) wIdx = some fw ∧
      (∀ x, fw x = restDerivCoef cfg k x) := by
    by_cases hcb : (k.val == 0 && cfg.cB.n != 0) = true
    · simp only [bBlk, wIdx, hcb, ↓reduceIte]
      have hk0 : k = 0 := Fin.ext (by simp only [Bool.and_eq_true, beq_iff_eq] at hcb; exact hcb.1)
      obtain ⟨fb0, hfb0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.cB : ℝ))
      obtain ⟨fb1, hfb1⟩ := opaque_fn (fun x => fw0 x + fb0 x)
      have s0 : evalOxFunI acc1 (mkc cfg.cB) = some fb0 := by
        simp [evalOxFunI, evalOxFun, mkc, qrToQ_def, hfb0]
      have s1 : evalOxFunI ([fb0] ++ acc1) (mk2 2 (base + wBlk.length - 1) (base + wBlk.length)) = some fb1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [fb0] acc1 _ (by omega), hgetW0,
            show base + wBlk.length = acc1.length + [].length from by rw [hl1]; rfl, get_head_ox fb0 [] acc1, hfb1]
      refine ⟨fb1, [fb1, fb0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, fun x => ?_⟩
      · rw [show base + wBlk.length + 1 = acc1.length + [fb0].length from by rw [hl1]; rfl]
        exact get_head_ox fb1 [fb0] acc1
      · simp only [hfb1, hfb0, hfw0_eq, restDerivCoef, hk0, ↓reduceIte]
    · simp only [bBlk, wIdx, hcb, ↓reduceIte]
      refine ⟨fw0, [], rfl, rfl, hgetW0, fun x => ?_⟩
      unfold restDerivCoef; dsimp only
      rw [hfw0_eq]
      by_cases hk0 : k = 0
      · subst hk0
        have hn0 : cfg.cB.n = 0 := by
          simp only [Fin.val_zero, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq,
            decide_eq_true_eq, not_not] at hcb
          exact hcb
        have hq0 : (qrToQ cfg.cB : ℝ) = 0 := by simp only [qrToQ_def]; simp [hn0]
        simp [hq0]
      · simp [hk0]
  obtain ⟨fw, mb, hfb, hlb, hgetW, hfw_eq⟩ := hbFold
  set acc2 := mb ++ acc1
  set bM := base + wBlk.length + bBlk.length
  have hl2 : acc2.length = bM := by simp [acc2, hlb, hl1, bM]; omega
  obtain ⟨fm0, hfm0⟩ := opaque_fn (fun x => fD x * fw x)
  obtain ⟨fm1, hfm1⟩ := opaque_fn (fun x => fAcc x + fm0 x)
  have hmFold : FoldI evalOxFunI [mk2 4 dIdx wIdx, mk2 2 accIdx bM] acc2 = some ([fm1, fm0] ++ acc2) := by
    have s0 : evalOxFunI acc2 (mk2 4 dIdx wIdx) = some fm0 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [idxGetG_append mb acc1 dIdx (by omega), idxGetG_append _ acc dIdx hlD, hD, hgetW, hfm0]
    have s1 : evalOxFunI ([fm0] ++ acc2) (mk2 2 accIdx bM) = some fm1 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [idxGetG_append [fm0] acc2 accIdx (by omega), idxGetG_append mb acc1 accIdx (by omega),
          idxGetG_append _ acc accIdx hlAcc, hAcc,
          show bM = acc2.length + [].length from by rw [hl2]; rfl, get_head_ox fm0 [] acc2, hfm1]
    exact fold_cons_eq s0 (fold_cons_eq s1 rfl)
  have hres_eq : g4AddDihTerm cfg idxNegG k dIdx accIdx acc.length =
      (wBlk ++ bBlk ++ [mk2 4 dIdx wIdx, mk2 2 accIdx bM], bM + 1) := by
    cases hcb : (k.val == 0 && cfg.cB.n != 0) <;>
      simp only [g4AddDihTerm, wBlk, bBlk, wIdx, bM, base, hcb, ↓reduceIte, Bool.false_eq_true]
  rw [hres_eq]
  refine ⟨fm1, [fm0] ++ mb ++ (fw0 :: mw0), ?_, ?_, ?_, ?_, ?_, fun x => by simp [hfm1, hfm0, hfw_eq]⟩
  · have hc := fold_append_chain (fold_append_chain hfw0 hfb) hmFold
    simpa [acc2, acc1, List.cons_append, List.append_assoc] using hc
  · simp only [List.length_cons, List.length_append] at hlw0 hlb ⊢; omega
  · rw [show (fm1 :: ([fm0] ++ mb ++ (fw0 :: mw0))) ++ acc = [fm1, fm0] ++ acc2 by simp [acc2, acc1, List.append_assoc]]
    rw [show bM + 1 = acc2.length + [fm0].length from by rw [hl2]; rfl]
    exact get_head_ox fm1 [fm0] acc2
  · simp only [List.length_append, List.length_cons, List.length_nil, bM, base]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega

private def g4BumpPair (cfg : RestFormulaCfg) (a5 u : Nat) : List (OxI.NNode 6) × Nat :=
  if !cfg.hasBump then ([], a5)
  else
    ([ mkc ⟨1, 1⟩, mkc ⟨63, 49⟩, mk2 4 0 u, mk2 3 (u + 2) (u + 1),
       mk2 4 3 u, mk2 3 (u + 4) (u + 1), mk2 4 (u + 5) (u + 5), mk2 4 (u + 3) (u + 3),
       mk2 3 (u + 6) (u + 7), mkc ⟨125000, 106928⟩, mk2 4 (u + 8) (u + 9), mk2 2 a5 (u + 10)
     ], u + 11)

set_option maxHeartbeats 2500000 in
private theorem fold_mkRestGamma4Nodes_core (cfg : RestFormulaCfg) (sig : Nat)
    (s : OxI.QR × OxI.QR × OxI.QR × OxI.QR)
    (bd0 : List (OxI.NNode 6)) (d0 b1 : Nat)
    (hbd0 : (bd0, d0) = g4OneDih sig 0 50) (hb1 : b1 = 50 + bd0.length)
    (bd1 : List (OxI.NNode 6)) (d1 b2 : Nat)
    (hbd1 : (bd1, d1) = g4OneDih sig 1 b1) (hb2 : b2 = b1 + bd1.length)
    (bd2 : List (OxI.NNode 6)) (d2 b3 : Nat)
    (hbd2 : (bd2, d2) = g4OneDih sig 2 b2) (hb3 : b3 = b2 + bd2.length)
    (bd3 : List (OxI.NNode 6)) (d3 b4 : Nat)
    (hbd3 : (bd3, d3) = g4OneDih sig 3 b3) (hb4 : b4 = b3 + bd3.length)
    (bd4 : List (OxI.NNode 6)) (d4 b5 : Nat)
    (hbd4 : (bd4, d4) = g4OneDih sig 4 b4) (hb5 : b5 = b4 + bd4.length)
    (bd5 : List (OxI.NNode 6)) (d5 t : Nat)
    (hbd5 : (bd5, d5) = g4OneDih sig 5 b5) (ht : t = b5 + bd5.length)
    (t0 : List (OxI.NNode 6)) (a0 c1 : Nat)
    (ht0_eq : (t0, a0) = g4AddDihTerm cfg (t + 5) 0 d0 (t + 4) (t + 6)) (hc1 : c1 = t + 6 + t0.length)
    (t1 : List (OxI.NNode 6)) (a1 c2 : Nat)
    (ht1_eq : (t1, a1) = g4AddDihTerm cfg (t + 5) 1 d1 a0 c1) (hc2_eq : c2 = c1 + t1.length)
    (t2 : List (OxI.NNode 6)) (a2 c3 : Nat)
    (ht2_eq : (t2, a2) = g4AddDihTerm cfg (t + 5) 2 d2 a1 c2) (hc3_eq : c3 = c2 + t2.length)
    (t3 : List (OxI.NNode 6)) (a3 c4 : Nat)
    (ht3_eq : (t3, a3) = g4AddDihTerm cfg (t + 5) 3 d3 a2 c3) (hc4_eq : c4 = c3 + t3.length)
    (t4 : List (OxI.NNode 6)) (a4 c5 : Nat)
    (ht4_eq : (t4, a4) = g4AddDihTerm cfg (t + 5) 4 d4 a3 c4) (hc5_eq : c5 = c4 + t4.length)
    (t5 : List (OxI.NNode 6)) (a5 u : Nat)
    (ht5_eq : (t5, a5) = g4AddDihTerm cfg (t + 5) 5 d5 a4 c5) (hu : u = c5 + t5.length)
    (bmpN : List (OxI.NNode 6)) (idxAB v : Nat)
    (hbmp_eq : (bmpN, idxAB) = g4BumpPair cfg a5 u) (hv : v = u + bmpN.length)
    (cN : List (OxI.NNode 6))
    (hcN_eq : cN = if cfg.cC.n == 0 then [] else [mkc cfg.cC, mk2 2 idxAB v]) :
    let nodes := restPreludeNodes true s.1 s.2.1 s.2.2.1 s.2.2.2 ++
      bd0 ++ bd1 ++ bd2 ++ bd3 ++ bd4 ++ bd5 ++
      [mkc (cfg.gQ.mul ⟨1, 11⟩), mk2 4 48 t, mkc cfg.gQ, mk2 4 19 (t + 2), mk2 2 (t + 1) (t + 3),
       mkc (OxI.QR.neg cfg.gQ)] ++
      t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ bmpN ++ cN
    ∃ ff fs,
      FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        InvPosCond nodes (ff :: fs) x →
        ff x = restGamma4Target cfg x) := by
  have hbd0_1 : bd0 = (g4OneDih sig 0 50).1 := congrArg Prod.fst hbd0
  have hd0_eq : d0 = (g4OneDih sig 0 50).2 := congrArg Prod.snd hbd0
  have hbd1_1 : bd1 = (g4OneDih sig 1 b1).1 := congrArg Prod.fst hbd1
  have hd1_eq : d1 = (g4OneDih sig 1 b1).2 := congrArg Prod.snd hbd1
  have hbd2_1 : bd2 = (g4OneDih sig 2 b2).1 := congrArg Prod.fst hbd2
  have hd2_eq : d2 = (g4OneDih sig 2 b2).2 := congrArg Prod.snd hbd2
  have hbd3_1 : bd3 = (g4OneDih sig 3 b3).1 := congrArg Prod.fst hbd3
  have hd3_eq : d3 = (g4OneDih sig 3 b3).2 := congrArg Prod.snd hbd3
  have hbd4_1 : bd4 = (g4OneDih sig 4 b4).1 := congrArg Prod.fst hbd4
  have hd4_eq : d4 = (g4OneDih sig 4 b4).2 := congrArg Prod.snd hbd4
  have hbd5_1 : bd5 = (g4OneDih sig 5 b5).1 := congrArg Prod.fst hbd5
  have hd5_eq : d5 = (g4OneDih sig 5 b5).2 := congrArg Prod.snd hbd5
  have ht0_1 : t0 = (g4AddDihTerm cfg (t + 5) 0 d0 (t + 4) (t + 6)).1 := congrArg Prod.fst ht0_eq
  have ha0_eq : a0 = (g4AddDihTerm cfg (t + 5) 0 d0 (t + 4) (t + 6)).2 := congrArg Prod.snd ht0_eq
  have ht1_1 : t1 = (g4AddDihTerm cfg (t + 5) 1 d1 a0 c1).1 := congrArg Prod.fst ht1_eq
  have ha1_eq : a1 = (g4AddDihTerm cfg (t + 5) 1 d1 a0 c1).2 := congrArg Prod.snd ht1_eq
  have ht2_1 : t2 = (g4AddDihTerm cfg (t + 5) 2 d2 a1 c2).1 := congrArg Prod.fst ht2_eq
  have ha2_eq : a2 = (g4AddDihTerm cfg (t + 5) 2 d2 a1 c2).2 := congrArg Prod.snd ht2_eq
  have ht3_1 : t3 = (g4AddDihTerm cfg (t + 5) 3 d3 a2 c3).1 := congrArg Prod.fst ht3_eq
  have ha3_eq : a3 = (g4AddDihTerm cfg (t + 5) 3 d3 a2 c3).2 := congrArg Prod.snd ht3_eq
  have ht4_1 : t4 = (g4AddDihTerm cfg (t + 5) 4 d4 a3 c4).1 := congrArg Prod.fst ht4_eq
  have ha4_eq : a4 = (g4AddDihTerm cfg (t + 5) 4 d4 a3 c4).2 := congrArg Prod.snd ht4_eq
  have ht5_1 : t5 = (g4AddDihTerm cfg (t + 5) 5 d5 a4 c5).1 := congrArg Prod.fst ht5_eq
  have ha5_eq : a5 = (g4AddDihTerm cfg (t + 5) 5 d5 a4 c5).2 := congrArg Prod.snd ht5_eq
  have hbmp_1 : bmpN = (g4BumpPair cfg a5 u).1 := congrArg Prod.fst hbmp_eq
  have hidxAB_eq : idxAB = (g4BumpPair cfg a5 u).2 := congrArg Prod.snd hbmp_eq
  obtain ⟨acc0, fS, fsD, f2sD, hpre, hl0, hy0, hx0, hc0, hc1_0, hc2, hc3, _, hPi2, hPi4, h8m, h4m, hg0, hg1,
    hS0, hsD0, h2sD0, hS_eq, hsD_eq⟩ := fold_restPreludeNodes true s.1 s.2.1 s.2.2.1 s.2.2.2
  have hsD_e : ∀ x, fsD x = Real.sqrt (deltaXY x) := fun x => (hsD_eq rfl x).1
  have h2sD_e : ∀ x, f2sD x = Real.sqrt (deltaXY x) * 2 := fun x => (hsD_eq rfl x).2
  -- Fold 6 dihedral blocks:
  have h50_b1 : 50 ≤ b1 := hb1 ▸ Nat.le_add_right _ _
  have hb1_b2 : b1 ≤ b2 := hb2 ▸ Nat.le_add_right _ _
  have hb2_b3 : b2 ≤ b3 := hb3 ▸ Nat.le_add_right _ _
  have hb3_b4 : b3 ≤ b4 := hb4 ▸ Nat.le_add_right _ _
  have hb4_b5 : b4 ≤ b5 := hb5 ▸ Nat.le_add_right _ _
  have hb5_t  : b5 ≤ t  := ht  ▸ Nat.le_add_right _ _
  have h50_b2 : 50 ≤ b2 := Nat.le_trans h50_b1 hb1_b2
  have h50_b3 : 50 ≤ b3 := Nat.le_trans h50_b2 hb2_b3
  have h50_b4 : 50 ≤ b4 := Nat.le_trans h50_b3 hb3_b4
  have h50_b5 : 50 ≤ b5 := Nat.le_trans h50_b4 hb4_b5
  have ht50   : 50 ≤ t  := Nat.le_trans h50_b5 hb5_t
  have hlt50 : ∀ i : Fin 6, i.val < 50 := fun i => Nat.lt_trans i.isLt (by decide)
  have h6lt50 : ∀ i : Fin 6, 6 + i.val < 50 := fun i => Nat.lt_trans (Nat.add_lt_add_left i.isLt 6) (by decide)
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_g4_oneDih acc0 (k := 0) (sm := (sig / 4 ^ 0) % 4)
    hy0 hx0 hS0 hc0 hc1_0 hc2 hc3 hPi2 hPi4 h2sD0 (by rw [hl0])
  rw [hl0] at hfd0 hld0 hfd0_eq
  have hfd0' : FoldI evalOxFunI bd0 acc0 = some (fd0 :: md0 ++ acc0) := by rwa [hbd0_1]
  have hld0' : (fd0 :: md0).length = bd0.length := by rwa [hbd0_1]
  set acc1 := (fd0 :: md0) ++ acc0
  have hl1 : acc1.length = b1 := by rw [hb1, show acc1.length = (fd0 :: md0).length + acc0.length from List.length_append .., hld0', hl0, Nat.add_comm]
  have g1 : ∀ idx < 50, idxGetG acc1 idx = idxGetG acc0 idx := fun idx hi => idxGetG_append _ acc0 idx (by rw [hl0]; exact hi)
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_g4_oneDih acc1 (k := 1) (sm := (sig / 4 ^ 1) % 4)
    (fun i => by rw [g1 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g1 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g1 27 (by decide)]; exact hS0) (by rw [g1 12 (by decide)]; exact hc0)
    (by rw [g1 13 (by decide)]; exact hc1_0) (by rw [g1 14 (by decide)]; exact hc2)
    (by rw [g1 15 (by decide)]; exact hc3) (by rw [g1 17 (by decide)]; exact hPi2)
    (by rw [g1 18 (by decide)]; exact hPi4) (by rw [g1 49 (by decide)]; exact h2sD0) (by rw [hl1]; exact h50_b1)
  rw [hl1] at hfd1 hld1 hfd1_eq
  have hfd1' : FoldI evalOxFunI bd1 acc1 = some (fd1 :: md1 ++ acc1) := by rwa [hbd1_1]
  have hld1' : (fd1 :: md1).length = bd1.length := by rwa [hbd1_1]
  set acc2 := (fd1 :: md1) ++ acc1
  have hl2 : acc2.length = b2 := by rw [hb2, show acc2.length = (fd1 :: md1).length + acc1.length from List.length_append .., hld1', hl1, Nat.add_comm]
  have g2 : ∀ idx < 50, idxGetG acc2 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc1 idx (by rw [hl1]; exact Nat.lt_of_lt_of_le hi h50_b1), g1 idx hi]
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_g4_oneDih acc2 (k := 2) (sm := (sig / 4 ^ 2) % 4)
    (fun i => by rw [g2 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g2 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g2 27 (by decide)]; exact hS0) (by rw [g2 12 (by decide)]; exact hc0)
    (by rw [g2 13 (by decide)]; exact hc1_0) (by rw [g2 14 (by decide)]; exact hc2)
    (by rw [g2 15 (by decide)]; exact hc3) (by rw [g2 17 (by decide)]; exact hPi2)
    (by rw [g2 18 (by decide)]; exact hPi4) (by rw [g2 49 (by decide)]; exact h2sD0) (by rw [hl2]; exact h50_b2)
  rw [hl2] at hfd2 hld2 hfd2_eq
  have hfd2' : FoldI evalOxFunI bd2 acc2 = some (fd2 :: md2 ++ acc2) := by rwa [hbd2_1]
  have hld2' : (fd2 :: md2).length = bd2.length := by rwa [hbd2_1]
  set acc3 := (fd2 :: md2) ++ acc2
  have hl3 : acc3.length = b3 := by rw [hb3, show acc3.length = (fd2 :: md2).length + acc2.length from List.length_append .., hld2', hl2, Nat.add_comm]
  have g3 : ∀ idx < 50, idxGetG acc3 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc2 idx (by rw [hl2]; exact Nat.lt_of_lt_of_le hi h50_b2), g2 idx hi]
  obtain ⟨fd3, md3, hfd3, hld3, hfd3_eq⟩ := fold_g4_oneDih acc3 (k := 3) (sm := (sig / 4 ^ 3) % 4)
    (fun i => by rw [g3 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g3 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g3 27 (by decide)]; exact hS0) (by rw [g3 12 (by decide)]; exact hc0)
    (by rw [g3 13 (by decide)]; exact hc1_0) (by rw [g3 14 (by decide)]; exact hc2)
    (by rw [g3 15 (by decide)]; exact hc3) (by rw [g3 17 (by decide)]; exact hPi2)
    (by rw [g3 18 (by decide)]; exact hPi4) (by rw [g3 49 (by decide)]; exact h2sD0) (by rw [hl3]; exact h50_b3)
  rw [hl3] at hfd3 hld3 hfd3_eq
  have hfd3' : FoldI evalOxFunI bd3 acc3 = some (fd3 :: md3 ++ acc3) := by rwa [hbd3_1]
  have hld3' : (fd3 :: md3).length = bd3.length := by rwa [hbd3_1]
  set acc4 := (fd3 :: md3) ++ acc3
  have hl4 : acc4.length = b4 := by rw [hb4, show acc4.length = (fd3 :: md3).length + acc3.length from List.length_append .., hld3', hl3, Nat.add_comm]
  have g4 : ∀ idx < 50, idxGetG acc4 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc3 idx (by rw [hl3]; exact Nat.lt_of_lt_of_le hi h50_b3), g3 idx hi]
  obtain ⟨fd4, md4, hfd4, hld4, hfd4_eq⟩ := fold_g4_oneDih acc4 (k := 4) (sm := (sig / 4 ^ 4) % 4)
    (fun i => by rw [g4 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g4 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g4 27 (by decide)]; exact hS0) (by rw [g4 12 (by decide)]; exact hc0)
    (by rw [g4 13 (by decide)]; exact hc1_0) (by rw [g4 14 (by decide)]; exact hc2)
    (by rw [g4 15 (by decide)]; exact hc3) (by rw [g4 17 (by decide)]; exact hPi2)
    (by rw [g4 18 (by decide)]; exact hPi4) (by rw [g4 49 (by decide)]; exact h2sD0) (by rw [hl4]; exact h50_b4)
  rw [hl4] at hfd4 hld4 hfd4_eq
  have hfd4' : FoldI evalOxFunI bd4 acc4 = some (fd4 :: md4 ++ acc4) := by rwa [hbd4_1]
  have hld4' : (fd4 :: md4).length = bd4.length := by rwa [hbd4_1]
  set acc5 := (fd4 :: md4) ++ acc4
  have hl5 : acc5.length = b5 := by rw [hb5, show acc5.length = (fd4 :: md4).length + acc4.length from List.length_append .., hld4', hl4, Nat.add_comm]
  have g5 : ∀ idx < 50, idxGetG acc5 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc4 idx (by rw [hl4]; exact Nat.lt_of_lt_of_le hi h50_b4), g4 idx hi]
  obtain ⟨fd5, md5, hfd5, hld5, hfd5_eq⟩ := fold_g4_oneDih acc5 (k := 5) (sm := (sig / 4 ^ 5) % 4)
    (fun i => by rw [g5 _ (hlt50 i)]; exact hy0 i) (fun i => by rw [g5 _ (h6lt50 i)]; exact hx0 i)
    (by rw [g5 27 (by decide)]; exact hS0) (by rw [g5 12 (by decide)]; exact hc0)
    (by rw [g5 13 (by decide)]; exact hc1_0) (by rw [g5 14 (by decide)]; exact hc2)
    (by rw [g5 15 (by decide)]; exact hc3) (by rw [g5 17 (by decide)]; exact hPi2)
    (by rw [g5 18 (by decide)]; exact hPi4) (by rw [g5 49 (by decide)]; exact h2sD0) (by rw [hl5]; exact h50_b5)
  rw [hl5] at hfd5 hld5 hfd5_eq
  have hfd5' : FoldI evalOxFunI bd5 acc5 = some (fd5 :: md5 ++ acc5) := by rwa [hbd5_1]
  have hld5' : (fd5 :: md5).length = bd5.length := by rwa [hbd5_1]
  set acc6 := (fd5 :: md5) ++ acc5
  have hl6 : acc6.length = t := by rw [ht, show acc6.length = (fd5 :: md5).length + acc5.length from List.length_append .., hld5', hl5, Nat.add_comm]
  have g6 : ∀ idx < 50, idxGetG acc6 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc5 idx (by rw [hl5]; exact Nat.lt_of_lt_of_le hi h50_b5), g5 idx hi]
  -- Lookups for d0..d5 in `acc6`:
  have hone_d : ∀ k base, (g4OneDih sig k base).2 = base + (g4OneDih sig k base).1.length - 1 ∧ 0 < (g4OneDih sig k base).1.length := by
    intro k base; unfold g4OneDih
    have h9 : ∀ a b c d e f g h i j, (restDx4Block a b c d e f g h i j).length = 9 := fun _ _ _ _ _ _ _ _ _ _ => rfl
    have hp : ∀ a b c d, 0 < (restDihFromDx4Block a b 49 12 13 17 18 c d).length := fun a b c d => by unfold restDihFromDx4Block; split_ifs <;> simp
    simp only [List.length_append, h9]; have := hp (restDihPerm k).1 (base + 8) (sig / 4 ^ k % 4) (base + 9); omega
  have hlt_d0_b1 : d0 < b1 := by have ⟨hd, hp⟩ := hone_d 0 50; rw [← hbd0_1] at hd hp; rw [← hd0_eq] at hd; rw [hb1, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d1_b2 : d1 < b2 := by have ⟨hd, hp⟩ := hone_d 1 b1; rw [← hbd1_1] at hd hp; rw [← hd1_eq] at hd; rw [hb2, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d2_b3 : d2 < b3 := by have ⟨hd, hp⟩ := hone_d 2 b2; rw [← hbd2_1] at hd hp; rw [← hd2_eq] at hd; rw [hb3, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d3_b4 : d3 < b4 := by have ⟨hd, hp⟩ := hone_d 3 b3; rw [← hbd3_1] at hd hp; rw [← hd3_eq] at hd; rw [hb4, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d4_b5 : d4 < b5 := by have ⟨hd, hp⟩ := hone_d 4 b4; rw [← hbd4_1] at hd hp; rw [← hd4_eq] at hd; rw [hb5, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d5_t  : d5 < t  := by have ⟨hd, hp⟩ := hone_d 5 b5; rw [← hbd5_1] at hd hp; rw [← hd5_eq] at hd; rw [ht, hd]; exact Nat.sub_lt (Nat.add_pos_right _ hp) Nat.zero_lt_one
  have hlt_d0 : d0 < t := Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 (Nat.le_trans hb4_b5 hb5_t))))
  have hlt_d1 : d1 < t := Nat.lt_of_lt_of_le hlt_d1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 (Nat.le_trans hb4_b5 hb5_t)))
  have hlt_d2 : d2 < t := Nat.lt_of_lt_of_le hlt_d2_b3 (Nat.le_trans hb3_b4 (Nat.le_trans hb4_b5 hb5_t))
  have hlt_d3 : d3 < t := Nat.lt_of_lt_of_le hlt_d3_b4 (Nat.le_trans hb4_b5 hb5_t)
  have hlt_d4 : d4 < t := Nat.lt_of_lt_of_le hlt_d4_b5 hb5_t
  have hlt_d5 : d5 < t := hlt_d5_t
  have hget_d0 : idxGetG acc6 d0 = some fd0 := by
    have ⟨hd, hp⟩ := hone_d 0 50; rw [← hbd0_1] at hd hp; rw [← hd0_eq] at hd
    have hidx : d0 = acc0.length + md0.length := by
      rw [hl0, hd, ← hld0', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d0 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 hb4_b5)))),
        idxGetG_append _ acc4 d0 (by rw [hl4]; exact Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 (Nat.le_trans hb2_b3 hb3_b4))),
        idxGetG_append _ acc3 d0 (by rw [hl3]; exact Nat.lt_of_lt_of_le hlt_d0_b1 (Nat.le_trans hb1_b2 hb2_b3)),
        idxGetG_append _ acc2 d0 (by rw [hl2]; exact Nat.lt_of_lt_of_le hlt_d0_b1 hb1_b2),
        idxGetG_append _ acc1 d0 (by rw [hl1]; exact hlt_d0_b1), hidx]; exact get_head_ox fd0 md0 acc0
  have hget_d1 : idxGetG acc6 d1 = some fd1 := by
    have ⟨hd, hp⟩ := hone_d 1 b1; rw [← hbd1_1] at hd hp; rw [← hd1_eq] at hd
    have hidx : d1 = acc1.length + md1.length := by
      rw [hl1, hd, ← hld1', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d1 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d1_b2 (Nat.le_trans hb2_b3 (Nat.le_trans hb3_b4 hb4_b5))),
        idxGetG_append _ acc4 d1 (by rw [hl4]; exact Nat.lt_of_lt_of_le hlt_d1_b2 (Nat.le_trans hb2_b3 hb3_b4)),
        idxGetG_append _ acc3 d1 (by rw [hl3]; exact Nat.lt_of_lt_of_le hlt_d1_b2 hb2_b3),
        idxGetG_append _ acc2 d1 (by rw [hl2]; exact hlt_d1_b2), hidx]; exact get_head_ox fd1 md1 acc1
  have hget_d2 : idxGetG acc6 d2 = some fd2 := by
    have ⟨hd, hp⟩ := hone_d 2 b2; rw [← hbd2_1] at hd hp; rw [← hd2_eq] at hd
    have hidx : d2 = acc2.length + md2.length := by
      rw [hl2, hd, ← hld2', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d2 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d2_b3 (Nat.le_trans hb3_b4 hb4_b5)),
        idxGetG_append _ acc4 d2 (by rw [hl4]; exact Nat.lt_of_lt_of_le hlt_d2_b3 hb3_b4),
        idxGetG_append _ acc3 d2 (by rw [hl3]; exact hlt_d2_b3), hidx]; exact get_head_ox fd2 md2 acc2
  have hget_d3 : idxGetG acc6 d3 = some fd3 := by
    have ⟨hd, hp⟩ := hone_d 3 b3; rw [← hbd3_1] at hd hp; rw [← hd3_eq] at hd
    have hidx : d3 = acc3.length + md3.length := by
      rw [hl3, hd, ← hld3', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d3 (by rw [hl5]; exact Nat.lt_of_lt_of_le hlt_d3_b4 hb4_b5),
        idxGetG_append _ acc4 d3 (by rw [hl4]; exact hlt_d3_b4), hidx]; exact get_head_ox fd3 md3 acc3
  have hget_d4 : idxGetG acc6 d4 = some fd4 := by
    have ⟨hd, hp⟩ := hone_d 4 b4; rw [← hbd4_1] at hd hp; rw [← hd4_eq] at hd
    have hidx : d4 = acc4.length + md4.length := by
      rw [hl4, hd, ← hld4', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [idxGetG_append _ acc5 d4 (by rw [hl5]; exact hlt_d4_b5), hidx]; exact get_head_ox fd4 md4 acc4
  have hget_d5 : idxGetG acc6 d5 = some fd5 := by
    have ⟨hd, hp⟩ := hone_d 5 b5; rw [← hbd5_1] at hd hp; rw [← hd5_eq] at hd
    have hidx : d5 = acc5.length + md5.length := by
      rw [hl5, hd, ← hld5', List.length_cons, ← Nat.add_assoc]; exact Nat.add_sub_cancel _ 1
    rw [hidx]; exact get_head_ox fd5 md5 acc5
  -- Fold `head` (6 nodes):
  have hg12_eq : (qrToQ (cfg.gQ.mul ⟨1, 11⟩) : ℝ) = (qrToQ cfg.gQ : ℝ) / 12 := by
    unfold OxI.QR.mul; simp only [qrToQ_def]
    have hd12 : (((cfg.gQ.d + 1) * (11 + 1) - 1 : Nat) : ℚ) + 1 = ((cfg.gQ.d : ℚ) + 1) * 12 := by
      have hnat : (cfg.gQ.d + 1) * (11 + 1) - 1 + 1 = (cfg.gQ.d + 1) * 12 :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (by decide))
      exact_mod_cast hnat
    rw [hd12]; push_cast; simp only [mul_one, div_mul_eq_div_div]
  have hnegG_eq : (qrToQ (OxI.QR.neg cfg.gQ) : ℝ) = -(qrToQ cfg.gQ : ℝ) := by
    unfold OxI.QR.neg; simp only [qrToQ_def]; simp [neg_div]
  obtain ⟨hh0, hhh0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.gQ : ℝ) / 12)
  obtain ⟨hh1, hhh1⟩ := opaque_fn (fun x => fsD x * hh0 x)
  obtain ⟨hh2, hhh2⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.gQ : ℝ))
  obtain ⟨hh3, hhh3⟩ := opaque_fn (fun x => (8 * mm1) * hh2 x)
  obtain ⟨hh4, hhh4⟩ := opaque_fn (fun x => hh1 x + hh3 x)
  obtain ⟨hh5, hhh5⟩ := opaque_fn (fun _ : Fin 6 → ℝ => -(qrToQ cfg.gQ : ℝ))
  set mHead : List ((Fin 6 → ℝ) → ℝ) := [hh5, hh4, hh3, hh2, hh1, hh0]
  have hhead : FoldI evalOxFunI
      [mkc (cfg.gQ.mul ⟨1, 11⟩), mk2 4 48 t, mkc cfg.gQ, mk2 4 19 (t + 2), mk2 2 (t + 1) (t + 3),
       mkc (OxI.QR.neg cfg.gQ)] acc6 = some (mHead ++ acc6) := by
    have s0 : evalOxFunI acc6 (mkc (cfg.gQ.mul ⟨1, 11⟩)) = some hh0 := by
      simp only [evalOxFunI, evalOxFun, mkc, hg12_eq, hhh0]
    have s1 : evalOxFunI ([hh0] ++ acc6) (mk2 4 48 t) = some hh1 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [idxGetG_append [hh0] acc6 48 (by rw [hl6]; exact Nat.lt_of_lt_of_le (by decide) ht50), g6 48 (by decide), hsD0,
          show t = acc6.length + [].length from by rw [hl6]; rfl, get_head_ox hh0 [] acc6, hhh1]
    have s2 : evalOxFunI ([hh1, hh0] ++ acc6) (mkc cfg.gQ) = some hh2 := by
      simp only [evalOxFunI, evalOxFun, mkc, qrToQ_def, hhh2]
    have s3 : evalOxFunI ([hh2, hh1, hh0] ++ acc6) (mk2 4 19 (t + 2)) = some hh3 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [idxGetG_append _ acc6 19 (by rw [hl6]; exact Nat.lt_of_lt_of_le (by decide) ht50), g6 19 (by decide), h8m,
          show t + 2 = acc6.length + [hh1, hh0].length from by rw [hl6]; rfl, get_head_ox hh2 _ acc6, hhh3]
    have s4 : evalOxFunI ([hh3, hh2, hh1, hh0] ++ acc6) (mk2 2 (t + 1) (t + 3)) = some hh4 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show t + 1 = acc6.length + [hh0].length from by rw [hl6]; rfl, get_in_m_ox [hh3, hh2] [hh0] acc6 hh1,
          show t + 3 = acc6.length + [hh2, hh1, hh0].length from by rw [hl6]; rfl, get_head_ox hh3 _ acc6, hhh4]
    have s5 : evalOxFunI ([hh4, hh3, hh2, hh1, hh0] ++ acc6) (mkc (OxI.QR.neg cfg.gQ)) = some hh5 := by
      simp only [evalOxFunI, evalOxFun, mkc, hnegG_eq, hhh5]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 rfl)))))
  set acc7 := mHead ++ acc6
  have hl7 : acc7.length = t + 6 := by rw [show acc7.length = mHead.length + acc6.length from List.length_append .., hl6]; exact Nat.add_comm 6 t
  have g7 : ∀ idx < t, idxGetG acc7 idx = idxGetG acc6 idx := fun idx hi => idxGetG_append mHead acc6 idx (by rw [hl6]; exact hi)
  have hgetAcc0 : idxGetG acc7 (t + 4) = some hh4 := by
    rw [show t + 4 = acc6.length + [hh3, hh2, hh1, hh0].length from by rw [hl6]; rfl]
    exact get_in_m_ox [hh5] _ acc6 hh4
  have hgetNegG : idxGetG acc7 (t + 5) = some (fun _ => -(qrToQ cfg.gQ : ℝ)) := by
    rw [show t + 5 = acc6.length + [hh4, hh3, hh2, hh1, hh0].length from by rw [hl6]; rfl]
    exact (get_head_ox hh5 [hh4, hh3, hh2, hh1, hh0] acc6).trans (congrArg some hhh5)
  -- Fold 6 `addDihTerm` blocks:
  have ht6_c1 : t + 6 ≤ c1 := hc1 ▸ Nat.le_add_right _ _
  have hc1_c2 : c1 ≤ c2 := hc2_eq ▸ Nat.le_add_right _ _
  have hc2_c3 : c2 ≤ c3 := hc3_eq ▸ Nat.le_add_right _ _
  have hc3_c4 : c3 ≤ c4 := hc4_eq ▸ Nat.le_add_right _ _
  have hc4_c5 : c4 ≤ c5 := hc5_eq ▸ Nat.le_add_right _ _
  have hc5_u  : c5 ≤ u  := hu ▸ Nat.le_add_right _ _
  have hlt_t_t6 : t < t + 6 := Nat.lt_add_of_pos_right (by decide)
  have h50_t6 : 50 ≤ t + 6 := Nat.le_trans ht50 (Nat.le_add_right _ _)
  obtain ⟨fa0, ma0, hfa0, hla0, hgetA0, hr0_eq, hr0_pos, hfa0_eq⟩ := fold_g4_addDihTerm cfg 0 d0 (t + 4) (t + 5) acc7
    (by rw [g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 0)
    (by rw [g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    hgetNegG (by rw [g7 d0 hlt_d0]; exact hget_d0) hgetAcc0
    (by rw [hl7]; exact Nat.le_trans (by decide) h50_t6)
    (by rw [hl7]; exact Nat.add_lt_add_left (by decide) t)
    (by rw [hl7]; exact Nat.lt_trans hlt_d0 hlt_t_t6)
    (by rw [hl7]; exact Nat.add_lt_add_left (by decide) t)
  rw [hl7] at hfa0 hla0 hgetA0 hr0_eq hr0_pos; rw [← ht0_1] at hfa0 hla0 hr0_eq hr0_pos; rw [← ha0_eq] at hgetA0 hr0_eq
  have ha0_lt : a0 < c1 := by rw [hc1, hr0_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr0_pos) Nat.zero_lt_one
  set acc8 := (fa0 :: ma0) ++ acc7
  have g8 : ∀ idx < t + 6, idxGetG acc8 idx = idxGetG acc7 idx := fun idx hi => idxGetG_append _ acc7 idx (by rw [hl7]; exact hi)
  have hl8 : acc8.length = c1 := by rw [hc1, show acc8.length = (fa0 :: ma0).length + acc7.length from List.length_append .., hla0, hl7, Nat.add_comm]
  obtain ⟨fa1, ma1, hfa1, hla1, hgetA1, hr1_eq, hr1_pos, hfa1_eq⟩ := fold_g4_addDihTerm cfg 1 d1 a0 (t + 5) acc8
    (by rw [g8 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 1)
    (by rw [g8 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g8 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g8 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g8 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g8 d1 (Nat.lt_trans hlt_d1 hlt_t_t6), g7 d1 hlt_d1]; exact hget_d1)
    hgetA0
    (by rw [hl8]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c1)
    (by rw [hl8]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c1)
    (by rw [hl8]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d1 hlt_t_t6) ht6_c1)
    (by rw [hl8]; exact ha0_lt)
  rw [hl8] at hfa1 hla1 hgetA1 hr1_eq hr1_pos; rw [← ht1_1] at hfa1 hla1 hr1_eq hr1_pos; rw [← ha1_eq] at hgetA1 hr1_eq
  have ha1_lt : a1 < c2 := by rw [hc2_eq, hr1_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr1_pos) Nat.zero_lt_one
  set acc9 := (fa1 :: ma1) ++ acc8
  have g9 : ∀ idx < t + 6, idxGetG acc9 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc8 idx (by rw [hl8]; exact Nat.lt_of_lt_of_le hi ht6_c1), g8 idx hi]
  have hl9 : acc9.length = c2 := by rw [hc2_eq, show acc9.length = (fa1 :: ma1).length + acc8.length from List.length_append .., hla1, hl8, Nat.add_comm]
  have ht6_c2 : t + 6 ≤ c2 := Nat.le_trans ht6_c1 hc1_c2
  obtain ⟨fa2, ma2, hfa2, hla2, hgetA2, hr2_eq, hr2_pos, hfa2_eq⟩ := fold_g4_addDihTerm cfg 2 d2 a1 (t + 5) acc9
    (by rw [g9 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 2)
    (by rw [g9 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g9 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g9 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g9 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g9 d2 (Nat.lt_trans hlt_d2 hlt_t_t6), g7 d2 hlt_d2]; exact hget_d2)
    hgetA1
    (by rw [hl9]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c2)
    (by rw [hl9]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c2)
    (by rw [hl9]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d2 hlt_t_t6) ht6_c2)
    (by rw [hl9]; exact ha1_lt)
  rw [hl9] at hfa2 hla2 hgetA2 hr2_eq hr2_pos; rw [← ht2_1] at hfa2 hla2 hr2_eq hr2_pos; rw [← ha2_eq] at hgetA2 hr2_eq
  have ha2_lt : a2 < c3 := by rw [hc3_eq, hr2_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr2_pos) Nat.zero_lt_one
  set acc10 := (fa2 :: ma2) ++ acc9
  have g10 : ∀ idx < t + 6, idxGetG acc10 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc9 idx (by rw [hl9]; exact Nat.lt_of_lt_of_le hi ht6_c2), g9 idx hi]
  have hl10 : acc10.length = c3 := by rw [hc3_eq, show acc10.length = (fa2 :: ma2).length + acc9.length from List.length_append .., hla2, hl9, Nat.add_comm]
  have ht6_c3 : t + 6 ≤ c3 := Nat.le_trans ht6_c2 hc2_c3
  obtain ⟨fa3, ma3, hfa3, hla3, hgetA3, hr3_eq, hr3_pos, hfa3_eq⟩ := fold_g4_addDihTerm cfg 3 d3 a2 (t + 5) acc10
    (by rw [g10 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 3)
    (by rw [g10 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g10 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g10 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g10 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g10 d3 (Nat.lt_trans hlt_d3 hlt_t_t6), g7 d3 hlt_d3]; exact hget_d3)
    hgetA2
    (by rw [hl10]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c3)
    (by rw [hl10]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c3)
    (by rw [hl10]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d3 hlt_t_t6) ht6_c3)
    (by rw [hl10]; exact ha2_lt)
  rw [hl10] at hfa3 hla3 hgetA3 hr3_eq hr3_pos; rw [← ht3_1] at hfa3 hla3 hr3_eq hr3_pos; rw [← ha3_eq] at hgetA3 hr3_eq
  have ha3_lt : a3 < c4 := by rw [hc4_eq, hr3_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr3_pos) Nat.zero_lt_one
  set acc11 := (fa3 :: ma3) ++ acc10
  have g11 : ∀ idx < t + 6, idxGetG acc11 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc10 idx (by rw [hl10]; exact Nat.lt_of_lt_of_le hi ht6_c3), g10 idx hi]
  have hl11 : acc11.length = c4 := by rw [hc4_eq, show acc11.length = (fa3 :: ma3).length + acc10.length from List.length_append .., hla3, hl10, Nat.add_comm]
  have ht6_c4 : t + 6 ≤ c4 := Nat.le_trans ht6_c3 hc3_c4
  obtain ⟨fa4, ma4, hfa4, hla4, hgetA4, hr4_eq, hr4_pos, hfa4_eq⟩ := fold_g4_addDihTerm cfg 4 d4 a3 (t + 5) acc11
    (by rw [g11 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 4)
    (by rw [g11 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g11 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g11 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g11 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g11 d4 (Nat.lt_trans hlt_d4 hlt_t_t6), g7 d4 hlt_d4]; exact hget_d4)
    hgetA3
    (by rw [hl11]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c4)
    (by rw [hl11]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c4)
    (by rw [hl11]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d4 hlt_t_t6) ht6_c4)
    (by rw [hl11]; exact ha3_lt)
  rw [hl11] at hfa4 hla4 hgetA4 hr4_eq hr4_pos; rw [← ht4_1] at hfa4 hla4 hr4_eq hr4_pos; rw [← ha4_eq] at hgetA4 hr4_eq
  have ha4_lt : a4 < c5 := by rw [hc5_eq, hr4_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr4_pos) Nat.zero_lt_one
  set acc12 := (fa4 :: ma4) ++ acc11
  have g12 : ∀ idx < t + 6, idxGetG acc12 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc11 idx (by rw [hl11]; exact Nat.lt_of_lt_of_le hi ht6_c4), g11 idx hi]
  have hl12 : acc12.length = c5 := by rw [hc5_eq, show acc12.length = (fa4 :: ma4).length + acc11.length from List.length_append .., hla4, hl11, Nat.add_comm]
  have ht6_c5 : t + 6 ≤ c5 := Nat.le_trans ht6_c4 hc4_c5
  obtain ⟨fa5, ma5, hfa5, hla5, hgetA5, hr5_eq, hr5_pos, hfa5_eq⟩ := fold_g4_addDihTerm cfg 5 d5 a4 (t + 5) acc12
    (by rw [g12 _ (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 _ (Nat.lt_of_lt_of_le (by decide) ht50), g6 _ (by decide)]; exact hy0 5)
    (by rw [g12 20 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 20 (Nat.lt_of_lt_of_le (by decide) ht50), g6 20 (by decide)]; exact h4m)
    (by rw [g12 21 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 21 (Nat.lt_of_lt_of_le (by decide) ht50), g6 21 (by decide)]; exact hg0)
    (by rw [g12 22 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 22 (Nat.lt_of_lt_of_le (by decide) ht50), g6 22 (by decide)]; exact hg1)
    (by rw [g12 (t + 5) (Nat.add_lt_add_left (by decide) t)]; exact hgetNegG)
    (by rw [g12 d5 (Nat.lt_trans hlt_d5 hlt_t_t6), g7 d5 hlt_d5]; exact hget_d5)
    hgetA4
    (by rw [hl12]; exact Nat.le_trans (Nat.le_trans (by decide) h50_t6) ht6_c5)
    (by rw [hl12]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) t) ht6_c5)
    (by rw [hl12]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hlt_d5 hlt_t_t6) ht6_c5)
    (by rw [hl12]; exact ha4_lt)
  rw [hl12] at hfa5 hla5 hgetA5 hr5_eq hr5_pos; rw [← ht5_1] at hfa5 hla5 hr5_eq hr5_pos; rw [← ha5_eq] at hgetA5 hr5_eq
  set acc13 := (fa5 :: ma5) ++ acc12
  have g13 : ∀ idx < t + 6, idxGetG acc13 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append _ acc12 idx (by rw [hl12]; exact Nat.lt_of_lt_of_le hi ht6_c5), g12 idx hi]
  have hu_eq : acc13.length = u := by rw [hu, show acc13.length = (fa5 :: ma5).length + acc12.length from List.length_append .., hla5, hl12, Nat.add_comm]
  have ha5_lt : a5 < u := by rw [hu, hr5_eq]; exact Nat.sub_lt (Nat.add_pos_right _ hr5_pos) Nat.zero_lt_one
  have ht6_u : t + 6 ≤ u := Nat.le_trans ht6_c5 hc5_u
  -- Fold `bumpBlk`:
  have hbumpFold : ∃ (fbmp : (Fin 6 → ℝ) → ℝ) (mbmp : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bmpN acc13 = some (mbmp ++ acc13) ∧
      mbmp.length = bmpN.length ∧
      idxGetG (mbmp ++ acc13) idxAB = some fbmp ∧
      idxAB = u + bmpN.length - 1 ∧
      idxAB < u + bmpN.length ∧
      (∀ x, fbmp x = fa5 x + (if cfg.hasBump then
        ((x 3 * (1 / 2) - 63 / 50) * (x 3 * (1 / 2) - 63 / 50) -
         (x 0 * (1 / 2) - 63 / 50) * (x 0 * (1 / 2) - 63 / 50)) * (125000 / 106929 : ℝ) else 0)) := by
    rw [hbmp_1, hidxAB_eq]; unfold g4BumpPair
    cases hhb : cfg.hasBump
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_nil, Nat.add_zero]
      exact ⟨fa5, [], rfl, rfl, hgetA5, by rw [hu, hr5_eq], ha5_lt, fun x => by ring⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have chalf : (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 := by simp only [qrToQ_def]; norm_num
      have c63 : (qrToQ ⟨63, 49⟩ : ℝ) = 63 / 50 := by simp only [qrToQ_def]; norm_num
      have c125 : (qrToQ ⟨125000, 106928⟩ : ℝ) = 125000 / 106929 := by simp only [qrToQ_def]; norm_num
      obtain ⟨bu0, hbu0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (1 : ℝ) / 2)
      obtain ⟨bu1, hbu1⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (63 : ℝ) / 50)
      obtain ⟨bu2, hbu2⟩ := opaque_fn (fun x => x 0 * bu0 x)
      obtain ⟨bu3, hbu3⟩ := opaque_fn (fun x => bu2 x - bu1 x)
      obtain ⟨bu4, hbu4⟩ := opaque_fn (fun x => x 3 * bu0 x)
      obtain ⟨bu5, hbu5⟩ := opaque_fn (fun x => bu4 x - bu1 x)
      obtain ⟨bu6, hbu6⟩ := opaque_fn (fun x => bu5 x * bu5 x)
      obtain ⟨bu7, hbu7⟩ := opaque_fn (fun x => bu3 x * bu3 x)
      obtain ⟨bu8, hbu8⟩ := opaque_fn (fun x => bu6 x - bu7 x)
      obtain ⟨bu9, hbu9⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (125000 : ℝ) / 106929)
      obtain ⟨bu10, hbu10⟩ := opaque_fn (fun x => bu8 x * bu9 x)
      obtain ⟨bu11, hbu11⟩ := opaque_fn (fun x => fa5 x + bu10 x)
      have go13 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < u → idxGetG (m ++ acc13) idx = idxGetG acc13 idx :=
        fun m idx hi => idxGetG_append m acc13 idx (by rw [hu_eq]; exact hi)
      have s0 : evalOxFunI acc13 (mkc ⟨1, 1⟩) = some bu0 := by simp only [evalOxFunI, evalOxFun, mkc, chalf, hbu0]
      have s1 : evalOxFunI ([bu0] ++ acc13) (mkc ⟨63, 49⟩) = some bu1 := by simp only [evalOxFunI, evalOxFun, mkc, c63, hbu1]
      have s2 : evalOxFunI ([bu1, bu0] ++ acc13) (mk2 4 0 u) = some bu2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go13 _ 0 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) h50_t6) ht6_u),
            g13 0 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 0 (Nat.lt_of_lt_of_le (by decide) ht50), g6 0 (by decide),
            show idxGetG acc0 0 = some (fun x => x 0) from hy0 0,
            show u = acc13.length + [].length from by rw [hu_eq]; rfl, get_in_m_ox [bu1] [] acc13 bu0, hbu2]
      have s3 : evalOxFunI ([bu2, bu1, bu0] ++ acc13) (mk2 3 (u + 2) (u + 1)) = some bu3 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show u + 2 = acc13.length + [bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu2 _ acc13,
            show u + 1 = acc13.length + [bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu2] [bu0] acc13 bu1, hbu3]
      have s4 : evalOxFunI ([bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 3 u) = some bu4 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go13 _ 3 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by decide) h50_t6) ht6_u),
            g13 3 (Nat.lt_of_lt_of_le (by decide) h50_t6), g7 3 (Nat.lt_of_lt_of_le (by decide) ht50), g6 3 (by decide),
            show idxGetG acc0 3 = some (fun x => x 3) from hy0 3,
            show u = acc13.length + [].length from by rw [hu_eq]; rfl, get_in_m_ox [bu3, bu2, bu1] [] acc13 bu0, hbu4]
      have s5 : evalOxFunI ([bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 3 (u + 4) (u + 1)) = some bu5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show u + 4 = acc13.length + [bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu4 _ acc13,
            show u + 1 = acc13.length + [bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu4, bu3, bu2] [bu0] acc13 bu1, hbu5]
      have s6 : evalOxFunI ([bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 (u + 5) (u + 5)) = some bu6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show u + 5 = acc13.length + [bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu5 _ acc13, hbu6]
      have s7 : evalOxFunI ([bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 (u + 3) (u + 3)) = some bu7 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show u + 3 = acc13.length + [bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu6, bu5, bu4] _ acc13 bu3, hbu7]
      have s8 : evalOxFunI ([bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 3 (u + 6) (u + 7)) = some bu8 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show u + 6 = acc13.length + [bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu7] _ acc13 bu6,
            show u + 7 = acc13.length + [bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu7 _ acc13, hbu8]
      have s9 : evalOxFunI ([bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mkc ⟨125000, 106928⟩) = some bu9 := by
        simp only [evalOxFunI, evalOxFun, mkc, c125, hbu9]
      have s10 : evalOxFunI ([bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 4 (u + 8) (u + 9)) = some bu10 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show u + 8 = acc13.length + [bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_in_m_ox [bu9] _ acc13 bu8,
            show u + 9 = acc13.length + [bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl, get_head_ox bu9 _ acc13, hbu10]
      have s11 : evalOxFunI ([bu10, bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0] ++ acc13) (mk2 2 a5 (u + 10)) = some bu11 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go13 _ a5 ha5_lt, hgetA5,
            show u + 10 = acc13.length + [bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl,
            get_head_ox bu10 _ acc13, hbu11]
      refine ⟨bu11, [bu11, bu10, bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0],
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
          (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
            (fold_cons_eq s10 (fold_cons_eq s11 rfl))))))))))),
        rfl, ?_, by simp, by simp, fun x => by simp [hbu11, hbu10, hbu9, hbu8, hbu7, hbu6, hbu5, hbu4, hbu3, hbu2, hbu1, hbu0]⟩
      rw [show u + 11 = acc13.length + [bu10, bu9, bu8, bu7, bu6, bu5, bu4, bu3, bu2, bu1, bu0].length from by rw [hu_eq]; rfl]
      exact get_head_ox bu11 _ acc13
  obtain ⟨fbmp, mbmp, hfbmp, hlbmp, hgetBmp, hidxAB_top, hidxAB_lt, hfbmp_eq⟩ := hbumpFold
  set acc14 := mbmp ++ acc13
  have hl14 : acc14.length = v := by
    rw [hv, show acc14.length = mbmp.length + acc13.length from List.length_append .., hlbmp, hu_eq, Nat.add_comm]
  have hacc14_ne : acc14 ≠ [] := by simp [acc14, acc13]
  -- Fold `cTail`:
  have hcFold : ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI cN acc14 = some (ff :: fs) ∧
      (∃ mpre, ff :: fs = mpre ++ acc14) ∧
      (∀ x, ff x = fbmp x + (qrToQ cfg.cC : ℝ)) := by
    rw [hcN_eq]
    by_cases hc : (cfg.cC.n == 0) = true
    · have hn0 : cfg.cC.n = 0 := by simpa using hc
      have hq0 : (qrToQ cfg.cC : ℝ) = 0 := by simp only [qrToQ_def]; simp [hn0]
      have hhead14 : ∃ tl, acc14 = fbmp :: tl := by
        have hidx_top : idxAB = acc14.length - 1 := by rw [hl14, hv, hidxAB_top]
        cases h14 : acc14 with
        | nil => exact absurd h14 hacc14_ne
        | cons hd tl =>
          rw [h14] at hgetBmp hidx_top
          have htop : idxGetG (hd :: tl) ((hd :: tl).length - 1) = some hd := by
            have := idxGetG_cons_top hd tl; simpa using this
          rw [hidx_top, htop, Option.some.injEq] at hgetBmp
          exact ⟨tl, by rw [hgetBmp]⟩
      obtain ⟨tl, htl⟩ := hhead14
      refine ⟨fbmp, tl, by simp [hc, FoldI, htl], ⟨[], by simpa using htl.symm⟩, fun x => by simp [hq0]⟩
    · simp only [hc, if_neg]
      obtain ⟨fc0, hfc0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cfg.cC : ℝ))
      obtain ⟨fc1, hfc1⟩ := opaque_fn (fun x => fbmp x + fc0 x)
      have s0 : evalOxFunI acc14 (mkc cfg.cC) = some fc0 := by
        simp [evalOxFunI, evalOxFun, mkc, qrToQ_def, hfc0]
      have s1 : evalOxFunI ([fc0] ++ acc14) (mk2 2 idxAB v) = some fc1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [fc0] acc14 _ (by rw [hl14, hv]; exact hidxAB_lt), hgetBmp,
            show v = acc14.length + [].length from by rw [hl14]; rfl, get_head_ox fc0 [] acc14, hfc1]
      exact ⟨fc1, fc0 :: acc14, fold_cons_eq s0 (fold_cons_eq s1 rfl), ⟨[fc1, fc0], rfl⟩,
        fun x => by simp [hfc1, hfc0]⟩
  obtain ⟨ff, fs, hfcTail, ⟨mpre, hmpre⟩, hff_eq⟩ := hcFold
  have hchain : FoldI evalOxFunI _ [] = some (ff :: fs) :=
    fold_append_chain
      (fold_append_chain
        (fold_append_chain
          (fold_append_chain
            (fold_append_chain
              (fold_append_chain
                (fold_append_chain
                  (fold_append_chain
                    (fold_append_chain
                      (fold_append_chain
                        (fold_append_chain
                          (fold_append_chain
                            (fold_append_chain
                              (fold_append_chain
                                (fold_append_chain hpre hfd0') hfd1') hfd2') hfd3') hfd4') hfd5')
                      hhead) hfa0) hfa1) hfa2) hfa3) hfa4) hfa5)
          hfbmp) hfcTail
  refine ⟨ff, fs, hchain, ?_⟩
  intro x hpos hdel hinv
  set allNodes := restPreludeNodes true s.1 s.2.1 s.2.2.1 s.2.2.2 ++
    bd0 ++ bd1 ++ bd2 ++ bd3 ++ bd4 ++ bd5 ++
    [mkc (cfg.gQ.mul ⟨1, 11⟩), mk2 4 48 t, mkc cfg.gQ, mk2 4 19 (t + 2), mk2 2 (t + 1) (t + 3),
     mkc (OxI.QR.neg cfg.gQ)] ++ t0 ++ t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ bmpN ++ cN
  have hmem_inv : ∀ {blk : List (OxI.NNode 6)} {tail accK : List ((Fin 6 → ℝ) → ℝ)},
      (∀ nd ∈ blk, nd ∈ allNodes) →
      ff :: fs = tail ++ accK →
      ∀ nd ∈ blk, nd.op = 5 → ∀ f, idxGetG (tail ++ accK) nd.a = some f → 0 < f x := by
    intro blk tail accK hsub heq nd hnd hop f hf
    rw [← heq] at hf; exact hinv nd (hsub nd hnd) hop f hf
  set post := mpre ++ mbmp ++ (fa5 :: ma5) ++ (fa4 :: ma4) ++ (fa3 :: ma3) ++ (fa2 :: ma2) ++ (fa1 :: ma1) ++ (fa0 :: ma0) ++ mHead
  have ht5 : ff :: fs = post ++ (fd5 :: md5 ++ acc5) := by
    rw [hmpre]; simp [post, acc14, acc13, acc12, acc11, acc10, acc9, acc8, acc7, acc6, List.append_assoc]
  have ht4 : ff :: fs = (post ++ (fd5 :: md5)) ++ (fd4 :: md4 ++ acc4) := by rw [ht5]; simp [acc5, List.append_assoc]
  have ht3 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4)) ++ (fd3 :: md3 ++ acc3) := by rw [ht4]; simp [acc4, List.append_assoc]
  have ht2 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3)) ++ (fd2 :: md2 ++ acc2) := by rw [ht3]; simp [acc3, List.append_assoc]
  have ht1 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3) ++ (fd2 :: md2)) ++ (fd1 :: md1 ++ acc1) := by rw [ht2]; simp [acc2, List.append_assoc]
  have ht0 : ff :: fs = (post ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3) ++ (fd2 :: md2) ++ (fd1 :: md1)) ++ (fd0 :: md0 ++ acc0) := by rw [ht1]; simp [acc1, List.append_assoc]
  have hsub0 : ∀ nd ∈ bd0, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))))))))
  have hsub1 : ∀ nd ∈ bd1, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))))))))
  have hsub2 : ∀ nd ∈ bd2, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))))))
  have hsub3 : ∀ nd ∈ bd3, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))))))
  have hsub4 : ∀ nd ∈ bd4, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))))
  have hsub5 : ∀ nd ∈ bd5, nd ∈ allNodes := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))))
  have hd0v := hfd0_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub0 ht0; rwa [hbd0_1] at this)
  have hd1v := hfd1_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub1 ht1; rwa [hbd1_1] at this)
  have hd2v := hfd2_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub2 ht2; rwa [hbd2_1] at this)
  have hd3v := hfd3_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub3 ht3; rwa [hbd3_1] at this)
  have hd4v := hfd4_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub4 ht4; rwa [hbd4_1] at this)
  have hd5v := hfd5_eq _ x hpos hdel (hS_eq x) (h2sD_e x) (by have := hmem_inv hsub5 ht5; rwa [hbd5_1] at this)
  simp only [hff_eq, hfbmp_eq, hfa5_eq, hfa4_eq, hfa3_eq, hfa2_eq, hfa1_eq, hfa0_eq,
      hhh4, hhh3, hhh2, hhh1, hhh0, hsD_e, hd0v, hd1v, hd2v, hd3v, hd4v, hd5v]
  unfold restGamma4Target; ring

/-- Full fold soundness of `mkRestGamma4Nodes`: unconditionally matches `restGamma4Target` on
any point with `∀ i, 0 < x i`, `0 < deltaXY x`, and `InvPosCond`! -/
theorem fold_mkRestGamma4Nodes (cfg : RestFormulaCfg) (sig : Nat) (sqrts : List OxI.QR) :
    ∃ ff fs,
      FoldI evalOxFunI (mkRestGamma4Nodes cfg sig sqrts) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
        InvPosCond (mkRestGamma4Nodes cfg sig sqrts) (ff :: fs) x →
        ff x = restGamma4Target cfg x) := by
  change (fun nodes => ∃ ff fs, FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) → 0 < deltaXY x →
      InvPosCond nodes (ff :: fs) x → ff x = restGamma4Target cfg x) (mkRestGamma4Nodes cfg sig sqrts)
  unfold mkRestGamma4Nodes
  cases hsq : unpackSqrt4 sqrts with | mk s0 s123 =>
  cases s123 with | mk s1 s23 =>
  cases s23 with | mk s2 s3 =>
  dsimp -zeta only
  extract_lets pre mkOneDih b0 b1 b2 b3 b4 b5 t g12 negG head idxAcc0 idxNegG addDihTerm c0 c1 c2 c3 c4 c5 u v cTail
  exact fold_mkRestGamma4Nodes_core cfg sig (s0, s1, s2, s3)
    (mkOneDih 0 b0).1 (mkOneDih 0 b0).2 b1 rfl rfl
    (mkOneDih 1 b1).1 (mkOneDih 1 b1).2 b2 rfl rfl
    (mkOneDih 2 b2).1 (mkOneDih 2 b2).2 b3 rfl rfl
    (mkOneDih 3 b3).1 (mkOneDih 3 b3).2 b4 rfl rfl
    (mkOneDih 4 b4).1 (mkOneDih 4 b4).2 b5 rfl rfl
    (mkOneDih 5 b5).1 (mkOneDih 5 b5).2 t rfl rfl
    (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).1 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1 rfl rfl
    (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).1
    (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2 rfl rfl
    (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).1
    (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3 rfl rfl
    (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).1
    (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4 rfl rfl
    (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).1
    (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5 rfl rfl
    (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).1
    (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).2 u rfl rfl
    (g4BumpPair cfg (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).2 u).1
    (g4BumpPair cfg (addDihTerm 5 (mkOneDih 5 b5).2 (addDihTerm 4 (mkOneDih 4 b4).2 (addDihTerm 3 (mkOneDih 3 b3).2 (addDihTerm 2 (mkOneDih 2 b2).2 (addDihTerm 1 (mkOneDih 1 b1).2 (addDihTerm 0 (mkOneDih 0 b0).2 idxAcc0 c0).2 c1).2 c2).2 c3).2 c4).2 c5).2 u).2 v rfl rfl
    cTail rfl

end Kepler.Nli.Engines.RestCompact
