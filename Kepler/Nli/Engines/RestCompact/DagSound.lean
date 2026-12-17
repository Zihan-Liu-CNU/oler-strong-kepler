/-
Kepler.Nli.Engines.RestCompact.DagSound — Mathlib-side Fold Soundness for
`mkRestGamma4Nodes` (re-exported from `DagSoundBase`) and `mkRestDerivNodes` (ALL 6 axes `0..5`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.DagSoundBase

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
open DagSoundAux

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 4. `mkRestDerivNodes` Vocabulary & Fold Soundness (ALL 6 Axes) -/

private theorem diffCBlock_vocab (cfg : RestFormulaCfg) (axis k : Fin 6)
    (idxGQ idxH02 idxCB base : Nat) :
    ∀ nd ∈ (diffCBlock cfg axis k idxGQ idxH02 idxCB base).1, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold diffCBlock
  refine vocab_app (vocab_app ?_ ?_) ?_
  · intro nd h1; cases hlk : cfg.lmMask k <;> cases hla : cfg.lmMask axis <;>
      simp only [hlk, hla, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at h1 <;>
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2])
  · intro nd h2; cases hc1 : (k.val == 0 && cfg.cB.n != 0) <;>
      simp only [hc1, ↓reduceIte, Bool.false_eq_true] at h2
    · cases h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> (left; simp [mk2])
  · intro nd h3; cases hc2 : (axis.val == 0 && cfg.cB.n != 0) <;>
      simp only [hc2, ↓reduceIte, Bool.false_eq_true] at h3
    · cases h3
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl <;> (left; simp [mk2])

private theorem restUpsBlock_vocab (xa xb xc c4 base : Nat) :
    ∀ nd ∈ restUpsBlock xa xb xc c4 base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd; unfold restUpsBlock at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])

theorem mkRestDerivNodes_vocab (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkRestDerivNodes axis cfg dihShift sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkRestDerivNodes
  refine vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app
    (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app
      (vocab_app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact restPreludeNodes_vocab _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · exact restDx4Block_vocab _ _ _ _ _ _ _ _ _ _
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> (left; simp [mkc])
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact diffCBlock_vocab _ _ _ _ _ _ _
  · exact restUpsBlock_vocab _ _ _ _ _
  · exact restUpsBlock_vocab _ _ _ _ _
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2])
  · exact fst_ite_vocab (fun _ h => nomatch h) (vocab_app (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _) (fun nd h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc])))
  · intro nd h; cases hb : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at h
    · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc])

private theorem gchi_identity : gchi0R + (63 / 25 : ℝ) * gchi1R = 4 * mm1 / Real.pi := by
  unfold gchi0R gchi1R; ring

private theorem fold_diffCBlock (cfg : RestFormulaCfg) (axis k : Fin 6)
    (acc : List ((Fin 6 → ℝ) → ℝ))
    (hYa : idxGetG acc axis.val = some (fun x => x axis))
    (hYk : idxGetG acc k.val = some (fun x => x k))
    (h20 : idxGetG acc 20 = some (fun _ => 4 * mm1 / Real.pi))
    (h21 : idxGetG acc 21 = some (fun _ => gchi0R))
    (h22 : idxGetG acc 22 = some (fun _ => gchi1R))
    (hGQ : idxGetG acc 104 = some (fun _ => (qrToQ cfg.gQ : ℝ)))
    (hH02 : idxGetG acc 105 = some (fun _ => (63 / 25 : ℝ)))
    (hCB : idxGetG acc 106 = some (fun _ => (qrToQ cfg.cB : ℝ)))
    (hlen : 108 ≤ acc.length) :
    let res := diffCBlock cfg axis k 104 105 106 acc.length
    ∃ (fdiff : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI res.1 acc = some (fdiff :: more ++ acc) ∧
      (fdiff :: more).length = res.1.length ∧
      idxGetG (fdiff :: more ++ acc) res.2 = some fdiff ∧
      res.2 < acc.length + res.1.length ∧
      (∀ x, fdiff x = restDerivCoef cfg k x * x axis - restDerivCoef cfg axis x * x k) := by
  set base := acc.length
  set gR : ℝ := (qrToQ cfg.gQ : ℝ)
  have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < 108 → idxGetG (m ++ acc) idx = idxGetG acc idx :=
    fun m idx hi => idxGetG_append m acc idx (by omega)
  -- Step 1: `b0` (4 cases of `(lmk, lma)`)
  let wBase (j : Fin 6) (x : Fin 6 → ℝ) : ℝ :=
    if cfg.lmMask j then (gchi0R + x j * gchi1R) * (-gR) else (4 * mm1 / Real.pi) * (-gR)
  set b0Pair :=
    if cfg.lmMask k && cfg.lmMask axis then
      ([mk2 4 21 104, mk2 3 k.val axis.val, mk2 4 base (base + 1)], base + 2)
    else if !cfg.lmMask k && !cfg.lmMask axis then
      ([mk2 4 20 104, mk2 3 k.val axis.val, mk2 4 base (base + 1)], base + 2)
    else if !cfg.lmMask k && cfg.lmMask axis then
      ([mk2 3 k.val axis.val, mk2 4 21 base, mk2 4 22 axis.val, mk2 3 k.val 105,
        mk2 4 (base + 2) (base + 3), mk2 2 (base + 1) (base + 4), mk2 4 104 (base + 5)], base + 6)
    else
      ([mk2 3 k.val axis.val, mk2 4 21 base, mk2 4 22 k.val, mk2 3 105 axis.val,
        mk2 4 (base + 2) (base + 3), mk2 2 (base + 1) (base + 4), mk2 4 104 (base + 5)], base + 6)
  have hb0 : ∃ (f0 : (Fin 6 → ℝ) → ℝ) (m0 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI b0Pair.1 acc = some (f0 :: m0 ++ acc) ∧
      (f0 :: m0).length = b0Pair.1.length ∧
      b0Pair.2 = base + m0.length ∧
      (∀ x, f0 x = wBase k x * x axis - wBase axis x * x k) := by
    cases hlk : cfg.lmMask k <;> cases hla : cfg.lmMask axis
    · -- false, false
      simp only [b0Pair, hlk, hla, Bool.and_false, Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (4 * mm1 / Real.pi) * gR)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => n0 x * n1 x)
      have s0 : evalOxFunI acc (mk2 4 20 104) = some n0 := by simp only [evalOxFunI, evalOxFun, mk2]; rw [h20, hGQ, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 k.val axis.val) = some n1 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [go0 _ k.val (by omega), hYk, go0 _ axis.val (by omega), hYa, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_head_ox n1 [n0] acc,
            show base = acc.length + [].length from rfl, get_in_m_ox [n1] [] acc n0, hn2]
      refine ⟨n2, [n1, n0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl, rfl, fun x => ?_⟩
      simp only [hn2, hn1, hn0, wBase, hlk, hla, Bool.false_eq_true, ↓reduceIte]; ring
    · -- false, true
      simp only [b0Pair, hlk, hla, Bool.and_false, Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => gchi0R * n0 x)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => gchi1R * x axis)
      obtain ⟨n3, hn3⟩ := opaque_fn (fun x => x k - (63 / 25 : ℝ))
      obtain ⟨n4, hn4⟩ := opaque_fn (fun x => n2 x * n3 x)
      obtain ⟨n5, hn5⟩ := opaque_fn (fun x => n1 x + n4 x)
      obtain ⟨n6, hn6⟩ := opaque_fn (fun x => gR * n5 x)
      have s0 : evalOxFunI acc (mk2 3 k.val axis.val) = some n0 := by simp only [evalOxFunI, evalOxFun, mk2]; rw [hYk, hYa, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 4 21 base) = some n1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 21 (by decide), h21, show base = acc.length + [].length from rfl, get_head_ox n0 [] acc, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 22 axis.val) = some n2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 22 (by decide), h22, go0 _ axis.val (by omega), hYa, hn2]
      have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 3 k.val 105) = some n3 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ k.val (by omega), hYk, go0 _ 105 (by decide), hH02, hn3]
      have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 2) (base + 3)) = some n4 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 2 = acc.length + [n1, n0].length from rfl, get_in_m_ox [n3] [n1, n0] acc n2,
            show base + 3 = acc.length + [n2, n1, n0].length from rfl, get_head_ox n3 _ acc, hn4]
      have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 1) (base + 4)) = some n5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_in_m_ox [n4, n3, n2] [n0] acc n1,
            show base + 4 = acc.length + [n3, n2, n1, n0].length from rfl, get_head_ox n4 _ acc, hn5]
      have s6 : evalOxFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 104 (base + 5)) = some n6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 104 (by decide), hGQ, show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from rfl,
            get_head_ox n5 _ acc, hn6]
      refine ⟨n6, [n5, n4, n3, n2, n1, n0],
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl)))))),
        rfl, rfl, fun x => ?_⟩
      simp only [hn6, hn5, hn4, hn3, hn2, hn1, hn0, wBase, hlk, hla, Bool.false_eq_true, ↓reduceIte]
      rw [← gchi_identity]; ring
    · -- true, false
      simp only [b0Pair, hlk, hla, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => gchi0R * n0 x)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => gchi1R * x k)
      obtain ⟨n3, hn3⟩ := opaque_fn (fun x => (63 / 25 : ℝ) - x axis)
      obtain ⟨n4, hn4⟩ := opaque_fn (fun x => n2 x * n3 x)
      obtain ⟨n5, hn5⟩ := opaque_fn (fun x => n1 x + n4 x)
      obtain ⟨n6, hn6⟩ := opaque_fn (fun x => gR * n5 x)
      have s0 : evalOxFunI acc (mk2 3 k.val axis.val) = some n0 := by simp only [evalOxFunI, evalOxFun, mk2]; rw [hYk, hYa, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 4 21 base) = some n1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 21 (by decide), h21, show base = acc.length + [].length from rfl, get_head_ox n0 [] acc, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 22 k.val) = some n2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 22 (by decide), h22, go0 _ k.val (by omega), hYk, hn2]
      have s3 : evalOxFunI ([n2, n1, n0] ++ acc) (mk2 3 105 axis.val) = some n3 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 105 (by decide), hH02, go0 _ axis.val (by omega), hYa, hn3]
      have s4 : evalOxFunI ([n3, n2, n1, n0] ++ acc) (mk2 4 (base + 2) (base + 3)) = some n4 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 2 = acc.length + [n1, n0].length from rfl, get_in_m_ox [n3] [n1, n0] acc n2,
            show base + 3 = acc.length + [n2, n1, n0].length from rfl, get_head_ox n3 _ acc, hn4]
      have s5 : evalOxFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base + 1) (base + 4)) = some n5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_in_m_ox [n4, n3, n2] [n0] acc n1,
            show base + 4 = acc.length + [n3, n2, n1, n0].length from rfl, get_head_ox n4 _ acc, hn5]
      have s6 : evalOxFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 104 (base + 5)) = some n6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 104 (by decide), hGQ, show base + 5 = acc.length + [n4, n3, n2, n1, n0].length from rfl,
            get_head_ox n5 _ acc, hn6]
      refine ⟨n6, [n5, n4, n3, n2, n1, n0],
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 (fold_cons_eq s5 (fold_cons_eq s6 rfl)))))),
        rfl, rfl, fun x => ?_⟩
      simp only [hn6, hn5, hn4, hn3, hn2, hn1, hn0, wBase, hlk, hla, Bool.false_eq_true, ↓reduceIte]
      rw [← gchi_identity]; ring
    · -- true, true
      simp only [b0Pair, hlk, hla, Bool.and_true, ↓reduceIte]
      obtain ⟨n0, hn0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => gchi0R * gR)
      obtain ⟨n1, hn1⟩ := opaque_fn (fun x => x k - x axis)
      obtain ⟨n2, hn2⟩ := opaque_fn (fun x => n0 x * n1 x)
      have s0 : evalOxFunI acc (mk2 4 21 104) = some n0 := by simp only [evalOxFunI, evalOxFun, mk2]; rw [h21, hGQ, hn0]
      have s1 : evalOxFunI ([n0] ++ acc) (mk2 3 k.val axis.val) = some n1 := by
        simp only [evalOxFunI, evalOxFun, mk2]; rw [go0 _ k.val (by omega), hYk, go0 _ axis.val (by omega), hYa, hn1]
      have s2 : evalOxFunI ([n1, n0] ++ acc) (mk2 4 base (base + 1)) = some n2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show base + 1 = acc.length + [n0].length from rfl, get_head_ox n1 [n0] acc,
            show base = acc.length + [].length from rfl, get_in_m_ox [n1] [] acc n0, hn2]
      refine ⟨n2, [n1, n0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl, rfl, fun x => ?_⟩
      simp only [hn2, hn1, hn0, wBase, hlk, hla, ↓reduceIte]; ring
  obtain ⟨f0, m0, hf0, hl0, hi0, hf0_eq⟩ := hb0
  set acc1 := (f0 :: m0) ++ acc
  set b1 := base + b0Pair.1.length
  have hl1 : acc1.length = b1 := by simp only [acc1, List.length_append, hl0, b1, base]; omega
  have hget0 : idxGetG acc1 b0Pair.2 = some f0 := by rw [hi0]; exact get_head_ox f0 m0 acc
  have hi0_lt : b0Pair.2 < b1 := by simp only [List.length_cons] at hl0; omega
  -- Step 2: `bC1` (`k = 0 ∧ cB ≠ 0`)
  set bC1Pair : List (OxI.NNode 6) × Nat :=
    if k.val == 0 && cfg.cB.n != 0 then ([mk2 4 106 axis.val, mk2 2 b0Pair.2 b1], b1 + 1)
    else ([], b0Pair.2)
  have hb1 : ∃ (f1 : (Fin 6 → ℝ) → ℝ) (m1 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bC1Pair.1 acc1 = some (m1 ++ acc1) ∧
      m1.length = bC1Pair.1.length ∧
      idxGetG (m1 ++ acc1) bC1Pair.2 = some f1 ∧
      (∀ x, f1 x = f0 x + (if k = 0 then (qrToQ cfg.cB : ℝ) * x axis else 0)) := by
    by_cases hc1 : (k.val == 0 && cfg.cB.n != 0) = true
    · simp only [bC1Pair, hc1, ↓reduceIte]
      have hk0 : k = 0 := Fin.ext (by simp only [Bool.and_eq_true, beq_iff_eq] at hc1; exact hc1.1)
      obtain ⟨p0, hp0⟩ := opaque_fn (fun x => (qrToQ cfg.cB : ℝ) * x axis)
      obtain ⟨p1, hp1⟩ := opaque_fn (fun x => f0 x + p0 x)
      have s0 : evalOxFunI acc1 (mk2 4 106 axis.val) = some p0 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [go0 _ 106 (by decide), hCB, go0 _ axis.val (by omega), hYa, hp0]
      have s1 : evalOxFunI ([p0] ++ acc1) (mk2 2 b0Pair.2 b1) = some p1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [p0] acc1 b0Pair.2 (by omega), hget0,
            show b1 = acc1.length + [].length from by rw [hl1]; rfl, get_head_ox p0 [] acc1, hp1]
      refine ⟨p1, [p1, p0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, fun x => by simp [hp1, hp0, hk0]⟩
      rw [show b1 + 1 = acc1.length + [p0].length from by rw [hl1]; rfl]
      exact get_head_ox p1 [p0] acc1
    · simp only [bC1Pair, hc1, ↓reduceIte]
      refine ⟨f0, [], rfl, rfl, hget0, fun x => ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hn0 : cfg.cB.n = 0 := by simp only [Fin.val_zero, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, decide_eq_true_eq, not_not] at hc1; exact hc1
        have hq0 : (qrToQ cfg.cB : ℝ) = 0 := by simp only [qrToQ_def]; simp [hn0]
        simp [hq0]
      · simp [hk0]
  obtain ⟨f1, m1, hf1, hlm1, hget1, hf1_eq⟩ := hb1
  set acc2 := m1 ++ acc1
  set b2 := b1 + bC1Pair.1.length
  have hl2 : acc2.length = b2 := by simp [acc2, hlm1, hl1, b2]; omega
  have hi1_lt : bC1Pair.2 < b2 := by
    cases hc1 : (k.val == 0 && cfg.cB.n != 0) <;> simp only [bC1Pair, hc1, ↓reduceIte, Bool.false_eq_true, b2, List.length_cons, List.length_nil] <;> omega
  -- Step 3: `bC2` (`axis = 0 ∧ cB ≠ 0`)
  set bC2Pair : List (OxI.NNode 6) × Nat :=
    if axis.val == 0 && cfg.cB.n != 0 then ([mk2 4 106 k.val, mk2 3 bC1Pair.2 b2], b2 + 1)
    else ([], bC1Pair.2)
  have hb2 : ∃ (f2 : (Fin 6 → ℝ) → ℝ) (m2 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bC2Pair.1 acc2 = some (m2 ++ acc2) ∧
      m2.length = bC2Pair.1.length ∧
      idxGetG (m2 ++ acc2) bC2Pair.2 = some f2 ∧
      (m2 ++ acc2).head? = some f2 ∧
      bC2Pair.2 < b2 + bC2Pair.1.length ∧
      (∀ x, f2 x = f1 x - (if axis = 0 then (qrToQ cfg.cB : ℝ) * x k else 0)) := by
    by_cases hc2 : (axis.val == 0 && cfg.cB.n != 0) = true
    · simp only [bC2Pair, hc2, ↓reduceIte]
      have ha0 : axis = 0 := Fin.ext (by simp only [Bool.and_eq_true, beq_iff_eq] at hc2; exact hc2.1)
      obtain ⟨q0, hq0⟩ := opaque_fn (fun x => (qrToQ cfg.cB : ℝ) * x k)
      obtain ⟨q1, hq1⟩ := opaque_fn (fun x => f1 x - q0 x)
      have s0 : evalOxFunI acc2 (mk2 4 106 k.val) = some q0 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append m1 acc1 106 (by omega), go0 _ 106 (by decide), hCB,
            idxGetG_append m1 acc1 k.val (by omega), go0 _ k.val (by omega), hYk, hq0]
      have s1 : evalOxFunI ([q0] ++ acc2) (mk2 3 bC1Pair.2 b2) = some q1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [q0] acc2 bC1Pair.2 (by omega), hget1,
            show b2 = acc2.length + [].length from by rw [hl2]; rfl, get_head_ox q0 [] acc2, hq1]
      refine ⟨q1, [q1, q0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, rfl, by simp, fun x => by simp [hq1, hq0, ha0]⟩
      rw [show b2 + 1 = acc2.length + [q0].length from by rw [hl2]; rfl]
      exact get_head_ox q1 [q0] acc2
    · simp only [bC2Pair, hc2, ↓reduceIte]
      have hhd : acc2.head? = some f1 := by
        -- `f1` is top of `acc2`!
        have htop : bC1Pair.2 = acc2.length - 1 := by
          cases hc1 : (k.val == 0 && cfg.cB.n != 0)
          · simp only [bC1Pair, hc1, ↓reduceIte, Bool.false_eq_true, hl2, b2, List.length_nil, Nat.add_zero]
            simp only [List.length_cons] at hl0; omega
          · simp only [bC1Pair, hc1, ↓reduceIte, hl2, b2, List.length_cons, List.length_nil]; omega
        cases h2 : acc2 with
        | nil => simp [acc2, acc1] at h2
        | cons hd tl =>
          rw [h2] at hget1 htop
          have ht := idxGetG_cons_top hd tl
          simp only [List.length_cons, Nat.add_sub_cancel] at htop ht
          rw [htop] at hget1; rw [ht, Option.some.injEq] at hget1; simp [hget1]
      refine ⟨f1, [], rfl, rfl, hget1, hhd, by simp; omega, fun x => ?_⟩
      by_cases ha0 : axis = 0
      · subst ha0
        have hn0 : cfg.cB.n = 0 := by simp only [Fin.val_zero, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, decide_eq_true_eq, not_not] at hc2; exact hc2
        have hq0 : (qrToQ cfg.cB : ℝ) = 0 := by simp only [qrToQ_def]; simp [hn0]
        simp [hq0]
      · simp [ha0]
  obtain ⟨f2, m2, hf2, hlm2, hget2, hhd2, hlt2, hf2_eq⟩ := hb2
  -- Extract `f2 :: more` from `m2 ++ m1 ++ (f0 :: m0)`:
  have hcons : ∃ more, m2 ++ m1 ++ (f0 :: m0) = f2 :: more := by
    cases h : m2 ++ m1 ++ (f0 :: m0) with
    | nil => simp at h
    | cons hd tl =>
      have : (m2 ++ acc2).head? = some hd := by
        rw [show m2 ++ acc2 = (m2 ++ m1 ++ (f0 :: m0)) ++ acc by simp [acc2, acc1, List.append_assoc], h]; rfl
      rw [hhd2, Option.some.injEq] at this
      exact ⟨tl, by rw [this]⟩
  obtain ⟨more, hmore⟩ := hcons
  have hres_eq : diffCBlock cfg axis k 104 105 106 acc.length = (b0Pair.1 ++ bC1Pair.1 ++ bC2Pair.1, bC2Pair.2) := rfl
  rw [hres_eq]
  refine ⟨f2, more, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · have hc := fold_append_chain (fold_append_chain hf0 hf1) hf2
    rwa [show m2 ++ acc2 = (f2 :: more) ++ acc by rw [← hmore]; simp [acc2, acc1, List.append_assoc]] at hc
  · have : (f2 :: more).length = (m2 ++ m1 ++ (f0 :: m0)).length := by rw [hmore]
    rw [this]; simp only [List.length_append, hlm2, hlm1, hl0]; omega
  · rwa [show (f2 :: more) ++ acc = m2 ++ acc2 by rw [← hmore]; simp [acc2, acc1, List.append_assoc]]
  · simp only [List.length_append]; omega
  · rw [hf2_eq, hf1_eq, hf0_eq]
    unfold restDerivCoef wBase; dsimp only [gR]
    cases cfg.lmMask k <;> cases cfg.lmMask axis <;> by_cases hk0 : k = 0 <;> by_cases ha0 : axis = 0 <;> simp [hk0, ha0] <;> ring

private theorem schlafliAxisTable_bounds (axis : Fin 6) :
    let (opp, a1, a2, da1, da2, b1, b2, db1, db2) := schlafliAxisTable axis
    opp < 6 ∧ a1 < 6 ∧ a2 < 6 ∧ da1 < 6 ∧ da2 < 6 ∧ b1 < 6 ∧ b2 < 6 ∧ db1 < 6 ∧ db2 < 6 := by
  fin_cases axis <;> decide

private def derivDihPair (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift opp r sPos : Nat) :
    List (OxI.NNode 6) × Nat :=
  if !cfg.lmMask axis then ([], r + 22)
  else
    let dB := restDihFromDx4Block axis.val (58 + 9 * opp) 49 12 13 17 18 (dihShift % 4) sPos
    let dIdx := sPos + dB.length - 1
    let u := sPos + dB.length
    (dB ++ [mkc (OxI.QR.neg cfg.gQ), mk2 4 22 u, mk2 4 48 dIdx,
            mk2 4 (u + 2) (u + 1), mk2 2 (r + 22) (u + 3)], u + 4)

private def derivBmpBlk (axis : Fin 6) (cfg : RestFormulaCfg) (idxAfterDih tPos : Nat) :
    List (OxI.NNode 6) :=
  if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
    let coef : OxI.QR := if axis.val == 0 then ⟨-125000, 106928⟩ else ⟨125000, 106928⟩
    [mkc ⟨1, 1⟩, mkc ⟨63, 49⟩, mk2 4 axis.val tPos, mk2 3 (tPos + 2) (tPos + 1),
     mkc coef, mk2 4 (tPos + 3) (tPos + 4), mk2 4 48 (tPos + 5), mk2 2 idxAfterDih (tPos + 6)]
  else []

private theorem fold_mkRestDerivNodes_core (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat)
    (s : OxI.QR × OxI.QR × OxI.QR × OxI.QR)
    (blOpp : List (OxI.NNode 6)) (dOpp p1 : Nat)
    (hblOpp : (blOpp, dOpp) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).1) 104 105 106 108)
    (hp1 : p1 = 108 + blOpp.length)
    (blA1 : List (OxI.NNode 6)) (dA1 p2 : Nat)
    (hblA1 : (blA1, dA1) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.1) 104 105 106 p1)
    (hp2 : p2 = p1 + blA1.length)
    (blA2 : List (OxI.NNode 6)) (dA2 p3 : Nat)
    (hblA2 : (blA2, dA2) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.1) 104 105 106 p2)
    (hp3 : p3 = p2 + blA2.length)
    (blB1 : List (OxI.NNode 6)) (dB1 p4 : Nat)
    (hblB1 : (blB1, dB1) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.1) 104 105 106 p3)
    (hp4 : p4 = p3 + blB1.length)
    (blB2 : List (OxI.NNode 6)) (dB2 q0 : Nat)
    (hblB2 : (blB2, dB2) = diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.2.1) 104 105 106 p4)
    (hq0 : q0 = p4 + blB2.length)
    (q1 r sPos : Nat) (hq1 : q1 = q0 + 6) (hr : r = q1 + 6) (hsPos : sPos = r + 23)
    (dihBlk : List (OxI.NNode 6)) (idxAfterDih tPos : Nat)
    (hdih_eq : (dihBlk, idxAfterDih) = derivDihPair axis cfg dihShift (schlafliAxisTable axis).1 r sPos)
    (htPos : tPos = sPos + dihBlk.length)
    (bmpN : List (OxI.NNode 6))
    (hbmp_eq : bmpN = derivBmpBlk axis cfg idxAfterDih tPos) :
    let needSqrt : Bool := cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))
    let tab := schlafliAxisTable axis
    let opp := tab.1; let a1 := tab.2.1; let a2 := tab.2.2.1
    let da1 := tab.2.2.2.1; let da2 := tab.2.2.2.2.1
    let b1 := tab.2.2.2.2.2.1; let b2 := tab.2.2.2.2.2.2.1
    let db1 := tab.2.2.2.2.2.2.2.1; let db2 := tab.2.2.2.2.2.2.2.2
    let nodes := restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2 ++
      restDx4Block 9 8 10 6 11 7 27 14 15 50 ++
      restDx4Block 10 6 11 7 9 8 27 14 15 59 ++
      restDx4Block 11 6 10 8 9 7 27 14 15 68 ++
      restDx4Block 6 7 8 9 10 11 27 14 15 77 ++
      restDx4Block 7 8 6 10 11 9 27 14 15 86 ++
      restDx4Block 8 6 7 11 9 10 27 14 15 95 ++
      [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] ++
      blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++
      restUpsBlock (6 + axis.val) (6 + a1) (6 + a2) 16 q0 ++
      restUpsBlock (6 + axis.val) (6 + b1) (6 + b2) 16 q1 ++
      [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
       mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
       mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
       mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
       mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
       mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
       mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] ++
      dihBlk ++ bmpN
    ∃ ff fs,
      FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) →
        (needSqrt = true → 0 < deltaXY x) →
        InvPosCond nodes (ff :: fs) x →
        ff x = restDerivTarget axis cfg x) := by
  have hblOpp_1 : blOpp = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).1) 104 105 106 108).1 := congrArg Prod.fst hblOpp
  have hdOpp_eq : dOpp = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).1) 104 105 106 108).2 := congrArg Prod.snd hblOpp
  have hblA1_1 : blA1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.1) 104 105 106 p1).1 := congrArg Prod.fst hblA1
  have hdA1_eq : dA1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.1) 104 105 106 p1).2 := congrArg Prod.snd hblA1
  have hblA2_1 : blA2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.1) 104 105 106 p2).1 := congrArg Prod.fst hblA2
  have hdA2_eq : dA2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.1) 104 105 106 p2).2 := congrArg Prod.snd hblA2
  have hblB1_1 : blB1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.1) 104 105 106 p3).1 := congrArg Prod.fst hblB1
  have hdB1_eq : dB1 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.1) 104 105 106 p3).2 := congrArg Prod.snd hblB1
  have hblB2_1 : blB2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.2.1) 104 105 106 p4).1 := congrArg Prod.fst hblB2
  have hdB2_eq : dB2 = (diffCBlock cfg axis (fin6Of (schlafliAxisTable axis).2.2.2.2.2.2.1) 104 105 106 p4).2 := congrArg Prod.snd hblB2
  have hdihBlk_1 : dihBlk = (derivDihPair axis cfg dihShift (schlafliAxisTable axis).1 r sPos).1 := congrArg Prod.fst hdih_eq
  have hidxAD_eq : idxAfterDih = (derivDihPair axis cfg dihShift (schlafliAxisTable axis).1 r sPos).2 := congrArg Prod.snd hdih_eq
  set needSqrt : Bool := cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))
  obtain ⟨acc0, fS, fsD, f2sD, hpre, hl0, hy0, hx0, hc0, hc1, hc2, hc3, hc4, hPi2, hPi4, _, h4m, hg0, hg1,
    hS0, hsD0, h2sD0, hS_eq, hsD_eq⟩ := fold_restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2
  -- Fold all 6 `dx0..dx5` blocks (50..103):
  obtain ⟨fdx0, mdx0, hfdx0, hldx0, hfdx0_eq⟩ := fold_restDx4Block acc0
    (hx0 3) (hx0 2) (hx0 4) (hx0 0) (hx0 5) (hx0 1) hS0 hc2 hc3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hl0] at hfdx0
  set aD0 := (fdx0 :: mdx0) ++ acc0
  have hlD0 : aD0.length = 59 := by simp only [aD0, List.length_append, hldx0, hl0]
  have gD0 : ∀ idx < 50, idxGetG aD0 idx = idxGetG acc0 idx := fun idx hi => idxGetG_append _ acc0 idx (by omega)
  obtain ⟨fdx1, mdx1, hfdx1, hldx1, hfdx1_eq⟩ := fold_restDx4Block aD0
    (by rw [gD0 10 (by decide)]; exact hx0 4) (by rw [gD0 6 (by decide)]; exact hx0 0)
    (by rw [gD0 11 (by decide)]; exact hx0 5) (by rw [gD0 7 (by decide)]; exact hx0 1)
    (by rw [gD0 9 (by decide)]; exact hx0 3) (by rw [gD0 8 (by decide)]; exact hx0 2)
    (by rw [gD0 27 (by decide)]; exact hS0) (by rw [gD0 14 (by decide)]; exact hc2) (by rw [gD0 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD0] at hfdx1
  set aD1 := (fdx1 :: mdx1) ++ aD0
  have hlD1 : aD1.length = 68 := by simp only [aD1, List.length_append, hldx1, hlD0]
  have gD1 : ∀ idx < 50, idxGetG aD1 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD0 idx (by omega), gD0 idx hi]
  obtain ⟨fdx2, mdx2, hfdx2, hldx2, hfdx2_eq⟩ := fold_restDx4Block aD1
    (by rw [gD1 11 (by decide)]; exact hx0 5) (by rw [gD1 6 (by decide)]; exact hx0 0)
    (by rw [gD1 10 (by decide)]; exact hx0 4) (by rw [gD1 8 (by decide)]; exact hx0 2)
    (by rw [gD1 9 (by decide)]; exact hx0 3) (by rw [gD1 7 (by decide)]; exact hx0 1)
    (by rw [gD1 27 (by decide)]; exact hS0) (by rw [gD1 14 (by decide)]; exact hc2) (by rw [gD1 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD1] at hfdx2
  set aD2 := (fdx2 :: mdx2) ++ aD1
  have hlD2 : aD2.length = 77 := by simp only [aD2, List.length_append, hldx2, hlD1]
  have gD2 : ∀ idx < 50, idxGetG aD2 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD1 idx (by omega), gD1 idx hi]
  obtain ⟨fdx3, mdx3, hfdx3, hldx3, hfdx3_eq⟩ := fold_restDx4Block aD2
    (by rw [gD2 6 (by decide)]; exact hx0 0) (by rw [gD2 7 (by decide)]; exact hx0 1)
    (by rw [gD2 8 (by decide)]; exact hx0 2) (by rw [gD2 9 (by decide)]; exact hx0 3)
    (by rw [gD2 10 (by decide)]; exact hx0 4) (by rw [gD2 11 (by decide)]; exact hx0 5)
    (by rw [gD2 27 (by decide)]; exact hS0) (by rw [gD2 14 (by decide)]; exact hc2) (by rw [gD2 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD2] at hfdx3
  set aD3 := (fdx3 :: mdx3) ++ aD2
  have hlD3 : aD3.length = 86 := by simp only [aD3, List.length_append, hldx3, hlD2]
  have gD3 : ∀ idx < 50, idxGetG aD3 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD2 idx (by omega), gD2 idx hi]
  obtain ⟨fdx4, mdx4, hfdx4, hldx4, hfdx4_eq⟩ := fold_restDx4Block aD3
    (by rw [gD3 7 (by decide)]; exact hx0 1) (by rw [gD3 8 (by decide)]; exact hx0 2)
    (by rw [gD3 6 (by decide)]; exact hx0 0) (by rw [gD3 10 (by decide)]; exact hx0 4)
    (by rw [gD3 11 (by decide)]; exact hx0 5) (by rw [gD3 9 (by decide)]; exact hx0 3)
    (by rw [gD3 27 (by decide)]; exact hS0) (by rw [gD3 14 (by decide)]; exact hc2) (by rw [gD3 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD3] at hfdx4
  set aD4 := (fdx4 :: mdx4) ++ aD3
  have hlD4 : aD4.length = 95 := by simp only [aD4, List.length_append, hldx4, hlD3]
  have gD4 : ∀ idx < 50, idxGetG aD4 idx = idxGetG acc0 idx := fun idx hi => by rw [idxGetG_append _ aD3 idx (by omega), gD3 idx hi]
  obtain ⟨fdx5, mdx5, hfdx5, hldx5, hfdx5_eq⟩ := fold_restDx4Block aD4
    (by rw [gD4 8 (by decide)]; exact hx0 2) (by rw [gD4 6 (by decide)]; exact hx0 0)
    (by rw [gD4 7 (by decide)]; exact hx0 1) (by rw [gD4 11 (by decide)]; exact hx0 5)
    (by rw [gD4 9 (by decide)]; exact hx0 3) (by rw [gD4 10 (by decide)]; exact hx0 4)
    (by rw [gD4 27 (by decide)]; exact hS0) (by rw [gD4 14 (by decide)]; exact hc2) (by rw [gD4 15 (by decide)]; exact hc3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlD4] at hfdx5
  set aD5 := (fdx5 :: mdx5) ++ aD4
  have hlD5 : aD5.length = 104 := by simp only [aD5, List.length_append, hldx5, hlD4]
  -- Fold `csts` (104..107):
  have c6325 : (qrToQ ⟨63, 24⟩ : ℝ) = 63 / 25 := by simp only [qrToQ_def]; norm_num
  have hg12_eq : (qrToQ (cfg.gQ.mul ⟨1, 11⟩) : ℝ) = (qrToQ cfg.gQ : ℝ) / 12 := by
    unfold OxI.QR.mul; simp only [qrToQ_def]
    have hd12 : (((cfg.gQ.d + 1) * (11 + 1) - 1 : Nat) : ℚ) + 1 = ((cfg.gQ.d : ℚ) + 1) * 12 := by
      have hnat : (cfg.gQ.d + 1) * (11 + 1) - 1 + 1 = (cfg.gQ.d + 1) * 12 :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (by decide))
      exact_mod_cast hnat
    rw [hd12]; push_cast; simp only [mul_one, div_mul_eq_div_div]
  set mCst : List ((Fin 6 → ℝ) → ℝ) :=
    [fun _ => (qrToQ cfg.gQ : ℝ) / 12, fun _ => (qrToQ cfg.cB : ℝ),
     fun _ => (63 / 25 : ℝ), fun _ => (qrToQ cfg.gQ : ℝ)]
  have hCst : FoldI evalOxFunI [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] aD5 =
      some (mCst ++ aD5) := by
    simp only [FoldI, evalOxFunI, evalOxFun, mkc, c6325, hg12_eq, mCst]; rfl
  set aC := mCst ++ aD5
  have hlC : aC.length = 108 := by simp [aC, mCst, hlD5]
  have gC0 : ∀ idx < 50, idxGetG aC idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append mCst aD5 idx (by omega), idxGetG_append _ aD4 idx (by omega), gD4 idx hi]
  -- Lookup any `dX_m` (`m < 6`) in `aC`!
  have hgetDX : ∀ m < 6, ∃ f, idxGetG aC (58 + 9 * m) = some f ∧ ∀ x, f x = dXPartY m x := by
    intro m hm
    match m with
    | 0 =>
      refine ⟨fdx0, ?_, fun x => by rw [hfdx0_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_0]⟩
      rw [idxGetG_append mCst aD5 58 (by omega), idxGetG_append _ aD4 58 (by omega),
          idxGetG_append _ aD3 58 (by omega), idxGetG_append _ aD2 58 (by omega),
          idxGetG_append _ aD1 58 (by omega), idxGetG_append _ aD0 58 (by omega),
          show (58 : Nat) = acc0.length + mdx0.length from by simp only [List.length_cons] at hldx0; omega]
      exact get_head_ox fdx0 mdx0 acc0
    | 1 =>
      refine ⟨fdx1, ?_, fun x => by rw [hfdx1_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_1]⟩
      rw [idxGetG_append mCst aD5 67 (by omega), idxGetG_append _ aD4 67 (by omega),
          idxGetG_append _ aD3 67 (by omega), idxGetG_append _ aD2 67 (by omega),
          idxGetG_append _ aD1 67 (by omega),
          show (67 : Nat) = aD0.length + mdx1.length from by simp only [List.length_cons] at hldx1; omega]
      exact get_head_ox fdx1 mdx1 aD0
    | 2 =>
      refine ⟨fdx2, ?_, fun x => by rw [hfdx2_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_2]⟩
      rw [idxGetG_append mCst aD5 76 (by omega), idxGetG_append _ aD4 76 (by omega),
          idxGetG_append _ aD3 76 (by omega), idxGetG_append _ aD2 76 (by omega),
          show (76 : Nat) = aD1.length + mdx2.length from by simp only [List.length_cons] at hldx2; omega]
      exact get_head_ox fdx2 mdx2 aD1
    | 3 =>
      refine ⟨fdx3, ?_, fun x => by rw [hfdx3_eq x (by rw [hS_eq]), dXPartY_eq_dX4_3]⟩
      rw [idxGetG_append mCst aD5 85 (by omega), idxGetG_append _ aD4 85 (by omega),
          idxGetG_append _ aD3 85 (by omega),
          show (85 : Nat) = aD2.length + mdx3.length from by simp only [List.length_cons] at hldx3; omega]
      exact get_head_ox fdx3 mdx3 aD2
    | 4 =>
      refine ⟨fdx4, ?_, fun x => by rw [hfdx4_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_4]⟩
      rw [idxGetG_append mCst aD5 94 (by omega), idxGetG_append _ aD4 94 (by omega),
          show (94 : Nat) = aD3.length + mdx4.length from by simp only [List.length_cons] at hldx4; omega]
      exact get_head_ox fdx4 mdx4 aD3
    | 5 =>
      refine ⟨fdx5, ?_, fun x => by rw [hfdx5_eq x (by rw [hS_eq]; ring), dXPartY_eq_dX4_5]⟩
      rw [idxGetG_append mCst aD5 103 (by omega),
          show (103 : Nat) = aD4.length + mdx5.length from by simp only [List.length_cons] at hldx5; omega]
      exact get_head_ox fdx5 mdx5 aD4
    | _ + 6 => omega
  have hC104 : idxGetG aC 104 = some (fun _ => (qrToQ cfg.gQ : ℝ)) := by
    rw [show (104 : Nat) = aD5.length + [].length from by rw [hlD5]; rfl]; exact get_in_m_ox [_, _, _] [] aD5 _
  have hC105 : idxGetG aC 105 = some (fun _ => (63 / 25 : ℝ)) := by
    rw [show (105 : Nat) = aD5.length + [_].length from by rw [hlD5]; rfl]; exact get_in_m_ox [_, _] [_] aD5 _
  have hC106 : idxGetG aC 106 = some (fun _ => (qrToQ cfg.cB : ℝ)) := by
    rw [show (106 : Nat) = aD5.length + [_, _].length from by rw [hlD5]; rfl]; exact get_in_m_ox [_] [_, _] aD5 _
  have hC107 : idxGetG aC 107 = some (fun _ => (qrToQ cfg.gQ : ℝ) / 12) := by
    rw [show (107 : Nat) = aD5.length + [_, _, _].length from by rw [hlD5]; rfl]; exact get_head_ox _ [_, _, _] aD5
  -- Unpack `schlafliAxisTable axis` and bounds:
  set tab := schlafliAxisTable axis
  have htb := schlafliAxisTable_bounds axis
  set opp := tab.1; set a1 := tab.2.1; set a2 := tab.2.2.1; set da1 := tab.2.2.2.1; set da2 := tab.2.2.2.2.1
  set b1 := tab.2.2.2.2.2.1; set b2 := tab.2.2.2.2.2.2.1; set db1 := tab.2.2.2.2.2.2.2.1; set db2 := tab.2.2.2.2.2.2.2.2
  have hopp : opp < 6 := htb.1; have ha1 : a1 < 6 := htb.2.1; have ha2 : a2 < 6 := htb.2.2.1
  have hda1 : da1 < 6 := htb.2.2.2.1; have hda2 : da2 < 6 := htb.2.2.2.2.1
  have hb1 : b1 < 6 := htb.2.2.2.2.2.1; have hb2 : b2 < 6 := htb.2.2.2.2.2.2.1
  have hdb1 : db1 < 6 := htb.2.2.2.2.2.2.2.1; have hdb2 : db2 < 6 := htb.2.2.2.2.2.2.2.2
  have hf_val : ∀ (k : Nat) (hk : k < 6), (fin6Of k).val = k := fun k hk => Nat.mod_eq_of_lt hk
  -- Fold 5 `diffCBlock`s (all base offsets `p1..p4, q0, q1, r` are opaque params!):
  have h108_p1 : 108 ≤ p1 := hp1 ▸ Nat.le_add_right _ _
  have hp1_p2 : p1 ≤ p2 := hp2 ▸ Nat.le_add_right _ _
  have hp2_p3 : p2 ≤ p3 := hp3 ▸ Nat.le_add_right _ _
  have hp3_p4 : p3 ≤ p4 := hp4 ▸ Nat.le_add_right _ _
  have hp4_q0 : p4 ≤ q0 := hq0 ▸ Nat.le_add_right _ _
  have hq0_q1 : q0 ≤ q1 := hq1 ▸ Nat.le_add_right _ _
  have hq1_r  : q1 ≤ r  := hr  ▸ Nat.le_add_right _ _
  have h108_p2 : 108 ≤ p2 := Nat.le_trans h108_p1 hp1_p2
  have h108_p3 : 108 ≤ p3 := Nat.le_trans h108_p2 hp2_p3
  have h108_p4 : 108 ≤ p4 := Nat.le_trans h108_p3 hp3_p4
  have h108_q0 : 108 ≤ q0 := Nat.le_trans h108_p4 hp4_q0
  have h108_q1 : 108 ≤ q1 := Nat.le_trans h108_q0 hq0_q1
  have h108_r  : 108 ≤ r  := Nat.le_trans h108_q1 hq1_r
  obtain ⟨fOpp, mOpp, hfOpp, hlOpp, hgetOpp, hltOpp, hfOpp_eq⟩ := fold_diffCBlock cfg axis (fin6Of opp) aC
    (by rw [gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gC0 _ (Nat.lt_trans (fin6Of opp).isLt (by decide))]; exact hy0 (fin6Of opp))
    (by rw [gC0 20 (by decide)]; exact h4m) (by rw [gC0 21 (by decide)]; exact hg0)
    (by rw [gC0 22 (by decide)]; exact hg1) hC104 hC105 hC106 (by rw [hlC])
  rw [hlC] at hfOpp hlOpp hgetOpp hltOpp; rw [← hblOpp_1] at hfOpp hlOpp hltOpp; rw [← hdOpp_eq] at hgetOpp hltOpp
  set aP1 := (fOpp :: mOpp) ++ aC
  have gP1 : ∀ idx < 108, idxGetG aP1 idx = idxGetG aC idx := fun idx hi => idxGetG_append _ aC idx (by rw [hlC]; exact hi)
  have hlP1 : aP1.length = p1 := by rw [hp1, show aP1.length = (fOpp :: mOpp).length + aC.length from List.length_append .., hlOpp, hlC, Nat.add_comm]
  obtain ⟨fA1, mA1, hfA1, hlA1, hgetA1, hltA1, hfA1_eq⟩ := fold_diffCBlock cfg axis (fin6Of a1) aP1
    (by rw [gP1 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP1 _ (Nat.lt_trans (fin6Of a1).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of a1).isLt (by decide))]; exact hy0 (fin6Of a1))
    (by rw [gP1 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP1 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP1 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP1 104 (by decide)]; exact hC104) (by rw [gP1 105 (by decide)]; exact hC105)
    (by rw [gP1 106 (by decide)]; exact hC106) (by rw [hlP1]; exact h108_p1)
  rw [hlP1] at hfA1 hlA1 hgetA1 hltA1; rw [← hblA1_1] at hfA1 hlA1 hltA1; rw [← hdA1_eq] at hgetA1 hltA1
  set aP2 := (fA1 :: mA1) ++ aP1
  have gP2 : ∀ idx < 108, idxGetG aP2 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP1 idx (by rw [hlP1]; exact Nat.lt_of_lt_of_le hi h108_p1), gP1 idx hi]
  have hlP2 : aP2.length = p2 := by rw [hp2, show aP2.length = (fA1 :: mA1).length + aP1.length from List.length_append .., hlA1, hlP1, Nat.add_comm]
  obtain ⟨fA2, mA2, hfA2, hlA2, hgetA2, hltA2, hfA2_eq⟩ := fold_diffCBlock cfg axis (fin6Of a2) aP2
    (by rw [gP2 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP2 _ (Nat.lt_trans (fin6Of a2).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of a2).isLt (by decide))]; exact hy0 (fin6Of a2))
    (by rw [gP2 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP2 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP2 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP2 104 (by decide)]; exact hC104) (by rw [gP2 105 (by decide)]; exact hC105)
    (by rw [gP2 106 (by decide)]; exact hC106) (by rw [hlP2]; exact h108_p2)
  rw [hlP2] at hfA2 hlA2 hgetA2 hltA2; rw [← hblA2_1] at hfA2 hlA2 hltA2; rw [← hdA2_eq] at hgetA2 hltA2
  set aP3 := (fA2 :: mA2) ++ aP2
  have gP3 : ∀ idx < 108, idxGetG aP3 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP2 idx (by rw [hlP2]; exact Nat.lt_of_lt_of_le hi h108_p2), gP2 idx hi]
  have hlP3 : aP3.length = p3 := by rw [hp3, show aP3.length = (fA2 :: mA2).length + aP2.length from List.length_append .., hlA2, hlP2, Nat.add_comm]
  obtain ⟨fB1, mB1, hfB1, hlB1, hgetB1, hltB1, hfB1_eq⟩ := fold_diffCBlock cfg axis (fin6Of b1) aP3
    (by rw [gP3 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP3 _ (Nat.lt_trans (fin6Of b1).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of b1).isLt (by decide))]; exact hy0 (fin6Of b1))
    (by rw [gP3 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP3 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP3 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP3 104 (by decide)]; exact hC104) (by rw [gP3 105 (by decide)]; exact hC105)
    (by rw [gP3 106 (by decide)]; exact hC106) (by rw [hlP3]; exact h108_p3)
  rw [hlP3] at hfB1 hlB1 hgetB1 hltB1; rw [← hblB1_1] at hfB1 hlB1 hltB1; rw [← hdB1_eq] at hgetB1 hltB1
  set aP4 := (fB1 :: mB1) ++ aP3
  have gP4 : ∀ idx < 108, idxGetG aP4 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP3 idx (by rw [hlP3]; exact Nat.lt_of_lt_of_le hi h108_p3), gP3 idx hi]
  have hlP4 : aP4.length = p4 := by rw [hp4, show aP4.length = (fB1 :: mB1).length + aP3.length from List.length_append .., hlB1, hlP3, Nat.add_comm]
  obtain ⟨fB2, mB2, hfB2, hlB2, hgetB2, hltB2, hfB2_eq⟩ := fold_diffCBlock cfg axis (fin6Of b2) aP4
    (by rw [gP4 _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
    (by rw [gP4 _ (Nat.lt_trans (fin6Of b2).isLt (by decide)), gC0 _ (Nat.lt_trans (fin6Of b2).isLt (by decide))]; exact hy0 (fin6Of b2))
    (by rw [gP4 20 (by decide), gC0 20 (by decide)]; exact h4m) (by rw [gP4 21 (by decide), gC0 21 (by decide)]; exact hg0)
    (by rw [gP4 22 (by decide), gC0 22 (by decide)]; exact hg1)
    (by rw [gP4 104 (by decide)]; exact hC104) (by rw [gP4 105 (by decide)]; exact hC105)
    (by rw [gP4 106 (by decide)]; exact hC106) (by rw [hlP4]; exact h108_p4)
  rw [hlP4] at hfB2 hlB2 hgetB2 hltB2; rw [← hblB2_1] at hfB2 hlB2 hltB2; rw [← hdB2_eq] at hgetB2 hltB2
  set aQ0 := (fB2 :: mB2) ++ aP4
  have gQ0 : ∀ idx < 108, idxGetG aQ0 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aP4 idx (by rw [hlP4]; exact Nat.lt_of_lt_of_le hi h108_p4), gP4 idx hi]
  have hlQ0 : aQ0.length = q0 := by rw [hq0, show aQ0.length = (fB2 :: mB2).length + aP4.length from List.length_append .., hlB2, hlP4, Nat.add_comm]
  -- Fold `upsA` and `upsB`:
  have h6lt : ∀ k < 6, 6 + k < 50 := fun k hk => Nat.lt_trans (Nat.add_lt_add_left hk 6) (by decide)
  obtain ⟨fUA, mUA, hfUA, hlUA, hfUA_eq⟩ := fold_restUpsBlock aQ0
    (xa := 6 + axis.val) (xb := 6 + a1) (xc := 6 + a2) (c4 := 16)
    (by rw [gQ0 _ (Nat.lt_trans (h6lt _ axis.isLt) (by decide)), gC0 _ (h6lt _ axis.isLt)]; exact hx0 axis)
    (by rw [gQ0 _ (Nat.lt_trans (h6lt _ ha1) (by decide)), gC0 _ (h6lt _ ha1), ← hf_val a1 ha1]; exact hx0 (fin6Of a1))
    (by rw [gQ0 _ (Nat.lt_trans (h6lt _ ha2) (by decide)), gC0 _ (h6lt _ ha2), ← hf_val a2 ha2]; exact hx0 (fin6Of a2))
    (by rw [gQ0 16 (by decide), gC0 16 (by decide)]; exact hc4)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ axis.isLt) (by decide)) h108_q0)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ ha1) (by decide)) h108_q0)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ ha2) (by decide)) h108_q0)
    (by rw [hlQ0]; exact Nat.lt_of_lt_of_le (by decide) h108_q0)
  rw [hlQ0] at hfUA
  set aQ1 := (fUA :: mUA) ++ aQ0
  have hlQ1 : aQ1.length = q1 := by rw [hq1, show aQ1.length = (fUA :: mUA).length + aQ0.length from List.length_append .., hlUA, hlQ0, Nat.add_comm]
  have gQ1 : ∀ idx < 108, idxGetG aQ1 idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aQ0 idx (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hi h108_q0), gQ0 idx hi]
  obtain ⟨fUB, mUB, hfUB, hlUB, hfUB_eq⟩ := fold_restUpsBlock aQ1
    (xa := 6 + axis.val) (xb := 6 + b1) (xc := 6 + b2) (c4 := 16)
    (by rw [gQ1 _ (Nat.lt_trans (h6lt _ axis.isLt) (by decide)), gC0 _ (h6lt _ axis.isLt)]; exact hx0 axis)
    (by rw [gQ1 _ (Nat.lt_trans (h6lt _ hb1) (by decide)), gC0 _ (h6lt _ hb1), ← hf_val b1 hb1]; exact hx0 (fin6Of b1))
    (by rw [gQ1 _ (Nat.lt_trans (h6lt _ hb2) (by decide)), gC0 _ (h6lt _ hb2), ← hf_val b2 hb2]; exact hx0 (fin6Of b2))
    (by rw [gQ1 16 (by decide), gC0 16 (by decide)]; exact hc4)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ axis.isLt) (by decide)) h108_q1)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ hb1) (by decide)) h108_q1)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (Nat.lt_trans (h6lt _ hb2) (by decide)) h108_q1)
    (by rw [hlQ1]; exact Nat.lt_of_lt_of_le (by decide) h108_q1)
  rw [hlQ1] at hfUB
  set aR := (fUB :: mUB) ++ aQ1
  have hlR : aR.length = r := by rw [hr, show aR.length = (fUB :: mUB).length + aQ1.length from List.length_append .., hlUB, hlQ1, Nat.add_comm]
  have gR : ∀ idx < 108, idxGetG aR idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append _ aQ1 idx (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hi h108_q1), gQ1 idx hi]
  -- Lookups in `aR` for `dOpp, dA1, dA2, dB1, dB2, idxUpsA, idxUpsB` and `dX_*`:
  have hltOpp' : dOpp < p1 := hp1 ▸ hltOpp
  have hltA1'  : dA1 < p2  := hp2 ▸ hltA1
  have hltA2'  : dA2 < p3  := hp3 ▸ hltA2
  have hltB1'  : dB1 < p4  := hp4 ▸ hltB1
  have hltB2'  : dB2 < q0  := hq0 ▸ hltB2
  have hR_dOpp : idxGetG aR dOpp = some fOpp := by
    rw [idxGetG_append _ aQ1 dOpp (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 hq0_q1))))),
        idxGetG_append _ aQ0 dOpp (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 hp4_q0)))),
        idxGetG_append _ aP4 dOpp (by rw [hlP4]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 hp3_p4))),
        idxGetG_append _ aP3 dOpp (by rw [hlP3]; exact Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 hp2_p3)),
        idxGetG_append _ aP2 dOpp (by rw [hlP2]; exact Nat.lt_of_lt_of_le hltOpp' hp1_p2),
        idxGetG_append _ aP1 dOpp (by rw [hlP1]; exact hltOpp')]; exact hgetOpp
  have hR_dA1 : idxGetG aR dA1 = some fA1 := by
    rw [idxGetG_append _ aQ1 dA1 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltA1' (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 hq0_q1)))),
        idxGetG_append _ aQ0 dA1 (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltA1' (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 hp4_q0))),
        idxGetG_append _ aP4 dA1 (by rw [hlP4]; exact Nat.lt_of_lt_of_le hltA1' (Nat.le_trans hp2_p3 hp3_p4)),
        idxGetG_append _ aP3 dA1 (by rw [hlP3]; exact Nat.lt_of_lt_of_le hltA1' hp2_p3),
        idxGetG_append _ aP2 dA1 (by rw [hlP2]; exact hltA1')]; exact hgetA1
  have hR_dA2 : idxGetG aR dA2 = some fA2 := by
    rw [idxGetG_append _ aQ1 dA2 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltA2' (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 hq0_q1))),
        idxGetG_append _ aQ0 dA2 (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltA2' (Nat.le_trans hp3_p4 hp4_q0)),
        idxGetG_append _ aP4 dA2 (by rw [hlP4]; exact Nat.lt_of_lt_of_le hltA2' hp3_p4),
        idxGetG_append _ aP3 dA2 (by rw [hlP3]; exact hltA2')]; exact hgetA2
  have hR_dB1 : idxGetG aR dB1 = some fB1 := by
    rw [idxGetG_append _ aQ1 dB1 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltB1' (Nat.le_trans hp4_q0 hq0_q1)),
        idxGetG_append _ aQ0 dB1 (by rw [hlQ0]; exact Nat.lt_of_lt_of_le hltB1' hp4_q0),
        idxGetG_append _ aP4 dB1 (by rw [hlP4]; exact hltB1')]; exact hgetB1
  have hR_dB2 : idxGetG aR dB2 = some fB2 := by
    rw [idxGetG_append _ aQ1 dB2 (by rw [hlQ1]; exact Nat.lt_of_lt_of_le hltB2' hq0_q1),
        idxGetG_append _ aQ0 dB2 (by rw [hlQ0]; exact hltB2')]; exact hgetB2
  have hR_uA : idxGetG aR (q0 + 5) = some fUA := by
    rw [idxGetG_append _ aQ1 (q0 + 5) (by rw [hlQ1, hq1]; exact Nat.add_lt_add_left (by decide) q0),
        show q0 + 5 = aQ0.length + mUA.length from by simp only [List.length_cons] at hlUA; rw [hlQ0]; omega]
    exact get_head_ox fUA mUA aQ0
  have hR_uB : idxGetG aR (q1 + 5) = some fUB := by
    rw [show q1 + 5 = aQ1.length + mUB.length from by simp only [List.length_cons] at hlUB; rw [hlQ1]; omega]
    exact get_head_ox fUB mUB aQ1
  obtain ⟨fDxAx, hDxAx, hDxAx_eq⟩ := hgetDX axis.val axis.isLt
  obtain ⟨fDxDa1, hDxDa1, hDxDa1_eq⟩ := hgetDX da1 hda1
  obtain ⟨fDxDa2, hDxDa2, hDxDa2_eq⟩ := hgetDX da2 hda2
  obtain ⟨fDxDb1, hDxDb1, hDxDb1_eq⟩ := hgetDX db1 hdb1
  obtain ⟨fDxDb2, hDxDb2, hDxDb2_eq⟩ := hgetDX db2 hdb2
  obtain ⟨fDxOpp, hDxOpp, hDxOpp_eq⟩ := hgetDX opp hopp
  -- Fold `algBlk` (23 nodes, `r+0..r+22`):
  obtain ⟨al0, hal0⟩ := opaque_fn (fun x => x axis * fDxAx x)
  obtain ⟨al1, hal1⟩ := opaque_fn (fun x => al0 x * ((qrToQ cfg.gQ : ℝ) / 12))
  obtain ⟨al2, hal2⟩ := opaque_fn (fun x => fOpp x * x (fin6Of opp))
  obtain ⟨al3, hal3⟩ := opaque_fn (fun x => al2 x * (2 : ℝ))
  obtain ⟨al4, hal4⟩ := opaque_fn (fun x => al1 x + al3 x)
  obtain ⟨al5, hal5⟩ := opaque_fn (fun x => fA1 x * x (fin6Of a1))
  obtain ⟨al6, hal6⟩ := opaque_fn (fun x => al5 x * fDxDa1 x)
  obtain ⟨al7, hal7⟩ := opaque_fn (fun x => fA2 x * x (fin6Of a2))
  obtain ⟨al8, hal8⟩ := opaque_fn (fun x => al7 x * fDxDa2 x)
  obtain ⟨al9, hal9⟩ := opaque_fn (fun x => al6 x + al8 x)
  obtain ⟨al10, hal10⟩ := opaque_fn (fun x => (fUA x)⁻¹)
  obtain ⟨al11, hal11⟩ := opaque_fn (fun x => al9 x * al10 x)
  obtain ⟨al12, hal12⟩ := opaque_fn (fun x => al11 x * (2 : ℝ))
  obtain ⟨al13, hal13⟩ := opaque_fn (fun x => al4 x - al12 x)
  obtain ⟨al14, hal14⟩ := opaque_fn (fun x => fB1 x * x (fin6Of b1))
  obtain ⟨al15, hal15⟩ := opaque_fn (fun x => al14 x * fDxDb1 x)
  obtain ⟨al16, hal16⟩ := opaque_fn (fun x => fB2 x * x (fin6Of b2))
  obtain ⟨al17, hal17⟩ := opaque_fn (fun x => al16 x * fDxDb2 x)
  obtain ⟨al18, hal18⟩ := opaque_fn (fun x => al15 x + al17 x)
  obtain ⟨al19, hal19⟩ := opaque_fn (fun x => (fUB x)⁻¹)
  obtain ⟨al20, hal20⟩ := opaque_fn (fun x => al18 x * al19 x)
  obtain ⟨al21, hal21⟩ := opaque_fn (fun x => al20 x * (2 : ℝ))
  obtain ⟨al22, hal22⟩ := opaque_fn (fun x => al13 x - al21 x)
  set mAlg : List ((Fin 6 → ℝ) → ℝ) :=
    [al22, al21, al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0]
  have halg : FoldI evalOxFunI
      [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
       mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
       mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
       mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
       mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
       mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
       mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] aR = some (mAlg ++ aR) := by
    have goR : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < r → idxGetG (m ++ aR) idx = idxGetG aR idx :=
      fun m idx hi => idxGetG_append m aR idx (by rw [hlR]; exact hi)
    have hlt108 : ∀ k < 6, k < 108 := fun k hk => Nat.lt_trans hk (by decide)
    have hlt50k : ∀ k < 6, k < 50 := fun k hk => Nat.lt_trans hk (by decide)
    have hdxlt : ∀ k < 6, 58 + 9 * k < 108 := fun k hk => by
      have : 9 * k ≤ 45 := Nat.mul_le_mul_left 9 (Nat.lt_succ_iff.mp hk)
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left this 58) (by decide)
    have hlt_aR : dOpp < r ∧ dA1 < r ∧ dA2 < r ∧ dB1 < r ∧ dB2 < r :=
      ⟨Nat.lt_of_lt_of_le hltOpp' (Nat.le_trans hp1_p2 (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r))))),
       Nat.lt_of_lt_of_le hltA1'  (Nat.le_trans hp2_p3 (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r)))),
       Nat.lt_of_lt_of_le hltA2'  (Nat.le_trans hp3_p4 (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r))),
       Nat.lt_of_lt_of_le hltB1'  (Nat.le_trans hp4_q0 (Nat.le_trans hq0_q1 hq1_r)),
       Nat.lt_of_lt_of_le hltB2'  (Nat.le_trans hq0_q1 hq1_r)⟩
    have s0 : evalOxFunI aR (mk2 4 axis.val (58 + 9 * axis.val)) = some al0 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [gR _ (hlt108 _ axis.isLt), gC0 _ (hlt50k _ axis.isLt), hy0 axis, gR _ (hdxlt _ axis.isLt), hDxAx, hal0]
    have s1 : evalOxFunI ([al0] ++ aR) (mk2 4 r 107) = some al1 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r = aR.length + [].length from by rw [hlR]; rfl, get_head_ox al0 [] aR,
          goR _ 107 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 107 (by decide), hC107, hal1]
    have s2 : evalOxFunI ([al1, al0] ++ aR) (mk2 4 dOpp opp) = some al2 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [goR _ dOpp hlt_aR.1, hR_dOpp, goR _ opp (Nat.lt_of_lt_of_le (hlt108 opp hopp) h108_r),
          gR _ (hlt108 opp hopp), gC0 _ (hlt50k opp hopp), ← hf_val opp hopp, hy0 (fin6Of opp), hal2]
    have s3 : evalOxFunI ([al2, al1, al0] ++ aR) (mk2 4 (r + 2) 14) = some al3 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 2 = aR.length + [al1, al0].length from by rw [hlR]; rfl, get_head_ox al2 _ aR,
          goR _ 14 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 14 (by decide), gC0 14 (by decide), hc2, hal3]
    have s4 : evalOxFunI ([al3, al2, al1, al0] ++ aR) (mk2 2 (r + 1) (r + 3)) = some al4 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 1 = aR.length + [al0].length from by rw [hlR]; rfl, get_in_m_ox [al3, al2] [al0] aR al1,
          show r + 3 = aR.length + [al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al3 _ aR, hal4]
    have s5 : evalOxFunI ([al4, al3, al2, al1, al0] ++ aR) (mk2 4 dA1 a1) = some al5 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [goR _ dA1 hlt_aR.2.1, hR_dA1, goR _ a1 (Nat.lt_of_lt_of_le (hlt108 a1 ha1) h108_r),
          gR _ (hlt108 a1 ha1), gC0 _ (hlt50k a1 ha1), ← hf_val a1 ha1, hy0 (fin6Of a1), hal5]
    have s6 : evalOxFunI ([al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 5) (58 + 9 * da1)) = some al6 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 5 = aR.length + [al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al5 _ aR,
          goR _ (58 + 9 * da1) (Nat.lt_of_lt_of_le (hdxlt da1 hda1) h108_r), gR _ (hdxlt da1 hda1), hDxDa1, hal6]
    have s7 : evalOxFunI ([al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 dA2 a2) = some al7 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [goR _ dA2 hlt_aR.2.2.1, hR_dA2, goR _ a2 (Nat.lt_of_lt_of_le (hlt108 a2 ha2) h108_r),
          gR _ (hlt108 a2 ha2), gC0 _ (hlt50k a2 ha2), ← hf_val a2 ha2, hy0 (fin6Of a2), hal7]
    have s8 : evalOxFunI ([al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 7) (58 + 9 * da2)) = some al8 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 7 = aR.length + [al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al7 _ aR,
          goR _ (58 + 9 * da2) (Nat.lt_of_lt_of_le (hdxlt da2 hda2) h108_r), gR _ (hdxlt da2 hda2), hDxDa2, hal8]
    have s9 : evalOxFunI ([al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 2 (r + 6) (r + 8)) = some al9 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 6 = aR.length + [al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_in_m_ox [al8, al7] _ aR al6,
          show r + 8 = aR.length + [al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al8 _ aR, hal9]
    have s10 : evalOxFunI ([al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 5 (q0 + 5) 0) = some al10 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [goR _ (q0 + 5) (Nat.lt_of_lt_of_le (hq1 ▸ Nat.add_lt_add_left (by decide) q0) hq1_r), hR_uA, hal10]
    have s11 : evalOxFunI ([al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 9) (r + 10)) = some al11 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 9 = aR.length + [al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_in_m_ox [al10] _ aR al9,
          show r + 10 = aR.length + [al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al10 _ aR, hal11]
    have s12 : evalOxFunI ([al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 11) 14) = some al12 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 11 = aR.length + [al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al11 _ aR,
          goR _ 14 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 14 (by decide), gC0 14 (by decide), hc2, hal12]
    have s13 : evalOxFunI ([al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 3 (r + 4) (r + 12)) = some al13 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 4 = aR.length + [al3, al2, al1, al0].length from by rw [hlR]; rfl, get_in_m_ox [al12, al11, al10, al9, al8, al7, al6, al5] _ aR al4,
          show r + 12 = aR.length + [al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl, get_head_ox al12 _ aR, hal13]
    have s14 : evalOxFunI ([al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 dB1 b1) = some al14 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [goR _ dB1 hlt_aR.2.2.2.1, hR_dB1, goR _ b1 (Nat.lt_of_lt_of_le (hlt108 b1 hb1) h108_r),
          gR _ (hlt108 b1 hb1), gC0 _ (hlt50k b1 hb1), ← hf_val b1 hb1, hy0 (fin6Of b1), hal14]
    have s15 : evalOxFunI ([al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 14) (58 + 9 * db1)) = some al15 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 14 = aR.length + [al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al14 _ aR, goR _ (58 + 9 * db1) (Nat.lt_of_lt_of_le (hdxlt db1 hdb1) h108_r), gR _ (hdxlt db1 hdb1), hDxDb1, hal15]
    have s16 : evalOxFunI ([al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 dB2 b2) = some al16 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [goR _ dB2 hlt_aR.2.2.2.2, hR_dB2, goR _ b2 (Nat.lt_of_lt_of_le (hlt108 b2 hb2) h108_r),
          gR _ (hlt108 b2 hb2), gC0 _ (hlt50k b2 hb2), ← hf_val b2 hb2, hy0 (fin6Of b2), hal16]
    have s17 : evalOxFunI ([al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 16) (58 + 9 * db2)) = some al17 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 16 = aR.length + [al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al16 _ aR, goR _ (58 + 9 * db2) (Nat.lt_of_lt_of_le (hdxlt db2 hdb2) h108_r), gR _ (hdxlt db2 hdb2), hDxDb2, hal17]
    have s18 : evalOxFunI ([al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 2 (r + 15) (r + 17)) = some al18 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 15 = aR.length + [al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_in_m_ox [al17, al16] _ aR al15,
          show r + 17 = aR.length + [al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al17 _ aR, hal18]
    have s19 : evalOxFunI ([al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 5 (q1 + 5) 0) = some al19 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [goR _ (q1 + 5) (hr ▸ Nat.add_lt_add_left (by decide) q1), hR_uB, hal19]
    have s20 : evalOxFunI ([al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 18) (r + 19)) = some al20 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 18 = aR.length + [al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_in_m_ox [al19] _ aR al18,
          show r + 19 = aR.length + [al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al19 _ aR, hal20]
    have s21 : evalOxFunI ([al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 4 (r + 20) 14) = some al21 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 20 = aR.length + [al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al20 _ aR, goR _ 14 (Nat.lt_of_lt_of_le (by decide) h108_r), gR 14 (by decide), gC0 14 (by decide), hc2, hal21]
    have s22 : evalOxFunI ([al21, al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0] ++ aR) (mk2 3 (r + 13) (r + 21)) = some al22 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show r + 13 = aR.length + [al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_in_m_ox [al21, al20, al19, al18, al17, al16, al15, al14] _ aR al13,
          show r + 21 = aR.length + [al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl,
          get_head_ox al21 _ aR, hal22]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 (fold_cons_eq s13 (fold_cons_eq s14
          (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19
            (fold_cons_eq s20 (fold_cons_eq s21 (fold_cons_eq s22 rfl))))))))))))))))))))))
  set aS := mAlg ++ aR
  have hlS : aS.length = sPos := by rw [hsPos, show aS.length = mAlg.length + aR.length from List.length_append .., hlR]; exact Nat.add_comm 23 r
  have gS : ∀ idx < 108, idxGetG aS idx = idxGetG aC idx := fun idx hi => by rw [idxGetG_append mAlg aR idx (by rw [hlR]; exact Nat.lt_of_lt_of_le hi h108_r), gR idx hi]
  have hgetAlg : idxGetG aS (r + 22) = some al22 := by
    rw [show r + 22 = aR.length + [al21, al20, al19, al18, al17, al16, al15, al14, al13, al12, al11, al10, al9, al8, al7, al6, al5, al4, al3, al2, al1, al0].length from by rw [hlR]; rfl]
    exact get_head_ox al22 _ aR
  -- Fold optional `dihBlk`:
  set dB := restDihFromDx4Block axis.val (58 + 9 * opp) 49 12 13 17 18 (dihShift % 4) sPos
  have hdihFold : ∃ (fAD : (Fin 6 → ℝ) → ℝ) (mD : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI dihBlk aS = some (mD ++ aS) ∧
      mD.length = dihBlk.length ∧
      idxGetG (mD ++ aS) idxAfterDih = some fAD ∧
      (mD ++ aS).head? = some fAD ∧
      idxAfterDih < sPos + dihBlk.length ∧
      (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
        0 < x axis → (needSqrt = true → 0 < deltaXY x) →
        (∀ nd ∈ dihBlk, nd.op = 5 → ∀ f, idxGetG (tail ++ (mD ++ aS)) nd.a = some f → 0 < f x) →
        fAD x = al22 x + (if cfg.lmMask axis then Real.sqrt (deltaXY x) * dihYPerm axis.val x * (gchi1R * (-(qrToQ cfg.gQ : ℝ))) else 0)) := by
    rw [hdihBlk_1, hidxAD_eq]; unfold derivDihPair
    cases hlm : cfg.lmMask axis
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_nil, Nat.add_zero]
      refine ⟨al22, [], rfl, rfl, hgetAlg, rfl, by rw [hsPos]; exact Nat.add_lt_add_left (by decide) r, fun _ _ _ _ _ => by ring⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnsT : needSqrt = true := by simp [needSqrt, hlm]
      have h108_sPos : 108 ≤ sPos := hsPos ▸ Nat.le_trans h108_r (Nat.le_add_right r 23)
      have h58_opp : 58 + 9 * opp < 108 := by
        have : 9 * opp ≤ 45 := Nat.mul_le_mul_left 9 (Nat.lt_succ_iff.mp hopp)
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left this 58) (by decide)
      obtain ⟨fd, md, hfd, hld, hfd_eq⟩ := fold_restDihFromDx4Block aS
        (yEdge := axis.val) (dx4Idx := 58 + 9 * opp) (twoSD := 49)
        (c0 := 12) (c1 := 13) (pPi2 := 17) (pPi4 := 18) (sm := dihShift % 4)
        (by rw [gS _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide))]; exact hy0 axis)
        (by rw [gS _ h58_opp]; exact hDxOpp)
        (by rw [gS 49 (by decide), gC0 49 (by decide)]; exact h2sD0)
        (by rw [gS 12 (by decide), gC0 12 (by decide)]; exact hc0)
        (by rw [gS 13 (by decide), gC0 13 (by decide)]; exact hc1)
        (by rw [gS 17 (by decide), gC0 17 (by decide)]; exact hPi2)
        (by rw [gS 18 (by decide), gC0 18 (by decide)]; exact hPi4)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (Nat.lt_trans axis.isLt (by decide)) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le h58_opp h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
        (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos)
      rw [hlS] at hfd hld hfd_eq
      set aDih := (fd :: md) ++ aS
      set uPos := sPos + dB.length
      have hld' : (fd :: md).length = dB.length := hld
      have hlDih : aDih.length = uPos := by rw [show aDih.length = (fd :: md).length + aS.length from List.length_append .., hld', hlS, Nat.add_comm]
      have hpos_dB : 0 < dB.length := by unfold dB restDihFromDx4Block; split_ifs <;> simp
      have hsPos_le_uPos : sPos ≤ uPos := Nat.le_add_right sPos dB.length
      have h108_uPos : 108 ≤ uPos := Nat.le_trans h108_sPos hsPos_le_uPos
      have huPos_pos : 0 < uPos := Nat.add_pos_right sPos hpos_dB
      have hgetFd : idxGetG aDih (uPos - 1) = some fd := by
        rw [show uPos - 1 = aS.length + md.length from by
          rw [hlS, show uPos = sPos + dB.length from rfl, ← hld', List.length_cons, ← Nat.add_assoc]
          exact Nat.add_sub_cancel _ 1]
        exact get_head_ox fd md aS
      have hnegG_eq : (qrToQ (OxI.QR.neg cfg.gQ) : ℝ) = -(qrToQ cfg.gQ : ℝ) := by
        unfold OxI.QR.neg; simp only [qrToQ_def]; simp [neg_div]
      obtain ⟨dm0, hdm0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => -(qrToQ cfg.gQ : ℝ))
      obtain ⟨dm1, hdm1⟩ := opaque_fn (fun x => gchi1R * dm0 x)
      obtain ⟨dm2, hdm2⟩ := opaque_fn (fun x => fsD x * fd x)
      obtain ⟨dm3, hdm3⟩ := opaque_fn (fun x => dm2 x * dm1 x)
      obtain ⟨dm4, hdm4⟩ := opaque_fn (fun x => al22 x + dm3 x)
      set mMul : List ((Fin 6 → ℝ) → ℝ) := [dm4, dm3, dm2, dm1, dm0]
      have hmul : FoldI evalOxFunI
          [mkc (OxI.QR.neg cfg.gQ), mk2 4 22 uPos, mk2 4 48 (uPos - 1),
           mk2 4 (uPos + 2) (uPos + 1), mk2 2 (r + 22) (uPos + 3)] aDih = some (mMul ++ aDih) := by
        have goD : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < uPos → idxGetG (m ++ aDih) idx = idxGetG aDih idx :=
          fun m idx hi => idxGetG_append m aDih idx (by rw [hlDih]; exact hi)
        have s0 : evalOxFunI aDih (mkc (OxI.QR.neg cfg.gQ)) = some dm0 := by simp only [evalOxFunI, evalOxFun, mkc, hnegG_eq, hdm0]
        have s1 : evalOxFunI ([dm0] ++ aDih) (mk2 4 22 uPos) = some dm1 := by
          simp only [evalOxFunI, evalOxFun, mk2]
          rw [goD _ 22 (Nat.lt_of_lt_of_le (by decide) h108_uPos),
              idxGetG_append _ aS 22 (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos),
              gS 22 (by decide), gC0 22 (by decide), hg1,
              show uPos = aDih.length + [].length from by rw [hlDih]; rfl, get_head_ox dm0 [] aDih, hdm1]
        have s2 : evalOxFunI ([dm1, dm0] ++ aDih) (mk2 4 48 (uPos - 1)) = some dm2 := by
          simp only [evalOxFunI, evalOxFun, mk2]
          rw [goD _ 48 (Nat.lt_of_lt_of_le (by decide) h108_uPos),
              idxGetG_append _ aS 48 (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos),
              gS 48 (by decide), gC0 48 (by decide), hsD0,
              goD _ (uPos - 1) (Nat.sub_lt huPos_pos Nat.zero_lt_one), hgetFd, hdm2]
        have s3 : evalOxFunI ([dm2, dm1, dm0] ++ aDih) (mk2 4 (uPos + 2) (uPos + 1)) = some dm3 := by
          simp only [evalOxFunI, evalOxFun, mk2]
          rw [show uPos + 2 = aDih.length + [dm1, dm0].length from by rw [hlDih]; rfl, get_head_ox dm2 _ aDih,
              show uPos + 1 = aDih.length + [dm0].length from by rw [hlDih]; rfl, get_in_m_ox [dm2] [dm0] aDih dm1, hdm3]
        have s4 : evalOxFunI ([dm3, dm2, dm1, dm0] ++ aDih) (mk2 2 (r + 22) (uPos + 3)) = some dm4 := by
          simp only [evalOxFunI, evalOxFun, mk2]
          rw [goD _ (r + 22) (Nat.lt_of_lt_of_le (hsPos ▸ Nat.add_lt_add_left (by decide) r) hsPos_le_uPos),
              idxGetG_append _ aS (r + 22) (by rw [hlS, hsPos]; exact Nat.add_lt_add_left (by decide) r), hgetAlg,
              show uPos + 3 = aDih.length + [dm2, dm1, dm0].length from by rw [hlDih]; rfl, get_head_ox dm3 _ aDih, hdm4]
        exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4 rfl))))
      refine ⟨dm4, mMul ++ (fd :: md), ?_, ?_, ?_, rfl,
        by simp only [List.length_append, List.length_cons, List.length_nil]; rw [← Nat.add_assoc]; exact Nat.add_lt_add_left (by decide) _, ?_⟩
      · simpa [aDih, List.append_assoc] using fold_append_chain hfd hmul
      · rw [List.length_append, hld', List.length_append]; simp only [mMul, List.length_cons, List.length_nil]; exact Nat.add_comm _ _
      · rw [show (mMul ++ (fd :: md)) ++ aS = mMul ++ aDih by simp [aDih, List.append_assoc]]
        rw [show sPos + dB.length + 4 = aDih.length + [dm3, dm2, dm1, dm0].length from by rw [hlDih]; rfl]
        exact get_head_ox dm4 _ aDih
      · intro tail x hposAx hdelFn hinv
        have hdel := hdelFn hnsT
        have hfdv := hfd_eq (tail ++ mMul) x (fun nd hnd hop f hf => by
          refine hinv nd (List.mem_append_left _ hnd) hop f ?_
          simpa [aDih, List.append_assoc] using hf)
        have hdih_eq : fd x = dihYPerm axis.val x := by
          rw [hfdv, hDxOpp_eq, (hsD_eq hnsT x).2]
          have hfin : ∀ {y1 y2 y3 y4 y5 y6 : ℝ}, 0 < y1 →
              deltaXY x = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
              dXPartY opp x = deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) →
              Real.pi / 2 + Real.arctan (-(dXPartY opp x) * (y1 * (Real.sqrt (deltaXY x) * 2))⁻¹) =
                dihY y1 y2 y3 y4 y5 y6 := by
            intro y1 y2 y3 y4 y5 y6 hy1 hdeq hd4eq
            rw [hd4eq, hdeq]; rw [hdeq] at hdel
            rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hdel]
            rw [show Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
                y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2) by
              rw [sqrt_4_mul_sq_mul hy1 (le_of_lt hdel)]; ring]
          fin_cases axis
          · exact hfin hposAx rfl
              (by change dXPartY 3 x = deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5); exact dXPartY_eq_dX4_3 x)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3); unfold deltaXY deltaX; ring)
              (by change dXPartY 4 x = deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3); exact (dXPartY_eq_dX4_4 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4); unfold deltaXY deltaX; ring)
              (by change dXPartY 5 x = deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4); exact (dXPartY_eq_dX4_5 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1); unfold deltaXY deltaX; ring)
              (by change dXPartY 0 x = deltaX4 (x 3 * x 3) (x 2 * x 2) (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1); exact (dXPartY_eq_dX4_0 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2); unfold deltaXY deltaX; ring)
              (by change dXPartY 1 x = deltaX4 (x 4 * x 4) (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) (x 3 * x 3) (x 2 * x 2); exact (dXPartY_eq_dX4_1 x).symm)
          · exact hfin hposAx
              (by change deltaXY x = deltaX (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1); unfold deltaXY deltaX; ring)
              (by change dXPartY 2 x = deltaX4 (x 5 * x 5) (x 0 * x 0) (x 4 * x 4) (x 2 * x 2) (x 3 * x 3) (x 1 * x 1); exact (dXPartY_eq_dX4_2 x).symm)
        simp only [hdm4, hdm3, hdm2, hdm1, hdm0, (hsD_eq hnsT x).1, hdih_eq]
  obtain ⟨fAD, mD, hfD, hlmD, hgetAD, hhdAD, hltAD, hfAD_eq⟩ := hdihFold
  set aT := mD ++ aS
  have hlT : aT.length = tPos := by rw [htPos, show aT.length = mD.length + aS.length from List.length_append .., hlmD, hlS, Nat.add_comm]
  -- Fold optional `bumpBlk`:
  have hbmpFold : ∃ (ff : (Fin 6 → ℝ) → ℝ) (fs : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI bmpN aT = some (ff :: fs) ∧
      (∃ mpre, ff :: fs = mpre ++ aT) ∧
      (∀ x, (needSqrt = true → 0 < deltaXY x) →
        ff x = fAD x + (if cfg.hasBump && (axis.val == 0 || axis.val == 3) then
          let coef : ℝ := if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ)
          Real.sqrt (deltaXY x) * ((x axis * (1 / 2) - 63 / 50) * coef) else 0)) := by
    rw [hbmp_eq]; unfold derivBmpBlk
    by_cases hbb : (cfg.hasBump && (axis.val == 0 || axis.val == 3)) = true
    · simp only [hbb, ↓reduceIte]
      have hnsT : needSqrt = true := by simp [needSqrt, hbb]
      have chalf : (qrToQ ⟨1, 1⟩ : ℝ) = 1 / 2 := by simp only [qrToQ_def]; norm_num
      have c63 : (qrToQ ⟨63, 49⟩ : ℝ) = 63 / 50 := by simp only [qrToQ_def]; norm_num
      have ccoef : (qrToQ (if axis.val == 0 then ⟨-125000, 106928⟩ else ⟨125000, 106928⟩) : ℝ) =
          if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ) := by
        split_ifs <;> (simp only [qrToQ_def]; norm_num)
      obtain ⟨bp0, hbp0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (1 : ℝ) / 2)
      obtain ⟨bp1, hbp1⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (63 : ℝ) / 50)
      obtain ⟨bp2, hbp2⟩ := opaque_fn (fun x => x axis * bp0 x)
      obtain ⟨bp3, hbp3⟩ := opaque_fn (fun x => bp2 x - bp1 x)
      obtain ⟨bp4, hbp4⟩ := opaque_fn (fun _ : Fin 6 → ℝ => if axis.val == 0 then -(125000 / 106929 : ℝ) else (125000 / 106929 : ℝ))
      obtain ⟨bp5, hbp5⟩ := opaque_fn (fun x => bp3 x * bp4 x)
      obtain ⟨bp6, hbp6⟩ := opaque_fn (fun x => fsD x * bp5 x)
      obtain ⟨bp7, hbp7⟩ := opaque_fn (fun x => fAD x + bp6 x)
      have h108_sPos' : 108 ≤ sPos := hsPos ▸ Nat.le_trans h108_r (Nat.le_add_right r 23)
      have hsPos_tPos : sPos ≤ tPos := htPos ▸ Nat.le_add_right sPos dihBlk.length
      have h108_tPos : 108 ≤ tPos := Nat.le_trans h108_sPos' hsPos_tPos
      have goT : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < tPos → idxGetG (m ++ aT) idx = idxGetG aT idx :=
        fun m idx hi => idxGetG_append m aT idx (by rw [hlT]; exact hi)
      have s0 : evalOxFunI aT (mkc ⟨1, 1⟩) = some bp0 := by simp only [evalOxFunI, evalOxFun, mkc, chalf, hbp0]
      have s1 : evalOxFunI ([bp0] ++ aT) (mkc ⟨63, 49⟩) = some bp1 := by simp only [evalOxFunI, evalOxFun, mkc, c63, hbp1]
      have s2 : evalOxFunI ([bp1, bp0] ++ aT) (mk2 4 axis.val tPos) = some bp2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [goT _ axis.val (Nat.lt_of_lt_of_le (Nat.lt_trans axis.isLt (by decide)) h108_tPos),
            idxGetG_append mD aS axis.val (by rw [hlS]; exact Nat.lt_of_lt_of_le (Nat.lt_trans axis.isLt (by decide)) h108_sPos'),
            gS _ (Nat.lt_trans axis.isLt (by decide)), gC0 _ (Nat.lt_trans axis.isLt (by decide)), hy0 axis,
            show tPos = aT.length + [].length from by rw [hlT]; rfl, get_in_m_ox [bp1] [] aT bp0, hbp2]
      have s3 : evalOxFunI ([bp2, bp1, bp0] ++ aT) (mk2 3 (tPos + 2) (tPos + 1)) = some bp3 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show tPos + 2 = aT.length + [bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp2 _ aT,
            show tPos + 1 = aT.length + [bp0].length from by rw [hlT]; rfl, get_in_m_ox [bp2] [bp0] aT bp1, hbp3]
      have s4 : evalOxFunI ([bp3, bp2, bp1, bp0] ++ aT) (mkc (if axis.val == 0 then ⟨-125000, 106928⟩ else ⟨125000, 106928⟩)) = some bp4 := by
        simp only [evalOxFunI, evalOxFun, mkc, ccoef, hbp4]
      have s5 : evalOxFunI ([bp4, bp3, bp2, bp1, bp0] ++ aT) (mk2 4 (tPos + 3) (tPos + 4)) = some bp5 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show tPos + 3 = aT.length + [bp2, bp1, bp0].length from by rw [hlT]; rfl, get_in_m_ox [bp4] _ aT bp3,
            show tPos + 4 = aT.length + [bp3, bp2, bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp4 _ aT, hbp5]
      have s6 : evalOxFunI ([bp5, bp4, bp3, bp2, bp1, bp0] ++ aT) (mk2 4 48 (tPos + 5)) = some bp6 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [goT _ 48 (Nat.lt_of_lt_of_le (by decide) h108_tPos),
            idxGetG_append mD aS 48 (by rw [hlS]; exact Nat.lt_of_lt_of_le (by decide) h108_sPos'),
            gS 48 (by decide), gC0 48 (by decide), hsD0,
            show tPos + 5 = aT.length + [bp4, bp3, bp2, bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp5 _ aT, hbp6]
      have s7 : evalOxFunI ([bp6, bp5, bp4, bp3, bp2, bp1, bp0] ++ aT) (mk2 2 idxAfterDih (tPos + 6)) = some bp7 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [goT _ idxAfterDih (htPos ▸ hltAD), hgetAD,
            show tPos + 6 = aT.length + [bp5, bp4, bp3, bp2, bp1, bp0].length from by rw [hlT]; rfl, get_head_ox bp6 _ aT, hbp7]
      refine ⟨bp7, [bp6, bp5, bp4, bp3, bp2, bp1, bp0] ++ aT,
        fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
          (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 rfl))))))),
        ⟨[bp7, bp6, bp5, bp4, bp3, bp2, bp1, bp0], rfl⟩,
        fun x _ => by simp [hbp7, hbp6, hbp5, hbp4, hbp3, hbp2, hbp1, hbp0, (hsD_eq hnsT x).1]⟩
    · rw [if_neg hbb]
      cases hT : aT with
      | nil => simp [aT, aS, mAlg] at hT
      | cons hd tl =>
        rw [hT] at hhdAD; simp only [List.head?_cons, Option.some.injEq] at hhdAD
        exact ⟨fAD, tl, by simp [FoldI, hhdAD], ⟨[], by simp [hhdAD]⟩, fun x _ => by rw [if_neg hbb]; ring⟩
  obtain ⟨ff, fs, hfbmp, ⟨mpre, hmpre⟩, hff_eq⟩ := hbmpFold
  have hchain : FoldI evalOxFunI
      (restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2 ++
       restDx4Block 9 8 10 6 11 7 27 14 15 50 ++
       restDx4Block 10 6 11 7 9 8 27 14 15 59 ++
       restDx4Block 11 6 10 8 9 7 27 14 15 68 ++
       restDx4Block 6 7 8 9 10 11 27 14 15 77 ++
       restDx4Block 7 8 6 10 11 9 27 14 15 86 ++
       restDx4Block 8 6 7 11 9 10 27 14 15 95 ++
       [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] ++
       blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++
       restUpsBlock (6 + axis.val) (6 + a1) (6 + a2) 16 q0 ++
       restUpsBlock (6 + axis.val) (6 + b1) (6 + b2) 16 q1 ++
       [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
        mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
        mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
        mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
        mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
        mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
        mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] ++
       dihBlk ++ bmpN) [] = some (ff :: fs) :=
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
                                (fold_append_chain
                                  (fold_append_chain
                                    (fold_append_chain hpre hfdx0) hfdx1) hfdx2) hfdx3) hfdx4) hfdx5)
                            hCst) hfOpp) hfA1) hfA2) hfB1) hfB2) hfUA) hfUB) halg) hfD) hfbmp
  refine ⟨ff, fs, hchain, ?_⟩
  intro x hpos hdelFn hinv
  have hsubD : ∀ nd ∈ dihBlk, nd ∈
      restPreludeNodes needSqrt s.1 s.2.1 s.2.2.1 s.2.2.2 ++
      restDx4Block 9 8 10 6 11 7 27 14 15 50 ++
      restDx4Block 10 6 11 7 9 8 27 14 15 59 ++
      restDx4Block 11 6 10 8 9 7 27 14 15 68 ++
      restDx4Block 6 7 8 9 10 11 27 14 15 77 ++
      restDx4Block 7 8 6 10 11 9 27 14 15 86 ++
      restDx4Block 8 6 7 11 9 10 27 14 15 95 ++
      [mkc cfg.gQ, mkc ⟨63, 24⟩, mkc cfg.cB, mkc (cfg.gQ.mul ⟨1, 11⟩)] ++
      blOpp ++ blA1 ++ blA2 ++ blB1 ++ blB2 ++
      restUpsBlock (6 + axis.val) (6 + a1) (6 + a2) 16 q0 ++
      restUpsBlock (6 + axis.val) (6 + b1) (6 + b2) 16 q1 ++
      [mk2 4 axis.val (58 + 9 * axis.val), mk2 4 r 107, mk2 4 dOpp opp, mk2 4 (r + 2) 14,
       mk2 2 (r + 1) (r + 3), mk2 4 dA1 a1, mk2 4 (r + 5) (58 + 9 * da1), mk2 4 dA2 a2,
       mk2 4 (r + 7) (58 + 9 * da2), mk2 2 (r + 6) (r + 8), mk2 5 (q0 + 5) 0,
       mk2 4 (r + 9) (r + 10), mk2 4 (r + 11) 14, mk2 3 (r + 4) (r + 12), mk2 4 dB1 b1,
       mk2 4 (r + 14) (58 + 9 * db1), mk2 4 dB2 b2, mk2 4 (r + 16) (58 + 9 * db2),
       mk2 2 (r + 15) (r + 17), mk2 5 (q1 + 5) 0, mk2 4 (r + 18) (r + 19),
       mk2 4 (r + 20) 14, mk2 3 (r + 13) (r + 21)] ++
      dihBlk ++ bmpN := fun nd hnd =>
    List.mem_append_left _ (List.mem_append_right _ hnd)
  have hADv := hfAD_eq mpre x (hpos axis) hdelFn (fun nd hnd hop f hf => by
    rw [← hmpre] at hf; exact hinv nd (hsubD nd hnd) hop f hf)
  simp only [hff_eq x hdelFn, hADv, hal22, hal21, hal20, hal19, hal18, hal17, hal16, hal15, hal14, hal13,
      hal12, hal11, hal10, hal9, hal8, hal7, hal6, hal5, hal4, hal3, hal2, hal1, hal0,
      hfOpp_eq, hfA1_eq, hfA2_eq, hfB1_eq, hfB2_eq, hfUA_eq, hfUB_eq,
      hDxAx_eq, hDxDa1_eq, hDxDa2_eq, hDxDb1_eq, hDxDb2_eq]
  unfold restDerivTarget; dsimp only [tab, opp, a1, a2, da1, da2, b1, b2, db1, db2]

/-- Full fold soundness of `mkRestDerivNodes axis cfg dihShift sqrts` for ALL 6 axes `0..5`! -/
theorem fold_mkRestDerivNodes (axis : Fin 6) (cfg : RestFormulaCfg) (dihShift : Nat) (sqrts : List OxI.QR) :
    ∃ ff fs,
      FoldI evalOxFunI (mkRestDerivNodes axis cfg dihShift sqrts) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) →
        ((cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))) = true → 0 < deltaXY x) →
        InvPosCond (mkRestDerivNodes axis cfg dihShift sqrts) (ff :: fs) x →
        ff x = restDerivTarget axis cfg x) := by
  change (fun nodes => ∃ ff fs, FoldI evalOxFunI nodes [] = some (ff :: fs) ∧
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, 0 < x i) →
      ((cfg.lmMask axis || (cfg.hasBump && (axis.val == 0 || axis.val == 3))) = true → 0 < deltaXY x) →
      InvPosCond nodes (ff :: fs) x → ff x = restDerivTarget axis cfg x)
    (mkRestDerivNodes axis cfg dihShift sqrts)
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
  have hh := fold_mkRestDerivNodes_core axis cfg dihShift (s0, s1, s2, s3)
    (diffCBlock cfg axis (finOf opp) 104 105 106 p0).1 (diffCBlock cfg axis (finOf opp) 104 105 106 p0).2 p1 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf a1) 104 105 106 p1).1 (diffCBlock cfg axis (finOf a1) 104 105 106 p1).2 p2 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf a2) 104 105 106 p2).1 (diffCBlock cfg axis (finOf a2) 104 105 106 p2).2 p3 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf b1) 104 105 106 p3).1 (diffCBlock cfg axis (finOf b1) 104 105 106 p3).2 p4 (by rw [htab]; rfl) rfl
    (diffCBlock cfg axis (finOf b2) 104 105 106 p4).1 (diffCBlock cfg axis (finOf b2) 104 105 106 p4).2 q0 (by rw [htab]; rfl) rfl
    q1 r sPos rfl rfl rfl
    (derivDihPair axis cfg dihShift opp r sPos).1 (derivDihPair axis cfg dihShift opp r sPos).2
    (sPos + (derivDihPair axis cfg dihShift opp r sPos).1.length) (by rw [htab]) rfl
    (derivBmpBlk axis cfg (derivDihPair axis cfg dihShift opp r sPos).2
      (sPos + (derivDihPair axis cfg dihShift opp r sPos).1.length)) rfl
  simp only [htab] at hh
  exact hh

end Kepler.Nli.Engines.RestCompact
