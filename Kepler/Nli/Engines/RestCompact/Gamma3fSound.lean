/-
Kepler.Nli.Engines.RestCompact.Gamma3fSound — Mathlib-side Soundness & Bridge for
`RestCompact.Gamma3fCore` (`mkGamma3fNodes`).

Proves:
1. `mkGamma3fNodes_vocab`: every node in `mkGamma3fNodes` has `op ≤ 7 ∨ op = 11`.
2. `fold_mkGamma3fNodes`: exact real-function evaluation of `mkGamma3fNodes` under
   `FoldI evalOxFunI`, discharging all 6 Möbius shifts unconditionally from `InvPosCond`!
3. `gamma3fExpr_eq_gamma3fTarget`: exact algebraic identity between the `gamma3f` formula
   (definitionally equal to `PackingAuto20.gamma3f y0 y1 y5 (Real.sqrt 2) lmfun`) minus
   `cSubDih * dihY y0 y1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 + cC` and
   `gamma3fTarget`.
4. `gamma3f_delta3_pos_of_eta2_le`: `eta_y(y0, y1, y5)^2 ≤ 1.34^2` on `[2, 2.8284]^3`
   implies `0 < deltaX 2 2 2 (y0^2) (y1^2) (y5^2)`!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Engines.RestCompact.CoreSound

@[expose] public section

namespace Kepler.Nli.Engines.RestCompact

open Kepler.Text
open OxI (idxGetG nthOptG)
open Kepler.Nli.Engines.OxCompact (qrToQ qrToQ_def FoldI evalOxFun evalOxFunI gchi0R gchi1R
  fold_append idxGetG_append idxGetG_cons_old idxGetG_cons_top fold_cons_eq
  fold_append_chain mk2 mkc mks mk7)
open Kepler.Nli.Engines.LpCompact (opaque_fn)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 4000000

/-! ## 1. Real-valued `gamma3f` Target & Exact Identity -/

/-- Exact real target of `mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts`. -/
noncomputable def gamma3fTarget (lmY1 : Bool) (cSubDih cC : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let r := Real.sqrt 2
  let sD3 := Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5))
  let d0 := dihY r r r (x 0) (x 1) (x 5)
  let d1 := dihY r r r (x 1) (x 5) (x 0)
  let d2 := dihY r r r (x 5) (x 0) (x 1)
  let d3 := dihY (x 0) r (x 1) r (x 5) r
  let d4 := dihY (x 1) r (x 5) r (x 0) r
  let d5 := dihY (x 5) r (x 1) r (x 0) r
  let w3 := (if lmY1 then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) - cSubDih
  let w4 := -(gchi0R + x 1 * gchi1R)
  let w5 := -(gchi0R + x 5 * gchi1R)
  sD3 * (1 / 12) + (8 * mm1) * (3 / 4) +
    (d0 + d1 + d2) * ((4 * mm1 / Real.pi) * (-1 / 2)) +
    d3 * w3 + d4 * w4 + d5 * w5 + cC

/-- Inline formula definitionally equal to `PackingAuto20.gamma3f y0 y1 y5 (Real.sqrt 2) f`. -/
noncomputable def gamma3fExpr (y0 y1 y5 : ℝ) (f : ℝ → ℝ) : ℝ :=
  let r := Real.sqrt 2
  volY r r r y0 y1 y5 -
    ((2 * mm1 / Real.pi) *
        (solY y0 y1 r r r y5 + solY y1 y5 r r r y0 + solY y5 y0 r r r y1) -
      (8 * mm2 / Real.pi) *
        (f (y0 / 2) * dihY y0 y1 r r r y5 +
          f (y1 / 2) * dihY y1 y5 r r r y0 +
          f (y5 / 2) * dihY y5 y0 r r r y1))

private theorem dihY_eq_of_dX {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ}
    (h1 : a1 * a1 = b1 * b1)
    (hd : deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
          deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6))
    (hd4 : deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
           deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6)) :
    dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := by
  unfold dihY dihXf
  rw [hd, hd4, h1]

private theorem lmfun_eq_lin_of_le {y : ℝ} (hy : y ≤ 2 * h0) :
    lmfun (y / 2) = (63 / 13 : ℝ) - (25 / 13 : ℝ) * y := by
  unfold lmfun
  rw [if_pos (by linarith)]
  unfold h0; norm_num; ring

private theorem lmfun_eq_zero_of_ge {y : ℝ} (hy : 2 * h0 ≤ y) :
    lmfun (y / 2) = 0 := by
  unfold lmfun
  by_cases hlt : y / 2 ≤ h0
  · rw [if_pos hlt]; have heq : y / 2 = h0 := by linarith
    rw [heq]; ring
  · rw [if_neg hlt]

/-- Exact identity bridging `gamma3fExpr - cSubDih * dihY + cC` to `gamma3fTarget`. -/
theorem gamma3fExpr_eq_gamma3fTarget (lmY1 : Bool) (cSubDih cC : ℝ) (x : Fin 6 → ℝ)
    (hy0 : if lmY1 then x 0 ≤ 2 * h0 else 2 * h0 ≤ x 0)
    (h1 : x 1 ≤ 2 * h0) (h5 : x 5 ≤ 2 * h0) :
    gamma3fExpr (x 0) (x 1) (x 5) lmfun -
      cSubDih * dihY (x 0) (x 1) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 5) + cC =
      gamma3fTarget lmY1 cSubDih cC x := by
  set r := Real.sqrt 2
  have hr2 : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hvol : volY r r r (x 0) (x 1) (x 5) =
      Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) * (1 / 12) := by
    unfold volY volXf; rw [hr2]; ring
  -- All 9 dihedrals appearing in `solY` and `vol3f` reduce to the 6 canonical `d0..d5`:
  have hd3a : dihY (x 0) (x 1) r r r (x 5) = dihY (x 0) r (x 1) r (x 5) r :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hd3b : dihY (x 0) r (x 5) r (x 1) r = dihY (x 0) r (x 1) r (x 5) r :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hd4a : dihY (x 1) (x 5) r r r (x 0) = dihY (x 1) r (x 5) r (x 0) r :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hd4b : dihY (x 1) r (x 0) r (x 5) r = dihY (x 1) r (x 5) r (x 0) r :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hd5a : dihY (x 5) (x 0) r r r (x 1) = dihY (x 5) r (x 1) r (x 0) r :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hd5b : dihY (x 5) r (x 1) r (x 0) r = dihY (x 5) r (x 1) r (x 0) r := rfl
  have hd0' : dihY r (x 1) (x 5) (x 0) r r = dihY r r r (x 0) (x 1) (x 5) :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hd1' : dihY r (x 5) (x 0) (x 1) r r = dihY r r r (x 1) (x 5) (x 0) :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hd2' : dihY r (x 0) (x 1) (x 5) r r = dihY r r r (x 5) (x 0) (x 1) :=
    dihY_eq_of_dX rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hw1 := lmfun_eq_lin_of_le h1
  have hw5 := lmfun_eq_lin_of_le h5
  unfold gamma3fExpr gamma3fTarget solY
  dsimp only
  rw [hvol, hd3a, hd3b, hd4a, hd4b, hd5a, hd0', hd1', hd2']
  cases lmY1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hy0 ⊢
    rw [lmfun_eq_zero_of_ge hy0, hw1, hw5]
    unfold gchi0R gchi1R; field_simp [hpi_ne]; ring
  · simp only [↓reduceIte] at hy0 ⊢
    rw [lmfun_eq_lin_of_le hy0, hw1, hw5]
    unfold gchi0R gchi1R; field_simp [hpi_ne]; ring

/-- On `[2, 2.8284]^3`, `etaY y0 y1 y5 ≤ 1.34` (i.e. `eta2X ≤ 1.34^2`) implies
`0 < deltaX 2 2 2 (y0^2) (y1^2) (y5^2)`! -/
theorem gamma3f_delta3_pos_of_eta2_le {y0 y1 y5 : ℝ}
    (h0l : (2 : ℝ) ≤ y0) (h0h : y0 ≤ 28284 / 10000)
    (h1l : (2 : ℝ) ≤ y1) (h1h : y1 ≤ 28284 / 10000)
    (h5l : (2 : ℝ) ≤ y5) (h5h : y5 ≤ 28284 / 10000)
    (heta : (y0 * y0) * (y1 * y1) * (y5 * y5) ≤ (134 / 100 : ℝ) ^ 2 * upsX (y0 * y0) (y1 * y1) (y5 * y5)) :
    0 < deltaX 2 2 2 (y0 * y0) (y1 * y1) (y5 * y5) := by
  have hid : deltaX 2 2 2 (y0 * y0) (y1 * y1) (y5 * y5) =
      2 * upsX (y0 * y0) (y1 * y1) (y5 * y5) - (y0 * y0) * (y1 * y1) * (y5 * y5) := by
    unfold deltaX upsX; ring
  have hups : 0 < upsX (y0 * y0) (y1 * y1) (y5 * y5) := by
    have hheron : upsX (y0 * y0) (y1 * y1) (y5 * y5) =
        ((y0 + y1 + y5) * (y0 + y1 - y5)) * ((y0 + y5 - y1) * (y1 + y5 - y0)) := by
      unfold upsX; ring
    rw [hheron]
    have s1 : 0 < y0 + y1 + y5 := by linarith
    have s2 : 0 < y0 + y1 - y5 := by linarith
    have s3 : 0 < y0 + y5 - y1 := by linarith
    have s4 : 0 < y1 + y5 - y0 := by linarith
    positivity
  rw [hid]; nlinarith

/-! ## 2. Vocabulary Check for `mkGamma3fNodes` -/

theorem restDx4Block_vocab (x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx base : Nat) :
    ∀ nd ∈ restDx4Block x1 x2 x3 x4 x5 x6 sIdx c2Idx c3Idx base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold restDx4Block at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hnd
  rcases hnd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2])

theorem restDihFromDx4Block_vocab (yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm base : Nat) :
    ∀ nd ∈ restDihFromDx4Block yEdge dx4Idx twoSD c0 c1 pPi2 pPi4 sm base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd hnd
  unfold restDihFromDx4Block at hnd
  split_ifs at hnd
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp [mk2]
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [mk2]
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hnd
    rcases hnd with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp [mk2]

theorem vocab_app {l1 l2 : List (OxI.NNode 6)}
    (h1 : ∀ nd ∈ l1, nd.op ≤ 7 ∨ nd.op = 11) (h2 : ∀ nd ∈ l2, nd.op ≤ 7 ∨ nd.op = 11) :
    ∀ nd ∈ l1 ++ l2, nd.op ≤ 7 ∨ nd.op = 11 :=
  fun nd h => (List.mem_append.mp h).elim (h1 nd) (h2 nd)

theorem mkGamma3fNodes_vocab (lmY1 : Bool) (cSubDih cC : OxI.QR) (sig3 : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  unfold mkGamma3fNodes
  refine vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app (vocab_app ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> (left; simp [mk2, mkc, mks, mk7])
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · exact vocab_app (restDx4Block_vocab _ _ _ _ _ _ _ _ _ _) (restDihFromDx4Block_vocab _ _ _ _ _ _ _ _ _)
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2, mkc])
  · intro nd h; cases lmY1 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at h
    · subst h; left; simp [mk2]
    · rcases h with rfl | rfl | rfl <;> (left; simp [mk2])
  · intro nd h; cases hc : (cSubDih.n == 0) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc])
    · cases h
  · intro nd h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (left; simp [mk2])
  · intro nd h; cases hc : (cC.n == 0) <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> (left; simp [mk2, mkc])
    · cases h

/-! ## 3. Fold Soundness of `mkGamma3fNodes` -/

private theorem dihY_of_arctan {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : 0 < y1) (hdel : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) :
    Real.pi / 2 + Real.arctan (-(deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) *
      (y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2))⁻¹) =
      dihY y1 y2 y3 y4 y5 y6 := by
  rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1 hdel]
  have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) =
      y1 * (Real.sqrt (deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6)) * 2) := by
    rw [sqrt_4_mul_sq_mul hy1 (le_of_lt hdel)]; ring
  rw [hsq]

private theorem fold_g3_oneDih (acc : List ((Fin 6 → ℝ) → ℝ))
    {x1 x2 x3 x4 x5 x6 y1Idx sm : Nat}
    {f1 f2 f3 f4 f5 f6 fy1 fS f2SD : (Fin 6 → ℝ) → ℝ}
    (h1 : idxGetG acc x1 = some f1) (h2 : idxGetG acc x2 = some f2)
    (h3 : idxGetG acc x3 = some f3) (h4 : idxGetG acc x4 = some f4)
    (h5 : idxGetG acc x5 = some f5) (h6 : idxGetG acc x6 = some f6)
    (hy1 : idxGetG acc y1Idx = some fy1)
    (hS : idxGetG acc 22 = some fS)
    (hc0 : idxGetG acc 3 = some (fun _ => (0 : ℝ)))
    (hc1 : idxGetG acc 4 = some (fun _ => (1 : ℝ)))
    (hc2 : idxGetG acc 5 = some (fun _ => (2 : ℝ)))
    (hc3 : idxGetG acc 6 = some (fun _ => (3 : ℝ)))
    (hPi2 : idxGetG acc 8 = some (fun _ => Real.pi / 2))
    (hPi4 : idxGetG acc 9 = some (fun _ => Real.pi / 4))
    (h2SD : idxGetG acc 42 = some f2SD)
    (hlen : 43 ≤ acc.length)
    (hl1 : x1 < acc.length) (hl2 : x2 < acc.length) (hl3 : x3 < acc.length)
    (hl4 : x4 < acc.length) (hl5 : x5 < acc.length) (hl6 : x6 < acc.length)
    (hly1 : y1Idx < acc.length) :
    ∃ (fd : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      let dxB := restDx4Block x1 x2 x3 x4 x5 x6 22 5 6 acc.length
      let dB := restDihFromDx4Block y1Idx (acc.length + 8) 42 3 4 8 9 sm (acc.length + 9)
      FoldI evalOxFunI (dxB ++ dB) acc = some (fd :: more ++ acc) ∧
      (fd :: more).length = (dxB ++ dB).length ∧
      (∀ (tail : List ((Fin 6 → ℝ) → ℝ)) (x : Fin 6 → ℝ),
        fS x = f1 x + f2 x + f3 x + f4 x + f5 x + f6 x →
        (∀ nd ∈ dxB ++ dB, nd.op = 5 →
          ∀ f, idxGetG (tail ++ (fd :: more ++ acc)) nd.a = some f → 0 < f x) →
        fd x = Real.pi / 2 + Real.arctan (-(deltaX4 (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x)) *
          (fy1 x * f2SD x)⁻¹)) := by
  obtain ⟨fdx, mdx, hfdx, hldx, hfdx_eq⟩ := fold_restDx4Block acc
    h1 h2 h3 h4 h5 h6 hS hc2 hc3 hl1 hl2 hl3 hl4 hl5 hl6 (by omega) (by omega) (by omega)
  set acc1 := (fdx :: mdx) ++ acc
  have hlen1 : acc1.length = acc.length + 9 := by simp only [acc1, List.length_append, hldx]; omega
  have go : ∀ idx, idx < acc.length → idxGetG acc1 idx = idxGetG acc idx := fun idx hi =>
    idxGetG_append (fdx :: mdx) acc idx hi
  have hgetDx : idxGetG acc1 (acc.length + 8) = some fdx := by
    rw [show acc.length + 8 = acc.length + mdx.length from by simp only [List.length_cons] at hldx; omega]
    exact get_head_ox fdx mdx acc
  obtain ⟨fd, md, hfd, hld, hfd_eq⟩ := fold_restDihFromDx4Block acc1
    (yEdge := y1Idx) (dx4Idx := acc.length + 8) (twoSD := 42)
    (c0 := 3) (c1 := 4) (pPi2 := 8) (pPi4 := 9) (sm := sm)
    (by rw [go _ hly1, hy1]) hgetDx (by rw [go 42 (by omega), h2SD])
    (by rw [go 3 (by omega), hc0]) (by rw [go 4 (by omega), hc1])
    (by rw [go 8 (by omega), hPi2]) (by rw [go 9 (by omega), hPi4])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlen1] at hfd hld hfd_eq
  refine ⟨fd, md ++ (fdx :: mdx), ?_, ?_, ?_⟩
  · have hc := fold_append_chain hfdx hfd
    simpa [acc1, List.cons_append, List.append_assoc] using hc
  · simp only [List.length_cons, List.length_append] at hldx hld ⊢
    have hlen_dx : (restDx4Block x1 x2 x3 x4 x5 x6 22 5 6 acc.length).length = 9 := rfl
    omega
  · intro tail x hSx hinv
    have hinv' : ∀ nd ∈ restDihFromDx4Block y1Idx (acc.length + 8) 42 3 4 8 9 sm (acc.length + 9),
        nd.op = 5 → ∀ f, idxGetG (tail ++ (fd :: md ++ acc1)) nd.a = some f → 0 < f x := by
      intro nd hnd hop f hf
      refine hinv nd (List.mem_append_right _ hnd) hop f ?_
      simpa [acc1, List.cons_append, List.append_assoc] using hf
    rw [hfd_eq tail x hinv', hfdx_eq x hSx]

/-- Full fold soundness of `mkGamma3fNodes`: unconditionally matches `gamma3fTarget` on any
point where `x 0, x 1, x 5 > 0`, `0 < deltaX 2 2 2 (x 0^2) (x 1^2) (x 5^2)`, and `InvPosCond` holds! -/
theorem fold_mkGamma3fNodes (lmY1 : Bool) (cSubDih cC : OxI.QR) (sig3 : Nat) (sqrts : List OxI.QR) :
    ∃ ff fs,
      FoldI evalOxFunI (mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ, 0 < x 0 → 0 < x 1 → 0 < x 5 →
        0 < deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) →
        InvPosCond (mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts) (ff :: fs) x →
        ff x = gamma3fTarget lmY1 (qrToQ cSubDih : ℝ) (qrToQ cC : ℝ) x) := by
  set s := unpackSqrt4 sqrts
  let fy0 : (Fin 6 → ℝ) → ℝ := fun x => x 0
  let fy1 : (Fin 6 → ℝ) → ℝ := fun x => x 1
  let fy5 : (Fin 6 → ℝ) → ℝ := fun x => x 5
  let fxa : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0
  let fxb : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  let fxc : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5
  let fyr : (Fin 6 → ℝ) → ℝ := fun _ => Real.sqrt 2
  obtain ⟨n18, h18⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (2 : ℝ) + 2)
  obtain ⟨n19, h19⟩ := opaque_fn (fun x => n18 x + 2)
  obtain ⟨n20, h20⟩ := opaque_fn (fun x => fxa x + fxb x)
  obtain ⟨n21, h21⟩ := opaque_fn (fun x => n20 x + fxc x)
  obtain ⟨n22, h22⟩ := opaque_fn (fun x => n19 x + n21 x)
  obtain ⟨n23, h23⟩ := opaque_fn (fun x => n18 x - fxa x)
  obtain ⟨n24, h24⟩ := opaque_fn (fun x => n18 x - fxb x)
  obtain ⟨n25, h25⟩ := opaque_fn (fun x => n18 x - fxc x)
  obtain ⟨n26, h26⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (2 : ℝ) * 4)
  obtain ⟨n27, h27⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (2 : ℝ) * 2)
  obtain ⟨n28, h28⟩ := opaque_fn (fun x => n26 x * n27 x)
  obtain ⟨n29, h29⟩ := opaque_fn (fun x => n23 x * n23 x)
  obtain ⟨n30, h30⟩ := opaque_fn (fun x => (2 : ℝ) * n29 x)
  obtain ⟨n31, h31⟩ := opaque_fn (fun x => n28 x - n30 x)
  obtain ⟨n32, h32⟩ := opaque_fn (fun x => n24 x * n24 x)
  obtain ⟨n33, h33⟩ := opaque_fn (fun x => (2 : ℝ) * n32 x)
  obtain ⟨n34, h34⟩ := opaque_fn (fun x => n31 x - n33 x)
  obtain ⟨n35, h35⟩ := opaque_fn (fun x => n25 x * n25 x)
  obtain ⟨n36, h36⟩ := opaque_fn (fun x => (2 : ℝ) * n35 x)
  obtain ⟨n37, h37⟩ := opaque_fn (fun x => n34 x - n36 x)
  obtain ⟨n38, h38⟩ := opaque_fn (fun x => n23 x * n24 x)
  obtain ⟨n39, h39⟩ := opaque_fn (fun x => n38 x * n25 x)
  obtain ⟨n40, h40⟩ := opaque_fn (fun x => n37 x + n39 x)
  obtain ⟨n41, h41⟩ := opaque_fn (fun x => Real.sqrt (n40 x))
  obtain ⟨n42, h42⟩ := opaque_fn (fun x => n41 x * (2 : ℝ))
  set base0 : List ((Fin 6 → ℝ) → ℝ) :=
    [fyr, fxc, fxb, fxa,
     fun _ => gchi1R, fun _ => gchi0R, fun _ => 4 * mm1 / Real.pi, fun _ => 8 * mm1,
     fun _ => Real.pi / 4, fun _ => Real.pi / 2,
     fun _ => (4 : ℝ), fun _ => (3 : ℝ), fun _ => (2 : ℝ), fun _ => (1 : ℝ), fun _ => (0 : ℝ),
     fy5, fy1, fy0]
  set acc0 : List ((Fin 6 → ℝ) → ℝ) :=
    [n42, n41, n40, n39, n38, n37, n36, n35, n34, n33, n32, n31, n30, n29, n28, n27, n26,
     n25, n24, n23, n22, n21, n20, n19, n18] ++ base0
  have hpre : FoldI evalOxFunI
      [mk2 1 0 0, mk2 1 1 0, mk2 1 5 0,
       mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
       mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5,
       mk2 4 0 0, mk2 4 1 1, mk2 4 2 2,
       mks 5 sqrt2LoQR sqrt2HiQR sqrt2LoQR sqrt2HiQR,
       mk2 2 5 5, mk2 2 18 5, mk2 2 14 15, mk2 2 20 16, mk2 2 19 21,
       mk2 3 18 14, mk2 3 18 15, mk2 3 18 16,
       mk2 4 5 7, mk2 4 5 5, mk2 4 26 27,
       mk2 4 23 23, mk2 4 5 29, mk2 3 28 30,
       mk2 4 24 24, mk2 4 5 32, mk2 3 31 33,
       mk2 4 25 25, mk2 4 5 35, mk2 3 34 36,
       mk2 4 23 24, mk2 4 38 25, mk2 2 37 39,
       mks 40 s.1 s.2.1 s.2.2.1 s.2.2.2, mk2 4 41 5] [] = some acc0 := by
    have c0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by simp only [qrToQ_def]; norm_num
    have c1 : (qrToQ ⟨1, 0⟩ : ℝ) = 1 := by simp only [qrToQ_def]; norm_num
    have c2 : (qrToQ ⟨2, 0⟩ : ℝ) = 2 := by simp only [qrToQ_def]; norm_num
    have c3 : (qrToQ ⟨3, 0⟩ : ℝ) = 3 := by simp only [qrToQ_def]; norm_num
    have c4 : (qrToQ ⟨4, 0⟩ : ℝ) = 4 := by simp only [qrToQ_def]; norm_num
    have hb0 : FoldI evalOxFunI
        [mk2 1 0 0, mk2 1 1 0, mk2 1 5 0,
         mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
         mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5,
         mk2 4 0 0, mk2 4 1 1, mk2 4 2 2,
         mks 5 sqrt2LoQR sqrt2HiQR sqrt2LoQR sqrt2HiQR] [] = some base0 := by
      simp only [FoldI, evalOxFunI, evalOxFun, mk2, mkc, mks, mk7, idxGetG, nthOptG,
        List.length_cons, List.length_nil, c0, c1, c2, c3, c4, fy0, fy1, fy5, fxa, fxb, fxc, fyr, base0]
      rfl
    have hstep : FoldI evalOxFunI
        [mk2 2 5 5, mk2 2 18 5, mk2 2 14 15, mk2 2 20 16, mk2 2 19 21,
         mk2 3 18 14, mk2 3 18 15, mk2 3 18 16,
         mk2 4 5 7, mk2 4 5 5, mk2 4 26 27,
         mk2 4 23 23, mk2 4 5 29, mk2 3 28 30,
         mk2 4 24 24, mk2 4 5 32, mk2 3 31 33,
         mk2 4 25 25, mk2 4 5 35, mk2 3 34 36,
         mk2 4 23 24, mk2 4 38 25, mk2 2 37 39,
         mks 40 s.1 s.2.1 s.2.2.1 s.2.2.2, mk2 4 41 5] base0 = some acc0 := by
      have step1 := fun {nd : OxI.NNode 6} {a : List ((Fin 6 → ℝ) → ℝ)} {v : (Fin 6 → ℝ) → ℝ} {ns : List (OxI.NNode 6)} {out}
        (hs : evalOxFunI a nd = some v) (hr : FoldI evalOxFunI ns (v :: a) = some out) => fold_cons_eq hs hr
      refine step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h18.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h19.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h20.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h21.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h22.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h23.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h24.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h25.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h26.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h27.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h28.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h29.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h30.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h31.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h32.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h33.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h34.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h35.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h36.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h37.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h38.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h39.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h40.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mks, idxGetG, nthOptG, base0]; exact congrArg some h41.symm)
        (step1 (by dsimp [evalOxFunI, evalOxFun, mk2, idxGetG, nthOptG, base0]; exact congrArg some h42.symm)
          rfl))))))))))))))))))))))))
    exact fold_append_chain hb0 hstep
  have hlen0 : acc0.length = 43 := rfl
  have hS3 : ∀ x, n22 x = (2 : ℝ) + 2 + 2 + fxa x + fxb x + fxc x := by
    intro x; simp only [h22, h21, h20, h19, h18]; ring
  have hD3 : ∀ x, n40 x = deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
    intro x
    simp only [h40, h39, h38, h37, h36, h35, h34, h33, h32, h31, h30, h29, h28, h27, h26,
      h25, h24, h23, h18, fxa, fxb, fxc]
    unfold deltaX; ring
  have h2SD : ∀ x, n42 x = Real.sqrt (deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)) * 2 := by
    intro x; simp only [h42, h41, hD3]
  -- Fold all 6 dihedral blocks sequentially:
  -- Block 0: (5,5,5,14,15,16), y=17
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_g3_oneDih acc0
    (x1 := 5) (x2 := 5) (x3 := 5) (x4 := 14) (x5 := 15) (x6 := 16) (y1Idx := 17) (sm := (sig3 / 4 ^ 0) % 4)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hlen0] at hfd0 hld0 hfd0_eq
  set acc1 := (fd0 :: md0) ++ acc0
  have g1 : ∀ idx < 43, idxGetG acc1 idx = idxGetG acc0 idx := fun idx hi => idxGetG_append _ acc0 idx hi
  have hl1 : acc1.length = 43 + (restDx4Block 5 5 5 14 15 16 22 5 6 43 ++ restDihFromDx4Block 17 51 42 3 4 8 9 ((sig3 / 4 ^ 0) % 4) 52).length := by
    rw [show acc1.length = (fd0 :: md0).length + acc0.length from List.length_append .., hld0, hlen0, Nat.add_comm]
  -- Block 1: (5,5,5,15,16,14), y=17
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_g3_oneDih acc1
    (x1 := 5) (x2 := 5) (x3 := 5) (x4 := 15) (x5 := 16) (x6 := 14) (y1Idx := 17) (sm := (sig3 / 4 ^ 1) % 4)
    (by rw [g1 5 (by decide)]; rfl) (by rw [g1 5 (by decide)]; rfl) (by rw [g1 5 (by decide)]; rfl)
    (by rw [g1 15 (by decide)]; rfl) (by rw [g1 16 (by decide)]; rfl) (by rw [g1 14 (by decide)]; rfl)
    (by rw [g1 17 (by decide)]; rfl) (by rw [g1 22 (by decide)]; rfl)
    (by rw [g1 3 (by decide)]; rfl) (by rw [g1 4 (by decide)]; rfl)
    (by rw [g1 5 (by decide)]; rfl) (by rw [g1 6 (by decide)]; rfl)
    (by rw [g1 8 (by decide)]; rfl) (by rw [g1 9 (by decide)]; rfl)
    (by rw [g1 42 (by decide)]; rfl) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hl1] at hfd1 hld1 hfd1_eq
  set b1 := 43 + (restDx4Block 5 5 5 14 15 16 22 5 6 43 ++ restDihFromDx4Block 17 51 42 3 4 8 9 ((sig3 / 4 ^ 0) % 4) 52).length
  set acc2 := (fd1 :: md1) ++ acc1
  have g2 : ∀ idx < 43, idxGetG acc2 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc1 idx (by omega), g1 idx hi]
  have hl2 : acc2.length = b1 + (restDx4Block 5 5 5 15 16 14 22 5 6 b1 ++ restDihFromDx4Block 17 (b1 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 1) % 4) (b1 + 9)).length := by
    simp only [acc2, List.length_append, hld1, hl1, b1]; omega
  -- Block 2: (5,5,5,16,14,15), y=17
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_g3_oneDih acc2
    (x1 := 5) (x2 := 5) (x3 := 5) (x4 := 16) (x5 := 14) (x6 := 15) (y1Idx := 17) (sm := (sig3 / 4 ^ 2) % 4)
    (by rw [g2 5 (by decide)]; rfl) (by rw [g2 5 (by decide)]; rfl) (by rw [g2 5 (by decide)]; rfl)
    (by rw [g2 16 (by decide)]; rfl) (by rw [g2 14 (by decide)]; rfl) (by rw [g2 15 (by decide)]; rfl)
    (by rw [g2 17 (by decide)]; rfl) (by rw [g2 22 (by decide)]; rfl)
    (by rw [g2 3 (by decide)]; rfl) (by rw [g2 4 (by decide)]; rfl)
    (by rw [g2 5 (by decide)]; rfl) (by rw [g2 6 (by decide)]; rfl)
    (by rw [g2 8 (by decide)]; rfl) (by rw [g2 9 (by decide)]; rfl)
    (by rw [g2 42 (by decide)]; rfl) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hl2] at hfd2 hld2 hfd2_eq
  set b2 := b1 + (restDx4Block 5 5 5 15 16 14 22 5 6 b1 ++ restDihFromDx4Block 17 (b1 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 1) % 4) (b1 + 9)).length
  set acc3 := (fd2 :: md2) ++ acc2
  have g3 : ∀ idx < 43, idxGetG acc3 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc2 idx (by omega), g2 idx hi]
  have hl3 : acc3.length = b2 + (restDx4Block 5 5 5 16 14 15 22 5 6 b2 ++ restDihFromDx4Block 17 (b2 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 2) % 4) (b2 + 9)).length := by
    simp only [acc3, List.length_append, hld2, hl2, b2]; omega
  -- Block 3: (14,5,15,5,16,5), y=0
  obtain ⟨fd3, md3, hfd3, hld3, hfd3_eq⟩ := fold_g3_oneDih acc3
    (x1 := 14) (x2 := 5) (x3 := 15) (x4 := 5) (x5 := 16) (x6 := 5) (y1Idx := 0) (sm := (sig3 / 4 ^ 3) % 4)
    (by rw [g3 14 (by decide)]; rfl) (by rw [g3 5 (by decide)]; rfl) (by rw [g3 15 (by decide)]; rfl)
    (by rw [g3 5 (by decide)]; rfl) (by rw [g3 16 (by decide)]; rfl) (by rw [g3 5 (by decide)]; rfl)
    (by rw [g3 0 (by decide)]; rfl) (by rw [g3 22 (by decide)]; rfl)
    (by rw [g3 3 (by decide)]; rfl) (by rw [g3 4 (by decide)]; rfl)
    (by rw [g3 5 (by decide)]; rfl) (by rw [g3 6 (by decide)]; rfl)
    (by rw [g3 8 (by decide)]; rfl) (by rw [g3 9 (by decide)]; rfl)
    (by rw [g3 42 (by decide)]; rfl) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hl3] at hfd3 hld3 hfd3_eq
  set b3 := b2 + (restDx4Block 5 5 5 16 14 15 22 5 6 b2 ++ restDihFromDx4Block 17 (b2 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 2) % 4) (b2 + 9)).length
  set acc4 := (fd3 :: md3) ++ acc3
  have g4 : ∀ idx < 43, idxGetG acc4 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc3 idx (by omega), g3 idx hi]
  have hl4 : acc4.length = b3 + (restDx4Block 14 5 15 5 16 5 22 5 6 b3 ++ restDihFromDx4Block 0 (b3 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 3) % 4) (b3 + 9)).length := by
    simp only [acc4, List.length_append, hld3, hl3, b3]; omega
  -- Block 4: (15,5,16,5,14,5), y=1
  obtain ⟨fd4, md4, hfd4, hld4, hfd4_eq⟩ := fold_g3_oneDih acc4
    (x1 := 15) (x2 := 5) (x3 := 16) (x4 := 5) (x5 := 14) (x6 := 5) (y1Idx := 1) (sm := (sig3 / 4 ^ 4) % 4)
    (by rw [g4 15 (by decide)]; rfl) (by rw [g4 5 (by decide)]; rfl) (by rw [g4 16 (by decide)]; rfl)
    (by rw [g4 5 (by decide)]; rfl) (by rw [g4 14 (by decide)]; rfl) (by rw [g4 5 (by decide)]; rfl)
    (by rw [g4 1 (by decide)]; rfl) (by rw [g4 22 (by decide)]; rfl)
    (by rw [g4 3 (by decide)]; rfl) (by rw [g4 4 (by decide)]; rfl)
    (by rw [g4 5 (by decide)]; rfl) (by rw [g4 6 (by decide)]; rfl)
    (by rw [g4 8 (by decide)]; rfl) (by rw [g4 9 (by decide)]; rfl)
    (by rw [g4 42 (by decide)]; rfl) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hl4] at hfd4 hld4 hfd4_eq
  set b4 := b3 + (restDx4Block 14 5 15 5 16 5 22 5 6 b3 ++ restDihFromDx4Block 0 (b3 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 3) % 4) (b3 + 9)).length
  set acc5 := (fd4 :: md4) ++ acc4
  have g5 : ∀ idx < 43, idxGetG acc5 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc4 idx (by omega), g4 idx hi]
  have hl5 : acc5.length = b4 + (restDx4Block 15 5 16 5 14 5 22 5 6 b4 ++ restDihFromDx4Block 1 (b4 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 4) % 4) (b4 + 9)).length := by
    simp only [acc5, List.length_append, hld4, hl4, b4]; omega
  -- Block 5: (16,5,15,5,14,5), y=2
  obtain ⟨fd5, md5, hfd5, hld5, hfd5_eq⟩ := fold_g3_oneDih acc5
    (x1 := 16) (x2 := 5) (x3 := 15) (x4 := 5) (x5 := 14) (x6 := 5) (y1Idx := 2) (sm := (sig3 / 4 ^ 5) % 4)
    (by rw [g5 16 (by decide)]; rfl) (by rw [g5 5 (by decide)]; rfl) (by rw [g5 15 (by decide)]; rfl)
    (by rw [g5 5 (by decide)]; rfl) (by rw [g5 14 (by decide)]; rfl) (by rw [g5 5 (by decide)]; rfl)
    (by rw [g5 2 (by decide)]; rfl) (by rw [g5 22 (by decide)]; rfl)
    (by rw [g5 3 (by decide)]; rfl) (by rw [g5 4 (by decide)]; rfl)
    (by rw [g5 5 (by decide)]; rfl) (by rw [g5 6 (by decide)]; rfl)
    (by rw [g5 8 (by decide)]; rfl) (by rw [g5 9 (by decide)]; rfl)
    (by rw [g5 42 (by decide)]; rfl) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [hl5] at hfd5 hld5 hfd5_eq
  set b5 := b4 + (restDx4Block 15 5 16 5 14 5 22 5 6 b4 ++ restDihFromDx4Block 1 (b4 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 4) % 4) (b4 + 9)).length
  set acc6 := (fd5 :: md5) ++ acc5
  set t := b5 + (restDx4Block 16 5 15 5 14 5 22 5 6 b5 ++ restDihFromDx4Block 2 (b5 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 5) % 4) (b5 + 9)).length
  have hl6 : acc6.length = t := by simp only [acc6, List.length_append, hld5, hl5, b5, t]; omega
  have g6 : ∀ idx < 43, idxGetG acc6 idx = idxGetG acc0 idx := fun idx hi => by
    rw [idxGetG_append _ acc5 idx (by omega), g5 idx hi]
  -- Index lookups for d0..d5 in `acc6`:
  have hlen_db : ∀ a b c d, 0 < (restDihFromDx4Block a b 42 3 4 8 9 c d).length := by
    intro a b c d; unfold restDihFromDx4Block; split_ifs <;> simp
  have hlen_d0 := hlen_db 17 51 ((sig3 / 4 ^ 0) % 4) 52
  have hlen_d1 := hlen_db 17 (b1 + 8) ((sig3 / 4 ^ 1) % 4) (b1 + 9)
  have hlen_d2 := hlen_db 17 (b2 + 8) ((sig3 / 4 ^ 2) % 4) (b2 + 9)
  have hlen_d3 := hlen_db 0 (b3 + 8) ((sig3 / 4 ^ 3) % 4) (b3 + 9)
  have hlen_d4 := hlen_db 1 (b4 + 8) ((sig3 / 4 ^ 4) % 4) (b4 + 9)
  have hlen_d5 := hlen_db 2 (b5 + 8) ((sig3 / 4 ^ 5) % 4) (b5 + 9)
  have hget_d0 : idxGetG acc6 (43 + 9 + (restDihFromDx4Block 17 51 42 3 4 8 9 ((sig3 / 4 ^ 0) % 4) 52).length - 1) = some fd0 := by
    have hidx : 43 + 9 + (restDihFromDx4Block 17 51 42 3 4 8 9 ((sig3 / 4 ^ 0) % 4) 52).length - 1 = acc0.length + md0.length := by
      have hld0' : (fd0 :: md0).length = (restDx4Block 5 5 5 14 15 16 22 5 6 43 ++ restDihFromDx4Block 17 51 42 3 4 8 9 ((sig3 / 4 ^ 0) % 4) 52).length := hld0
      simp only [List.length_cons, List.length_append] at hld0'; have : (restDx4Block 5 5 5 14 15 16 22 5 6 43).length = 9 := rfl; omega
    have hlt1 : acc0.length + md0.length < acc1.length := by simp [acc1]; omega
    rw [hidx, idxGetG_append _ acc5 _ (by omega), idxGetG_append _ acc4 _ (by omega),
        idxGetG_append _ acc3 _ (by omega), idxGetG_append _ acc2 _ (by omega),
        idxGetG_append _ acc1 _ hlt1]
    exact get_head_ox fd0 md0 acc0
  have hget_d1 : idxGetG acc6 (b1 + 9 + (restDihFromDx4Block 17 (b1 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 1) % 4) (b1 + 9)).length - 1) = some fd1 := by
    have hidx : b1 + 9 + (restDihFromDx4Block 17 (b1 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 1) % 4) (b1 + 9)).length - 1 = acc1.length + md1.length := by
      simp only [List.length_cons, List.length_append] at hld1; have : (restDx4Block 5 5 5 15 16 14 22 5 6 b1).length = 9 := rfl; omega
    have hlt2 : acc1.length + md1.length < acc2.length := by simp [acc2]; omega
    rw [hidx, idxGetG_append _ acc5 _ (by omega), idxGetG_append _ acc4 _ (by omega),
        idxGetG_append _ acc3 _ (by omega), idxGetG_append _ acc2 _ hlt2]
    exact get_head_ox fd1 md1 acc1
  have hget_d2 : idxGetG acc6 (b2 + 9 + (restDihFromDx4Block 17 (b2 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 2) % 4) (b2 + 9)).length - 1) = some fd2 := by
    have hidx : b2 + 9 + (restDihFromDx4Block 17 (b2 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 2) % 4) (b2 + 9)).length - 1 = acc2.length + md2.length := by
      simp only [List.length_cons, List.length_append] at hld2; have : (restDx4Block 5 5 5 16 14 15 22 5 6 b2).length = 9 := rfl; omega
    have hlt3 : acc2.length + md2.length < acc3.length := by simp [acc3]; omega
    rw [hidx, idxGetG_append _ acc5 _ (by omega), idxGetG_append _ acc4 _ (by omega),
        idxGetG_append _ acc3 _ hlt3]
    exact get_head_ox fd2 md2 acc2
  have hget_d3 : idxGetG acc6 (b3 + 9 + (restDihFromDx4Block 0 (b3 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 3) % 4) (b3 + 9)).length - 1) = some fd3 := by
    have hidx : b3 + 9 + (restDihFromDx4Block 0 (b3 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 3) % 4) (b3 + 9)).length - 1 = acc3.length + md3.length := by
      simp only [List.length_cons, List.length_append] at hld3; have : (restDx4Block 14 5 15 5 16 5 22 5 6 b3).length = 9 := rfl; omega
    have hlt4 : acc3.length + md3.length < acc4.length := by simp [acc4]; omega
    rw [hidx, idxGetG_append _ acc5 _ (by omega), idxGetG_append _ acc4 _ hlt4]
    exact get_head_ox fd3 md3 acc3
  have hget_d4 : idxGetG acc6 (b4 + 9 + (restDihFromDx4Block 1 (b4 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 4) % 4) (b4 + 9)).length - 1) = some fd4 := by
    have hidx : b4 + 9 + (restDihFromDx4Block 1 (b4 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 4) % 4) (b4 + 9)).length - 1 = acc4.length + md4.length := by
      simp only [List.length_cons, List.length_append] at hld4; have : (restDx4Block 15 5 16 5 14 5 22 5 6 b4).length = 9 := rfl; omega
    have hlt5 : acc4.length + md4.length < acc5.length := by simp [acc5]; omega
    rw [hidx, idxGetG_append _ acc5 _ hlt5]
    exact get_head_ox fd4 md4 acc4
  have hget_d5 : idxGetG acc6 (b5 + 9 + (restDihFromDx4Block 2 (b5 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 5) % 4) (b5 + 9)).length - 1) = some fd5 := by
    have hidx : b5 + 9 + (restDihFromDx4Block 2 (b5 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 5) % 4) (b5 + 9)).length - 1 = acc5.length + md5.length := by
      simp only [List.length_cons, List.length_append] at hld5; have : (restDx4Block 16 5 15 5 14 5 22 5 6 b5).length = 9 := rfl; omega
    rw [hidx]; exact get_head_ox fd5 md5 acc5
  set d0 := 43 + 9 + (restDihFromDx4Block 17 51 42 3 4 8 9 ((sig3 / 4 ^ 0) % 4) 52).length - 1
  set d1 := b1 + 9 + (restDihFromDx4Block 17 (b1 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 1) % 4) (b1 + 9)).length - 1
  set d2 := b2 + 9 + (restDihFromDx4Block 17 (b2 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 2) % 4) (b2 + 9)).length - 1
  set d3 := b3 + 9 + (restDihFromDx4Block 0 (b3 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 3) % 4) (b3 + 9)).length - 1
  set d4 := b4 + 9 + (restDihFromDx4Block 1 (b4 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 4) % 4) (b4 + 9)).length - 1
  set d5 := b5 + 9 + (restDihFromDx4Block 2 (b5 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 5) % 4) (b5 + 9)).length - 1
  have hlt_d0 : d0 < t := by
    have : (restDx4Block 5 5 5 14 15 16 22 5 6 43).length = 9 := rfl
    simp only [d0, t, b5, b4, b3, b2, b1, List.length_append] at *; omega
  have hlt_d1 : d1 < t := by
    have : (restDx4Block 5 5 5 15 16 14 22 5 6 b1).length = 9 := rfl
    simp only [d1, t, b5, b4, b3, b2, List.length_append] at *; omega
  have hlt_d2 : d2 < t := by
    have : (restDx4Block 5 5 5 16 14 15 22 5 6 b2).length = 9 := rfl
    simp only [d2, t, b5, b4, b3, List.length_append] at *; omega
  have hlt_d3 : d3 < t := by
    have : (restDx4Block 14 5 15 5 16 5 22 5 6 b3).length = 9 := rfl
    simp only [d3, t, b5, b4, List.length_append] at *; omega
  have hlt_d4 : d4 < t := by
    have : (restDx4Block 15 5 16 5 14 5 22 5 6 b4).length = 9 := rfl
    simp only [d4, t, b5, List.length_append] at *; omega
  have hlt_d5 : d5 < t := by
    have : (restDx4Block 16 5 15 5 14 5 22 5 6 b5).length = 9 := rfl
    simp only [d5, t, List.length_append] at *; omega
  -- Fold `head` (12 nodes):
  obtain ⟨ht0, hht0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (1 : ℝ) / 12)
  obtain ⟨ht1, hht1⟩ := opaque_fn (fun x => n41 x * ht0 x)
  obtain ⟨ht2, hht2⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (3 : ℝ) / 4)
  obtain ⟨ht3, hht3⟩ := opaque_fn (fun x => (8 * mm1) * ht2 x)
  obtain ⟨ht4, hht4⟩ := opaque_fn (fun x => ht1 x + ht3 x)
  obtain ⟨ht5, hht5⟩ := opaque_fn (fun x => fd0 x + fd1 x)
  obtain ⟨ht6, hht6⟩ := opaque_fn (fun x => ht5 x + fd2 x)
  obtain ⟨ht7, hht7⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (-1 : ℝ) / 2)
  obtain ⟨ht8, hht8⟩ := opaque_fn (fun x => (4 * mm1 / Real.pi) * ht7 x)
  obtain ⟨ht9, hht9⟩ := opaque_fn (fun x => ht6 x * ht8 x)
  obtain ⟨ht10, hht10⟩ := opaque_fn (fun x => ht4 x + ht9 x)
  obtain ⟨ht11, hht11⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (-1 : ℝ))
  set mHead : List ((Fin 6 → ℝ) → ℝ) := [ht11, ht10, ht9, ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0]
  have hhead : FoldI evalOxFunI
      [mkc ⟨1, 11⟩, mk2 4 41 t, mkc ⟨3, 3⟩, mk2 4 10 (t + 2), mk2 2 (t + 1) (t + 3),
       mk2 2 d0 d1, mk2 2 (t + 5) d2, mkc ⟨-1, 1⟩, mk2 4 11 (t + 7), mk2 4 (t + 6) (t + 8),
       mk2 2 (t + 4) (t + 9), mkc ⟨-1, 0⟩] acc6 = some (mHead ++ acc6) := by
    have go6 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < t → idxGetG (m ++ acc6) idx = idxGetG acc6 idx :=
      fun m idx hi => idxGetG_append m acc6 idx (by omega)
    have c112 : (qrToQ ⟨1, 11⟩ : ℝ) = 1 / 12 := by simp only [qrToQ_def]; norm_num
    have c34 : (qrToQ ⟨3, 3⟩ : ℝ) = 3 / 4 := by simp only [qrToQ_def]; norm_num
    have cm12 : (qrToQ ⟨-1, 1⟩ : ℝ) = -1 / 2 := by simp only [qrToQ_def]; norm_num
    have cm1 : (qrToQ ⟨-1, 0⟩ : ℝ) = -1 := by simp only [qrToQ_def]; norm_num
    have s0 : evalOxFunI acc6 (mkc ⟨1, 11⟩) = some ht0 := by simp only [evalOxFunI, evalOxFun, mkc, c112, hht0]
    have s1 : evalOxFunI ([ht0] ++ acc6) (mk2 4 41 t) = some ht1 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go6 _ 41 (by omega), g6 41 (by decide), show t = acc6.length + [].length from by rw [hl6]; rfl,
          get_head_ox ht0 [] acc6, hht1]; rfl
    have s2 : evalOxFunI ([ht1, ht0] ++ acc6) (mkc ⟨3, 3⟩) = some ht2 := by
      simp only [evalOxFunI, evalOxFun, mkc, c34, hht2]
    have s3 : evalOxFunI ([ht2, ht1, ht0] ++ acc6) (mk2 4 10 (t + 2)) = some ht3 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go6 _ 10 (by omega), g6 10 (by decide), show t + 2 = acc6.length + [ht1, ht0].length from by rw [hl6]; rfl,
          get_head_ox ht2 _ acc6, hht3]; rfl
    have s4 : evalOxFunI ([ht3, ht2, ht1, ht0] ++ acc6) (mk2 2 (t + 1) (t + 3)) = some ht4 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show t + 1 = acc6.length + [ht0].length from by rw [hl6]; rfl, get_in_m_ox [ht3, ht2] [ht0] acc6 ht1,
          show t + 3 = acc6.length + [ht2, ht1, ht0].length from by rw [hl6]; rfl, get_head_ox ht3 _ acc6, hht4]
    have s5 : evalOxFunI ([ht4, ht3, ht2, ht1, ht0] ++ acc6) (mk2 2 d0 d1) = some ht5 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go6 _ d0 hlt_d0, hget_d0, go6 _ d1 hlt_d1, hget_d1, hht5]
    have s6 : evalOxFunI ([ht5, ht4, ht3, ht2, ht1, ht0] ++ acc6) (mk2 2 (t + 5) d2) = some ht6 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show t + 5 = acc6.length + [ht4, ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl, get_head_ox ht5 _ acc6,
          go6 _ d2 hlt_d2, hget_d2, hht6]
    have s7 : evalOxFunI ([ht6, ht5, ht4, ht3, ht2, ht1, ht0] ++ acc6) (mkc ⟨-1, 1⟩) = some ht7 := by
      simp only [evalOxFunI, evalOxFun, mkc, cm12, hht7]
    have s8 : evalOxFunI ([ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0] ++ acc6) (mk2 4 11 (t + 7)) = some ht8 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go6 _ 11 (by omega), g6 11 (by decide),
          show t + 7 = acc6.length + [ht6, ht5, ht4, ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl,
          get_head_ox ht7 _ acc6, hht8]; rfl
    have s9 : evalOxFunI ([ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0] ++ acc6) (mk2 4 (t + 6) (t + 8)) = some ht9 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show t + 6 = acc6.length + [ht5, ht4, ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl,
          get_in_m_ox [ht8, ht7] _ acc6 ht6,
          show t + 8 = acc6.length + [ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl,
          get_head_ox ht8 _ acc6, hht9]
    have s10 : evalOxFunI ([ht9, ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0] ++ acc6) (mk2 2 (t + 4) (t + 9)) = some ht10 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show t + 4 = acc6.length + [ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl,
          get_in_m_ox [ht9, ht8, ht7, ht6, ht5] _ acc6 ht4,
          show t + 9 = acc6.length + [ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl,
          get_head_ox ht9 _ acc6, hht10]
    have s11 : evalOxFunI ([ht10, ht9, ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0] ++ acc6) (mkc ⟨-1, 0⟩) = some ht11 := by
      simp only [evalOxFunI, evalOxFun, mkc, cm1, hht11]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        (fold_cons_eq s10 (fold_cons_eq s11 rfl)))))))))))
  set acc7 := mHead ++ acc6
  have hl7 : acc7.length = t + 12 := by simp only [acc7, mHead, List.length_append, List.length_cons, List.length_nil, hl6]; omega
  have g7 : ∀ idx < t, idxGetG acc7 idx = idxGetG acc6 idx := fun idx hi => idxGetG_append mHead acc6 idx (by omega)
  have hgetAcc1 : idxGetG acc7 (t + 10) = some ht10 := by
    rw [show t + 10 = acc6.length + [ht9, ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl]
    exact get_in_m_ox [ht11] _ acc6 ht10
  have hgetNeg1 : idxGetG acc7 (t + 11) = some ht11 := by
    rw [show t + 11 = acc6.length + [ht10, ht9, ht8, ht7, ht6, ht5, ht4, ht3, ht2, ht1, ht0].length from by rw [hl6]; rfl]
    exact get_head_ox ht11 _ acc6
  -- Fold `w3Base` (case split on `lmY1`):
  set w3BaseN : List (OxI.NNode 6) :=
    if !lmY1 then [mk2 4 11 (t + 11)]
    else [mk2 4 0 13, mk2 2 12 (t + 12), mk2 4 (t + 12 + 1) (t + 11)]
  have hw3Base : ∃ (fw3b : (Fin 6 → ℝ) → ℝ) (mw3b : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI w3BaseN acc7 = some (fw3b :: mw3b ++ acc7) ∧
      (fw3b :: mw3b).length = w3BaseN.length ∧
      (∀ x, fw3b x = if lmY1 then -(gchi0R + x 0 * gchi1R) else -(4 * mm1 / Real.pi)) := by
    cases lmY1
    · simp only [w3BaseN, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      obtain ⟨w0, hw0⟩ := opaque_fn (fun x => (4 * mm1 / Real.pi) * ht11 x)
      have s0 : evalOxFunI acc7 (mk2 4 11 (t + 11)) = some w0 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [g7 11 (by omega), g6 11 (by decide), hgetNeg1, hw0]; rfl
      refine ⟨w0, [], fold_cons_eq s0 rfl, rfl, fun x => by simp [hw0, hht11]⟩
    · simp only [w3BaseN, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨w0, hw0⟩ := opaque_fn (fun x => x 0 * gchi1R)
      obtain ⟨w1, hw1⟩ := opaque_fn (fun x => gchi0R + w0 x)
      obtain ⟨w2, hw2⟩ := opaque_fn (fun x => w1 x * ht11 x)
      have s0 : evalOxFunI acc7 (mk2 4 0 13) = some w0 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [g7 0 (by omega), g6 0 (by decide), g7 13 (by omega), g6 13 (by decide), hw0]; rfl
      have s1 : evalOxFunI ([w0] ++ acc7) (mk2 2 12 (t + 12)) = some w1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [w0] acc7 12 (by omega), g7 12 (by omega), g6 12 (by decide),
            show t + 12 = acc7.length + [].length from by rw [hl7]; rfl, get_head_ox w0 [] acc7, hw1]; rfl
      have s2 : evalOxFunI ([w1, w0] ++ acc7) (mk2 4 (t + 12 + 1) (t + 11)) = some w2 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [show t + 12 + 1 = acc7.length + [w0].length from by rw [hl7]; rfl, get_head_ox w1 [w0] acc7,
            idxGetG_append [w1, w0] acc7 (t + 11) (by omega), hgetNeg1, hw2]
      refine ⟨w2, [w1, w0], fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 rfl)), rfl,
        fun x => by simp [hw2, hw1, hw0, hht11]⟩
  obtain ⟨fw3b, mw3b, hfw3b, hlw3b, hfw3b_eq⟩ := hw3Base
  set acc8 := (fw3b :: mw3b) ++ acc7
  set bW3Sub := t + 12 + w3BaseN.length
  have hl8 : acc8.length = bW3Sub := by simp only [acc8, List.length_append, hlw3b, hl7, bW3Sub]; omega
  have hgetW3b : idxGetG acc8 (t + 12 + w3BaseN.length - 1) = some fw3b := by
    have hpos : 0 < w3BaseN.length := by cases lmY1 <;> simp [w3BaseN]
    rw [show t + 12 + w3BaseN.length - 1 = acc7.length + mw3b.length from by
      simp only [List.length_cons] at hlw3b; omega]
    exact get_head_ox fw3b mw3b acc7
  -- Fold `w3Sub` (case split on `cSubDih.n == 0`):
  set w3SubN : List (OxI.NNode 6) :=
    if cSubDih.n == 0 then []
    else [mkc (OxI.QR.neg cSubDih), mk2 2 (t + 12 + w3BaseN.length - 1) bW3Sub]
  have hw3Sub : ∃ (fw3 : (Fin 6 → ℝ) → ℝ) (mw3 : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI w3SubN acc8 = some (mw3 ++ acc8) ∧
      mw3.length = w3SubN.length ∧
      idxGetG (mw3 ++ acc8) (if cSubDih.n == 0 then t + 12 + w3BaseN.length - 1 else bW3Sub + 1) = some fw3 ∧
      (∀ x, fw3 x = fw3b x - (qrToQ cSubDih : ℝ)) := by
    by_cases hc : (cSubDih.n == 0) = true
    · have hn0 : cSubDih.n = 0 := by simpa using hc
      have hq0 : (qrToQ cSubDih : ℝ) = 0 := by simp only [qrToQ_def]; simp [hn0]
      refine ⟨fw3b, [], by simp [w3SubN, hc, FoldI], by simp [w3SubN, hc], ?_, fun x => by simp [hq0]⟩
      simpa [hc] using hgetW3b
    · simp only [w3SubN, hc, if_neg]
      obtain ⟨ws0, hws0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => -(qrToQ cSubDih : ℝ))
      obtain ⟨ws1, hws1⟩ := opaque_fn (fun x => fw3b x + ws0 x)
      have hneg : (qrToQ (OxI.QR.neg cSubDih) : ℝ) = -(qrToQ cSubDih : ℝ) := by
        unfold OxI.QR.neg; simp only [qrToQ_def]; simp [neg_div]
      have s0 : evalOxFunI acc8 (mkc (OxI.QR.neg cSubDih)) = some ws0 := by
        simp only [evalOxFunI, evalOxFun, mkc, hneg, hws0]
      have s1 : evalOxFunI ([ws0] ++ acc8) (mk2 2 (t + 12 + w3BaseN.length - 1) bW3Sub) = some ws1 := by
        have hpos : 0 < w3BaseN.length := by cases lmY1 <;> simp [w3BaseN]
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [ws0] acc8 _ (by omega), hgetW3b,
            show bW3Sub = acc8.length + [].length from by rw [hl8]; rfl, get_head_ox ws0 [] acc8, hws1]
      refine ⟨ws1, [ws1, ws0], fold_cons_eq s0 (fold_cons_eq s1 rfl), rfl, ?_, fun x => by simp [hws1, hws0]; ring⟩
      rw [show bW3Sub + 1 = acc8.length + [ws0].length from by rw [hl8]; rfl]
      exact get_head_ox ws1 [ws0] acc8
  obtain ⟨fw3, mw3, hfw3, hlw3, hgetW3, hfw3_eq⟩ := hw3Sub
  set acc9 := mw3 ++ acc8
  set u := bW3Sub + w3SubN.length
  have hl9 : acc9.length = u := by simp only [acc9, List.length_append, hlw3, hl8, u]; omega
  have g9_7 : ∀ idx < t + 12, idxGetG acc9 idx = idxGetG acc7 idx := fun idx hi => by
    rw [idxGetG_append mw3 acc8 idx (by omega), idxGetG_append _ acc7 idx (by omega)]
  have g9_6 : ∀ idx < t, idxGetG acc9 idx = idxGetG acc6 idx := fun idx hi => by
    rw [g9_7 idx (by omega), g7 idx hi]
  -- Fold `tailRest` (12 nodes):
  obtain ⟨tr0, htr0⟩ := opaque_fn (fun x => fd3 x * fw3 x)
  obtain ⟨tr1, htr1⟩ := opaque_fn (fun x => ht10 x + tr0 x)
  obtain ⟨tr2, htr2⟩ := opaque_fn (fun x => x 1 * gchi1R)
  obtain ⟨tr3, htr3⟩ := opaque_fn (fun x => gchi0R + tr2 x)
  obtain ⟨tr4, htr4⟩ := opaque_fn (fun x => tr3 x * ht11 x)
  obtain ⟨tr5, htr5⟩ := opaque_fn (fun x => fd4 x * tr4 x)
  obtain ⟨tr6, htr6⟩ := opaque_fn (fun x => tr1 x + tr5 x)
  obtain ⟨tr7, htr7⟩ := opaque_fn (fun x => x 5 * gchi1R)
  obtain ⟨tr8, htr8⟩ := opaque_fn (fun x => gchi0R + tr7 x)
  obtain ⟨tr9, htr9⟩ := opaque_fn (fun x => tr8 x * ht11 x)
  obtain ⟨tr10, htr10⟩ := opaque_fn (fun x => fd5 x * tr9 x)
  obtain ⟨tr11, htr11⟩ := opaque_fn (fun x => tr6 x + tr10 x)
  set mTail : List ((Fin 6 → ℝ) → ℝ) := [tr11, tr10, tr9, tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0]
  set idxW3 := if cSubDih.n == 0 then t + 12 + w3BaseN.length - 1 else bW3Sub + 1
  have htailRest : FoldI evalOxFunI
      [mk2 4 d3 idxW3, mk2 2 (t + 10) u, mk2 4 1 13, mk2 2 12 (u + 2), mk2 4 (u + 3) (t + 11),
       mk2 4 d4 (u + 4), mk2 2 (u + 1) (u + 5), mk2 4 2 13, mk2 2 12 (u + 7), mk2 4 (u + 8) (t + 11),
       mk2 4 d5 (u + 9), mk2 2 (u + 6) (u + 10)] acc9 = some (mTail ++ acc9) := by
    have go9 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) idx, idx < u → idxGetG (m ++ acc9) idx = idxGetG acc9 idx :=
      fun m idx hi => idxGetG_append m acc9 idx (by omega)
    have s0 : evalOxFunI acc9 (mk2 4 d3 idxW3) = some tr0 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [g9_6 d3 hlt_d3, hget_d3, hgetW3, htr0]
    have s1 : evalOxFunI ([tr0] ++ acc9) (mk2 2 (t + 10) u) = some tr1 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go9 _ (t + 10) (by omega), g9_7 (t + 10) (by omega), hgetAcc1,
          show u = acc9.length + [].length from by rw [hl9]; rfl, get_head_ox tr0 [] acc9, htr1]
    have s2 : evalOxFunI ([tr1, tr0] ++ acc9) (mk2 4 1 13) = some tr2 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go9 _ 1 (by omega), g9_6 1 (by omega), g6 1 (by decide),
          go9 _ 13 (by omega), g9_6 13 (by omega), g6 13 (by decide), htr2]; rfl
    have s3 : evalOxFunI ([tr2, tr1, tr0] ++ acc9) (mk2 2 12 (u + 2)) = some tr3 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go9 _ 12 (by omega), g9_6 12 (by omega), g6 12 (by decide),
          show u + 2 = acc9.length + [tr1, tr0].length from by rw [hl9]; rfl, get_head_ox tr2 _ acc9, htr3]; rfl
    have s4 : evalOxFunI ([tr3, tr2, tr1, tr0] ++ acc9) (mk2 4 (u + 3) (t + 11)) = some tr4 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show u + 3 = acc9.length + [tr2, tr1, tr0].length from by rw [hl9]; rfl, get_head_ox tr3 _ acc9,
          go9 _ (t + 11) (by omega), g9_7 (t + 11) (by omega), hgetNeg1, htr4]
    have s5 : evalOxFunI ([tr4, tr3, tr2, tr1, tr0] ++ acc9) (mk2 4 d4 (u + 4)) = some tr5 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go9 _ d4 (by omega), g9_6 d4 hlt_d4, hget_d4,
          show u + 4 = acc9.length + [tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl, get_head_ox tr4 _ acc9, htr5]
    have s6 : evalOxFunI ([tr5, tr4, tr3, tr2, tr1, tr0] ++ acc9) (mk2 2 (u + 1) (u + 5)) = some tr6 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show u + 1 = acc9.length + [tr0].length from by rw [hl9]; rfl, get_in_m_ox [tr5, tr4, tr3, tr2] _ acc9 tr1,
          show u + 5 = acc9.length + [tr4, tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl, get_head_ox tr5 _ acc9, htr6]
    have s7 : evalOxFunI ([tr6, tr5, tr4, tr3, tr2, tr1, tr0] ++ acc9) (mk2 4 2 13) = some tr7 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go9 _ 2 (by omega), g9_6 2 (by omega), g6 2 (by decide),
          go9 _ 13 (by omega), g9_6 13 (by omega), g6 13 (by decide), htr7]; rfl
    have s8 : evalOxFunI ([tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0] ++ acc9) (mk2 2 12 (u + 7)) = some tr8 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go9 _ 12 (by omega), g9_6 12 (by omega), g6 12 (by decide),
          show u + 7 = acc9.length + [tr6, tr5, tr4, tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl,
          get_head_ox tr7 _ acc9, htr8]; rfl
    have s9 : evalOxFunI ([tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0] ++ acc9) (mk2 4 (u + 8) (t + 11)) = some tr9 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show u + 8 = acc9.length + [tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl,
          get_head_ox tr8 _ acc9, go9 _ (t + 11) (by omega), g9_7 (t + 11) (by omega), hgetNeg1, htr9]
    have s10 : evalOxFunI ([tr9, tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0] ++ acc9) (mk2 4 d5 (u + 9)) = some tr10 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [go9 _ d5 (by omega), g9_6 d5 hlt_d5, hget_d5,
          show u + 9 = acc9.length + [tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl,
          get_head_ox tr9 _ acc9, htr10]
    have s11 : evalOxFunI ([tr10, tr9, tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0] ++ acc9) (mk2 2 (u + 6) (u + 10)) = some tr11 := by
      simp only [evalOxFunI, evalOxFun, mk2]
      rw [show u + 6 = acc9.length + [tr5, tr4, tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl,
          get_in_m_ox [tr10, tr9, tr8, tr7] _ acc9 tr6,
          show u + 10 = acc9.length + [tr9, tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl,
          get_head_ox tr10 _ acc9, htr11]
    exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
      (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        (fold_cons_eq s10 (fold_cons_eq s11 rfl)))))))))))
  set acc10 := mTail ++ acc9
  have hl10 : acc10.length = u + 12 := by simp only [acc10, mTail, List.length_append, List.length_cons, List.length_nil, hl9]; omega
  -- Fold `cTail` (case split on `cC.n == 0`):
  set cTailN : List (OxI.NNode 6) := if cC.n == 0 then [] else [mkc cC, mk2 2 (u + 11) (u + 12)]
  have hcTail : ∃ (ff : (Fin 6 → ℝ) → ℝ) (mc : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalOxFunI cTailN acc10 = some (ff :: mc) ∧
      (∃ mpre, ff :: mc = mpre ++ acc10) ∧
      (∀ x, ff x = tr11 x + (qrToQ cC : ℝ)) := by
    by_cases hc : (cC.n == 0) = true
    · have hn0 : cC.n = 0 := by simpa using hc
      have hq0 : (qrToQ cC : ℝ) = 0 := by simp only [qrToQ_def]; simp [hn0]
      refine ⟨tr11, [tr10, tr9, tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0] ++ acc9,
        by simp [cTailN, hc, FoldI, acc10, mTail], ⟨[], by simp [acc10, mTail]⟩, fun x => by simp [hq0]⟩
    · simp only [cTailN, hc, if_neg]
      obtain ⟨fc0, hfc0⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cC : ℝ))
      obtain ⟨fc1, hfc1⟩ := opaque_fn (fun x => tr11 x + fc0 x)
      have s0 : evalOxFunI acc10 (mkc cC) = some fc0 := by
        simp [evalOxFunI, evalOxFun, mkc, qrToQ_def, hfc0]
      have s1 : evalOxFunI ([fc0] ++ acc10) (mk2 2 (u + 11) (u + 12)) = some fc1 := by
        simp only [evalOxFunI, evalOxFun, mk2]
        rw [idxGetG_append [fc0] acc10 (u + 11) (by omega),
            show u + 11 = acc9.length + [tr10, tr9, tr8, tr7, tr6, tr5, tr4, tr3, tr2, tr1, tr0].length from by rw [hl9]; rfl,
            get_head_ox tr11 _ acc9,
            show u + 12 = acc10.length + [].length from by rw [hl10]; rfl, get_head_ox fc0 [] acc10, hfc1]
      refine ⟨fc1, fc0 :: acc10, fold_cons_eq s0 (fold_cons_eq s1 rfl), ⟨[fc1, fc0], rfl⟩,
        fun x => by simp [hfc1, hfc0]⟩
  obtain ⟨ff, fs, hfcTail, ⟨mpre, hmpre⟩, hff_eq⟩ := hcTail
  -- Chain the entire FoldI!
  have hfull_raw :=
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
                        (fold_append_chain hpre hfd0) hfd1) hfd2) hfd3) hfd4) hfd5)
                hhead) hfw3b) hfw3) htailRest) hfcTail
  have hmk_eq : mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts =
      ([mk2 1 0 0, mk2 1 1 0, mk2 1 5 0,
        mkc ⟨0, 0⟩, mkc ⟨1, 0⟩, mkc ⟨2, 0⟩, mkc ⟨3, 0⟩, mkc ⟨4, 0⟩,
        mk7 0, mk7 1, mk7 2, mk7 3, mk7 4, mk7 5,
        mk2 4 0 0, mk2 4 1 1, mk2 4 2 2,
        mks 5 sqrt2LoQR sqrt2HiQR sqrt2LoQR sqrt2HiQR,
        mk2 2 5 5, mk2 2 18 5, mk2 2 14 15, mk2 2 20 16, mk2 2 19 21,
        mk2 3 18 14, mk2 3 18 15, mk2 3 18 16,
        mk2 4 5 7, mk2 4 5 5, mk2 4 26 27,
        mk2 4 23 23, mk2 4 5 29, mk2 3 28 30,
        mk2 4 24 24, mk2 4 5 32, mk2 3 31 33,
        mk2 4 25 25, mk2 4 5 35, mk2 3 34 36,
        mk2 4 23 24, mk2 4 38 25, mk2 2 37 39,
        mks 40 s.1 s.2.1 s.2.2.1 s.2.2.2, mk2 4 41 5] ++
       (restDx4Block 5 5 5 14 15 16 22 5 6 43 ++ restDihFromDx4Block 17 51 42 3 4 8 9 ((sig3 / 4 ^ 0) % 4) 52) ++
       (restDx4Block 5 5 5 15 16 14 22 5 6 b1 ++ restDihFromDx4Block 17 (b1 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 1) % 4) (b1 + 9)) ++
       (restDx4Block 5 5 5 16 14 15 22 5 6 b2 ++ restDihFromDx4Block 17 (b2 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 2) % 4) (b2 + 9)) ++
       (restDx4Block 14 5 15 5 16 5 22 5 6 b3 ++ restDihFromDx4Block 0 (b3 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 3) % 4) (b3 + 9)) ++
       (restDx4Block 15 5 16 5 14 5 22 5 6 b4 ++ restDihFromDx4Block 1 (b4 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 4) % 4) (b4 + 9)) ++
       (restDx4Block 16 5 15 5 14 5 22 5 6 b5 ++ restDihFromDx4Block 2 (b5 + 8) 42 3 4 8 9 ((sig3 / 4 ^ 5) % 4) (b5 + 9)) ++
       [mkc ⟨1, 11⟩, mk2 4 41 t, mkc ⟨3, 3⟩, mk2 4 10 (t + 2), mk2 2 (t + 1) (t + 3),
        mk2 2 d0 d1, mk2 2 (t + 5) d2, mkc ⟨-1, 1⟩, mk2 4 11 (t + 7), mk2 4 (t + 6) (t + 8),
        mk2 2 (t + 4) (t + 9), mkc ⟨-1, 0⟩] ++
       w3BaseN ++ w3SubN ++
       [mk2 4 d3 idxW3, mk2 2 (t + 10) u, mk2 4 1 13, mk2 2 12 (u + 2), mk2 4 (u + 3) (t + 11),
        mk2 4 d4 (u + 4), mk2 2 (u + 1) (u + 5), mk2 4 2 13, mk2 2 12 (u + 7), mk2 4 (u + 8) (t + 11),
        mk2 4 d5 (u + 9), mk2 2 (u + 6) (u + 10)] ++
       cTailN) := rfl
  have hfull : FoldI evalOxFunI (mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts) [] = some (ff :: fs) := by
    rw [hmk_eq]; exact hfull_raw
  refine ⟨ff, fs, hfull, ?_⟩
  intro x hx0 hx1 hx5 hdel3 hinv
  have hr_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- Helper to extract `InvPosCond` for each of the 6 dihedral blocks
  have hmem_inv : ∀ {blk : List (OxI.NNode 6)} {tail accK : List ((Fin 6 → ℝ) → ℝ)},
      (∀ nd ∈ blk, nd ∈ mkGamma3fNodes lmY1 cSubDih cC sig3 sqrts) →
      ff :: fs = tail ++ accK →
      ∀ nd ∈ blk, nd.op = 5 → ∀ f, idxGetG (tail ++ accK) nd.a = some f → 0 < f x := by
    intro blk tail accK hsub heq nd hnd hop f hf
    rw [← heq] at hf
    exact hinv nd (hsub nd hnd) hop f hf
  -- Assemble the 6 dihedral values from `hfd0_eq .. hfd5_eq`:
  have htail_eq5 : ff :: fs = (mpre ++ mTail ++ mw3 ++ (fw3b :: mw3b) ++ mHead) ++ (fd5 :: md5 ++ acc5) := by
    rw [hmpre]; simp [acc10, acc9, acc8, acc7, acc6, List.append_assoc]
  have htail_eq4 : ff :: fs = (mpre ++ mTail ++ mw3 ++ (fw3b :: mw3b) ++ mHead ++ (fd5 :: md5)) ++ (fd4 :: md4 ++ acc4) := by
    rw [htail_eq5]; simp [acc5, List.append_assoc]
  have htail_eq3 : ff :: fs = (mpre ++ mTail ++ mw3 ++ (fw3b :: mw3b) ++ mHead ++ (fd5 :: md5) ++ (fd4 :: md4)) ++ (fd3 :: md3 ++ acc3) := by
    rw [htail_eq4]; simp [acc4, List.append_assoc]
  have htail_eq2 : ff :: fs = (mpre ++ mTail ++ mw3 ++ (fw3b :: mw3b) ++ mHead ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3)) ++ (fd2 :: md2 ++ acc2) := by
    rw [htail_eq3]; simp [acc3, List.append_assoc]
  have htail_eq1 : ff :: fs = (mpre ++ mTail ++ mw3 ++ (fw3b :: mw3b) ++ mHead ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3) ++ (fd2 :: md2)) ++ (fd1 :: md1 ++ acc1) := by
    rw [htail_eq2]; simp [acc2, List.append_assoc]
  have htail_eq0 : ff :: fs = (mpre ++ mTail ++ mw3 ++ (fw3b :: mw3b) ++ mHead ++ (fd5 :: md5) ++ (fd4 :: md4) ++ (fd3 :: md3) ++ (fd2 :: md2) ++ (fd1 :: md1)) ++ (fd0 :: md0 ++ acc0) := by
    rw [htail_eq1]; simp [acc1, List.append_assoc]
  have hd0_val : fd0 x = dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 0) (x 1) (x 5) := by
    have h1 := hfd0_eq _ x (by rw [hS3])
      (hmem_inv (fun nd hnd => by rw [hmk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))))) htail_eq0)
    rw [h1, h2SD]; dsimp only [fyr, fxa, fxb, fxc]
    have hdeq : deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by rw [hr2]
    have hd4eq : deltaX4 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX4 (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by rw [hr2]
    rw [hd4eq, hdeq]; exact dihY_of_arctan hr_pos (by rwa [← hdeq])
  have hd1_val : fd1 x = dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 1) (x 5) (x 0) := by
    have h1 := hfd1_eq _ x (by rw [hS3]; ring)
      (hmem_inv (fun nd hnd => by rw [hmk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))))) htail_eq1)
    rw [h1, h2SD]; dsimp only [fyr, fxa, fxb, fxc]
    have hdeq : deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) := by
      rw [hr2]; unfold deltaX; ring
    have hd4eq : deltaX4 2 2 2 (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) =
        deltaX4 (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (x 5 * x 5) (x 0 * x 0) := by rw [hr2]
    rw [hd4eq, hdeq]; exact dihY_of_arctan hr_pos (by rwa [← hdeq])
  have hd2_val : fd2 x = dihY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) (x 5) (x 0) (x 1) := by
    have h1 := hfd2_eq _ x (by rw [hS3]; ring)
      (hmem_inv (fun nd hnd => by rw [hmk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))))) htail_eq2)
    rw [h1, h2SD]; dsimp only [fyr, fxa, fxb, fxc]
    have hdeq : deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) := by
      rw [hr2]; unfold deltaX; ring
    have hd4eq : deltaX4 2 2 2 (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) =
        deltaX4 (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (x 0 * x 0) (x 1 * x 1) := by rw [hr2]
    rw [hd4eq, hdeq]; exact dihY_of_arctan hr_pos (by rwa [← hdeq])
  have hd3_val : fd3 x = dihY (x 0) (Real.sqrt 2) (x 1) (Real.sqrt 2) (x 5) (Real.sqrt 2) := by
    have h1 := hfd3_eq _ x (by rw [hS3]; ring)
      (hmem_inv (fun nd hnd => by rw [hmk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))))) htail_eq3)
    rw [h1, h2SD]; dsimp only [fy0, fxa, fxb, fxc]
    have hdeq : deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) := by
      rw [hr2]; unfold deltaX; ring
    have hd4eq : deltaX4 (x 0 * x 0) 2 (x 1 * x 1) 2 (x 5 * x 5) 2 =
        deltaX4 (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) := by rw [hr2]
    rw [hd4eq, hdeq]; exact dihY_of_arctan hx0 (by rwa [← hdeq])
  have hd4_val : fd4 x = dihY (x 1) (Real.sqrt 2) (x 5) (Real.sqrt 2) (x 0) (Real.sqrt 2) := by
    have h1 := hfd4_eq _ x (by rw [hS3]; ring)
      (hmem_inv (fun nd hnd => by rw [hmk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd))))))) htail_eq4)
    rw [h1, h2SD]; dsimp only [fy1, fxa, fxb, fxc]
    have hdeq : deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) := by
      rw [hr2]; unfold deltaX; ring
    have hd4eq : deltaX4 (x 1 * x 1) 2 (x 5 * x 5) 2 (x 0 * x 0) 2 =
        deltaX4 (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) := by rw [hr2]
    rw [hd4eq, hdeq]; exact dihY_of_arctan hx1 (by rwa [← hdeq])
  have hd5_val : fd5 x = dihY (x 5) (Real.sqrt 2) (x 1) (Real.sqrt 2) (x 0) (Real.sqrt 2) := by
    have h1 := hfd5_eq _ x (by rw [hS3]; ring)
      (hmem_inv (fun nd hnd => by rw [hmk_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hnd)))))) htail_eq5)
    rw [h1, h2SD]; dsimp only [fy5, fxa, fxb, fxc]
    have hdeq : deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) =
        deltaX (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) := by
      rw [hr2]; unfold deltaX; ring
    have hd4eq : deltaX4 (x 5 * x 5) 2 (x 1 * x 1) 2 (x 0 * x 0) 2 =
        deltaX4 (x 5 * x 5) (Real.sqrt 2 * Real.sqrt 2) (x 1 * x 1) (Real.sqrt 2 * Real.sqrt 2) (x 0 * x 0) (Real.sqrt 2 * Real.sqrt 2) := by rw [hr2]
    rw [hd4eq, hdeq]; exact dihY_of_arctan hx5 (by rwa [← hdeq])
  -- Final algebraic assembly:
  simp only [hff_eq, htr11, htr10, htr9, htr8, htr7, htr6, htr5, htr4, htr3, htr2, htr1, htr0,
      hfw3_eq, hfw3b_eq, hht11, hht10, hht9, hht8, hht7, hht6, hht5, hht4, hht3, hht2, hht1, hht0,
      h41, hD3, hd0_val, hd1_val, hd2_val, hd3_val, hd4_val, hd5_val, gamma3fTarget]
  cases lmY1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

end Kepler.Nli.Engines.RestCompact
