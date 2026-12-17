/-
Kepler.Nli.T11Direct.CloseA2a — lane `t11-direct-20-close-w1` (2026-12-10).

Closes BOTH `tauResidualX_t11` open sorry declarations in `Kepler.Nli.Assembly.Nli`:
- `mainEstimate_7796879304_proved`: eliminates ALL `atan` & `√Δ` via global Padé1
  (`PadeMatan.tauResidualX_ge_pade1`), pure-polynomial monotonicity (`Cert7796Poly1V2`
  + `Cert7796Poly2V2`, tags `{0, 2}`), and 3D lower strip (`Cert7796StripB`, tag `{0}`).
- `mainEstimate_5202826650_a_proved`: 0-leaf algebraic corollary of `7796879304` +
  `2314572187` + `taum_eq_sqrt_mul_tauResidualX_252`!
Plus kernel-verified negative control `nc_a2a_bad_7796`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.T11MonoKit
public import Kepler.Nli.Certs.T11Direct.CloseA2b2
public import Kepler.Nli.Certs.T11Direct.Cert7796StripB
public import Kepler.Nli.Certs.T11Direct.Cert7796Poly1V2
public import Kepler.Nli.Certs.T11Direct.Cert7796Poly2V2

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Kepler.Nli.T11Direct.CloseA2a

open Kepler.Text
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.PadeMatan
open Kepler.Nli.T11Direct.T11MonoKit
open Kepler.Nli.T11Direct.CloseA2b2 (mainEstimate_2314572187_proved)

/-! ## 1. Tag-filtered `checkTree_sound` (rules out unused pruner tags) -/

def treeTagsOK {d : Nat} (p : Nat → Bool) : CTree d → Bool
  | .sym _ _ => true
  | .leaf tag _ _ _ => p tag
  | .split _ _ l r => treeTagsOK p l && treeTagsOK p r

theorem checkTree_sound_tags {d : Nat} (mkDag : Nat → SqHint → List CNode) (sm : SymMode)
    (lo hi : Fin d → CQR) (t : CTree d) (p : Nat → Bool)
    (hchk : checkTree mkDag sm lo hi t = true)
    (htags : treeTagsOK p t = true)
    (x : Fin d → ℝ)
    (hx : ∀ i : Fin d, cqrToR (lo i) ≤ x i ∧ x i ≤ cqrToR (hi i))
    (hsym : symHolds sm x) :
    ∃ tag sq, p tag = true ∧ ∀ v vs, FoldC (evalPt x) (mkDag tag sq) [] = some (v :: vs) → 0 < v := by
  induction t generalizing lo hi with
  | sym i j =>
    dsimp only [checkTree] at hchk
    rw [Bool.and_eq_true] at hchk
    have hlt : cqrToR (hi j) < cqrToR (lo i) :=
      cqr_lt_iff hchk.2
    have hi_le := (hx i).1
    have hj_le := (hx j).2
    have hij : x i ≤ x j := by
      cases sm with
      | none => simp [symAllowed] at hchk
      | ord12 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h0d : 0 < d := by omega
        have h1d : 1 < d := by omega
        have h0 : i = ⟨0, h0d⟩ := Fin.ext hchk.1.1
        have h1 : j = ⟨1, h1d⟩ := Fin.ext hchk.1.2
        rw [h0, h1]; exact hsym h0d h1d
      | ord23 =>
        simp only [symAllowed, Bool.and_eq_true, beq_iff_eq] at hchk
        have h1d : 1 < d := by omega
        have h2d : 2 < d := by omega
        have h1 : i = ⟨1, h1d⟩ := Fin.ext hchk.1.1
        have h2 : j = ⟨2, h2d⟩ := Fin.ext hchk.1.2
        rw [h1, h2]; exact hsym h1d h2d
      | ord123 =>
        simp only [symAllowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hchk
        rcases hchk.1 with ⟨hi0, hj1⟩ | ⟨hi1, hj2⟩
        · have h0d : 0 < d := by omega
          have h1d : 1 < d := by omega
          have h0 : i = ⟨0, h0d⟩ := Fin.ext hi0
          have h1 : j = ⟨1, h1d⟩ := Fin.ext hj1
          rw [h0, h1]; exact hsym.1 h0d h1d
        · have h1d : 1 < d := by omega
          have h2d : 2 < d := by omega
          have h1 : i = ⟨1, h1d⟩ := Fin.ext hi1
          have h2 : j = ⟨2, h2d⟩ := Fin.ext hj2
          rw [h1, h2]; exact hsym.2 h1d h2d
    linarith
  | leaf tag _ _ sq =>
    dsimp only [checkTree] at hchk
    dsimp only [treeTagsOK] at htags
    exact ⟨tag, sq, htags, fun v vs hpt => coreLeaf_pos lo hi (mkDag tag sq) hchk x hx hpt⟩
  | split axis mid l r ihl ihr =>
    dsimp only [checkTree] at hchk
    dsimp only [treeTagsOK] at htags
    rw [Bool.and_eq_true] at hchk htags
    rcases le_total (x axis) (cqrToR mid) with hle | hge
    · refine ihl lo (updFin hi axis mid) hchk.1 htags.1 (fun i => ?_)
      unfold updFin; by_cases h : i = axis
      · subst h; rw [if_pos rfl]; exact ⟨(hx i).1, hle⟩
      · rw [if_neg h]; exact hx i
    · refine ihr (updFin lo axis mid) hi hchk.2 htags.2 (fun i => ?_)
      unfold updFin; by_cases h : i = axis
      · subst h; rw [if_pos rfl]; exact ⟨hge, (hx i).2⟩
      · rw [if_neg h]; exact hx i

private theorem stripB_tags : treeTagsOK (fun tg => tg == 0) Cert7796StripB.tree = true := by
  decide +kernel

private theorem poly1V2_tags : treeTagsOK (fun tg => tg == 0 || tg == 2) Cert7796Poly1V2.tree = true := by
  decide +kernel

private theorem poly2V2_tags : treeTagsOK (fun tg => tg == 0 || tg == 2) Cert7796Poly2V2.tree = true := by
  decide +kernel

/-! ## 2. `mainEstimate_7796879304_proved` -/

private theorem d4_2_7796_pos {y1 y2 y3 x4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (hx4 : 8 ≤ x4 ∧ x4 ≤ 16) :
    0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) 4 4 x4 := by
  have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 4 4 4 8 16 = true := by decide +kernel
  have h := deltaX4_gt_of_boxQ hchk
    (x1 := y2*y2) (x2 := y3*y3) (x3 := y1*y1) (x4 := 4) (x5 := 4) (x6 := x4)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
  simpa using h

private theorem d4_3_7796_pos {y1 y2 y3 x4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (hx4 : 8 ≤ x4 ∧ x4 ≤ 16) :
    0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) 4 x4 4 := by
  have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 4 8 16 4 4 = true := by decide +kernel
  have h := deltaX4_gt_of_boxQ hchk
    (x1 := y3*y3) (x2 := y1*y1) (x3 := y2*y2) (x4 := 4) (x5 := x4) (x6 := 4)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num, by norm_num⟩
  simpa using h

private theorem tauResidualX_t11_swap23 (x1 x2 x3 x4 : ℝ) :
    tauResidualX_t11 x1 x3 x2 x4 4 4 = tauResidualX_t11 x1 x2 x3 x4 4 4 := by
  unfold tauResidualX_t11 rotate2_t11 rotate3_t11
    rhazimXDivSqrtdeltaPosbranch_t11 dihXDivSqrtdeltaPosbranch_t11
  have hd1 : deltaX x1 x3 x2 x4 4 4 = deltaX x1 x2 x3 x4 4 4 := by unfold deltaX; ring
  have hd2 : deltaX x3 x2 x1 4 4 x4 = deltaX x3 x1 x2 4 x4 4 := by unfold deltaX; ring
  have hd3 : deltaX x2 x1 x3 4 x4 4 = deltaX x2 x3 x1 4 4 x4 := by unfold deltaX; ring
  have h41 : deltaX4 x1 x3 x2 x4 4 4 = deltaX4 x1 x2 x3 x4 4 4 := by unfold deltaX4; ring
  have h42 : deltaX4 x3 x2 x1 4 4 x4 = deltaX4 x3 x1 x2 4 x4 4 := by unfold deltaX4; ring
  have h43 : deltaX4 x2 x1 x3 4 x4 4 = deltaX4 x2 x3 x1 4 4 x4 := by unfold deltaX4; ring
  rw [hd1, hd2, hd3, h41, h42, h43]; ring

private theorem dpade1_pos_at {y1 y2 y3 s : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h23 : y2 ≤ y3)
    (hs : 0 ≤ s ∧ s ≤ 0.34)
    (hD : 0 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((l4_7796 y1 y2 y3 + s) * (l4_7796 y1 y2 y3 + s)) 4 4) :
    0 < dpade1T1 y1 y2 y3 ((l4_7796 y1 y2 y3 + s) * (l4_7796 y1 y2 y3 + s)) +
        dpade1T2 y1 y2 y3 ((l4_7796 y1 y2 y3 + s) * (l4_7796 y1 y2 y3 + s)) +
        dpade1T2 y1 y3 y2 ((l4_7796 y1 y2 y3 + s) * (l4_7796 y1 y2 y3 + s)) := by
  set y4 := l4_7796 y1 y2 y3 + s
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x4 := y4 * y4
  set d := deltaX x1 x2 x3 x4 4 4
  set d4_1 := deltaX4 x1 x2 x3 x4 4 4
  set d4_2 := deltaX4 x2 x3 x1 4 4 x4
  set d4_3 := deltaX4 x3 x1 x2 4 x4 4
  have hl4_lo : (2.83 : ℝ) ≤ l4_7796 y1 y2 y3 := by unfold l4_7796; linarith
  have hl4_hi : l4_7796 y1 y2 y3 ≤ (3.73 : ℝ) := by unfold l4_7796; linarith
  have hx4_ge_l4 : l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3 ≤ x4 := by dsimp [x4, y4]; nlinarith
  have hd41_neg : d4_1 < 0 := by
    have h0 := deltaX4_l4_7796_neg h1 h2 h3
    have hlin : d4_1 = deltaX4 x1 x2 x3 (l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) 4 4 -
        2 * x1 * (x4 - l4_7796 y1 y2 y3 * l4_7796 y1 y2 y3) := by
      dsimp [d4_1, x1, x2, x3]; unfold deltaX4; ring
    have hx1_pos : 0 < x1 := by dsimp [x1]; nlinarith
    nlinarith
  have hx4_box : 8 ≤ x4 ∧ x4 ≤ 17 := by dsimp [x4, y4]; constructor <;> nlinarith
  have hd42_pos : 0 < d4_2 := by
    have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 4 4 4 8 17 = true := by decide +kernel
    have h := deltaX4_gt_of_boxQ hchk
      (x1 := y2*y2) (x2 := y3*y3) (x3 := y1*y1) (x4 := 4) (x5 := 4) (x6 := x4)
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
    simpa [d4_2, x1, x2, x3] using h
  have hd43_pos : 0 < d4_3 := by
    have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 4 8 17 4 4 = true := by decide +kernel
    have h := deltaX4_gt_of_boxQ hchk
      (x1 := y3*y3) (x2 := y1*y1) (x3 := y2*y2) (x4 := 4) (x5 := x4) (x6 := 4)
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num, by norm_num⟩
    simpa [d4_3, x1, x2, x3] using h
  have hQ1_pos : 0 < 15 * (d4_1 * d4_1) + 36 * (x1 * d) := by
    have hx1_nn : 0 ≤ x1 := mul_self_nonneg y1
    nlinarith [mul_self_pos.mpr hd41_neg.ne, mul_nonneg hx1_nn hD]
  have hD2_pos : 0 < 3 * (d4_2 * d4_2) + 4 * (x2 * d) := by
    have hx2_nn : 0 ≤ x2 := mul_self_nonneg y2
    nlinarith [mul_self_pos.mpr hd42_pos.ne', mul_nonneg hx2_nn hD]
  have hD3_pos : 0 < 3 * (d4_3 * d4_3) + 4 * (x3 * d) := by
    have hx3_nn : 0 ≤ x3 := mul_self_nonneg y3
    nlinarith [mul_self_pos.mpr hd43_pos.ne', mul_nonneg hx3_nn hD]
  -- 1. Poly1V2: dpade1T1 > 0.002 + 0.002*(y1 - 2)
  have ht1 : (0.002 : ℝ) + 0.002 * (y1 - 2) < dpade1T1 y1 y2 y3 x4 := by
    obtain ⟨tag, sq, htg, hpos⟩ := checkTree_sound_tags mk7796Poly1Dag4D .ord23
      Cert7796Poly1V2.rootLo Cert7796Poly1V2.rootHi Cert7796Poly1V2.tree (fun tg => tg == 0 || tg == 2)
      Cert7796Poly1V2.cert_ok poly1V2_tags ![y1, y2, y3, s]
      (by intro i; fin_cases i <;> (dsimp [Cert7796Poly1V2.rootLo, Cert7796Poly1V2.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
      (by intro _ _; exact h23)
    obtain ⟨rs, hev⟩ := eval_mk7796Poly1Dag4D tag sq y1 y2 y3 s
    have hcert := hpos _ rs hev
    simp only [Bool.or_eq_true, beq_iff_eq] at htg
    rcases htg with rfl | rfl
    · unfold dpade1T1
      have hden_pos : 0 < (d4_1 * d4_1) * ((15 * (d4_1 * d4_1) + 36 * (x1 * d)) * (15 * (d4_1 * d4_1) + 36 * (x1 * d))) :=
        mul_pos (mul_self_pos.mpr hd41_neg.ne) (mul_pos hQ1_pos hQ1_pos)
      rw [lt_div_iff₀ hden_pos]
      exact sub_pos.mp hcert
    · have hneg : 0 < -d := hcert
      linarith
  -- 2. Poly2V2 at (y1, y2, y3, s): dpade1T2 y1 y2 y3 > -(0.001 + 0.001*(y1-2) + 0.0005*(y2-y3))
  have hpoly2 : ∀ u2 u3 : ℝ, (2 ≤ u2 ∧ u2 ≤ 2.52) → (2 ≤ u3 ∧ u3 ≤ 2.52) →
      l4_7796 y1 u2 u3 = l4_7796 y1 y2 y3 →
      0 ≤ deltaX (y1 * y1) (u2 * u2) (u3 * u3) ((l4_7796 y1 u2 u3 + s) * (l4_7796 y1 u2 u3 + s)) 4 4 →
      0 < 3 * (deltaX4 (u2 * u2) (u3 * u3) (y1 * y1) 4 4 ((l4_7796 y1 u2 u3 + s) * (l4_7796 y1 u2 u3 + s)) *
               deltaX4 (u2 * u2) (u3 * u3) (y1 * y1) 4 4 ((l4_7796 y1 u2 u3 + s) * (l4_7796 y1 u2 u3 + s))) +
          4 * (u2 * u2 * deltaX (y1 * y1) (u2 * u2) (u3 * u3) ((l4_7796 y1 u2 u3 + s) * (l4_7796 y1 u2 u3 + s)) 4 4) →
      -((0.001 : ℝ) + 0.001 * (y1 - 2) + 0.0005 * (u2 - u3)) < dpade1T2 y1 u2 u3 x4 := by
    intro u2 u3 hu2 hu3 hl4eq hDu hD2u
    obtain ⟨tag, sq, htg, hpos⟩ := checkTree_sound_tags mk7796Poly2Dag4D .none
      Cert7796Poly2V2.rootLo Cert7796Poly2V2.rootHi Cert7796Poly2V2.tree (fun tg => tg == 0 || tg == 2)
      Cert7796Poly2V2.cert_ok poly2V2_tags ![y1, u2, u3, s]
      (by intro i; fin_cases i <;> (dsimp [Cert7796Poly2V2.rootLo, Cert7796Poly2V2.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
      trivial
    obtain ⟨rs, hev⟩ := eval_mk7796Poly2Dag4D tag sq y1 u2 u3 s
    have hcert := hpos _ rs hev
    simp only [Bool.or_eq_true, beq_iff_eq] at htg
    rcases htg with rfl | rfl
    · unfold dpade1T2
      have hx4u : (l4_7796 y1 u2 u3 + s) * (l4_7796 y1 u2 u3 + s) = x4 := by rw [hl4eq]
      rw [hx4u] at hD2u
      have hden_pos : 0 < (3 * (deltaX4 (u2 * u2) (u3 * u3) (y1 * y1) 4 4 x4 *
          deltaX4 (u2 * u2) (u3 * u3) (y1 * y1) 4 4 x4) +
          4 * (u2 * u2 * deltaX (y1 * y1) (u2 * u2) (u3 * u3) x4 4 4)) *
          (3 * (deltaX4 (u2 * u2) (u3 * u3) (y1 * y1) 4 4 x4 *
          deltaX4 (u2 * u2) (u3 * u3) (y1 * y1) 4 4 x4) +
          4 * (u2 * u2 * deltaX (y1 * y1) (u2 * u2) (u3 * u3) x4 4 4)) := mul_pos hD2u hD2u
      rw [lt_div_iff₀ hden_pos, neg_mul, neg_lt_iff_pos_add]
      rw [← hx4u]
      exact hcert
    · have hneg : 0 < -deltaX (y1 * y1) (u2 * u2) (u3 * u3) ((l4_7796 y1 u2 u3 + s) * (l4_7796 y1 u2 u3 + s)) 4 4 := hcert
      linarith
  have ht2 := hpoly2 y2 y3 h2 h3 rfl hD hD2_pos
  have hl4_sym : l4_7796 y1 y3 y2 = l4_7796 y1 y2 y3 := by unfold l4_7796; ring
  have hD_sym : 0 ≤ deltaX (y1 * y1) (y3 * y3) (y2 * y2) ((l4_7796 y1 y3 y2 + s) * (l4_7796 y1 y3 y2 + s)) 4 4 := by
    rw [hl4_sym]; have : deltaX (y1*y1) (y3*y3) (y2*y2) x4 4 4 = d := by dsimp [d, x1, x2, x3]; unfold deltaX; ring
    dsimp [x4, y4] at this; linarith
  have hD3_sym : 0 < 3 * (deltaX4 (y3 * y3) (y2 * y2) (y1 * y1) 4 4 ((l4_7796 y1 y3 y2 + s) * (l4_7796 y1 y3 y2 + s)) *
      deltaX4 (y3 * y3) (y2 * y2) (y1 * y1) 4 4 ((l4_7796 y1 y3 y2 + s) * (l4_7796 y1 y3 y2 + s))) +
      4 * (y3 * y3 * deltaX (y1 * y1) (y3 * y3) (y2 * y2) ((l4_7796 y1 y3 y2 + s) * (l4_7796 y1 y3 y2 + s)) 4 4) := by
    rw [hl4_sym]
    have e1 : deltaX4 (y3*y3) (y2*y2) (y1*y1) 4 4 x4 = d4_3 := by dsimp [d4_3, x1, x2, x3]; unfold deltaX4; ring
    have e2 : deltaX (y1*y1) (y3*y3) (y2*y2) x4 4 4 = d := by dsimp [d, x1, x2, x3]; unfold deltaX; ring
    dsimp [x4, y4] at e1 e2; rw [e1, e2]; exact hD3_pos
  have ht3 := hpoly2 y3 y2 h3 h2 hl4_sym hD_sym hD3_sym
  linarith

private theorem deltaX_ear_lt_of_lt {s1 a b u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v)
    (hd1 : 0 < -deltaX4 s1 (a * a) (b * b) (u * u) 4 4)
    (hd2 : 0 < -deltaX4 s1 (a * a) (b * b) (v * v) 4 4) :
    deltaX s1 (a * a) (b * b) (v * v) 4 4 < deltaX s1 (a * a) (b * b) (u * u) 4 4 := by
  have hquad : deltaX s1 (a * a) (b * b) (v * v) 4 4 - deltaX s1 (a * a) (b * b) (u * u) 4 4 =
      (v * v - u * u) *
      (deltaX4 s1 (a * a) (b * b) (v * v) 4 4 + deltaX4 s1 (a * a) (b * b) (u * u) 4 4) / 2 := by
    unfold deltaX deltaX4; ring
  have hsq : u * u < v * v := by nlinarith
  nlinarith

private theorem mainEstimate_7796879304_ord {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h23 : y2 ≤ y3)
    (h4 : 3.01 ≤ y4 ∧ y4 ≤ 3.915)
    (hD0 : 0 ≤ deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4)
    (hD80 : deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 ≤ 80) :
    tauResidualX_t11 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 > muY_t11 y1 y2 y3 := by
  set l4 := l4_7796 y1 y2 y3
  have hl4_lo : (2.83 : ℝ) ≤ l4 := by dsimp [l4]; unfold l4_7796; linarith
  have hl4_hi : l4 ≤ (3.73 : ℝ) := by dsimp [l4]; unfold l4_7796; linarith
  -- Step 1: show l4 ≤ y4 ≤ l4 + 0.34
  have hl4_le : l4 ≤ y4 := by
    rcases le_total l4 3.01 with hle | hge
    · linarith
    · by_contra hlt; push Not at hlt
      have hd_l4 := delta_l4_7796_gt_80 h1 h2 h3
      have hneg_y4 : 0 < -deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 := by
        have := deltaX4_44_neg (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := y4*y4)
          (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
        linarith
      have hneg_l4 : 0 < -deltaX4 (y1*y1) (y2*y2) (y3*y3) (l4*l4) 4 4 := by
        have := deltaX4_l4_7796_neg h1 h2 h3; linarith
      have hdec := deltaX_ear_lt_of_lt (s1 := y1*y1) (a := y2) (b := y3) (by linarith) hlt hneg_y4 hneg_l4
      linarith
  have hy4_le : y4 ≤ l4 + 0.34 := by
    by_contra hlt; push Not at hlt
    have hd_h4 := delta_h4_7796_lt_0 h1 h2 h3
    have hneg_h4 : 0 < -deltaX4 (y1*y1) (y2*y2) (y3*y3) ((l4+0.34)*(l4+0.34)) 4 4 := by
      have := deltaX4_44_neg (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := (l4+0.34)*(l4+0.34))
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      linarith
    have hneg_y4 : 0 < -deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 := by
      have := deltaX4_44_neg (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := y4*y4)
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      linarith
    have hdec := deltaX_ear_lt_of_lt (s1 := y1*y1) (a := y2) (b := y3) (by linarith) hlt hneg_h4 hneg_y4
    linarith
  -- Step 2: pade1X(l4^2) ≤ pade1X(y4^2) via monotoneOn_of_deriv_nonneg
  have hhd_at : ∀ z ∈ Set.Icc (l4 * l4) (y4 * y4),
      HasDerivAt (fun t => pade1X y1 y2 y3 t)
        (dpade1T1 y1 y2 y3 z + dpade1T2 y1 y2 y3 z + dpade1T2 y1 y3 y2 z) z ∧
      0 < dpade1T1 y1 y2 y3 z + dpade1T2 y1 y2 y3 z + dpade1T2 y1 y3 y2 z := by
    intro z hz
    set w := Real.sqrt z
    have hz_pos : 0 < z := by nlinarith [hz.1]
    have hw_sq : w * w = z := Real.mul_self_sqrt hz_pos.le
    have hw_lo : l4 ≤ w := by
      have h1' : Real.sqrt (l4 * l4) ≤ Real.sqrt z := Real.sqrt_le_sqrt hz.1
      rwa [Real.sqrt_mul_self (by linarith)] at h1'
    have hw_hi : w ≤ y4 := by
      have h1' : Real.sqrt z ≤ Real.sqrt (y4 * y4) := Real.sqrt_le_sqrt hz.2
      rwa [Real.sqrt_mul_self (by linarith)] at h1'
    set s := w - l4
    have hs : 0 ≤ s ∧ s ≤ 0.34 := ⟨by linarith, by linarith⟩
    have hw_eq : l4_7796 y1 y2 y3 + s = w := by dsimp [s, l4]; ring
    have hd41_neg : deltaX4 (y1*y1) (y2*y2) (y3*y3) z 4 4 < 0 := by
      have h0 := deltaX4_l4_7796_neg h1 h2 h3
      have hlin : deltaX4 (y1*y1) (y2*y2) (y3*y3) z 4 4 =
          deltaX4 (y1*y1) (y2*y2) (y3*y3) (l4*l4) 4 4 - 2 * (y1*y1) * (z - l4*l4) := by
        unfold deltaX4; ring
      have hx1_pos : 0 < y1 * y1 := by nlinarith
      nlinarith [hz.1]
    have hDz : 0 ≤ deltaX (y1*y1) (y2*y2) (y3*y3) z 4 4 := by
      rcases eq_or_lt_of_le hw_hi with rfl | hlt
      · rwa [hw_sq] at hD0
      · have hneg_w : 0 < -deltaX4 (y1*y1) (y2*y2) (y3*y3) (w*w) 4 4 := by rw [hw_sq]; linarith
        have hneg_y4 : 0 < -deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 := by
          have := deltaX4_44_neg (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := y4*y4)
            (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
          linarith
        have hdec := deltaX_ear_lt_of_lt (s1 := y1*y1) (a := y2) (b := y3) (by linarith) hlt hneg_w hneg_y4
        rw [hw_sq] at hdec; linarith
    have hz_box : 8 ≤ z ∧ z ≤ 16 := ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
    have hd42_pos := d4_2_7796_pos h1 h2 h3 hz_box
    have hd43_pos := d4_3_7796_pos h1 h2 h3 hz_box
    have hQ1_ne : 15 * (deltaX4 (y1*y1) (y2*y2) (y3*y3) z 4 4 * deltaX4 (y1*y1) (y2*y2) (y3*y3) z 4 4) +
        36 * (y1*y1 * deltaX (y1*y1) (y2*y2) (y3*y3) z 4 4) ≠ 0 := by
      have : 0 < 15 * (deltaX4 (y1*y1) (y2*y2) (y3*y3) z 4 4 * deltaX4 (y1*y1) (y2*y2) (y3*y3) z 4 4) +
          36 * (y1*y1 * deltaX (y1*y1) (y2*y2) (y3*y3) z 4 4) := by
        nlinarith [mul_self_pos.mpr hd41_neg.ne, mul_nonneg (mul_self_nonneg y1) hDz]
      exact this.ne'
    have hD2_ne : 3 * (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 z * deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 z) +
        4 * (y2*y2 * deltaX (y1*y1) (y2*y2) (y3*y3) z 4 4) ≠ 0 := by
      have : 0 < 3 * (deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 z * deltaX4 (y2*y2) (y3*y3) (y1*y1) 4 4 z) +
          4 * (y2*y2 * deltaX (y1*y1) (y2*y2) (y3*y3) z 4 4) := by
        nlinarith [mul_self_pos.mpr hd42_pos.ne', mul_nonneg (mul_self_nonneg y2) hDz]
      exact this.ne'
    have hD3_ne : 3 * (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 z 4 * deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 z 4) +
        4 * (y3*y3 * deltaX (y1*y1) (y2*y2) (y3*y3) z 4 4) ≠ 0 := by
      have : 0 < 3 * (deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 z 4 * deltaX4 (y3*y3) (y1*y1) (y2*y2) 4 z 4) +
          4 * (y3*y3 * deltaX (y1*y1) (y2*y2) (y3*y3) z 4 4) := by
        nlinarith [mul_self_pos.mpr hd43_pos.ne', mul_nonneg (mul_self_nonneg y3) hDz]
      exact this.ne'
    refine ⟨hasDerivAt_pade1X y1 y2 y3 z hd41_neg.ne hQ1_ne hD2_ne hD3_ne, ?_⟩
    have hdp := dpade1_pos_at h1 h2 h3 h23 hs (by rw [hw_eq, hw_sq]; exact hDz)
    rw [hw_eq, hw_sq] at hdp; exact hdp
  have hmono : MonotoneOn (fun t => pade1X y1 y2 y3 t) (Set.Icc (l4 * l4) (y4 * y4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z hz; exact (hhd_at z hz).1.continuousAt.continuousWithinAt
    · intro z hz; exact (hhd_at z (interior_subset hz)).1.differentiableAt.differentiableWithinAt
    · intro z hz
      have h := hhd_at z (interior_subset hz)
      rw [h.1.deriv]; exact h.2.le
  have hl4_sq_le : l4 * l4 ≤ y4 * y4 := by nlinarith
  have hpade_le : pade1X y1 y2 y3 (l4 * l4) ≤ pade1X y1 y2 y3 (y4 * y4) :=
    hmono ⟨le_rfl, hl4_sq_le⟩ ⟨hl4_sq_le, le_rfl⟩ hl4_sq_le
  -- Step 3: pade1X(l4^2) > muY via Cert7796StripB (tag = 0 only!)
  have hstrip : muY_t11 y1 y2 y3 < pade1X y1 y2 y3 (l4 * l4) := by
    obtain ⟨tag, sq, htg, hpos⟩ := checkTree_sound_tags
      (mkPade1Dag3D ⟨⟨56, 24⟩, ⟨-31, 49⟩, ⟨27, 49⟩, ⟨27, 49⟩⟩ ⟨⟨597, 2499⟩, ⟨-7, 99⟩, ⟨-1, 99⟩, ⟨-1, 99⟩⟩)
      .ord23 Cert7796StripB.rootLo Cert7796StripB.rootHi Cert7796StripB.tree (fun tg => tg == 0)
      Cert7796StripB.cert_ok stripB_tags ![y1, y2, y3]
      (by intro i; fin_cases i <;> (dsimp [Cert7796StripB.rootLo, Cert7796StripB.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
      (by intro _ _; exact h23)
    simp only [beq_iff_eq] at htg; subst htg
    obtain ⟨rs, hev⟩ := eval_mkPade1Dag3D
      ⟨⟨56, 24⟩, ⟨-31, 49⟩, ⟨27, 49⟩, ⟨27, 49⟩⟩ ⟨⟨597, 2499⟩, ⟨-7, 99⟩, ⟨-1, 99⟩, ⟨-1, 99⟩⟩
      0 sq y1 y2 y3
    have hcert := hpos _ rs hev
    have hL4eq : evalAff3 ⟨⟨56, 24⟩, ⟨-31, 49⟩, ⟨27, 49⟩, ⟨27, 49⟩⟩ y1 y2 y3 = l4 := by
      dsimp [l4]; unfold evalAff3 l4_7796 cqrToR; norm_num; ring
    have hMueq : evalAff3 ⟨⟨597, 2499⟩, ⟨-7, 99⟩, ⟨-1, 99⟩, ⟨-1, 99⟩⟩ y1 y2 y3 = muY_t11 y1 y2 y3 := by
      unfold evalAff3 muY_t11 cqrToR; norm_num; ring
    have hcert' : 0 < pade1X y1 y2 y3 (evalAff3 ⟨⟨56, 24⟩, ⟨-31, 49⟩, ⟨27, 49⟩, ⟨27, 49⟩⟩ y1 y2 y3 *
        evalAff3 ⟨⟨56, 24⟩, ⟨-31, 49⟩, ⟨27, 49⟩, ⟨27, 49⟩⟩ y1 y2 y3) -
        evalAff3 ⟨⟨597, 2499⟩, ⟨-7, 99⟩, ⟨-1, 99⟩, ⟨-1, 99⟩⟩ y1 y2 y3 := hcert
    rw [hL4eq, hMueq] at hcert'
    linarith
  -- Step 4: tauResidualX_t11 ≥ pade1X(y4^2) > muY_t11
  have hd41_y4 : deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 < 0 :=
    deltaX4_44_neg (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have hd42_y4 := d4_2_7796_pos (x4 := y4 * y4) h1 h2 h3 ⟨by nlinarith, by nlinarith⟩
  have hd43_y4 := d4_3_7796_pos (x4 := y4 * y4) h1 h2 h3 ⟨by nlinarith, by nlinarith⟩
  have hge := tauResidualX_ge_pade1 h1.1 h2.1 h3.1 hD0 hd41_y4 hd42_y4 hd43_y4
  linarith

theorem mainEstimate_7796879304_proved : mainEstimate_7796879304 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h1l' : (2 : ℝ) ≤ y1 := by norm_num at h1l ⊢; linarith
  have hy5 : y5 = 2 := by linarith
  have hy6 : y6 = 2 := by linarith
  subst hy5; subst hy6
  by_cases hD0 : deltaY y1 y2 y3 y4 2 2 < 0
  · exact Or.inl hD0
  · by_cases hD80 : deltaY y1 y2 y3 y4 2 2 > 80
    · exact Or.inr (Or.inl hD80)
    · right; right
      push Not at hD0 hD80
      have hD0' : 0 ≤ deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 := by
        unfold deltaY at hD0; norm_num at hD0 ⊢; exact hD0
      have hD80' : deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 ≤ 80 := by
        unfold deltaY at hD80; norm_num at hD80 ⊢; exact hD80
      have hrhs : (0.012 : ℝ) + 0.07 * (2.52 - y1) + 0.01 * (2.52 * 2 - y2 - y3) = muY_t11 y1 y2 y3 := by
        unfold muY_t11; ring
      rw [hrhs]
      unfold yOfX
      have h4 : (2 : ℝ) * 2 = 4 := by norm_num
      rw [h4]
      rcases le_total y2 y3 with h23 | h32
      · exact mainEstimate_7796879304_ord ⟨h1l', h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ h23 ⟨h4l, h4h⟩ hD0' hD80'
      · have hD0s : 0 ≤ deltaX (y1*y1) (y3*y3) (y2*y2) (y4*y4) 4 4 := by
          have : deltaX (y1*y1) (y3*y3) (y2*y2) (y4*y4) 4 4 = deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 := by unfold deltaX; ring
          linarith
        have hD80s : deltaX (y1*y1) (y3*y3) (y2*y2) (y4*y4) 4 4 ≤ 80 := by
          have : deltaX (y1*y1) (y3*y3) (y2*y2) (y4*y4) 4 4 = deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) 4 4 := by unfold deltaX; ring
          linarith
        have h := mainEstimate_7796879304_ord ⟨h1l', h1h⟩ ⟨h3l, h3h⟩ ⟨h2l, h2h⟩ h32 ⟨h4l, h4h⟩ hD0s hD80s
        rw [tauResidualX_t11_swap23, show muY_t11 y1 y3 y2 = muY_t11 y1 y2 y3 by unfold muY_t11; ring] at h
        exact h

/-! ## 3. `mainEstimate_5202826650_a_proved` (0-leaf corollary of `7796879304` + `2314572187`!) -/

theorem mainEstimate_5202826650_a_proved : mainEstimate_5202826650_a := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy1 : y1 = 2.52 := by linarith
  have hy5 : y5 = 2 := by linarith
  have hy6 : y6 = 2 := by linarith
  subst hy1; subst hy5; subst hy6
  by_cases hD0 : deltaY 2.52 y2 y3 y4 2 2 < 0
  · exact Or.inr hD0
  · left
    push Not at hD0
    have hmu_pos : 0 < muY_t11 2.52 y2 y3 := by unfold muY_t11; linarith
    by_cases hD80 : deltaY 2.52 y2 y3 y4 2 2 ≤ 80
    · -- Case 1: 0 ≤ delta ≤ 80 -> direct from mainEstimate_7796879304_proved!
      have h7796 := mainEstimate_7796879304_proved 2.52 y2 y3 y4 2 2
        (by norm_num) (by norm_num) h2l h2h h3l h3h h4l h4h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases h7796 with hlt | hgt | hres
      · linarith
      · linarith
      · have : (0.012 : ℝ) + 0.07 * (2.52 - 2.52) + 0.01 * (2.52 * 2 - y2 - y3) = muY_t11 2.52 y2 y3 := by
          unfold muY_t11; ring
        linarith
    · -- Case 2: delta > 80 -> taum > taud = √Δ * muY > 0 (from mainEstimate_2314572187_proved)!
      push Not at hD80
      have h2314 := mainEstimate_2314572187_proved 2.52 y2 y3 y4 2 2
        (by norm_num) (by norm_num) h2l h2h h3l h3h h4l h4h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases h2314 with hgt | hlt
      · have hD_pos : 0 < deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
          unfold deltaY at hD80; norm_num at hD80 ⊢; linarith
        have hsD_pos : 0 < Real.sqrt (deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) :=
          Real.sqrt_pos.mpr hD_pos
        have hd1 : deltaX4 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 < 0 :=
          deltaX4_44_neg (by norm_num) (by norm_num) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
        have hd2 := d4_2_7796_pos (y1 := 2.52) (x4 := y4 * y4) ⟨by norm_num, by norm_num⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by nlinarith, by nlinarith⟩
        have hd3 := d4_3_7796_pos (y1 := 2.52) (x4 := y4 * y4) ⟨by norm_num, by norm_num⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by nlinarith, by nlinarith⟩
        have heq := taum_eq_sqrt_mul_tauResidualX_252 (by linarith) (by linarith) hD_pos hd1 hd2 hd3
        have htaud_eq : yOfX taudX_t11 2.52 y2 y3 y4 2 2 =
            Real.sqrt (deltaX (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) * muY_t11 2.52 y2 y3 := by
          unfold yOfX taudX_t11 flatTermX_t11 flatTerm_t11
          rw [Real.sqrt_mul_self (by norm_num), Real.sqrt_mul_self (by linarith), Real.sqrt_mul_self (by linarith)]
          have h4 : (2 : ℝ) * 2 = 4 := by norm_num
          have h2h0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
          rw [h4, h2h0]; ring
        rw [heq, htaud_eq] at hgt
        have hres_pos : 0 < tauResidualX_t11 (2.52 * 2.52) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
          nlinarith [mul_pos hsD_pos hmu_pos]
        unfold yOfX
        have h4 : (2 : ℝ) * 2 = 4 := by norm_num
        rw [h4]; exact hres_pos
      · linarith

/-! ## 4. Kernel-verified negative control for Batch A2a -/

/-- Impossible RHS `10` on `7796StripB` must be rejected (`false`) by Lean's kernel. -/
theorem nc_a2a_bad_7796 :
    checkTree (mkPade1Dag3D ⟨⟨224, 99⟩, ⟨-62, 99⟩, ⟨54, 99⟩, ⟨54, 99⟩⟩ ⟨⟨10, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩)
      .ord23 Cert7796StripB.rootLo Cert7796StripB.rootHi
      (.leaf 0 [⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩]
        ⟨⟨1, 0⟩, ⟨2, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩⟩) = false := by
  decide +kernel

end Kepler.Nli.T11Direct.CloseA2a
