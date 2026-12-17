/-
  Kepler.Text.LP.GeoCore.LpRealEmitBridge — Complete dissolution of U1 finding
  D1 (`piM`/`sol0M`/`spiM`/`r218M`/`s8M` truncation mismatch) across ALL 226
  `FamX` families and ALL archived precisions `3 ≤ p ≤ 7`
  (lane `lp-hlp-ck23-modelsat-w1`, 2026-12-08).

  Main definitions and theorems:
  * `modelOfReal` — the exact true-real-constant model row of every `FamX`
    family (`Real.pi`, `sol0`, `lpConst1 = sol0 / Real.pi`,
    `lpRho218 = 1 + lpConst1 * (9 / 26)`, `Real.sqrt 8` in place of the 5
    truncated rationals `piM`, `sol0M`, `spiM`, `r218M`, `s8M`; identical to
    `modelOfXR` on the 184 exact-rational families).
  * `emitRowDatXR_real_eq_dat` — **0-mismatch rounding identity**: for ALL
    `g : GraphData`, ALL `f : FamX`, ALL `i : Nat`, and ALL `p ∈ {3,4,5,6,7}`,
    `emitRowDatXR (mulOfX f) p (modelOfReal g f i) = rowOfDatX g p f i`.
  * `rowValidOfReal` — **unperturbed real-constant validity**: at ANY
    nonnegative real point `P` (in particular the exact unperturbed geometric
    point `lpGeoPoint`!), satisfying `mSatRX P (modelOfReal g f i)` directly
    implies `rowSatXR P (rowOfDatX g p f i)` for all `3 ≤ p ≤ 7`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpRealConstBounds

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.RealEmit

open Kepler.Text Kepler.Text.LP Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealConst

/-! ## §1 True-real-constant model rows (`modelOfReal`) -/

/-- Exact real-constant model row for all 226 `FamX` families (42 irrational-
constant arms replace `piM`/`sol0M`/`spiM`/`r218M`/`s8M` by true `ℝ` values;
184 exact-rational arms delegate to `modelOfXR`). -/
noncomputable def modelOfReal (g : GraphData) : FamX → Nat → ModelRowXR
  | .inl .azim_sum, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 2 * Real.pi }
  | .inl .azim_sum_neg, i =>
      { lc := (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(2 * Real.pi) }
  | .inl .rhazim_sum, i =>
      { lc := (LpVarX.inl (LpVar.rho (el g i)), -(2 * Real.pi)) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 0 }
  | .inl .rhazim_sum_neg, i =>
      { lc := (LpVarX.inl (LpVar.rho (el g i)), 2 * Real.pi) ::
          (g.nodeDarts (el g i)).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := 0 }
  | .inl .tau_sum3, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 1 * (Real.pi + sol0) }
  | .inl .tau_sum3_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(1 * (Real.pi + sol0)) }
  | .inl .tau_sum4, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 2 * (Real.pi + sol0) }
  | .inl .tau_sum4_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(2 * (Real.pi + sol0)) }
  | .inl .tau_sum5, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 3 * (Real.pi + sol0) }
  | .inl .tau_sum5_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(3 * (Real.pi + sol0)) }
  | .inl .tau_sum6, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (1 : ℝ))),
        rhs := 4 * (Real.pi + sol0) }
  | .inl .tau_sum6_neg, i =>
      { lc := (LpVarX.inl (LpVar.tau i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.rhazim d), (-1 : ℝ))),
        rhs := -(4 * (Real.pi + sol0)) }
  | .inl .sol_sum3, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 1 * Real.pi }
  | .inl .sol_sum3_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(1 * Real.pi) }
  | .inl .sol_sum4, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 2 * Real.pi }
  | .inl .sol_sum4_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(2 * Real.pi) }
  | .inl .sol_sum5, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 3 * Real.pi }
  | .inl .sol_sum5_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(3 * Real.pi) }
  | .inl .sol_sum6, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (-1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (1 : ℝ))),
        rhs := 4 * Real.pi }
  | .inl .sol_sum6_neg, i =>
      { lc := (LpVarX.inl (LpVar.sol i), (1 : ℝ)) :: (pk g i).map (fun d => (LpVarX.inl (LpVar.azim d), (-1 : ℝ))),
        rhs := -(4 * Real.pi) }
  | .inl .rho_def, i =>
      { lc := [(LpVarX.inl (LpVar.rho (el g i)), 1), (LpVarX.inl (LpVar.ln (el g i)), lpConst1)],
        rhs := 1 + lpConst1 }
  | .inl .azim_hi, i => { lc := [(LpVarX.inl (LpVar.azim (dr g i)), 1)], rhs := Real.pi }
  | .inl .rhazim_hi, i => { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1)], rhs := Real.pi + sol0 }
  | .inl .rho_hi, i => { lc := [(LpVarX.inl (LpVar.rho (el g i)), 1)], rhs := 1 + lpConst1 }
  | .inl .RHB, i =>
      { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1), (LpVarX.inl (LpVar.azim (dr g i)), -(1 + lpConst1))],
        rhs := 0 }
  | .RHBHI, i =>
      { lc := [(LpVarX.inl (LpVar.azim (dr g i)), lpRho218), (LpVarX.inl (LpVar.rhazim (dr g i)), -1)],
        rhs := 0 }
  | .RHBLO, i =>
      { lc := [(LpVarX.inl (LpVar.rhazim (dr g i)), 1), (LpVarX.inl (LpVar.azim (dr g i)), -lpRho218)],
        rhs := 0 }
  | .azim2_hi, i => { lc := [(LpVarX.azim2 (dr g i), 1)], rhs := Real.pi }
  | .azim3_hi, i => { lc := [(LpVarX.azim3 (dr g i), 1)], rhs := Real.pi }
  | .rho_def_neg, i =>
      { lc := [(LpVarX.inl (LpVar.rho (el g i)), -1), (LpVarX.inl (LpVar.ln (el g i)), -lpConst1)],
        rhs := -(1 + lpConst1) }
  | .sol_hi, i => { lc := [(LpVarX.inl (LpVar.sol i), 1)], rhs := 4 * Real.pi }
  | .yy12, i => { lc := [(LpVarX.inl (LpVar.y4 (dk g 3 i)), -1)], rhs := -Real.sqrt 8 }
  | .yy15, i => { lc := [(LpVarX.inl (LpVar.y4 (dk g 3 i)), 1)], rhs := Real.sqrt 8 }
  | .crossdiag, i => { lc := (modelOfXR g .crossdiag i).lc, rhs := (-126951 / 25000 : ℝ) + Real.sqrt 8 }
  | .yapex_sup_flat, i => { lc := (modelOfXR g .yapex_sup_flat i).lc, rhs := (-799 / 100 : ℝ) + (11 / 4 : ℝ) * Real.sqrt 8 }
  | .ineq73, i => { lc := (modelOfXR g .ineq73 i).lc, rhs := (-5687 / 2500 : ℝ) + (-149 / 200 : ℝ) * Real.sqrt 8 }
  | .ineq74, i => { lc := (modelOfXR g .ineq74 i).lc, rhs := (-5687 / 2500 : ℝ) + (-149 / 200 : ℝ) * Real.sqrt 8 }
  | .ineq82, i => { lc := (modelOfXR g .ineq82 i).lc, rhs := (-126951 / 25000 : ℝ) + Real.sqrt 8 }
  | .ineq83, i => { lc := (modelOfXR g .ineq83 i).lc, rhs := (2163 / 1000 : ℝ) + (-107 / 100 : ℝ) * Real.sqrt 8 }
  | .ineq84, i => { lc := (modelOfXR g .ineq84 i).lc, rhs := (-7313 / 5000 : ℝ) + (-821 / 1000 : ℝ) * Real.sqrt 8 }
  | .ineq85, i => { lc := (modelOfXR g .ineq85 i).lc, rhs := (6154 / 3125 : ℝ) + (-583 / 8000 : ℝ) * Real.sqrt 8 }
  | .ineq86, i => { lc := (modelOfXR g .ineq86 i).lc, rhs := (21 / 250 : ℝ) + (-583 / 8000 : ℝ) * Real.sqrt 8 }
  | f, i => modelOfXR g f i

/-! ## §2 Congruence helper & per-constant floor/ceil agreement (`p ∈ {3..7}`) -/

private theorem emitRowDatXR_eq_of_parts {mul p : Nat} {m1 m2 : ModelRowXR}
    (hlc : m1.lc.map (fun t => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) =
           m2.lc.map (fun t => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))))
    (hrhs : Int.ceil (m1.rhs * q10R p * q10R (p * mul)) =
            Int.ceil (m2.rhs * q10R p * q10R (p * mul))) :
    emitRowDatXR mul p m1 = emitRowDatXR mul p m2 := by
  unfold emitRowDatXR
  rw [hlc, hrhs]

private def Floor5 (a b q : ℚ) : Prop :=
  ∀ p : Nat, 3 ≤ p → p ≤ 7 →
    Int.floor (a * q10 p) = Int.floor (q * q10 p) ∧
    Int.floor (b * q10 p) = Int.floor (q * q10 p)

private def Ceil5 (mul : Nat) (a b q : ℚ) : Prop :=
  ∀ p : Nat, 3 ≤ p → p ≤ 7 →
    Int.ceil (a * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul)) ∧
    Int.ceil (b * q10 p * q10 (p * mul)) = Int.ceil (q * q10 p * q10 (p * mul))

private theorem floor_of_check5 {x : ℝ} {a b q : ℚ} {p : Nat}
    (hp : 3 ≤ p ∧ p ≤ 7) (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hchk : Floor5 a b q) :
    Int.floor (x * q10R p) = Int.floor ((q : ℝ) * q10R p) := by
  obtain ⟨h1, h2⟩ := hchk p hp.1 hp.2
  exact floor_scale_eq_of_bounds hax hxb h1 h2

private theorem ceil_of_check5 {x : ℝ} {a b q : ℚ} {mul p : Nat}
    (hp : 3 ≤ p ∧ p ≤ 7) (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hchk : Ceil5 mul a b q) :
    Int.ceil (x * q10R p * q10R (p * mul)) = Int.ceil ((q : ℝ) * q10R p * q10R (p * mul)) := by
  obtain ⟨h1, h2⟩ := hchk p hp.1 hp.2
  exact ceil_scale_eq_of_bounds hax hxb h1 h2

macro "prove_fc5" : tactic =>
  `(tactic| (
    intro p h3 h7
    have hp5 : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
    rcases hp5 with h | h | h | h | h <;> subst h <;>
      norm_num [q10, piLoQ, piHiQ, sol0LoQ, sol0HiQ, spiLoQ, spiHiQ,
        r218LoQ, r218HiQ, s8LoQ, s8HiQ, piM, sol0M, spiM, r218M, s8M]))

-- 7 irrational coefficient floor checks (kernel norm_num)
private theorem fl_neg2pi : Floor5 (-2 * piHiQ) (-2 * piLoQ) (-(2 * piM)) := by prove_fc5
private theorem fl_2pi : Floor5 (2 * piLoQ) (2 * piHiQ) (2 * piM) := by prove_fc5
private theorem fl_spi : Floor5 spiLoQ spiHiQ spiM := by prove_fc5
private theorem fl_negspi : Floor5 (-spiHiQ) (-spiLoQ) ((-1) * spiM) := by prove_fc5
private theorem fl_neg1spi : Floor5 (-(1 + spiHiQ)) (-(1 + spiLoQ)) (-(1 + spiM)) := by prove_fc5
private theorem fl_r218 : Floor5 r218LoQ r218HiQ (1 * r218M) := by prove_fc5
private theorem fl_negr218 : Floor5 (-r218HiQ) (-r218LoQ) ((-1) * r218M) := by prove_fc5

-- 32 irrational RHS ceil checks (kernel norm_num)
private theorem cl_1pi : Ceil5 1 piLoQ piHiQ (1 * piM) := by prove_fc5
private theorem cl_n1pi : Ceil5 1 (-piHiQ) (-piLoQ) (-(1 * piM)) := by prove_fc5
private theorem cl_2pi : Ceil5 1 (2 * piLoQ) (2 * piHiQ) (2 * piM) := by prove_fc5
private theorem cl_n2pi : Ceil5 1 (-2 * piHiQ) (-2 * piLoQ) (-(2 * piM)) := by prove_fc5
private theorem cl_3pi : Ceil5 1 (3 * piLoQ) (3 * piHiQ) (3 * piM) := by prove_fc5
private theorem cl_n3pi : Ceil5 1 (-3 * piHiQ) (-3 * piLoQ) (-(3 * piM)) := by prove_fc5
private theorem cl_4pi : Ceil5 1 (4 * piLoQ) (4 * piHiQ) (4 * piM) := by prove_fc5
private theorem cl_n4pi : Ceil5 1 (-4 * piHiQ) (-4 * piLoQ) (-(4 * piM)) := by prove_fc5
private theorem cl_1ps : Ceil5 1 (piLoQ + sol0LoQ) (piHiQ + sol0HiQ) (1 * (piM + sol0M)) := by prove_fc5
private theorem cl_n1ps : Ceil5 1 (-(piHiQ + sol0HiQ)) (-(piLoQ + sol0LoQ)) (-(1 * (piM + sol0M))) := by prove_fc5
private theorem cl_2ps : Ceil5 1 (2 * (piLoQ + sol0LoQ)) (2 * (piHiQ + sol0HiQ)) (2 * (piM + sol0M)) := by prove_fc5
private theorem cl_n2ps : Ceil5 1 (-(2 * (piHiQ + sol0HiQ))) (-(2 * (piLoQ + sol0LoQ))) (-(2 * (piM + sol0M))) := by prove_fc5
private theorem cl_3ps : Ceil5 1 (3 * (piLoQ + sol0LoQ)) (3 * (piHiQ + sol0HiQ)) (3 * (piM + sol0M)) := by prove_fc5
private theorem cl_n3ps : Ceil5 1 (-(3 * (piHiQ + sol0HiQ))) (-(3 * (piLoQ + sol0LoQ))) (-(3 * (piM + sol0M))) := by prove_fc5
private theorem cl_4ps : Ceil5 1 (4 * (piLoQ + sol0LoQ)) (4 * (piHiQ + sol0HiQ)) (4 * (piM + sol0M)) := by prove_fc5
private theorem cl_n4ps : Ceil5 1 (-(4 * (piHiQ + sol0HiQ))) (-(4 * (piLoQ + sol0LoQ))) (-(4 * (piM + sol0M))) := by prove_fc5
private theorem cl_1spi : Ceil5 1 (1 + spiLoQ) (1 + spiHiQ) (1 + spiM) := by prove_fc5
private theorem cl_n1spi : Ceil5 1 (-(1 + spiHiQ)) (-(1 + spiLoQ)) ((-1) + ((-1) * spiM)) := by prove_fc5
private theorem cl_b_pi : Ceil5 0 piLoQ piHiQ piM := by prove_fc5
private theorem cl_b_1pi : Ceil5 0 piLoQ piHiQ (1 * piM) := by prove_fc5
private theorem cl_b_ps : Ceil5 0 (piLoQ + sol0LoQ) (piHiQ + sol0HiQ) (piM + sol0M) := by prove_fc5
private theorem cl_b_1spi : Ceil5 0 (1 + spiLoQ) (1 + spiHiQ) (1 + spiM) := by prove_fc5
private theorem cl_b_4pi : Ceil5 0 (4 * piLoQ) (4 * piHiQ) (4 * piM) := by prove_fc5
private theorem cl_ns8 : Ceil5 1 (-s8HiQ) (-s8LoQ) ((-1) * s8M) := by prove_fc5
private theorem cl_s8 : Ceil5 1 s8LoQ s8HiQ (1 * s8M) := by prove_fc5
private theorem cl_cd : Ceil5 1 (-126951 / 25000 + s8LoQ) (-126951 / 25000 + s8HiQ) ((-126951 / 25000) + 1 * s8M) := by prove_fc5
private theorem cl_yap : Ceil5 1 (-799 / 100 + 11 / 4 * s8LoQ) (-799 / 100 + 11 / 4 * s8HiQ) ((-799 / 100) + 11 / 4 * s8M) := by prove_fc5
private theorem cl_i73 : Ceil5 1 (-5687 / 2500 - 149 / 200 * s8HiQ) (-5687 / 2500 - 149 / 200 * s8LoQ) ((-5687 / 2500) + (-149 / 200) * s8M) := by prove_fc5
private theorem cl_i83 : Ceil5 1 (2163 / 1000 - 107 / 100 * s8HiQ) (2163 / 1000 - 107 / 100 * s8LoQ) ((2163 / 1000) + (-107 / 100) * s8M) := by prove_fc5
private theorem cl_i84 : Ceil5 1 (-7313 / 5000 - 821 / 1000 * s8HiQ) (-7313 / 5000 - 821 / 1000 * s8LoQ) ((-7313 / 5000) + (-821 / 1000) * s8M) := by prove_fc5
private theorem cl_i85 : Ceil5 1 (6154 / 3125 - 583 / 8000 * s8HiQ) (6154 / 3125 - 583 / 8000 * s8LoQ) ((6154 / 3125) + (-583 / 8000) * s8M) := by prove_fc5
private theorem cl_i86 : Ceil5 1 (21 / 250 - 583 / 8000 * s8HiQ) (21 / 250 - 583 / 8000 * s8LoQ) ((21 / 250) + (-583 / 8000) * s8M) := by prove_fc5

/-! ## §3 Main 0-mismatch rounding theorem (`emitRowDatXR_real_eq_dat`) -/

macro "close_rhs_only" cl:ident : tactic =>
  `(tactic| (
    refine emitRowDatXR_eq_of_parts ?_ ?_
    · simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf,
        List.map_cons, List.map_nil, List.map_map, Function.comp_def,
        Rat.cast_neg, Rat.cast_one]
    · dsimp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, mulOfX, mulOf]
      exact ceil_of_check5 ‹_› (by push_cast; linarith [pi_bounds_d20.1, pi_bounds_d20.2,
        sol0_bounds_d18.1, sol0_bounds_d18.2, lpConst1_bounds_d18.1, lpConst1_bounds_d18.2,
        sqrt8_bounds_d18.1, sqrt8_bounds_d18.2])
        (by push_cast; linarith [pi_bounds_d20.1, pi_bounds_d20.2,
        sol0_bounds_d18.1, sol0_bounds_d18.2, lpConst1_bounds_d18.1, lpConst1_bounds_d18.2,
        sqrt8_bounds_d18.1, sqrt8_bounds_d18.2]) $cl))

macro "close_s8_rhs" cl:ident : tactic =>
  `(tactic| (
    refine emitRowDatXR_eq_of_parts rfl ?_
    dsimp only [modelOfReal, modelOfX, castModelXR, mulOfX]
    exact ceil_of_check5 ‹_› (by push_cast; linarith [sqrt8_bounds_d18.1, sqrt8_bounds_d18.2])
      (by push_cast; linarith [sqrt8_bounds_d18.1, sqrt8_bounds_d18.2]) $cl))

/-- **Main D1-Dissolution Theorem**: Across ALL 226 `FamX` families and ALL
archived precisions `3 ≤ p ≤ 7`, outward-rounding the exact real-constant model
row `modelOfReal g f i` produces the **exact same** integer row `rowOfDatX g p f i`
as the truncated rational model row `modelOfX g f i`. -/
theorem emitRowDatXR_real_eq_dat (g : GraphData) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (f : FamX) (i : Nat) :
    emitRowDatXR (mulOfX f) p (modelOfReal g f i) = rowOfDatX g p f i := by
  have hpi := pi_bounds_d20
  have hspi := lpConst1_bounds_d18
  have hr218 := lpRho218_bounds_d18
  simp only [rowOfDatX, ← emitRowDatXR_cast]
  cases f with
  | inl f0 =>
    cases f0 <;> try rfl
    · close_rhs_only cl_2pi
    · close_rhs_only cl_n2pi
    · refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR, liftModel, modelOf])
      simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_map, Function.comp_def, Rat.cast_one]
      congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hpi.2]) (by push_cast; linarith [hpi.1]) fl_neg2pi
    · refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR, liftModel, modelOf])
      simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_map, Function.comp_def, Rat.cast_neg, Rat.cast_one]
      congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hpi.1]) (by push_cast; linarith [hpi.2]) fl_2pi
    · close_rhs_only cl_1ps
    · close_rhs_only cl_n1ps
    · close_rhs_only cl_2ps
    · close_rhs_only cl_n2ps
    · close_rhs_only cl_3ps
    · close_rhs_only cl_n3ps
    · close_rhs_only cl_4ps
    · close_rhs_only cl_n4ps
    · close_rhs_only cl_1pi
    · close_rhs_only cl_n1pi
    · close_rhs_only cl_2pi
    · close_rhs_only cl_n2pi
    · close_rhs_only cl_3pi
    · close_rhs_only cl_n3pi
    · close_rhs_only cl_4pi
    · close_rhs_only cl_n4pi
    · refine emitRowDatXR_eq_of_parts ?_ ?_
      · simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, Rat.cast_one]
        congr 1; congr 1; congr 1; congr 1
        exact floor_of_check5 hp (le_of_lt hspi.1) (le_of_lt hspi.2) fl_spi
      · dsimp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, mulOfX, mulOf]
        exact ceil_of_check5 hp (by push_cast; linarith [hspi.1]) (by push_cast; linarith [hspi.2]) cl_1spi
    · close_rhs_only cl_b_pi
    · close_rhs_only cl_b_ps
    · close_rhs_only cl_b_1spi
    · refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR, liftModel, modelOf])
      simp only [modelOfReal, modelOfX, castModelXR, liftModel, modelOf, List.map_cons, List.map_nil, Rat.cast_one]
      congr 1; congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hspi.2]) (by push_cast; linarith [hspi.1]) fl_neg1spi
  | RHBHI =>
    refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR])
    simp only [modelOfReal, modelOfX, castModelXR, List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one]
    congr 1; congr 1; congr 1
    exact floor_of_check5 hp (le_of_lt hr218.1) (le_of_lt hr218.2) fl_r218
  | RHBLO =>
    refine emitRowDatXR_eq_of_parts ?_ (by simp [modelOfReal, modelOfX, castModelXR])
    simp only [modelOfReal, modelOfX, castModelXR, List.map_cons, List.map_nil, Rat.cast_one]
    congr 1; congr 1; congr 1; congr 1
    exact floor_of_check5 hp (by push_cast; linarith [hr218.2]) (by push_cast; linarith [hr218.1]) fl_negr218
  | azim2_hi => close_rhs_only cl_b_1pi
  | azim3_hi => close_rhs_only cl_b_1pi
  | rho_def_neg =>
    refine emitRowDatXR_eq_of_parts ?_ ?_
    · simp only [modelOfReal, modelOfX, castModelXR, List.map_cons, List.map_nil, Rat.cast_neg, Rat.cast_one]
      congr 1; congr 1; congr 1; congr 1
      exact floor_of_check5 hp (by push_cast; linarith [hspi.2]) (by push_cast; linarith [hspi.1]) fl_negspi
    · dsimp only [modelOfReal, modelOfX, castModelXR, mulOfX]
      exact ceil_of_check5 hp (by push_cast; linarith [hspi.2]) (by push_cast; linarith [hspi.1]) cl_n1spi
  | sol_hi => close_rhs_only cl_b_4pi
  | yy12 => close_rhs_only cl_ns8
  | yy15 => close_rhs_only cl_s8
  | crossdiag => close_s8_rhs cl_cd
  | yapex_sup_flat => close_s8_rhs cl_yap
  | ineq73 => close_s8_rhs cl_i73
  | ineq74 => close_s8_rhs cl_i73
  | ineq82 => close_s8_rhs cl_cd
  | ineq83 => close_s8_rhs cl_i83
  | ineq84 => close_s8_rhs cl_i84
  | ineq85 => close_s8_rhs cl_i85
  | ineq86 => close_s8_rhs cl_i86
  | _ => rfl

/-- **Unperturbed real-constant row validity (replaces `rowValidOfDatXR`)**:
At ANY nonnegative real point `P` (in particular the unperturbed `lpGeoPoint`),
satisfying the true-real-constant model row `modelOfReal g f i` implies
satisfying the `.dat`-emitted integer row `rowOfDatX g p f i` for every
archived precision `3 ≤ p ≤ 7`. -/
theorem rowValidOfReal (g : GraphData) (p : Nat) (hp : 3 ≤ p ∧ p ≤ 7)
    (f : FamX) (i : Nat) (P : LpPointX) (hP : NonnegX P)
    (h : mSatRX P (modelOfReal g f i)) :
    rowSatXR P (rowOfDatX g p f i) := by
  rw [← emitRowDatXR_real_eq_dat g p hp f i]
  exact emitRowDatXR_valid P (modelOfReal g f i) (mulOfX f) p (fun v _ => hP v) h

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.RealEmit
