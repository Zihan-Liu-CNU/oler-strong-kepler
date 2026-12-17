/-
  Kepler.Text.LP.GeoCore.LpModelSatXPerimZ — TRUE supply for the `perimZ`
  split family (lane `hlp-modelsatx-m2-w1`, gap4 wave, 2026-12-10; pure
  addition).

  ## Route (new, does not use the sorry'd `LocalAuto11.LEMMA_5691615370`)

  HOL `perimZ_std` (`lp_ineqs_proofs2-compiled.hl:477`) concludes
  `8.472 ≤ y5 f⁻¹ + y6 f⁻¹ + y5 f + y6 f` from the 4-dart, the two diagonal
  bounds `3 ≤ y4'(d)`, `3 ≤ y4'(f d)` and `E = ESTD V`.  HOL proves it from
  `Lp_details.LEMMA_5691615370` (whose Lean transcription is sorry'd).  Here
  we prove it from **Ptolemy's inequality** for the four quad vertices
  `v, w, u, w'` plus the standard edge bounds:

    |vu| · |ww'| ≤ |vw| · |uw'| + |wu| · |w'v|     (Ptolemy, any ℝ³ points)
    9 ≤ |vu| · |ww'|                                 (the two y4′ guards)
    edges ∈ [2, 2.52],  P := y6+y9+y8+y5 ≤ 8.472
      ⇒ y6·y8 + y9·y5 < 9                           (AM-GM numeric core)

  The numeric core is sharp: `max (y6·y8+y9·y5) = 16 + (8.472-4)² / 4
  = 8.9997 < 9` on the box `[2,2.52]⁴ × {Σ ≤ 8.472}`, so the contradiction
  is `9 ≤ LHS ≤ RHS < 9`.  This mirrors the HOL constant 8.472 = 4+√20 − ε.

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpModelSatXDebt

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelX.PerimZ

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.Quad

/-! ## §1 The numeric core (AM-GM + `4 + √20` slack) -/

/-- **Numeric core**: four edges in `[2, 2.52]` with perimeter `≤ 8.472`
have `y6*y8 + y9*y5 < 9` (sharp: the box maximum is `8.9997`). -/
theorem perimZ_numeric_core {y5 y6 y8 y9 : ℝ}
    (h5a : (2 : ℝ) ≤ y5) (h5b : y5 ≤ 2.52)
    (h6a : (2 : ℝ) ≤ y6) (h6b : y6 ≤ 2.52)
    (h8a : (2 : ℝ) ≤ y8) (h8b : y8 ≤ 2.52)
    (h9a : (2 : ℝ) ≤ y9) (h9b : y9 ≤ 2.52)
    (hs : y5 + y6 + y8 + y9 ≤ (8.472 : ℝ)) :
    y6 * y8 + y9 * y5 < (9 : ℝ) := by
  set U := y6 + y8 with hU
  set V := y9 + y5 with hV
  have hUa : 4 ≤ U := by rw [hU]; linarith
  have hVa : 4 ≤ V := by rw [hV]; linarith
  have hUV : U + V ≤ 8.472 := by rw [hU, hV]; linarith
  have hUVprod : U * V ≥ 4 * (U + V) - 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hUa) (sub_nonneg.mpr hVa)]
  have hsq : U ^ 2 + V ^ 2 ≤ (8.472 : ℝ) ^ 2 - 8 * 8.472 + 32 := by nlinarith
  have hprod : 4 * (y6 * y8) ≤ U ^ 2 := by
    rw [hU]; nlinarith [sq_nonneg (y6 - y8)]
  have hprod2 : 4 * (y9 * y5) ≤ V ^ 2 := by
    rw [hV]; nlinarith [sq_nonneg (y9 - y5)]
  nlinarith

/-! ## §2 The quad-vertex dictionary at a 4-dart -/

/-- **`perimZ` true supply**: the two diagonal guards (`3 ≤ y4'(d)`,
`3 ≤ y4'(f d)`, the HOL `perimZ_std` hypotheses) imply the model row at the
geometric point.  Proof: Ptolemy on the four quad vertices `d.1, d.2, u, w'`
plus the standard edge bounds and the numeric core (no `LEMMA_5691615370`). -/
theorem mSatRX_perimZ_guarded (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    {i : Nat} (hi : i ∈ famIndicesX ctx.gdata .perimZ)
    (hy4 : (3 : ℝ) ≤ y4pFan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))
    (hy4f : (3 : ℝ) ≤ y4pFan ctx.V ctx.E
      (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)))) :
    mSatRX ctx.P (modelOfReal ctx.gdata .perimZ i) := by
  set d : V3 × V3 := ctx.g (dk ctx.gdata 4 i) with hd
  have hd3 : d ∈ dartsK 4 (hypermapOfFanTl ctx.V ctx.E ctx.hfan) := by
    rw [hd]; exact ctx.g_dk_mem_dartsK hi
  have hd1 : d ∈ dart1OfFan ctx.V ctx.E := dartsTl_mem hd3.1
  have h4 : ((hypermapOfFanTl ctx.V ctx.E ctx.hfan).face d).ncard = 4 := hd3.2
  set u : V3 := inverse1SigmaFan 0 ctx.V ctx.E d.2 d.1 with hu
  set w' : V3 := inverse1SigmaFan 0 ctx.V ctx.E u d.2 with hw'
  obtain ⟨hFace, hwu1, huw'1, hw'v1, hσvw, hσw'v, hf1, hf2, hf3, hf4⟩ :=
    fan4_cycle (v := d.1) (w := d.2) ctx.hfan hd1 h4
  rw [← hu] at hwu1 hf1
  rw [← hw'] at hσvw hw'v1 hf4
  rw [← hw', ← hu] at hFace huw'1 hσw'v hf2 hf3
  -- inv f d = (w', d.1)
  have hinv : Function.invFun (fFanPairExt 0 ctx.V ctx.E) d = (w', d.1) := by
    rw [yk_invFunFFanPairExt_apply ctx.hfan d, if_pos hd1, hσvw]
  -- σ_w u = d.1
  have hσwu : sigmaFan 0 ctx.V ctx.E d.2 u = d.1 := by
    have h := (INVERSE1_SIGMA_FAN ctx.hfan).2.1 d.1 (by
      rw [Set.pair_comm]; exact hd1)
    rwa [← hu] at h
  -- inv f (f d) = d
  have hinvfd : Function.invFun (fFanPairExt 0 ctx.V ctx.E) (d.2, u) = d := by
    rw [yk_invFunFFanPairExt_apply ctx.hfan (d.2, u), if_pos hwu1, hσwu]
  -- y-identities
  have e1 : y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      = y8Fan ctx.V ctx.E d := rfl
  have e2 : y6Fan (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      = y5Fan ctx.V ctx.E d := rfl
  have e3 : y5Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d) = y6Fan d := by
    show dist (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
        (fFanPairExt 0 ctx.V ctx.E d)).1
      (Function.invFun (fFanPairExt 0 ctx.V ctx.E)
        (fFanPairExt 0 ctx.V ctx.E d)).2 = dist d.1 d.2
    rw [hf1, hinvfd]
  have e4 : y6Fan (fFanPairExt 0 ctx.V ctx.E d) = y9Fan ctx.V ctx.E d := rfl
  -- diagonal / edge identities via ys_eq_alt
  have hy4d : y4pFan ctx.V ctx.E d = dist d.2 w' := by
    have h := (ys_eq_alt ctx.hfan hd1).2.2.2.1
    rw [hσvw] at h
    exact h
  have hy4fd : y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d) = dist u d.1 := by
    rw [hf1]
    have h := (ys_eq_alt ctx.hfan hwu1).2.2.2.1
    rw [hσwu] at h
    exact h
  have hy6 : y6Fan d = dist d.1 d.2 := rfl
  have hy5 : y5Fan ctx.V ctx.E d = dist d.1 w' := by
    have h := (ys_eq_alt ctx.hfan hd1).2.2.2.2.1
    rw [hσvw] at h
    exact h
  have hy8 : y8Fan ctx.V ctx.E d = dist w' u := by
    show y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d) = dist w' u
    rw [hinv]
    have h := (ys_eq_alt ctx.hfan hw'v1).2.2.2.2.1
    rw [hσw'v] at h
    exact h
  have hy9 : y9Fan ctx.V ctx.E d = dist d.2 u := by
    show dist (fFanPairExt 0 ctx.V ctx.E d).1 (fFanPairExt 0 ctx.V ctx.E d).2 = dist d.2 u
    rw [hf1]
  have hy94 : y9Fan ctx.V ctx.E d = y4Fan ctx.V ctx.E d := rfl
  have hy85 : y8Fan ctx.V ctx.E d = y5Fan ctx.V ctx.E (w', d.1) := by
    show y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      = y5Fan ctx.V ctx.E (w', d.1)
    rw [hinv]
  -- perimeter bound at the fan darts
  have hP : (8.472 : ℝ) ≤
      y5Fan ctx.V ctx.E (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      + y6Fan (Function.invFun (fFanPairExt 0 ctx.V ctx.E) d)
      + y5Fan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d)
      + y6Fan (fFanPairExt 0 ctx.V ctx.E d) := by
    by_contra hlt
    push_neg at hlt
    rw [e1, e2, e3, e4] at hlt
    have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
    have hb8 : (2 : ℝ) ≤ y8Fan ctx.V ctx.E d ∧ y8Fan ctx.V ctx.E d ≤ 2.52 := by
      constructor
      · rw [hy85]; exact y5_lo ctx.hfan ctx.hlpfan.2.2.2.2 hw'v1
      · rw [hy85]; have := y5_hi_std2 ctx.hfan hE hw'v1; linarith
    have hb5 : (2 : ℝ) ≤ y5Fan ctx.V ctx.E d ∧ y5Fan ctx.V ctx.E d ≤ 2.52 := by
      constructor
      · exact y5_lo ctx.hfan ctx.hlpfan.2.2.2.2 hd1
      · have := y5_hi_std2 ctx.hfan hE hd1; linarith
    have hb6 : (2 : ℝ) ≤ y6Fan d ∧ y6Fan d ≤ 2.52 := by
      constructor
      · exact y6_lo ctx.hfan ctx.hlpfan.2.2.2.2 hd1
      · have := y6_hi_std2 hE hd1; linarith
    have hb9 : (2 : ℝ) ≤ y9Fan ctx.V ctx.E d ∧ y9Fan ctx.V ctx.E d ≤ 2.52 := by
      constructor
      · rw [hy94]; exact y4_lo ctx.hfan ctx.hlpfan.2.2.2.2 hd1
      · rw [hy94]; have := y4_hi_std2 ctx.hfan hE hd1; linarith
    have hnum : y6Fan d * y8Fan ctx.V ctx.E d + y9Fan ctx.V ctx.E d * y5Fan ctx.V ctx.E d < (9 : ℝ) :=
      perimZ_numeric_core hb5.1 hb5.2 hb6.1 hb6.2 hb8.1 hb8.2 hb9.1 hb9.2
        (show y5Fan ctx.V ctx.E d + y6Fan d + y8Fan ctx.V ctx.E d
          + y9Fan ctx.V ctx.E d ≤ (8.472 : ℝ) from by linarith)
    -- Ptolemy on d.1, d.2, u, w'
    have hpt := @EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist V3 V3 _ _ _ _
      d.1 d.2 u w'
    rw [dist_comm d.1 u, dist_comm u w',
      ← hy4fd, ← hy4d, ← hy6, ← hy8, ← hy9, ← hy5] at hpt
    -- the two diagonals are ≥ 3
    have hguard : (9 : ℝ) ≤ y4pFan ctx.V ctx.E (fFanPairExt 0 ctx.V ctx.E d)
        * y4pFan ctx.V ctx.E d := by nlinarith
    linarith
  -- row
  have hdL := ctx.dk_mem_darts hi
  unpack_row
  rw [ctx.g_prevDart hdL, ctx.g_nextDart hdL]
  norm_num
  linarith


end Kepler.Text.LP.GeoCore.ModelX.PerimZ
