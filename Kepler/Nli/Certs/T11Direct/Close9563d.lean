/-
Kepler.Nli.T11Direct.Close9563d — lane `t11-direct-20-close-w1` (2026-12-10).

Closes `mainEstimate_9563139965_d` via 9 zero-atan 5D `K2DerivDag` derivative
certificates + MVT interior-point pinning (`taum_sub_half_pin_y5/y6`) +
`Cert9563dC1` + `Cert9563dV2B0..B12` (70 airtight 3D rects covering C2 + C3).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.T11MonoKit
public import Kepler.Nli.Certs.T11Direct.Cert9563dC1
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC1Hi
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC2y5Hi
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC2y6Lo
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC2y6Hi
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC3aLo
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC3bLo
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC3bHi
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC3cLo
public import Kepler.Nli.Certs.T11Direct.Cert9563dDerivC3cHi
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B0
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B1
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B2
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B3
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B4
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B5
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B6
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B7
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B8
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B9
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B10
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B11
public import Kepler.Nli.Certs.T11Direct.Cert9563dV2B12

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Nli.T11Direct.Close9563d

open Kepler.Text
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.T11MonoKit
open Kepler.Nli.Has140 (taum_swap23)

private theorem delta_9563d_gt37 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    37 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6) := by
  have hchk : deltaBoxGtQ 37 4 (63504 / 10000) 4 (63504 / 10000) 4 (63504 / 10000) 9 9 4 (61108 / 10000) 4 (61108 / 10000) = true := by
    decide +kernel
  have h := deltaX_gt_of_boxQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
    (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := 9) (x5 := y5*y5) (x6 := y6*y6)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa using h

private theorem d4_2_9563d_pos {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    0 < deltaX4 (y2 * y2) (y3 * y3) (y1 * y1) (y5 * y5) (y6 * y6) 9 := by
  have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 (612 / 100) 4 (612 / 100) 9 9 = true := by
    decide +kernel
  have h := deltaX4_gt_of_boxQ hchk
    (x1 := y2*y2) (x2 := y3*y3) (x3 := y1*y1) (x4 := y5*y5) (x5 := y6*y6) (x6 := 9)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
  simpa using h

private theorem d4_3_9563d_pos {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    0 < deltaX4 (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) 9 (y5 * y5) := by
  have hchk : deltaX4BoxGtQ 0 4 (636 / 100) 4 (636 / 100) 4 (636 / 100) 4 (612 / 100) 9 9 4 (612 / 100) = true := by
    decide +kernel
  have h := deltaX4_gt_of_boxQ hchk
    (x1 := y3*y3) (x2 := y1*y1) (x3 := y2*y2) (x4 := y6*y6) (x5 := 9) (x6 := y5*y5)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa using h

private theorem d4_1_9563d_lt_24 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 9 (y5 * y5) (y6 * y6) < 24 := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1 : 4 ≤ x1 ∧ x1 ≤ 6.36 := ⟨by nlinarith, by nlinarith⟩
  have hx2 : 4 ≤ x2 ∧ x2 ≤ 6.36 := ⟨by nlinarith, by nlinarith⟩
  have hx3 : 4 ≤ x3 ∧ x3 ≤ 6.36 := ⟨by nlinarith, by nlinarith⟩
  have hx5 : 4 ≤ x5 ∧ x5 ≤ 6.12 := ⟨by nlinarith, by nlinarith⟩
  have hx6 : 4 ≤ x6 ∧ x6 ≤ 6.12 := ⟨by nlinarith, by nlinarith⟩
  have hid : deltaX4 x1 x2 x3 9 x5 x6 =
      -x1 * x1 + x1 * (x2 + x3 + x5 + x6 - 18) + (x2 - x6) * (x5 - x3) := by
    unfold deltaX4; ring
  have hterm1 : -x1 * x1 + x1 * (x2 + x3 + x5 + x6 - 18) ≤ 12.5 := by nlinarith
  have hterm2 : (x2 - x6) * (x5 - x3) ≤ 6 := by nlinarith
  linarith

private theorem box_9563d_pos {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    0 < deltaY y1 y2 y3 3 y5 y6 ∧ 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) := by
  have hD : 0 < deltaY y1 y2 y3 3 y5 y6 := by
    have h := delta_9563d_gt37 h1 h2 h3 h5 h6
    unfold deltaY; norm_num at h ⊢; linarith
  have hu : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
    upsX_pos_of_tri (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  exact ⟨hD, hu⟩

/-- Universal single-rect closing lemma for `9563139965_d` (handles C1, C2, C3a, C3b, C3c1..C3c4!). -/
private theorem close_9563d_rect
    {p : Taum3DParams} {sm : SymMode} {lo hi : Fin 3 → CQR} {t : CTree 3}
    (hchk : checkTree (fun _ sq => mkTaum3DDag p sq) sm lo hi t = true)
    {y1 y2 y3 y5 y6 a5 b5 p5 a6 b6 p6 m5Lo m5Hi m6Lo m6Hi pen5 pen6 lin0 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (hy5 : a5 ≤ y5 ∧ y5 ≤ b5) (ha5 : 2 ≤ a5) (hb5 : b5 ≤ 2.472) (hp5 : a5 ≤ p5 ∧ p5 ≤ b5)
    (hy6 : a6 ≤ y6 ∧ y6 ≤ b6) (ha6 : 2 ≤ a6) (hb6 : b6 ≤ 2.472) (hp6 : a6 ≤ p6 ∧ p6 ≤ b6)
    (hx : ∀ i : Fin 3, cqrToR (lo i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
                        (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hi i))
    (hsym : symHolds sm ![y1, y2, y3])
    (hd5Lo : p5 < b5 → ∀ q ∈ Set.Icc a5 b5,
      m5Lo ≤ num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)))
    (hd5Hi : a5 < p5 → ∀ q ∈ Set.Icc a5 b5,
      num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 y6) (xrr y2 y3 3) * y2 * q /
        (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q y6)) ≤ m5Hi)
    (hd6Lo : p6 < b6 → ∀ q ∈ Set.Icc a6 b6,
      m6Lo ≤ num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 p5) (xrr y3 y2 3) * y3 * q /
        (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q p5)))
    (hd6Hi : a6 < p6 → ∀ q ∈ Set.Icc a6 b6,
      num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 p5) (xrr y3 y2 3) * y3 * q /
        (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q p5)) ≤ m6Hi)
    (hpen5L : (m5Hi - 0.5) * (p5 - a5) ≤ pen5) (hpen5R : (0.5 - m5Lo) * (b5 - p5) ≤ pen5) (hpen50 : 0 ≤ pen5)
    (hpen6L : (m6Hi - 0.5) * (p6 - a6) ≤ pen6) (hpen6R : (0.5 - m6Lo) * (b6 - p6) ≤ pen6) (hpen60 : 0 ≤ pen6)
    (hp4 : evalAff3 p.y4 y1 y2 y3 = 3)
    (hp5e : evalAff3 p.y5 y1 y2 y3 = p5)
    (hp6e : evalAff3 p.y6 y1 y2 y3 = p6)
    (hline : evalAff3 p.lin y1 y2 y3 = lin0)
    (hlin_le : lin0 ≤ (3769 : ℝ) / 2000 - 0.5 * p5 - 0.5 * p6 - pen5 - pen6)
    (hmok : (p.m1 = .plain ∧ p.m2 = .plain ∧ p.m3 = .plain) ∨
            (p.m1 = .mobiusPos ∧ p.m2 = .mobiusNeg ∧ p.m3 = .mobiusNeg)) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have hy6_box : 2 ≤ y6 ∧ y6 ≤ 2.472 := ⟨by linarith, by linarith⟩
  have hp5_box : 2 ≤ p5 ∧ p5 ≤ 2.472 := ⟨by linarith, by linarith⟩
  have hp6_box : 2 ≤ p6 ∧ p6 ≤ 2.472 := ⟨by linarith, by linarith⟩
  have hstep5 := taum_sub_half_pin_y5 (by linarith) (by linarith) (by linarith) (by linarith)
    hp5 hy5 (fun q hq => box_9563d_pos h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ hy6_box)
    hd5Lo hd5Hi hpen5L hpen5R hpen50
  have hstep6 := taum_sub_half_pin_y6 (by linarith) (by linarith) (by linarith) (by linarith)
    hp6 hy6 (fun q hq => box_9563d_pos h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ hp5_box)
    hd6Lo hd6Hi hpen6L hpen6R hpen60
  have hD37 := delta_9563d_gt37 h1 h2 h3 hp5_box hp6_box
  have hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
      (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
      (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
      (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3) := by
    rw [hp4, hp5e, hp6e]; norm_num at hD37 ⊢; linarith
  have hsD_gt : (6 : ℝ) < Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) 9 (p5*p5) (p6*p6)) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hms :
      dihModeOK p.m1
        (deltaX4 (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
          (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
        (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
          (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))) ∧
      dihModeOK p.m2
        (deltaX4 (y2*y2) (y3*y3) (y1*y1) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
          (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3))
        (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
          (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))) ∧
      dihModeOK p.m3
        (deltaX4 (y3*y3) (y1*y1) (y2*y2) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)
          (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3))
        (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
          (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))) := by
    rcases hmok with ⟨hm1, hm2, hm3⟩ | ⟨hm1, hm2, hm3⟩
    · rw [hm1, hm2, hm3]; exact ⟨trivial, trivial, trivial⟩
    · rw [hm1, hm2, hm3, hp4, hp5e, hp6e]
      have h9 : (3 : ℝ) * 3 = 9 := by norm_num
      rw [h9]
      have hd1 := d4_1_9563d_lt_24 h1 h2 h3 hp5_box hp6_box
      have hd2 := d4_2_9563d_pos h1 h2 h3 hp5_box hp6_box
      have hd3 := d4_3_9563d_pos h1 h2 h3 hp5_box hp6_box
      refine ⟨?_, ?_, ?_⟩ <;> simp only [dihModeOK]
      · nlinarith
      · nlinarith
      · nlinarith
  obtain ⟨_, sq, hpos⟩ := checkTree_sound (fun _ sq => mkTaum3DDag p sq) sm lo hi t hchk ![y1, y2, y3] hx hsym
  obtain ⟨rs, hev⟩ := eval_mkTaum3DDag p sq y1 y2 y3 (by linarith) (by linarith) (by linarith) hD hms.1 hms.2.1 hms.2.2
  have hcert := hpos _ rs hev
  rw [hp4, hp5e, hp6e, hline] at hcert
  linarith

-- Subcase C1: 2.20 <= y2 <= y3 <= 2.52
private theorem close_C1 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2.20 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2.20 ≤ y3 ∧ y3 ≤ 2.52) (h23 : y2 ≤ y3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h23 : symHolds .ord23 ![y1, y2, y3] := fun _ _ => h23
  have h1' := h1; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨by linarith, h2.2⟩
  have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨by linarith, h3.2⟩
  have hd_hi : ∀ u2 u3 u5 u6 : ℝ, 2.20 ≤ u2 → u2 ≤ 2.52 → 2.20 ≤ u3 → u3 ≤ 2.52 →
      2 ≤ u5 → u5 ≤ 2.472 → 2 ≤ u6 → u6 ≤ 2.472 →
      num1 (rho u2) (rho u3) (rho y1) (xrr y1 u3 u5) (xrr y1 u2 u6) (xrr u2 u3 3) * u2 * u5 /
        (2 * xrr y1 u3 u5 * (16 - xrr y1 u3 u5) * Real.sqrt (deltaY y1 u2 u3 3 u5 u6)) ≤ (1 : ℝ) / 2 := by
    intro u2 u3 u5 u6 hu2l hu2h hu3l hu3h hu5l hu5h hu6l hu6h
    have hbox := box_9563d_pos h1 ⟨by linarith, hu2h⟩ ⟨by linarith, hu3h⟩ ⟨hu5l, hu5h⟩ ⟨hu6l, hu6h⟩
    have hD : 0 < deltaX (y1 * y1) (u2 * u2) (u3 * u3) 9 (u5 * u5) (u6 * u6) := by
      have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
    have hres := deriv_y5_le_of_cert Cert9563dDerivC1Hi.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
      hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC1Hi.rootLo, Cert9563dDerivC1Hi.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
    have hc : cqrToR ⟨1, 0⟩ / 2 = (1 : ℝ) / 2 := by norm_num [cqrToR]
    rw [hc] at hres
    unfold deltaY; norm_num; exact hres
  exact close_9563d_rect Cert9563dC1.cert_ok h1' h2' h3'
    (a5 := 2) (b5 := 2.472) (p5 := 2.472) (a6 := 2) (b6 := 2.472) (p6 := 2.472)
    (m5Lo := 0) (m5Hi := 1 / 2) (m6Lo := 0) (m6Hi := 1 / 2)
    (pen5 := 0) (pen6 := 0) (lin0 := -(47 : ℝ) / 80)
    h5 (by norm_num) (by norm_num) (by constructor <;> norm_num)
    h6 (by norm_num) (by norm_num) (by constructor <;> norm_num)
    (by intro i; fin_cases i <;> (dsimp [Cert9563dC1.rootLo, Cert9563dC1.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
    h23
    (fun hlt => by norm_num at hlt) (fun _ q hq => hd_hi y2 y3 q y6 h2.1 h2.2 h3.1 h3.2 hq.1 hq.2 h6.1 h6.2)
    (fun hlt => by norm_num at hlt) (fun _ q hq => hd_hi y3 y2 q 2.472 h3.1 h3.2 h2.1 h2.2 hq.1 hq.2 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
    (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
    (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)


-- Reusable 5D derivative bound wrappers
private theorem deriv_C2_y5Hi {y1 y2 y3 q v : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.20) (h3 : 2.20 ≤ y3 ∧ y3 ≤ 2.52)
    (hq : 2 ≤ q ∧ q ≤ 2.472) (hv : 2 ≤ v ∧ v ≤ 309 / 125) :
    num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 q) (xrr y1 y2 v) (xrr y2 y3 3) * y2 * q /
      (2 * xrr y1 y3 q * (16 - xrr y1 y3 q) * Real.sqrt (deltaY y1 y2 y3 3 q v)) ≤ (53 : ℝ) / 100 := by
  have hbox := box_9563d_pos h1 ⟨h2.1, by linarith⟩ ⟨by linarith, h3.2⟩ hq ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_le_of_cert Cert9563dDerivC2y5Hi.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC2y5Hi.rootLo, Cert9563dDerivC2y5Hi.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨53, 49⟩ / 2 = (53 : ℝ) / 100 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

private theorem deriv_C2_y6Lo {y1 y2 y3 q v : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.20) (h3 : 2.20 ≤ y3 ∧ y3 ≤ 2.52)
    (hq : 2 ≤ q ∧ q ≤ 2.472) (hv : 2 ≤ v ∧ v ≤ 309 / 125) :
    (1 : ℝ) / 4 ≤ num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 v) (xrr y3 y2 3) * y3 * q /
      (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q v)) := by
  have hbox := box_9563d_pos h1 ⟨by linarith, h3.2⟩ ⟨h2.1, by linarith⟩ hq ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (y3*y3) (y2*y2) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_ge_of_cert Cert9563dDerivC2y6Lo.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC2y6Lo.rootLo, Cert9563dDerivC2y6Lo.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨1, 1⟩ / 2 = (1 : ℝ) / 4 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

private theorem deriv_C2_y6Hi {y1 y2 y3 q v : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.20) (h3 : 2.20 ≤ y3 ∧ y3 ≤ 2.52)
    (hq : 2 ≤ q ∧ q ≤ 2.472) (hv : 2 ≤ v ∧ v ≤ 309 / 125) :
    num1 (rho y3) (rho y2) (rho y1) (xrr y1 y2 q) (xrr y1 y3 v) (xrr y3 y2 3) * y3 * q /
      (2 * xrr y1 y2 q * (16 - xrr y1 y2 q) * Real.sqrt (deltaY y1 y3 y2 3 q v)) ≤ (29 : ℝ) / 50 := by
  have hbox := box_9563d_pos h1 ⟨by linarith, h3.2⟩ ⟨h2.1, by linarith⟩ hq ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (y3*y3) (y2*y2) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_le_of_cert Cert9563dDerivC2y6Hi.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC2y6Hi.rootLo, Cert9563dDerivC2y6Hi.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨29, 24⟩ / 2 = (29 : ℝ) / 50 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

private theorem deriv_C3a_Lo {y1 u2 u3 q v : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.06) (h2 : 2 ≤ u2 ∧ u2 ≤ 2.04) (h3 : 2 ≤ u3 ∧ u3 ≤ 2.04)
    (hq : 2 ≤ q ∧ q ≤ 2.24) (hv : 2 ≤ v ∧ v ≤ 56 / 25) :
    (1 : ℝ) / 2 ≤ num1 (rho u2) (rho u3) (rho y1) (xrr y1 u3 q) (xrr y1 u2 v) (xrr u2 u3 3) * u2 * q /
      (2 * xrr y1 u3 q * (16 - xrr y1 u3 q) * Real.sqrt (deltaY y1 u2 u3 3 q v)) := by
  have hbox := box_9563d_pos ⟨h1.1, by linarith⟩ ⟨h2.1, by linarith⟩ ⟨h3.1, by linarith⟩ ⟨hq.1, by linarith⟩ ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (u2*u2) (u3*u3) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_ge_of_cert Cert9563dDerivC3aLo.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC3aLo.rootLo, Cert9563dDerivC3aLo.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨1, 0⟩ / 2 = (1 : ℝ) / 2 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

private theorem deriv_C3b_Lo {y1 u2 u3 q v : ℝ}
    (h1 : 2.26 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ u2 ∧ u2 ≤ 2.20) (h3 : 2 ≤ u3 ∧ u3 ≤ 2.20)
    (hq : 2 ≤ q ∧ q ≤ 2.472) (hv : 2 ≤ v ∧ v ≤ 309 / 125) :
    (1 : ℝ) / 4 ≤ num1 (rho u2) (rho u3) (rho y1) (xrr y1 u3 q) (xrr y1 u2 v) (xrr u2 u3 3) * u2 * q /
      (2 * xrr y1 u3 q * (16 - xrr y1 u3 q) * Real.sqrt (deltaY y1 u2 u3 3 q v)) := by
  have hbox := box_9563d_pos ⟨by linarith, h1.2⟩ ⟨h2.1, by linarith⟩ ⟨h3.1, by linarith⟩ hq ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (u2*u2) (u3*u3) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_ge_of_cert Cert9563dDerivC3bLo.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC3bLo.rootLo, Cert9563dDerivC3bLo.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨1, 1⟩ / 2 = (1 : ℝ) / 4 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

private theorem deriv_C3b_Hi {y1 u2 u3 q v : ℝ}
    (h1 : 2.26 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ u2 ∧ u2 ≤ 2.20) (h3 : 2 ≤ u3 ∧ u3 ≤ 2.20)
    (hq : 2 ≤ q ∧ q ≤ 2.472) (hv : 2 ≤ v ∧ v ≤ 309 / 125) :
    num1 (rho u2) (rho u3) (rho y1) (xrr y1 u3 q) (xrr y1 u2 v) (xrr u2 u3 3) * u2 * q /
      (2 * xrr y1 u3 q * (16 - xrr y1 u3 q) * Real.sqrt (deltaY y1 u2 u3 3 q v)) ≤ (33 : ℝ) / 50 := by
  have hbox := box_9563d_pos ⟨by linarith, h1.2⟩ ⟨h2.1, by linarith⟩ ⟨h3.1, by linarith⟩ hq ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (u2*u2) (u3*u3) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_le_of_cert Cert9563dDerivC3bHi.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC3bHi.rootLo, Cert9563dDerivC3bHi.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨33, 24⟩ / 2 = (33 : ℝ) / 50 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

private theorem deriv_C3c_Lo {y1 u2 u3 q v : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.26) (h2 : 2 ≤ u2 ∧ u2 ≤ 2.20) (h3 : 2 ≤ u3 ∧ u3 ≤ 2.20)
    (hq : 2 ≤ q ∧ q ≤ 2.472) (hv : 2 ≤ v ∧ v ≤ 309 / 125) :
    (8 : ℝ) / 25 ≤ num1 (rho u2) (rho u3) (rho y1) (xrr y1 u3 q) (xrr y1 u2 v) (xrr u2 u3 3) * u2 * q /
      (2 * xrr y1 u3 q * (16 - xrr y1 u3 q) * Real.sqrt (deltaY y1 u2 u3 3 q v)) := by
  have hbox := box_9563d_pos ⟨h1.1, by linarith⟩ ⟨h2.1, by linarith⟩ ⟨h3.1, by linarith⟩ hq ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (u2*u2) (u3*u3) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_ge_of_cert Cert9563dDerivC3cLo.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC3cLo.rootLo, Cert9563dDerivC3cLo.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨16, 24⟩ / 2 = (8 : ℝ) / 25 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

private theorem deriv_C3c_Hi {y1 u2 u3 q v : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.26) (h2 : 2 ≤ u2 ∧ u2 ≤ 2.20) (h3 : 2 ≤ u3 ∧ u3 ≤ 2.20)
    (hq : 2 ≤ q ∧ q ≤ 2.472) (hv : 2 ≤ v ∧ v ≤ 309 / 125) :
    num1 (rho u2) (rho u3) (rho y1) (xrr y1 u3 q) (xrr y1 u2 v) (xrr u2 u3 3) * u2 * q /
      (2 * xrr y1 u3 q * (16 - xrr y1 u3 q) * Real.sqrt (deltaY y1 u2 u3 3 q v)) ≤ (31 : ℝ) / 50 := by
  have hbox := box_9563d_pos ⟨h1.1, by linarith⟩ ⟨h2.1, by linarith⟩ ⟨h3.1, by linarith⟩ hq ⟨hv.1, by norm_num at hv ⊢; linarith⟩
  have hD : 0 < deltaX (y1*y1) (u2*u2) (u3*u3) 9 (q*q) (v*v) := by
    have := hbox.1; unfold deltaY at this; norm_num at this ⊢; exact this
  have hres := deriv_y5_le_of_cert Cert9563dDerivC3cHi.cert_ok (by linarith) (by linarith) (by linarith) (by linarith)
    hD hbox.2 (by intro i; fin_cases i <;> (dsimp [Cert9563dDerivC3cHi.rootLo, Cert9563dDerivC3cHi.rootHi, cqrToR]; constructor <;> norm_num <;> linarith))
  have hc : cqrToR ⟨31, 24⟩ / 2 = (31 : ℝ) / 50 := by norm_num [cqrToR]
  rw [hc] at hres; unfold deltaY; norm_num; exact hres

-- Subcase C2 (17 rects)
private theorem close_C2 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.20) (h3 : 2.20 ≤ y3 ∧ y3 ≤ 2.52)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 309 / 125 := ⟨h5.1, by norm_num at h5 ⊢; linarith⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 309 / 125 := ⟨h6.1, by norm_num at h6 ⊢; linarith⟩
  have h1' := h1; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2.1, by linarith⟩; have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨by linarith, h3.2⟩
  let loRef := Cert9563dV2B0.lo_0
  let hiRef := Cert9563dV2B0.hi_0
  have hx : ∀ i : Fin 3, cqrToR (loRef i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
      (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hiRef i) := by
    intro i; fin_cases i <;> (dsimp [loRef, hiRef, Cert9563dV2B0.lo_0, Cert9563dV2B0.hi_0, cqrToR]; constructor <;> norm_num <;> linarith)
  rcases le_total y5 ((559 : ℝ) / 250) with hcut | hcut
  · have h5_1L := And.intro h5.1 hcut
    rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
    · have h6_2B := And.intro h6.1 hcut
      exact close_9563d_rect Cert9563dV2B0.rect_0_ok h1' h2' h3'
        (a5 := (2 : ℝ)) (b5 := ((559 : ℝ) / 250)) (p5 := ((559 : ℝ) / 250))
        (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((4177 : ℝ) / 2000))
        (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
        (pen5 := ((177 : ℝ) / 25000)) (pen6 := ((59 : ℝ) / 8000)) (lin0 := ((-58441 : ℝ) / 200000))
        h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B0.lo_0 = loRef from rfl, show Cert9563dV2B0.hi_0 = hiRef from rfl] using hx)
        trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
    · have h6_2T := And.intro hcut h6.2
      rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
      · have h6_3B := And.intro h6_2T.1 hcut
        exact close_9563d_rect Cert9563dV2B1.rect_5_ok h1' h2' h3'
          (a5 := (2 : ℝ)) (b5 := ((559 : ℝ) / 250)) (p5 := ((559 : ℝ) / 250))
          (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((4413 : ℝ) / 2000))
          (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
          (pen5 := ((177 : ℝ) / 25000)) (pen6 := ((59 : ℝ) / 8000)) (lin0 := ((-70241 : ℝ) / 200000))
          h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B1.lo_5 = loRef from rfl, show Cert9563dV2B1.hi_5 = hiRef from rfl] using hx)
          trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6_2T.2
        rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
        · have h6_4B := And.intro h6_3T.1 hcut
          exact close_9563d_rect Cert9563dV2B3.rect_9_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((559 : ℝ) / 250)) (p5 := ((559 : ℝ) / 250))
            (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((4649 : ℝ) / 2000))
            (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
            (pen5 := ((177 : ℝ) / 25000)) (pen6 := ((59 : ℝ) / 8000)) (lin0 := ((-82041 : ℝ) / 200000))
            h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B3.lo_9 = loRef from rfl, show Cert9563dV2B3.hi_9 = hiRef from rfl] using hx)
            trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6_3T.2
          exact close_9563d_rect Cert9563dV2B4.rect_12_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((559 : ℝ) / 250)) (p5 := ((559 : ℝ) / 250))
            (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((977 : ℝ) / 400))
            (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
            (pen5 := ((177 : ℝ) / 25000)) (pen6 := ((59 : ℝ) / 8000)) (lin0 := ((-93841 : ℝ) / 200000))
            h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4T (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B4.lo_12 = loRef from rfl, show Cert9563dV2B4.hi_12 = hiRef from rfl] using hx)
            trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
  · have h5_1R := And.intro hcut h5.2
    rcases le_total y6 ((2059 : ℝ) / 1000) with hcut | hcut
    · have h6_2B := And.intro h6.1 hcut
      rcases le_total y5 ((1177 : ℝ) / 500) with hcut | hcut
      · have h5_3L := And.intro h5_1R.1 hcut
        exact close_9563d_rect Cert9563dV2B0.rect_1_ok h1' h2' h3'
          (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((1177 : ℝ) / 500))
          (a6 := (2 : ℝ)) (b6 := ((2059 : ℝ) / 1000)) (p6 := ((8177 : ℝ) / 4000))
          (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
          (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-128741 : ℝ) / 400000))
          h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B0.lo_1 = loRef from rfl, show Cert9563dV2B0.hi_1 = hiRef from rfl] using hx)
          trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
      · have h5_3R := And.intro hcut h5_1R.2
        exact close_9563d_rect Cert9563dV2B0.rect_2_ok h1' h2' h3'
          (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
          (a6 := (2 : ℝ)) (b6 := ((2059 : ℝ) / 1000)) (p6 := ((8177 : ℝ) / 4000))
          (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
          (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-152341 : ℝ) / 400000))
          h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B0.lo_2 = loRef from rfl, show Cert9563dV2B0.hi_2 = hiRef from rfl] using hx)
          trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h6_2T := And.intro hcut h6.2
      rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
      · have h6_3B := And.intro h6_2T.1 hcut
        rcases le_total y5 ((1177 : ℝ) / 500) with hcut | hcut
        · have h5_4L := And.intro h5_1R.1 hcut
          exact close_9563d_rect Cert9563dV2B1.rect_3_ok h1' h2' h3'
            (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((1177 : ℝ) / 500))
            (a6 := ((2059 : ℝ) / 1000)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((8413 : ℝ) / 4000))
            (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
            (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-140541 : ℝ) / 400000))
            h5_4L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B1.lo_3 = loRef from rfl, show Cert9563dV2B1.hi_3 = hiRef from rfl] using hx)
            trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h5_4R := And.intro hcut h5_1R.2
          exact close_9563d_rect Cert9563dV2B1.rect_4_ok h1' h2' h3'
            (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
            (a6 := ((2059 : ℝ) / 1000)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((8413 : ℝ) / 4000))
            (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
            (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-164141 : ℝ) / 400000))
            h5_4R (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B1.lo_4 = loRef from rfl, show Cert9563dV2B1.hi_4 = hiRef from rfl] using hx)
            trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6_2T.2
        rcases le_total y6 ((2177 : ℝ) / 1000) with hcut | hcut
        · have h6_4B := And.intro h6_3T.1 hcut
          rcases le_total y5 ((1177 : ℝ) / 500) with hcut | hcut
          · have h5_5L := And.intro h5_1R.1 hcut
            exact close_9563d_rect Cert9563dV2B1.rect_6_ok h1' h2' h3'
              (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((1177 : ℝ) / 500))
              (a6 := ((1059 : ℝ) / 500)) (b6 := ((2177 : ℝ) / 1000)) (p6 := ((8649 : ℝ) / 4000))
              (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
              (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-152341 : ℝ) / 400000))
              h5_5L (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B1.lo_6 = loRef from rfl, show Cert9563dV2B1.hi_6 = hiRef from rfl] using hx)
              trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h5_5R := And.intro hcut h5_1R.2
            exact close_9563d_rect Cert9563dV2B2.rect_7_ok h1' h2' h3'
              (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
              (a6 := ((1059 : ℝ) / 500)) (b6 := ((2177 : ℝ) / 1000)) (p6 := ((8649 : ℝ) / 4000))
              (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
              (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-175941 : ℝ) / 400000))
              h5_5R (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B2.lo_7 = loRef from rfl, show Cert9563dV2B2.hi_7 = hiRef from rfl] using hx)
              trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6_3T.2
          rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
          · have h6_5B := And.intro h6_4T.1 hcut
            exact close_9563d_rect Cert9563dV2B2.rect_8_ok h1' h2' h3'
              (a5 := ((559 : ℝ) / 250)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
              (a6 := ((2177 : ℝ) / 1000)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1777 : ℝ) / 800))
              (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
              (pen5 := ((177 : ℝ) / 25000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-189157 : ℝ) / 400000))
              h5_1R (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B2.lo_8 = loRef from rfl, show Cert9563dV2B2.hi_8 = hiRef from rfl] using hx)
              trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h6_5T := And.intro hcut h6_4T.2
            rcases le_total y6 ((459 : ℝ) / 200) with hcut | hcut
            · have h6_6B := And.intro h6_5T.1 hcut
              exact close_9563d_rect Cert9563dV2B3.rect_10_ok h1' h2' h3'
                (a5 := ((559 : ℝ) / 250)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
                (a6 := ((559 : ℝ) / 250)) (b6 := ((459 : ℝ) / 200)) (p6 := ((9121 : ℝ) / 4000))
                (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
                (pen5 := ((177 : ℝ) / 25000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-200957 : ℝ) / 400000))
                h5_1R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                h6_6B (by norm_num) (by norm_num) (by constructor <;> norm_num)
                (by simpa only [show Cert9563dV2B3.lo_10 = loRef from rfl, show Cert9563dV2B3.hi_10 = hiRef from rfl] using hx)
                trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
            · have h6_6T := And.intro hcut h6_5T.2
              rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
              · have h6_7B := And.intro h6_6T.1 hcut
                exact close_9563d_rect Cert9563dV2B4.rect_11_ok h1' h2' h3'
                  (a5 := ((559 : ℝ) / 250)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
                  (a6 := ((459 : ℝ) / 200)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((9357 : ℝ) / 4000))
                  (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
                  (pen5 := ((177 : ℝ) / 25000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-212757 : ℝ) / 400000))
                  h5_1R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                  h6_7B (by norm_num) (by norm_num) (by constructor <;> norm_num)
                  (by simpa only [show Cert9563dV2B4.lo_11 = loRef from rfl, show Cert9563dV2B4.hi_11 = hiRef from rfl] using hx)
                  trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                  (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                  (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
              · have h6_7T := And.intro hcut h6_6T.2
                rcases le_total y5 ((1177 : ℝ) / 500) with hcut | hcut
                · have h5_8L := And.intro h5_1R.1 hcut
                  rcases le_total y6 ((2413 : ℝ) / 1000) with hcut | hcut
                  · have h6_9B := And.intro h6_7T.1 hcut
                    exact close_9563d_rect Cert9563dV2B5.rect_13_ok h1' h2' h3'
                      (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((1177 : ℝ) / 500))
                      (a6 := ((1177 : ℝ) / 500)) (b6 := ((2413 : ℝ) / 1000)) (p6 := ((9593 : ℝ) / 4000))
                      (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
                      (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-199541 : ℝ) / 400000))
                      h5_8L (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      h6_9B (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      (by simpa only [show Cert9563dV2B5.lo_13 = loRef from rfl, show Cert9563dV2B5.hi_13 = hiRef from rfl] using hx)
                      trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
                  · have h6_9T := And.intro hcut h6_7T.2
                    exact close_9563d_rect Cert9563dV2B5.rect_15_ok h1' h2' h3'
                      (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((1177 : ℝ) / 500))
                      (a6 := ((2413 : ℝ) / 1000)) (b6 := ((309 : ℝ) / 125)) (p6 := ((9829 : ℝ) / 4000))
                      (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
                      (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-211341 : ℝ) / 400000))
                      h5_8L (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      h6_9T (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      (by simpa only [show Cert9563dV2B5.lo_15 = loRef from rfl, show Cert9563dV2B5.hi_15 = hiRef from rfl] using hx)
                      trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
                · have h5_8R := And.intro hcut h5_1R.2
                  rcases le_total y6 ((2413 : ℝ) / 1000) with hcut | hcut
                  · have h6_9B := And.intro h6_7T.1 hcut
                    exact close_9563d_rect Cert9563dV2B5.rect_14_ok h1' h2' h3'
                      (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
                      (a6 := ((1177 : ℝ) / 500)) (b6 := ((2413 : ℝ) / 1000)) (p6 := ((9593 : ℝ) / 4000))
                      (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
                      (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-223141 : ℝ) / 400000))
                      h5_8R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      h6_9B (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      (by simpa only [show Cert9563dV2B5.lo_14 = loRef from rfl, show Cert9563dV2B5.hi_14 = hiRef from rfl] using hx)
                      trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
                  · have h6_9T := And.intro hcut h6_7T.2
                    exact close_9563d_rect Cert9563dV2B6.rect_16_ok h1' h2' h3'
                      (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((309 : ℝ) / 125))
                      (a6 := ((2413 : ℝ) / 1000)) (b6 := ((309 : ℝ) / 125)) (p6 := ((9829 : ℝ) / 4000))
                      (m5Lo := (0 : ℝ)) (m5Hi := ((53 : ℝ) / 100)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((29 : ℝ) / 50))
                      (pen5 := ((177 : ℝ) / 50000)) (pen6 := ((59 : ℝ) / 16000)) (lin0 := ((-234941 : ℝ) / 400000))
                      h5_8R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      h6_9T (by norm_num) (by norm_num) (by constructor <;> norm_num)
                      (by simpa only [show Cert9563dV2B6.lo_16 = loRef from rfl, show Cert9563dV2B6.hi_16 = hiRef from rfl] using hx)
                      trivial (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C2_y5Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C2_y6Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C2_y6Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                      (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)

-- Subcase C3a (1 rects)
private theorem close_C3a {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.06) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.04) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.04) (h23 : y2 ≤ y3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.24) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.24) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h23 : symHolds .ord23 ![y1, y2, y3] := fun _ _ => h23
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 56 / 25 := ⟨h5.1, by norm_num at h5 ⊢; linarith⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 56 / 25 := ⟨h6.1, by norm_num at h6 ⊢; linarith⟩
  have h1' : 2 ≤ y1 ∧ y1 ≤ 2.52 := ⟨h1.1, by linarith⟩; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2.1, by linarith⟩; have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨h3.1, by linarith⟩
  let loRef := Cert9563dV2B6.lo_17
  let hiRef := Cert9563dV2B6.hi_17
  have hx : ∀ i : Fin 3, cqrToR (loRef i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
      (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hiRef i) := by
    intro i; fin_cases i <;> (dsimp [loRef, hiRef, Cert9563dV2B6.lo_17, Cert9563dV2B6.hi_17, cqrToR]; constructor <;> norm_num <;> linarith)
  exact close_9563d_rect Cert9563dV2B6.rect_17_ok h1' h2' h3'
    (a5 := (2 : ℝ)) (b5 := ((56 : ℝ) / 25)) (p5 := (2 : ℝ))
    (a6 := (2 : ℝ)) (b6 := ((56 : ℝ) / 25)) (p6 := (2 : ℝ))
    (m5Lo := ((1 : ℝ) / 2)) (m5Hi := (1 : ℝ)) (m6Lo := ((1 : ℝ) / 2)) (m6Hi := (1 : ℝ))
    (pen5 := (0 : ℝ)) (pen6 := (0 : ℝ)) (lin0 := ((-231 : ℝ) / 2000))
    h5 (by norm_num) (by norm_num) (by constructor <;> norm_num)
    h6 (by norm_num) (by norm_num) (by constructor <;> norm_num)
    (by simpa only [show Cert9563dV2B6.lo_17 = loRef from rfl, show Cert9563dV2B6.hi_17 = hiRef from rfl] using hx)
    h23 (fun _ q hq => deriv_C3a_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun hlt => by norm_num at hlt) (fun _ q hq => deriv_C3a_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun hlt => by norm_num at hlt)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
    (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
    (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)

-- Subcase C3b (10 rects)
private theorem close_C3b {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2.26 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.20) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.20) (h23 : y2 ≤ y3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h23 : symHolds .ord23 ![y1, y2, y3] := fun _ _ => h23
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 309 / 125 := ⟨h5.1, by norm_num at h5 ⊢; linarith⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 309 / 125 := ⟨h6.1, by norm_num at h6 ⊢; linarith⟩
  have h1' : 2 ≤ y1 ∧ y1 ≤ 2.52 := ⟨by linarith, h1.2⟩; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2.1, by linarith⟩; have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨h3.1, by linarith⟩
  let loRef := Cert9563dV2B6.lo_18
  let hiRef := Cert9563dV2B6.hi_18
  have hx : ∀ i : Fin 3, cqrToR (loRef i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
      (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hiRef i) := by
    intro i; fin_cases i <;> (dsimp [loRef, hiRef, Cert9563dV2B6.lo_18, Cert9563dV2B6.hi_18, cqrToR]; constructor <;> norm_num <;> linarith)
  rcases le_total y5 ((1059 : ℝ) / 500) with hcut | hcut
  · have h5_1L := And.intro h5.1 hcut
    rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
    · have h6_2B := And.intro h6.1 hcut
      exact close_9563d_rect Cert9563dV2B6.rect_18_ok h1' h2' h3'
        (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
        (a6 := (2 : ℝ)) (b6 := ((559 : ℝ) / 250)) (p6 := ((2677 : ℝ) / 1250))
        (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
        (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 2500)) (lin0 := ((-2571 : ℝ) / 10000))
        h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B6.lo_18 = loRef from rfl, show Cert9563dV2B6.hi_18 = hiRef from rfl] using hx)
        h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
    · have h6_2T := And.intro hcut h6.2
      rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
      · have h6_3B := And.intro h6_2T.1 hcut
        exact close_9563d_rect Cert9563dV2B6.rect_20_ok h1' h2' h3'
          (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
          (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
          (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
          (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 5000)) (lin0 := ((-3279 : ℝ) / 10000))
          h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B6.lo_20 = loRef from rfl, show Cert9563dV2B6.hi_20 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6_2T.2
        exact close_9563d_rect Cert9563dV2B7.rect_21_ok h1' h2' h3'
          (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
          (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
          (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
          (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 5000)) (lin0 := ((-3869 : ℝ) / 10000))
          h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3T (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B7.lo_21 = loRef from rfl, show Cert9563dV2B7.hi_21 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
  · have h5_1R := And.intro hcut h5.2
    rcases le_total y5 ((559 : ℝ) / 250) with hcut | hcut
    · have h5_2L := And.intro h5_1R.1 hcut
      rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
      · have h6_3B := And.intro h6.1 hcut
        exact close_9563d_rect Cert9563dV2B6.rect_19_ok h1' h2' h3'
          (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
          (a6 := (2 : ℝ)) (b6 := ((559 : ℝ) / 250)) (p6 := ((2677 : ℝ) / 1250))
          (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
          (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 2500)) (lin0 := ((-3161 : ℝ) / 10000))
          h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B6.lo_19 = loRef from rfl, show Cert9563dV2B6.hi_19 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6.2
        exact close_9563d_rect Cert9563dV2B7.rect_22_ok h1' h2' h3'
          (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
          (a6 := ((559 : ℝ) / 250)) (b6 := ((309 : ℝ) / 125)) (p6 := ((1486 : ℝ) / 625))
          (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
          (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 2500)) (lin0 := ((-4341 : ℝ) / 10000))
          h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3T (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B7.lo_22 = loRef from rfl, show Cert9563dV2B7.hi_22 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h5_2R := And.intro hcut h5_1R.2
      rcases le_total y5 ((1177 : ℝ) / 500) with hcut | hcut
      · have h5_3L := And.intro h5_2R.1 hcut
        rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
        · have h6_4B := And.intro h6.1 hcut
          exact close_9563d_rect Cert9563dV2B7.rect_23_ok h1' h2' h3'
            (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
            (a6 := (2 : ℝ)) (b6 := ((559 : ℝ) / 250)) (p6 := ((2677 : ℝ) / 1250))
            (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
            (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 2500)) (lin0 := ((-3751 : ℝ) / 10000))
            h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B7.lo_23 = loRef from rfl, show Cert9563dV2B7.hi_23 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6.2
          exact close_9563d_rect Cert9563dV2B8.rect_25_ok h1' h2' h3'
            (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
            (a6 := ((559 : ℝ) / 250)) (b6 := ((309 : ℝ) / 125)) (p6 := ((1486 : ℝ) / 625))
            (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
            (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 2500)) (lin0 := ((-4931 : ℝ) / 10000))
            h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4T (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B8.lo_25 = loRef from rfl, show Cert9563dV2B8.hi_25 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
      · have h5_3R := And.intro hcut h5_2R.2
        rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
        · have h6_4B := And.intro h6.1 hcut
          exact close_9563d_rect Cert9563dV2B7.rect_24_ok h1' h2' h3'
            (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
            (a6 := (2 : ℝ)) (b6 := ((559 : ℝ) / 250)) (p6 := ((2677 : ℝ) / 1250))
            (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
            (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 2500)) (lin0 := ((-4341 : ℝ) / 10000))
            h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B7.lo_24 = loRef from rfl, show Cert9563dV2B7.hi_24 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6.2
          rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
          · have h6_5B := And.intro h6_4T.1 hcut
            exact close_9563d_rect Cert9563dV2B8.rect_26_ok h1' h2' h3'
              (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
              (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
              (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
              (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 5000)) (lin0 := ((-5049 : ℝ) / 10000))
              h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B8.lo_26 = loRef from rfl, show Cert9563dV2B8.hi_26 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h6_5T := And.intro hcut h6_4T.2
            exact close_9563d_rect Cert9563dV2B8.rect_27_ok h1' h2' h3'
              (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
              (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
              (m5Lo := ((1 : ℝ) / 4)) (m5Hi := ((33 : ℝ) / 50)) (m6Lo := ((1 : ℝ) / 4)) (m6Hi := ((33 : ℝ) / 50))
              (pen5 := ((59 : ℝ) / 5000)) (pen6 := ((59 : ℝ) / 5000)) (lin0 := ((-5639 : ℝ) / 10000))
              h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5T (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B8.lo_27 = loRef from rfl, show Cert9563dV2B8.hi_27 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3b_Lo h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Hi h1 h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3b_Lo h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3b_Hi h1 h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)

-- Subcase C3c1 (15 rects)
private theorem close_C3c1 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2.06 ≤ y1 ∧ y1 ≤ 2.26) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.20) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.20) (h23 : y2 ≤ y3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h23 : symHolds .ord23 ![y1, y2, y3] := fun _ _ => h23
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 309 / 125 := ⟨h5.1, by norm_num at h5 ⊢; linarith⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 309 / 125 := ⟨h6.1, by norm_num at h6 ⊢; linarith⟩
  have h1c : 2 ≤ y1 ∧ y1 ≤ 2.26 := ⟨by linarith, h1.2⟩
  have h1' : 2 ≤ y1 ∧ y1 ≤ 2.52 := ⟨by linarith, by linarith⟩; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2.1, by linarith⟩; have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨h3.1, by linarith⟩
  let loRef := Cert9563dV2B8.lo_28
  let hiRef := Cert9563dV2B8.hi_28
  have hx : ∀ i : Fin 3, cqrToR (loRef i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
      (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hiRef i) := by
    intro i; fin_cases i <;> (dsimp [loRef, hiRef, Cert9563dV2B8.lo_28, Cert9563dV2B8.hi_28, cqrToR]; constructor <;> norm_num <;> linarith)
  rcases le_total y5 ((1059 : ℝ) / 500) with hcut | hcut
  · have h5_1L := And.intro h5.1 hcut
    rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
    · have h6_2B := And.intro h6.1 hcut
      rcases le_total y5 ((2059 : ℝ) / 1000) with hcut | hcut
      · have h5_3L := And.intro h5_1L.1 hcut
        exact close_9563d_rect Cert9563dV2B8.rect_28_ok h1' h2' h3'
          (a5 := (2 : ℝ)) (b5 := ((2059 : ℝ) / 1000)) (p5 := ((10177 : ℝ) / 5000))
          (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
          (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
          (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-5667 : ℝ) / 31250))
          h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B8.lo_28 = loRef from rfl, show Cert9563dV2B8.hi_28 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h5_3R := And.intro hcut h5_1L.2
        exact close_9563d_rect Cert9563dV2B8.rect_29_ok h1' h2' h3'
          (a5 := ((2059 : ℝ) / 1000)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((1309 : ℝ) / 625))
          (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
          (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
          (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-52711 : ℝ) / 250000))
          h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B8.lo_29 = loRef from rfl, show Cert9563dV2B8.hi_29 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
    · have h6_2T := And.intro hcut h6.2
      rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
      · have h6_3B := And.intro h6_2T.1 hcut
        exact close_9563d_rect Cert9563dV2B8.rect_30_ok h1' h2' h3'
          (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
          (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
          (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
          (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-65573 : ℝ) / 250000))
          h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B8.lo_30 = loRef from rfl, show Cert9563dV2B8.hi_30 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6_2T.2
        rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
        · have h6_4B := And.intro h6_3T.1 hcut
          exact close_9563d_rect Cert9563dV2B9.rect_33_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
            (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-80323 : ℝ) / 250000))
            h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B9.lo_33 = loRef from rfl, show Cert9563dV2B9.hi_33 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6_3T.2
          exact close_9563d_rect Cert9563dV2B9.rect_34_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
            (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-95073 : ℝ) / 250000))
            h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4T (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B9.lo_34 = loRef from rfl, show Cert9563dV2B9.hi_34 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
  · have h5_1R := And.intro hcut h5.2
    rcases le_total y5 ((559 : ℝ) / 250) with hcut | hcut
    · have h5_2L := And.intro h5_1R.1 hcut
      rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
      · have h6_3B := And.intro h6.1 hcut
        exact close_9563d_rect Cert9563dV2B9.rect_31_ok h1' h2' h3'
          (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
          (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
          (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
          (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-65573 : ℝ) / 250000))
          h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B9.lo_31 = loRef from rfl, show Cert9563dV2B9.hi_31 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6.2
        rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
        · have h6_4B := And.intro h6_3T.1 hcut
          exact close_9563d_rect Cert9563dV2B9.rect_32_ok h1' h2' h3'
            (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
            (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-80323 : ℝ) / 250000))
            h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B9.lo_32 = loRef from rfl, show Cert9563dV2B9.hi_32 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6_3T.2
          exact close_9563d_rect Cert9563dV2B9.rect_35_ok h1' h2' h3'
            (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
            (a6 := ((559 : ℝ) / 250)) (b6 := ((309 : ℝ) / 125)) (p6 := ((1486 : ℝ) / 625))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 31250)) (lin0 := ((-106047 : ℝ) / 250000))
            h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4T (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B9.lo_35 = loRef from rfl, show Cert9563dV2B9.hi_35 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h5_2R := And.intro hcut h5_1R.2
      rcases le_total y5 ((1177 : ℝ) / 500) with hcut | hcut
      · have h5_3L := And.intro h5_2R.1 hcut
        rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
        · have h6_4B := And.intro h6.1 hcut
          exact close_9563d_rect Cert9563dV2B10.rect_36_ok h1' h2' h3'
            (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
            (a6 := (2 : ℝ)) (b6 := ((559 : ℝ) / 250)) (p6 := ((2677 : ℝ) / 1250))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 31250)) (lin0 := ((-91297 : ℝ) / 250000))
            h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B10.lo_36 = loRef from rfl, show Cert9563dV2B10.hi_36 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6.2
          rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
          · have h6_5B := And.intro h6_4T.1 hcut
            exact close_9563d_rect Cert9563dV2B10.rect_39_ok h1' h2' h3'
              (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
              (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-109823 : ℝ) / 250000))
              h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B10.lo_39 = loRef from rfl, show Cert9563dV2B10.hi_39 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h6_5T := And.intro hcut h6_4T.2
            exact close_9563d_rect Cert9563dV2B10.rect_40_ok h1' h2' h3'
              (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
              (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-124573 : ℝ) / 250000))
              h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5T (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B10.lo_40 = loRef from rfl, show Cert9563dV2B10.hi_40 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
      · have h5_3R := And.intro hcut h5_2R.2
        rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
        · have h6_4B := And.intro h6.1 hcut
          exact close_9563d_rect Cert9563dV2B10.rect_37_ok h1' h2' h3'
            (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
            (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-95073 : ℝ) / 250000))
            h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B10.lo_37 = loRef from rfl, show Cert9563dV2B10.hi_37 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6.2
          rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
          · have h6_5B := And.intro h6_4T.1 hcut
            exact close_9563d_rect Cert9563dV2B10.rect_38_ok h1' h2' h3'
              (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
              (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-109823 : ℝ) / 250000))
              h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B10.lo_38 = loRef from rfl, show Cert9563dV2B10.hi_38 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h6_5T := And.intro hcut h6_4T.2
            rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
            · have h6_6B := And.intro h6_5T.1 hcut
              exact close_9563d_rect Cert9563dV2B10.rect_41_ok h1' h2' h3'
                (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
                (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
                (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
                (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-124573 : ℝ) / 250000))
                h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                h6_6B (by norm_num) (by norm_num) (by constructor <;> norm_num)
                (by simpa only [show Cert9563dV2B10.lo_41 = loRef from rfl, show Cert9563dV2B10.hi_41 = hiRef from rfl] using hx)
                h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
            · have h6_6T := And.intro hcut h6_5T.2
              exact close_9563d_rect Cert9563dV2B11.rect_42_ok h1' h2' h3'
                (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
                (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
                (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
                (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-139323 : ℝ) / 250000))
                h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                h6_6T (by norm_num) (by norm_num) (by constructor <;> norm_num)
                (by simpa only [show Cert9563dV2B11.lo_42 = loRef from rfl, show Cert9563dV2B11.hi_42 = hiRef from rfl] using hx)
                h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3 ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3 h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)

-- Subcase C3c2 (20 rects)
private theorem close_C3c2 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.06) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.20) (h3 : 2.04 ≤ y3 ∧ y3 ≤ 2.20) (h23 : y2 ≤ y3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h23 : symHolds .ord23 ![y1, y2, y3] := fun _ _ => h23
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 309 / 125 := ⟨h5.1, by norm_num at h5 ⊢; linarith⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 309 / 125 := ⟨h6.1, by norm_num at h6 ⊢; linarith⟩
  have h1c : 2 ≤ y1 ∧ y1 ≤ 2.26 := ⟨h1.1, by linarith⟩; have h3c : 2 ≤ y3 ∧ y3 ≤ 2.20 := ⟨by linarith, h3.2⟩
  have h1' : 2 ≤ y1 ∧ y1 ≤ 2.52 := ⟨h1.1, by linarith⟩; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2.1, by linarith⟩; have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨by linarith, by linarith⟩
  let loRef := Cert9563dV2B11.lo_43
  let hiRef := Cert9563dV2B11.hi_43
  have hx : ∀ i : Fin 3, cqrToR (loRef i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
      (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hiRef i) := by
    intro i; fin_cases i <;> (dsimp [loRef, hiRef, Cert9563dV2B11.lo_43, Cert9563dV2B11.hi_43, cqrToR]; constructor <;> norm_num <;> linarith)
  rcases le_total y5 ((1059 : ℝ) / 500) with hcut | hcut
  · have h5_1L := And.intro h5.1 hcut
    rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
    · have h6_2B := And.intro h6.1 hcut
      rcases le_total y5 ((2059 : ℝ) / 1000) with hcut | hcut
      · have h5_3L := And.intro h5_1L.1 hcut
        rcases le_total y6 ((2059 : ℝ) / 1000) with hcut | hcut
        · have h6_4B := And.intro h6_2B.1 hcut
          exact close_9563d_rect Cert9563dV2B11.rect_43_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((2059 : ℝ) / 1000)) (p5 := ((10177 : ℝ) / 5000))
            (a6 := (2 : ℝ)) (b6 := ((2059 : ℝ) / 1000)) (p6 := ((10177 : ℝ) / 5000))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 125000)) (lin0 := ((-39849 : ℝ) / 250000))
            h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B11.lo_43 = loRef from rfl, show Cert9563dV2B11.hi_43 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6_2B.2
          exact close_9563d_rect Cert9563dV2B11.rect_44_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((2059 : ℝ) / 1000)) (p5 := ((10177 : ℝ) / 5000))
            (a6 := ((2059 : ℝ) / 1000)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((1309 : ℝ) / 625))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 125000)) (lin0 := ((-5903 : ℝ) / 31250))
            h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4T (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B11.lo_44 = loRef from rfl, show Cert9563dV2B11.hi_44 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h5_3R := And.intro hcut h5_1L.2
        exact close_9563d_rect Cert9563dV2B11.rect_45_ok h1' h2' h3'
          (a5 := ((2059 : ℝ) / 1000)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((1309 : ℝ) / 625))
          (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
          (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
          (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-52711 : ℝ) / 250000))
          h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B11.lo_45 = loRef from rfl, show Cert9563dV2B11.hi_45 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
    · have h6_2T := And.intro hcut h6.2
      rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
      · have h6_3B := And.intro h6_2T.1 hcut
        exact close_9563d_rect Cert9563dV2B11.rect_46_ok h1' h2' h3'
          (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
          (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
          (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
          (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-65573 : ℝ) / 250000))
          h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B11.lo_46 = loRef from rfl, show Cert9563dV2B11.hi_46 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6_2T.2
        rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
        · have h6_4B := And.intro h6_3T.1 hcut
          exact close_9563d_rect Cert9563dV2B11.rect_49_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
            (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-80323 : ℝ) / 250000))
            h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B11.lo_49 = loRef from rfl, show Cert9563dV2B11.hi_49 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6_3T.2
          exact close_9563d_rect Cert9563dV2B11.rect_50_ok h1' h2' h3'
            (a5 := (2 : ℝ)) (b5 := ((1059 : ℝ) / 500)) (p5 := ((5177 : ℝ) / 2500))
            (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-95073 : ℝ) / 250000))
            h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4T (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B11.lo_50 = loRef from rfl, show Cert9563dV2B11.hi_50 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
  · have h5_1R := And.intro hcut h5.2
    rcases le_total y5 ((559 : ℝ) / 250) with hcut | hcut
    · have h5_2L := And.intro h5_1R.1 hcut
      rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
      · have h6_3B := And.intro h6.1 hcut
        exact close_9563d_rect Cert9563dV2B11.rect_47_ok h1' h2' h3'
          (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
          (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
          (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
          (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-65573 : ℝ) / 250000))
          h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
          h6_3B (by norm_num) (by norm_num) (by constructor <;> norm_num)
          (by simpa only [show Cert9563dV2B11.lo_47 = loRef from rfl, show Cert9563dV2B11.hi_47 = hiRef from rfl] using hx)
          h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
          (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
      · have h6_3T := And.intro hcut h6.2
        rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
        · have h6_4B := And.intro h6_3T.1 hcut
          exact close_9563d_rect Cert9563dV2B11.rect_48_ok h1' h2' h3'
            (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
            (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-80323 : ℝ) / 250000))
            h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B11.lo_48 = loRef from rfl, show Cert9563dV2B11.hi_48 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inr ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6_3T.2
          rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
          · have h6_5B := And.intro h6_4T.1 hcut
            exact close_9563d_rect Cert9563dV2B11.rect_51_ok h1' h2' h3'
              (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
              (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-95073 : ℝ) / 250000))
              h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B11.lo_51 = loRef from rfl, show Cert9563dV2B11.hi_51 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h6_5T := And.intro hcut h6_4T.2
            exact close_9563d_rect Cert9563dV2B11.rect_52_ok h1' h2' h3'
              (a5 := ((1059 : ℝ) / 500)) (b5 := ((559 : ℝ) / 250)) (p5 := ((1368 : ℝ) / 625))
              (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-109823 : ℝ) / 250000))
              h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5T (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B11.lo_52 = loRef from rfl, show Cert9563dV2B11.hi_52 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h5_2R := And.intro hcut h5_1R.2
      rcases le_total y5 ((1177 : ℝ) / 500) with hcut | hcut
      · have h5_3L := And.intro h5_2R.1 hcut
        rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
        · have h6_4B := And.intro h6.1 hcut
          exact close_9563d_rect Cert9563dV2B11.rect_53_ok h1' h2' h3'
            (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
            (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
            (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
            (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-80323 : ℝ) / 250000))
            h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
            h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
            (by simpa only [show Cert9563dV2B11.lo_53 = loRef from rfl, show Cert9563dV2B11.hi_53 = hiRef from rfl] using hx)
            h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
            (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6.2
          rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
          · have h6_5B := And.intro h6_4T.1 hcut
            exact close_9563d_rect Cert9563dV2B11.rect_54_ok h1' h2' h3'
              (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
              (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-95073 : ℝ) / 250000))
              h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B11.lo_54 = loRef from rfl, show Cert9563dV2B11.hi_54 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h6_5T := And.intro hcut h6_4T.2
            rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
            · have h6_6B := And.intro h6_5T.1 hcut
              exact close_9563d_rect Cert9563dV2B12.rect_58_ok h1' h2' h3'
                (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
                (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
                (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
                (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-109823 : ℝ) / 250000))
                h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
                h6_6B (by norm_num) (by norm_num) (by constructor <;> norm_num)
                (by simpa only [show Cert9563dV2B12.lo_58 = loRef from rfl, show Cert9563dV2B12.hi_58 = hiRef from rfl] using hx)
                h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
            · have h6_6T := And.intro hcut h6_5T.2
              exact close_9563d_rect Cert9563dV2B12.rect_59_ok h1' h2' h3'
                (a5 := ((559 : ℝ) / 250)) (b5 := ((1177 : ℝ) / 500)) (p5 := ((5767 : ℝ) / 2500))
                (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
                (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
                (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-124573 : ℝ) / 250000))
                h5_3L (by norm_num) (by norm_num) (by constructor <;> norm_num)
                h6_6T (by norm_num) (by norm_num) (by constructor <;> norm_num)
                (by simpa only [show Cert9563dV2B12.lo_59 = loRef from rfl, show Cert9563dV2B12.hi_59 = hiRef from rfl] using hx)
                h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
      · have h5_3R := And.intro hcut h5_2R.2
        rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
        · have h6_4B := And.intro h6.1 hcut
          rcases le_total y5 ((2413 : ℝ) / 1000) with hcut | hcut
          · have h5_5L := And.intro h5_3R.1 hcut
            exact close_9563d_rect Cert9563dV2B12.rect_55_ok h1' h2' h3'
              (a5 := ((1177 : ℝ) / 500)) (b5 := ((2413 : ℝ) / 1000)) (p5 := ((11947 : ℝ) / 5000))
              (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-44793 : ℝ) / 125000))
              h5_5L (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B12.lo_55 = loRef from rfl, show Cert9563dV2B12.hi_55 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h5_5R := And.intro hcut h5_3R.2
            exact close_9563d_rect Cert9563dV2B12.rect_56_ok h1' h2' h3'
              (a5 := ((2413 : ℝ) / 1000)) (b5 := ((309 : ℝ) / 125)) (p5 := ((6121 : ℝ) / 2500))
              (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-96961 : ℝ) / 250000))
              h5_5R (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_4B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B12.lo_56 = loRef from rfl, show Cert9563dV2B12.hi_56 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
        · have h6_4T := And.intro hcut h6.2
          rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
          · have h6_5B := And.intro h6_4T.1 hcut
            exact close_9563d_rect Cert9563dV2B12.rect_57_ok h1' h2' h3'
              (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
              (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
              (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
              (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-109823 : ℝ) / 250000))
              h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
              h6_5B (by norm_num) (by norm_num) (by constructor <;> norm_num)
              (by simpa only [show Cert9563dV2B12.lo_57 = loRef from rfl, show Cert9563dV2B12.hi_57 = hiRef from rfl] using hx)
              h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
              (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
          · have h6_5T := And.intro hcut h6_4T.2
            rcases le_total y6 ((1177 : ℝ) / 500) with hcut | hcut
            · have h6_6B := And.intro h6_5T.1 hcut
              exact close_9563d_rect Cert9563dV2B12.rect_60_ok h1' h2' h3'
                (a5 := ((1177 : ℝ) / 500)) (b5 := ((309 : ℝ) / 125)) (p5 := ((3031 : ℝ) / 1250))
                (a6 := ((559 : ℝ) / 250)) (b6 := ((1177 : ℝ) / 500)) (p6 := ((5767 : ℝ) / 2500))
                (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
                (pen5 := ((531 : ℝ) / 62500)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-124573 : ℝ) / 250000))
                h5_3R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                h6_6B (by norm_num) (by norm_num) (by constructor <;> norm_num)
                (by simpa only [show Cert9563dV2B12.lo_60 = loRef from rfl, show Cert9563dV2B12.hi_60 = hiRef from rfl] using hx)
                h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
            · have h6_6T := And.intro hcut h6_5T.2
              rcases le_total y5 ((2413 : ℝ) / 1000) with hcut | hcut
              · have h5_7L := And.intro h5_3R.1 hcut
                exact close_9563d_rect Cert9563dV2B12.rect_61_ok h1' h2' h3'
                  (a5 := ((1177 : ℝ) / 500)) (b5 := ((2413 : ℝ) / 1000)) (p5 := ((11947 : ℝ) / 5000))
                  (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
                  (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
                  (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-33459 : ℝ) / 62500))
                  h5_7L (by norm_num) (by norm_num) (by constructor <;> norm_num)
                  h6_6T (by norm_num) (by norm_num) (by constructor <;> norm_num)
                  (by simpa only [show Cert9563dV2B12.lo_61 = loRef from rfl, show Cert9563dV2B12.hi_61 = hiRef from rfl] using hx)
                  h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                  (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                  (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
              · have h5_7R := And.intro hcut h5_3R.2
                exact close_9563d_rect Cert9563dV2B12.rect_62_ok h1' h2' h3'
                  (a5 := ((2413 : ℝ) / 1000)) (b5 := ((309 : ℝ) / 125)) (p5 := ((6121 : ℝ) / 2500))
                  (a6 := ((1177 : ℝ) / 500)) (b6 := ((309 : ℝ) / 125)) (p6 := ((3031 : ℝ) / 1250))
                  (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
                  (pen5 := ((531 : ℝ) / 125000)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-141211 : ℝ) / 250000))
                  h5_7R (by norm_num) (by norm_num) (by constructor <;> norm_num)
                  h6_6T (by norm_num) (by norm_num) (by constructor <;> norm_num)
                  (by simpa only [show Cert9563dV2B12.lo_62 = loRef from rfl, show Cert9563dV2B12.hi_62 = hiRef from rfl] using hx)
                  h23 (fun _ q hq => deriv_C3c_Lo h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2 h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2 ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                  (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
                  (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)

-- Subcase C3c3 (4 rects)
private theorem close_C3c3 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.06) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.04) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.04) (h23 : y2 ≤ y3)
    (h5 : 2.24 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h23 : symHolds .ord23 ![y1, y2, y3] := fun _ _ => h23
  have h5 : (56 : ℝ) / 25 ≤ y5 ∧ y5 ≤ 309 / 125 := ⟨by norm_num at h5 ⊢; linarith, by norm_num at h5 ⊢; linarith⟩
  have h6 : (2 : ℝ) ≤ y6 ∧ y6 ≤ 309 / 125 := ⟨h6.1, by norm_num at h6 ⊢; linarith⟩
  have h1c : 2 ≤ y1 ∧ y1 ≤ 2.26 := ⟨h1.1, by linarith⟩; have h2c : 2 ≤ y2 ∧ y2 ≤ 2.20 := ⟨h2.1, by linarith⟩; have h3c : 2 ≤ y3 ∧ y3 ≤ 2.20 := ⟨h3.1, by linarith⟩
  have h1' : 2 ≤ y1 ∧ y1 ≤ 2.52 := ⟨h1.1, by linarith⟩; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2.1, by linarith⟩; have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨h3.1, by linarith⟩
  let loRef := Cert9563dV2B12.lo_63
  let hiRef := Cert9563dV2B12.hi_63
  have hx : ∀ i : Fin 3, cqrToR (loRef i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
      (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hiRef i) := by
    intro i; fin_cases i <;> (dsimp [loRef, hiRef, Cert9563dV2B12.lo_63, Cert9563dV2B12.hi_63, cqrToR]; constructor <;> norm_num <;> linarith)
  rcases le_total y6 ((1059 : ℝ) / 500) with hcut | hcut
  · have h6_1B := And.intro h6.1 hcut
    rcases le_total y5 ((589 : ℝ) / 250) with hcut | hcut
    · have h5_2L := And.intro h5.1 hcut
      exact close_9563d_rect Cert9563dV2B12.rect_63_ok h1' h2' h3'
        (a5 := ((56 : ℝ) / 25)) (b5 := ((589 : ℝ) / 250)) (p5 := ((2887 : ℝ) / 1250))
        (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
        (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
        (pen5 := ((261 : ℝ) / 31250)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-80637 : ℝ) / 250000))
        h5_2L (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_1B (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B12.lo_63 = loRef from rfl, show Cert9563dV2B12.hi_63 = hiRef from rfl] using hx)
        h23 (fun _ q hq => deriv_C3c_Lo h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h5_2R := And.intro hcut h5.2
      exact close_9563d_rect Cert9563dV2B12.rect_64_ok h1' h2' h3'
        (a5 := ((589 : ℝ) / 250)) (b5 := ((309 : ℝ) / 125)) (p5 := ((1516 : ℝ) / 625))
        (a6 := (2 : ℝ)) (b6 := ((1059 : ℝ) / 500)) (p6 := ((5177 : ℝ) / 2500))
        (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
        (pen5 := ((261 : ℝ) / 31250)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-95137 : ℝ) / 250000))
        h5_2R (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_1B (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B12.lo_64 = loRef from rfl, show Cert9563dV2B12.hi_64 = hiRef from rfl] using hx)
        h23 (fun _ q hq => deriv_C3c_Lo h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
  · have h6_1T := And.intro hcut h6.2
    rcases le_total y6 ((559 : ℝ) / 250) with hcut | hcut
    · have h6_2B := And.intro h6_1T.1 hcut
      exact close_9563d_rect Cert9563dV2B12.rect_65_ok h1' h2' h3'
        (a5 := ((56 : ℝ) / 25)) (b5 := ((309 : ℝ) / 125)) (p5 := ((1487 : ℝ) / 625))
        (a6 := ((1059 : ℝ) / 500)) (b6 := ((559 : ℝ) / 250)) (p6 := ((1368 : ℝ) / 625))
        (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
        (pen5 := ((261 : ℝ) / 15625)) (pen6 := ((531 : ℝ) / 62500)) (lin0 := ((-4247 : ℝ) / 10000))
        h5 (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B12.lo_65 = loRef from rfl, show Cert9563dV2B12.hi_65 = hiRef from rfl] using hx)
        h23 (fun _ q hq => deriv_C3c_Lo h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h6_2T := And.intro hcut h6_1T.2
      exact close_9563d_rect Cert9563dV2B12.rect_66_ok h1' h2' h3'
        (a5 := ((56 : ℝ) / 25)) (b5 := ((309 : ℝ) / 125)) (p5 := ((1487 : ℝ) / 625))
        (a6 := ((559 : ℝ) / 250)) (b6 := ((309 : ℝ) / 125)) (p6 := ((1486 : ℝ) / 625))
        (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
        (pen5 := ((261 : ℝ) / 15625)) (pen6 := ((531 : ℝ) / 31250)) (lin0 := ((-131899 : ℝ) / 250000))
        h5 (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_2T (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B12.lo_66 = loRef from rfl, show Cert9563dV2B12.hi_66 = hiRef from rfl] using hx)
        h23 (fun _ q hq => deriv_C3c_Lo h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Hi h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6) (fun _ q hq => deriv_C3c_Lo h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)

-- Subcase C3c4 (3 rects)
private theorem close_C3c4 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.06) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.04) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.04) (h23 : y2 ≤ y3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.24) (h6 : 2.24 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  have h23 : symHolds .ord23 ![y1, y2, y3] := fun _ _ => h23
  have h5 : (2 : ℝ) ≤ y5 ∧ y5 ≤ 56 / 25 := ⟨h5.1, by norm_num at h5 ⊢; linarith⟩
  have h6 : (56 : ℝ) / 25 ≤ y6 ∧ y6 ≤ 309 / 125 := ⟨by norm_num at h6 ⊢; linarith, by norm_num at h6 ⊢; linarith⟩
  have h1c : 2 ≤ y1 ∧ y1 ≤ 2.26 := ⟨h1.1, by linarith⟩; have h2c : 2 ≤ y2 ∧ y2 ≤ 2.20 := ⟨h2.1, by linarith⟩; have h3c : 2 ≤ y3 ∧ y3 ≤ 2.20 := ⟨h3.1, by linarith⟩
  have h1' : 2 ≤ y1 ∧ y1 ≤ 2.52 := ⟨h1.1, by linarith⟩; have h2' : 2 ≤ y2 ∧ y2 ≤ 2.52 := ⟨h2.1, by linarith⟩; have h3' : 2 ≤ y3 ∧ y3 ≤ 2.52 := ⟨h3.1, by linarith⟩
  have h6c : (2 : ℝ) ≤ y6 ∧ y6 ≤ 309 / 125 := ⟨by linarith, h6.2⟩
  let loRef := Cert9563dV2B12.lo_67
  let hiRef := Cert9563dV2B12.hi_67
  have hx : ∀ i : Fin 3, cqrToR (loRef i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
      (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hiRef i) := by
    intro i; fin_cases i <;> (dsimp [loRef, hiRef, Cert9563dV2B12.lo_67, Cert9563dV2B12.hi_67, cqrToR]; constructor <;> norm_num <;> linarith)
  rcases le_total y5 ((53 : ℝ) / 25) with hcut | hcut
  · have h5_1L := And.intro h5.1 hcut
    rcases le_total y6 ((589 : ℝ) / 250) with hcut | hcut
    · have h6_2B := And.intro h6.1 hcut
      exact close_9563d_rect Cert9563dV2B12.rect_67_ok h1' h2' h3'
        (a5 := (2 : ℝ)) (b5 := ((53 : ℝ) / 25)) (p5 := ((259 : ℝ) / 125))
        (a6 := ((56 : ℝ) / 25)) (b6 := ((589 : ℝ) / 250)) (p6 := ((2887 : ℝ) / 1250))
        (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
        (pen5 := ((27 : ℝ) / 3125)) (pen6 := ((261 : ℝ) / 31250)) (lin0 := ((-80823 : ℝ) / 250000))
        h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_2B (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B12.lo_67 = loRef from rfl, show Cert9563dV2B12.hi_67 = hiRef from rfl] using hx)
        h23 (fun _ q hq => deriv_C3c_Lo h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6c) (fun _ q hq => deriv_C3c_Hi h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6c) (fun _ q hq => deriv_C3c_Lo h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h6_2T := And.intro hcut h6.2
      exact close_9563d_rect Cert9563dV2B12.rect_68_ok h1' h2' h3'
        (a5 := (2 : ℝ)) (b5 := ((53 : ℝ) / 25)) (p5 := ((259 : ℝ) / 125))
        (a6 := ((589 : ℝ) / 250)) (b6 := ((309 : ℝ) / 125)) (p6 := ((1516 : ℝ) / 625))
        (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
        (pen5 := ((27 : ℝ) / 3125)) (pen6 := ((261 : ℝ) / 31250)) (lin0 := ((-95323 : ℝ) / 250000))
        h5_1L (by norm_num) (by norm_num) (by constructor <;> norm_num)
        h6_2T (by norm_num) (by norm_num) (by constructor <;> norm_num)
        (by simpa only [show Cert9563dV2B12.lo_68 = loRef from rfl, show Cert9563dV2B12.hi_68 = hiRef from rfl] using hx)
        h23 (fun _ q hq => deriv_C3c_Lo h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6c) (fun _ q hq => deriv_C3c_Hi h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6c) (fun _ q hq => deriv_C3c_Lo h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
        (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)
  · have h5_1R := And.intro hcut h5.2
    exact close_9563d_rect Cert9563dV2B12.rect_69_ok h1' h2' h3'
      (a5 := ((53 : ℝ) / 25)) (b5 := ((56 : ℝ) / 25)) (p5 := ((274 : ℝ) / 125))
      (a6 := ((56 : ℝ) / 25)) (b6 := ((309 : ℝ) / 125)) (p6 := ((1487 : ℝ) / 625))
      (m5Lo := ((8 : ℝ) / 25)) (m5Hi := ((31 : ℝ) / 50)) (m6Lo := ((8 : ℝ) / 25)) (m6Hi := ((31 : ℝ) / 50))
      (pen5 := ((27 : ℝ) / 3125)) (pen6 := ((261 : ℝ) / 15625)) (lin0 := ((-106611 : ℝ) / 250000))
      h5_1R (by norm_num) (by norm_num) (by constructor <;> norm_num)
      h6 (by norm_num) (by norm_num) (by constructor <;> norm_num)
      (by simpa only [show Cert9563dV2B12.lo_69 = loRef from rfl, show Cert9563dV2B12.hi_69 = hiRef from rfl] using hx)
      h23 (fun _ q hq => deriv_C3c_Lo h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6c) (fun _ q hq => deriv_C3c_Hi h1c h2c h3c ⟨by linarith [hq.1], by linarith [hq.2]⟩ h6c) (fun _ q hq => deriv_C3c_Lo h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num)) (fun _ q hq => deriv_C3c_Hi h1c h3c h2c ⟨by linarith [hq.1], by linarith [hq.2]⟩ (by constructor <;> norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
      (by norm_num [evalAff3, cqrToR]) (by norm_num [evalAff3, cqrToR])
      (by norm_num) (Or.inl ⟨rfl, rfl, rfl⟩)

-- Main theorem: mainEstimate_9563139965_d_proved
private theorem mainEstimate_9563139965_d_ord {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52) (h23 : y2 ≤ y3)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2.472) (h6 : 2 ≤ y6 ∧ y6 ≤ 2.472) :
    taum y1 y2 y3 3 y5 y6 + 0.5 * (8.472 / 2 - y5 - y6) > 0.467 / 2 := by
  rcases le_total (2.20 : ℝ) y2 with h2ge | h2le
  · exact close_C1 h1 ⟨h2ge, h2.2⟩ ⟨by linarith, h3.2⟩ h23 h5 h6
  · rcases le_total (2.20 : ℝ) y3 with h3ge | h3le
    · exact close_C2 h1 ⟨h2.1, h2le⟩ ⟨h3ge, h3.2⟩ h5 h6
    · rcases le_total (2.26 : ℝ) y1 with h1ge | h1le
      · exact close_C3b ⟨h1ge, h1.2⟩ ⟨h2.1, h2le⟩ ⟨h3.1, h3le⟩ h23 h5 h6
      · rcases le_total (2.06 : ℝ) y1 with h1ge' | h1le'
        · exact close_C3c1 ⟨h1ge', h1le⟩ ⟨h2.1, h2le⟩ ⟨h3.1, h3le⟩ h23 h5 h6
        · rcases le_total (2.04 : ℝ) y3 with h3ge' | h3le'
          · exact close_C3c2 ⟨h1.1, h1le'⟩ ⟨h2.1, h2le⟩ ⟨h3ge', h3le⟩ h23 h5 h6
          · have h2_204 : 2 ≤ y2 ∧ y2 ≤ 2.04 := ⟨h2.1, by linarith⟩
            rcases le_total (2.24 : ℝ) y5 with h5ge | h5le
            · exact close_C3c3 ⟨h1.1, h1le'⟩ h2_204 ⟨h3.1, h3le'⟩ h23 ⟨h5ge, h5.2⟩ h6
            · rcases le_total (2.24 : ℝ) y6 with h6ge | h6le
              · exact close_C3c4 ⟨h1.1, h1le'⟩ h2_204 ⟨h3.1, h3le'⟩ h23 ⟨h5.1, h5le⟩ ⟨h6ge, h6.2⟩
              · exact close_C3a ⟨h1.1, h1le'⟩ h2_204 ⟨h3.1, h3le'⟩ h23 ⟨h5.1, h5le⟩ ⟨h6.1, h6le⟩

theorem mainEstimate_9563139965_d_proved : mainEstimate_9563139965_d := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  rw [hh0] at h1h h2h h3h
  have hy4 : y4 = 3 := by linarith
  subst hy4
  rcases le_total y2 y3 with h23 | h32
  · exact mainEstimate_9563139965_d_ord ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ h23 ⟨h5l, h5h⟩ ⟨h6l, h6h⟩
  · have h := mainEstimate_9563139965_d_ord ⟨h1l, h1h⟩ ⟨h3l, h3h⟩ ⟨h2l, h2h⟩ h32 ⟨h6l, h6h⟩ ⟨h5l, h5h⟩
    rw [taum_swap23]
    linarith

end Kepler.Nli.T11Direct.Close9563d
