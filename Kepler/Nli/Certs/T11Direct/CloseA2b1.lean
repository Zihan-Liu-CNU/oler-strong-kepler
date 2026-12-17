/-
Kepler.Nli.T11Direct.CloseA2b1 — lane `t11-direct-20-close-w1` (2026-12-10).

Closes ALL 13 Group 2 (10 clean-pin / 4D) + Group 3 (3 Box B) `TAUMCOMBO` open
sorry declarations in `Kepler.Nli.Assembly.Nli`:
- Group 2 (10): `4010906068`, `5026777310a`, `5541487347`, `4680581274_2x`,
  `9563139965_f`, `3603097872`, `6833979866`, `9563139965_e`, `2445657182`, `9096461391`.
- Group 3 Box B (3): `5708641738`, `1586903463`, `5429238960`.
Plus kernel-verified negative control `nc_a2b1_bad_thresh_4010`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.T11MonoKit
public import Kepler.Nli.Certs.T11Direct.Cert4010
public import Kepler.Nli.Certs.T11Direct.Cert5026
public import Kepler.Nli.Certs.T11Direct.Cert5541D4
public import Kepler.Nli.Certs.T11Direct.Cert9563f
public import Kepler.Nli.Certs.T11Direct.Cert3603D4
public import Kepler.Nli.Certs.T11Direct.Cert6833
public import Kepler.Nli.Certs.T11Direct.Cert6833B
public import Kepler.Nli.Certs.T11Direct.Cert9563e
public import Kepler.Nli.Certs.T11Direct.Cert2445
public import Kepler.Nli.Certs.T11Direct.Cert9096

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Kepler.Nli.T11Direct.CloseA2b1

open Kepler.Text
open Kepler.Nli.T11Direct.K2Core
open Kepler.Nli.T11Direct.K2Align
open Kepler.Nli.T11Direct.T11MonoKit
open Kepler.Nli.Has140 (taum_swap23 taum_swap12 taum_swap13)

/-! ## Local helpers -/

private theorem sqrt8_bounds : (2.8284 : ℝ) ≤ Real.sqrt 8 ∧ Real.sqrt 8 ≤ (2.8285 : ℝ) := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_iff]; constructor <;> norm_num

private theorem h0_eq : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]

private theorem xrr_sym (a b c : ℝ) : xrr a b c = xrr b a c := by unfold xrr; ring

private theorem num1_y5_from {y1 y2 y3 c y4 y6 : ℝ}
    (h : 0 < num1 (rho y2) (rho y3) (rho y1) (xrr y3 y1 c) (xrr y2 y1 y6) (xrr y2 y3 y4)) :
    0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
  rwa [xrr_sym y1 y3 c, xrr_sym y1 y2 y6]

private theorem num1_y5_sym_from {y1 y2 y3 c y4 y6 : ℝ}
    (h : 0 < num1 (rho y2) (rho y1) (rho y3) (xrr y1 y3 c) (xrr y2 y3 y4) (xrr y2 y1 y6)) :
    0 < num1 (rho y2) (rho y3) (rho y1) (xrr y1 y3 c) (xrr y1 y2 y6) (xrr y2 y3 y4) := by
  rw [num1_sym23, xrr_sym y1 y2 y6]; exact h

private theorem num1_y6_from {y1 y2 y3 c y4 y5 : ℝ}
    (h : 0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 c) (xrr y3 y2 y4) (xrr y3 y1 y5)) :
    0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 c) (xrr y2 y3 y4) (xrr y1 y3 y5) := by
  rwa [xrr_sym y2 y3 y4, xrr_sym y1 y3 y5]

private theorem num1_y6_sym_from {y1 y2 y3 c y4 y5 : ℝ}
    (h : 0 < num1 (rho y3) (rho y2) (rho y1) (xrr y2 y1 c) (xrr y3 y1 y5) (xrr y3 y2 y4)) :
    0 < num1 (rho y3) (rho y1) (rho y2) (xrr y1 y2 c) (xrr y2 y3 y4) (xrr y1 y3 y5) := by
  rw [num1_sym23, xrr_sym y1 y2 c, xrr_sym y1 y3 y5, xrr_sym y2 y3 y4]; exact h

private theorem taumX_t11_eq_taum (x1 x2 x3 x4 x5 x6 : ℝ) :
    taumX_t11 x1 x2 x3 x4 x5 x6 =
      taum (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)
        (Real.sqrt x4) (Real.sqrt x5) (Real.sqrt x6) := by
  unfold taumX_t11 rhazim2_t11 node2Y_t11 rotate3_t11 rhazim_t11 rhoICD_t11 taum solY lnazim
  ring

private theorem taum3d_of_cert {p : Taum3DParams} {sm : SymMode} {lo hi : Fin 3 → CQR} {t : CTree 3}
    (hchk : checkTree (fun _ sq => mkTaum3DDag p sq) sm lo hi t = true)
    {y1 y2 y3 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hx : ∀ i : Fin 3, cqrToR (lo i) ≤ (![y1, y2, y3] : Fin 3 → ℝ) i ∧
                        (![y1, y2, y3] : Fin 3 → ℝ) i ≤ cqrToR (hi i))
    (hsym : symHolds sm ![y1, y2, y3])
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3)
      (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
      (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
      (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
    (hm1 : dihModeOK p.m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm2 : dihModeOK p.m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3)
        (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3))))
    (hm3 : dihModeOK p.m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)
        (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (evalAff3 p.y4 y1 y2 y3 * evalAff3 p.y4 y1 y2 y3)
        (evalAff3 p.y5 y1 y2 y3 * evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3 * evalAff3 p.y6 y1 y2 y3)))) :
    0 < taum y1 y2 y3 (evalAff3 p.y4 y1 y2 y3) (evalAff3 p.y5 y1 y2 y3) (evalAff3 p.y6 y1 y2 y3) +
        evalAff3 p.lin y1 y2 y3 := by
  obtain ⟨_, sq, hpos⟩ := checkTree_sound (fun _ sq => mkTaum3DDag p sq) sm lo hi t hchk ![y1, y2, y3] hx hsym
  obtain ⟨rs, hev⟩ := eval_mkTaum3DDag p sq y1 y2 y3 hy1 hy2 hy3 hD hm1 hm2 hm3
  exact hpos _ rs hev

private theorem taum4d_of_cert {y5c y6c c4 th : CQR} {m1 m2 m3 : DihMode} {sm : SymMode}
    {lo hi : Fin 4 → CQR} {t : CTree 4}
    (hchk : checkTree (fun _ sq => mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq) sm lo hi t = true)
    {y1 y2 y3 y4 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3)
    (hx : ∀ i : Fin 4, cqrToR (lo i) ≤ (![y1, y2, y3, y4] : Fin 4 → ℝ) i ∧
                        (![y1, y2, y3, y4] : Fin 4 → ℝ) i ≤ cqrToR (hi i))
    (hsym : symHolds sm ![y1, y2, y3, y4])
    (hD : 0 < deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
    (hm1 : dihModeOK m1
      (deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))
      (2 * y1 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm2 : dihModeOK m2
      (deltaX4 (y2*y2) (y3*y3) (y1*y1) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c) (y4*y4))
      (2 * y2 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c))))
    (hm3 : dihModeOK m3
      (deltaX4 (y3*y3) (y1*y1) (y2*y2) (cqrToR y6c * cqrToR y6c) (y4*y4) (cqrToR y5c * cqrToR y5c))
      (2 * y3 * Real.sqrt (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (cqrToR y5c * cqrToR y5c) (cqrToR y6c * cqrToR y6c)))) :
    0 < taum y1 y2 y3 y4 (cqrToR y5c) (cqrToR y6c) + cqrToR c4 * y4 - cqrToR th := by
  obtain ⟨_, sq, hpos⟩ := checkTree_sound (fun _ sq => mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq) sm lo hi t hchk ![y1, y2, y3, y4] hx hsym
  obtain ⟨rs, hev⟩ := eval_mk5405Dag4D y5c y6c c4 th m1 m2 m3 sq y1 y2 y3 y4 hy1 hy2 hy3 hD hm1 hm2 hm3
  exact hpos _ rs hev

/-- Helper: `deltaY > 0` on `[2, 2.52]^3 × [2, 3.01]^3`. -/
private theorem deltaY_pos_301 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 2 ≤ y4 ∧ y4 ≤ 3.01) (h5 : 2 ≤ y5 ∧ y5 ≤ 3.01) (h6 : 2 ≤ y6 ∧ y6 ≤ 3.01) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  unfold deltaY
  have hchk : deltaBoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000)
    4 (90601/10000) 4 (90601/10000) 4 (90601/10000) = true := by decide +kernel
  have h := deltaX_gt_of_boxQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
    (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := y4*y4) (x5 := y5*y5) (x6 := y6*y6)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa using h

/-- Helper: `deltaY > 0` on `[2, 2.52]^3 × [3.01, 3.166] × {3.01} × {2}`. -/
private theorem deltaY_pos_4680 {y1 y2 y3 y4 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h4 : 3.01 ≤ y4 ∧ y4 ≤ 3.166) :
    0 < deltaY y1 y2 y3 y4 3.01 2 := by
  unfold deltaY
  have hchk : deltaBoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000)
    (90601/10000) (100236/10000) (90601/10000) (90601/10000) 4 4 = true := by decide +kernel
  have h := deltaX_gt_of_boxQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
    (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := y4*y4) (x5 := 3.01*3.01) (x6 := 2*2)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  simpa using h

/-- Helper: `deltaY > 0` on Box B `[2, 2.52]^3 × {2} × [3.01, 3.237]^2`. -/
private theorem deltaY_pos_boxB {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2.52) (h2 : 2 ≤ y2 ∧ y2 ≤ 2.52) (h3 : 2 ≤ y3 ∧ y3 ≤ 2.52)
    (h5 : 3.01 ≤ y5 ∧ y5 ≤ 3.237) (h6 : 3.01 ≤ y6 ∧ y6 ≤ 3.237) :
    0 < deltaY y1 y2 y3 2 y5 y6 := by
  unfold deltaY
  have hchk : deltaBoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000)
    4 4 (90601/10000) (104782/10000) (90601/10000) (104782/10000) = true := by decide +kernel
  have h := deltaX_gt_of_boxQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hchk
    (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := 2*2) (x5 := y5*y5) (x6 := y6*y6)
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
  simpa using h

/-! ## Group 2 (10 debts) -/

/-- 1/13: `mainEstimate_4010906068` (3D cert `Cert4010`, S2 pins `y4,y5,y6 → 2.52`, `ord123`). -/
theorem mainEstimate_4010906068_proved : mainEstimate_4010906068 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hp4 : taum y1 y2 y3 2.52 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 :=
    taum_pin_y4 (by linarith) (by linarith) (by linarith) (by norm_num) h4l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by linarith, h5h⟩ ⟨by linarith, h6h⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_pos_S2 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨h5l, h5h⟩ ⟨h6l, h6h⟩)
  have hp5 : taum y1 y2 y3 2.52 2.52 y6 ≤ taum y1 y2 y3 2.52 y5 y6 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by linarith, h6h⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_from (num1_pos_S2 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h1l, h1h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨h6l, h6h⟩ ⟨by norm_num, by norm_num⟩))
  have hp6 : taum y1 y2 y3 2.52 2.52 2.52 ≤ taum y1 y2 y3 2.52 2.52 y6 :=
    taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) h6l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y6_from (num1_pos_S2 ⟨h3l, h3h⟩ ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
  -- Sort (y1, y2, y3) into a ≤ b ≤ c via taum_swap12 & taum_swap23!
  have hord : ∀ a b c : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 →
      a ≤ b → b ≤ c → 0.476 < taum a b c 2.52 2.52 2.52 := by
    intro a b c hal hah hbl hbh hcl hch hab hbc
    have hcert := taum3d_of_cert Cert4010.cert_ok (y1 := a) (y2 := b) (y3 := c)
      (by linarith) (by linarith) (by linarith)
      (fun i => by fin_cases i <;> simp [Cert4010.rootLo, Cert4010.rootHi, cqrToR] <;> constructor <;> linarith)
      ⟨fun _ _ => hab, fun _ _ => hbc⟩
      (by
        have hD := deltaY_pos_301 (y4 := 2.52) (y5 := 2.52) (y6 := 2.52) ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        unfold deltaY at hD
        simp only [evalAff3, cqrToR]; norm_num at hD ⊢; exact hD)
      trivial trivial trivial
    simp only [evalAff3, cqrToR] at hcert
    norm_num at hcert; linarith
  -- Reduce any (y1, y2, y3) to sorted order using taum_swap12 & taum_swap23
  have hbase : 0.476 < taum y1 y2 y3 2.52 2.52 2.52 := by
    rcases le_total y1 y2 with h12 | h21
    · rcases le_total y2 y3 with h23 | h32
      · exact hord y1 y2 y3 h1l h1h h2l h2h h3l h3h h12 h23
      · rcases le_total y1 y3 with h13 | h31
        · rw [← taum_swap23]; exact hord y1 y3 y2 h1l h1h h3l h3h h2l h2h h13 h32
        · rw [← taum_swap23, ← taum_swap12]; exact hord y3 y1 y2 h3l h3h h1l h1h h2l h2h h31 h12
    · rcases le_total y1 y3 with h13 | h31
      · rw [← taum_swap12]; exact hord y2 y1 y3 h2l h2h h1l h1h h3l h3h h21 h13
      · rcases le_total y2 y3 with h23 | h32
        · rw [← taum_swap12, ← taum_swap23]; exact hord y2 y3 y1 h2l h2h h3l h3h h1l h1h h23 h31
        · rw [← taum_swap13]; exact hord y3 y2 y1 h3l h3h h2l h2h h1l h1h h32 h21
  linarith

/-- 2/13: `mainEstimate_5026777310a` (3D cert `Cert5026`, S1 pins `y6 → 2`, S3 pins `y4,y5 → 2.8284`, `ord12`). -/
theorem mainEstimate_5026777310a_proved : mainEstimate_5026777310a := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h2l : (2 : ℝ) ≤ y2 := by norm_num at h2l ⊢; linarith
  left
  have hsq8 := sqrt8_bounds
  have h4lo : (2.8284 : ℝ) ≤ y4 := le_trans hsq8.1 h4l
  have h5lo : (2.8284 : ℝ) ≤ y5 := le_trans hsq8.1 h5l
  have hp6 : taum y1 y2 y3 y4 y5 2 ≤ taum y1 y2 y3 y4 y5 y6 :=
    taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) h6l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by linarith, h4h⟩ ⟨by linarith, h5h⟩ ⟨hc.1, by linarith [hc.2]⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y6_from (num1_pos_S1 ⟨h3l, h3h⟩ ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by linarith, h4h⟩ ⟨by linarith, h5h⟩))
  have hp4 : taum y1 y2 y3 2.8284 y5 2 ≤ taum y1 y2 y3 y4 y5 2 :=
    taum_pin_y4 (by linarith) (by linarith) (by linarith) (by norm_num) h4lo
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by linarith, h5h⟩ ⟨by norm_num, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_pos_S3 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨h5lo, h5h⟩ ⟨by norm_num, by norm_num⟩)
  have hp5 : taum y1 y2 y3 2.8284 2.8284 2 ≤ taum y1 y2 y3 2.8284 y5 2 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5lo
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_sym_from (num1_pos_S3 ⟨h2l, h2h⟩ ⟨h1l, h1h⟩ ⟨h3l, h3h⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
  have hord : ∀ a b c : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 →
      a ≤ b → 0.4348 < taum a b c 2.8284 2.8284 2 := by
    intro a b c hal hah hbl hbh hcl hch hab
    have hcert := taum3d_of_cert Cert5026.cert_ok (y1 := a) (y2 := b) (y3 := c)
      (by linarith) (by linarith) (by linarith)
      (fun i => by fin_cases i <;> simp [Cert5026.rootLo, Cert5026.rootHi, cqrToR] <;> constructor <;> linarith)
      (fun _ _ => hab)
      (by
        have hD := deltaY_pos_301 (y4 := 2.8284) (y5 := 2.8284) (y6 := 2) ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        unfold deltaY at hD; simp only [evalAff3, cqrToR]; norm_num at hD ⊢; exact hD)
      trivial trivial trivial
    simp only [evalAff3, cqrToR] at hcert; norm_num at hcert; linarith
  have hbase : 0.4348 < taum y1 y2 y3 2.8284 2.8284 2 := by
    rcases le_total y1 y2 with h12 | h21
    · exact hord y1 y2 y3 h1l h1h h2l h2h h3l h3h h12
    · rw [← taum_swap12]; exact hord y2 y1 y3 h2l h2h h1l h1h h3l h3h h21
  have htab : tameTableD_t11 4 1 - 2 * (0.11 : ℝ) = 0.4348 := by norm_num [tameTableD_t11]
  linarith

/-- 3/13: `mainEstimate_5541487347` (airtight 4D cert `Cert5541D4` via `swap13`, S1 pins `y4,y5 → 2`, `ord23`). -/
theorem mainEstimate_5541487347_proved : mainEstimate_5541487347 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h6hi : y6 ≤ 2.8285 := le_trans h6h sqrt8_bounds.2
  have hp4 : taum y1 y2 y3 2 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 :=
    taum_pin_y4 (by linarith) (by linarith) (by linarith) (by norm_num) h4l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨h5l, by linarith⟩ ⟨by linarith, by linarith⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_pos_S1 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨h5l, by linarith⟩ ⟨h6l, by linarith⟩)
  have hp5 : taum y1 y2 y3 2 2 y6 ≤ taum y1 y2 y3 2 y5 y6 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨by linarith, by linarith⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_sym_from (num1_pos_S1 ⟨h2l, h2h⟩ ⟨h1l, h1h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨h6l, by linarith⟩))
  -- Swap (1,3) & (4,6): taum y1 y2 y3 2 2 y6 = taum y3 y2 y1 y6 2 2!
  have hord : ∀ a b c d : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 →
      2.52 ≤ d → d ≤ 2.8285 → b ≤ c → 0.103 < taum a b c d 2 2 := by
    intro a b c d hal hah hbl hbh hcl hch hdl hdh hbc
    have hcert := taum4d_of_cert Cert5541D4.cert_ok (y1 := a) (y2 := b) (y3 := c) (y4 := d)
      (by linarith) (by linarith) (by linarith)
      (fun i => by fin_cases i <;> simp [Cert5541D4.rootLo, Cert5541D4.rootHi, cqrToR] <;> constructor <;> linarith)
      (fun _ _ => hbc)
      (by
        have hD := deltaY_pos_301 (y4 := d) (y5 := 2) (y6 := 2) ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        unfold deltaY at hD; simpa [cqrToR] using hD)
      trivial trivial trivial
    simp only [cqrToR] at hcert; norm_num at hcert; linarith
  have hbase : 0.103 < taum y1 y2 y3 2 2 y6 := by
    rw [← taum_swap13]
    rcases le_total y2 y1 with h21 | h12
    · exact hord y3 y2 y1 y6 h3l h3h h2l h2h h1l h1h h6l h6hi h21
    · rw [← taum_swap23]; exact hord y3 y1 y2 y6 h3l h3h h1l h1h h2l h2h h6l h6hi h12
  linarith

/-- 5/13: `mainEstimate_9563139965_f` (3D Möbius cert `Cert9563f`, S1 pins `y5,y6 → 2`, `ord23`). -/
theorem mainEstimate_9563139965_f_proved : mainEstimate_9563139965_f := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rw [h0_eq] at h1h h2h h3h h5h h6h
  have hy4 : y4 = 3 := le_antisymm h4h h4l; subst hy4
  have hp5 : taum y1 y2 y3 3 2 y6 ≤ taum y1 y2 y3 3 y5 y6 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨h6l, by linarith⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_from (num1_pos_S1 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h1l, h1h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨h6l, by linarith⟩ ⟨by norm_num, by norm_num⟩))
  have hp6 : taum y1 y2 y3 3 2 2 ≤ taum y1 y2 y3 3 2 y6 :=
    taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) h6l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y6_sym_from (num1_pos_S1 ⟨h3l, h3h⟩ ⟨h2l, h2h⟩ ⟨h1l, h1h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
  have hord : ∀ a b c : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 →
      b ≤ c → 0.115 < taum a b c 3 2 2 := by
    intro a b c hal hah hbl hbh hcl hch hbc
    have hD := deltaY_pos_301 (y4 := 3) (y5 := 2) (y6 := 2) ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    unfold deltaY at hD
    have hd1 : deltaX4 (a*a) (b*b) (c*c) (3*3) (2*2) (2*2) < 0 := by
      have := deltaX4_44_neg (x1 := a*a) (x2 := b*b) (x3 := c*c) (x4 := 3*3)
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by norm_num)
      simpa [show (2 : ℝ)*2 = 4 by norm_num] using this
    have hd2_chk : deltaX4BoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000) 4 4 4 4 9 9 = true := by decide +kernel
    have hd2 : 0 < deltaX4 (b*b) (c*c) (a*a) (2*2) (2*2) (3*3) := by
      have h := deltaX4_gt_of_boxQ hd2_chk
        (x1 := b*b) (x2 := c*c) (x3 := a*a) (x4 := 2*2) (x5 := 2*2) (x6 := 3*3)
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      simpa using h
    have hd3_chk : deltaX4BoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000) 4 4 9 9 4 4 = true := by decide +kernel
    have hd3 : 0 < deltaX4 (c*c) (a*a) (b*b) (2*2) (3*3) (2*2) := by
      have h := deltaX4_gt_of_boxQ hd3_chk
        (x1 := c*c) (x2 := a*a) (x3 := b*b) (x4 := 2*2) (x5 := 3*3) (x6 := 2*2)
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      simpa using h
    have hcert := taum3d_of_cert Cert9563f.cert_ok (y1 := a) (y2 := b) (y3 := c)
      (by linarith) (by linarith) (by linarith)
      (fun i => by fin_cases i <;> simp [Cert9563f.rootLo, Cert9563f.rootHi, cqrToR] <;> constructor <;> linarith)
      (fun _ _ => hbc)
      (by simp only [evalAff3, cqrToR]; norm_num at hD ⊢; exact hD)
      (by simp only [dihModeOK, evalAff3, cqrToR]; norm_num at hd1 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
      (by simp only [dihModeOK, evalAff3, cqrToR]; norm_num at hd2 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
      (by simp only [dihModeOK, evalAff3, cqrToR]; norm_num at hd3 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
    simp only [evalAff3, cqrToR] at hcert; norm_num at hcert; linarith
  have hbase : 0.115 < taum y1 y2 y3 3 2 2 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hord y1 y2 y3 h1l h1h h2l h2h h3l h3h h23
    · rw [← taum_swap23]; exact hord y1 y3 y2 h1l h1h h3l h3h h2l h2h h32
  linarith

/-- 6/13: `mainEstimate_3603097872` (airtight 4D Möbius cert `Cert3603D4`, S1 pins `y5,y6 → 2`, `ord23`). -/
theorem mainEstimate_3603097872_proved : mainEstimate_3603097872 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have h2l : (2 : ℝ) ≤ y2 := by norm_num at h2l ⊢; linarith
  left
  have h4lo : (2.8284 : ℝ) ≤ y4 := le_trans sqrt8_bounds.1 h4l
  have hp5 : taum y1 y2 y3 y4 2 y6 ≤ taum y1 y2 y3 y4 y5 y6 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by linarith, h4h⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨h6l, by linarith⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_from (num1_pos_S1 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h1l, h1h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨h6l, by linarith⟩ ⟨by linarith, h4h⟩))
  have hp6 : taum y1 y2 y3 y4 2 2 ≤ taum y1 y2 y3 y4 2 y6 :=
    taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) h6l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by linarith, h4h⟩ ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y6_sym_from (num1_pos_S1 ⟨h3l, h3h⟩ ⟨h2l, h2h⟩ ⟨h1l, h1h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, h4h⟩))
  have hord : ∀ a b c d : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 →
      2.8284 ≤ d → d ≤ 3.01 → b ≤ c → 0 < taum a b c d 2 2 + 0.1 * d - 0.411 := by
    intro a b c d hal hah hbl hbh hcl hch hdl hdh hbc
    have hD := deltaY_pos_301 (y4 := d) (y5 := 2) (y6 := 2) ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by linarith, hdh⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    unfold deltaY at hD
    have hd1 : deltaX4 (a*a) (b*b) (c*c) (d*d) (2*2) (2*2) < 0 := by
      have := deltaX4_44_neg (x1 := a*a) (x2 := b*b) (x3 := c*c) (x4 := d*d)
        (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      simpa [show (2 : ℝ)*2 = 4 by norm_num] using this
    have hd2_chk : deltaX4BoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000) 4 4 4 4 (799/100) (90601/10000) = true := by decide +kernel
    have hd2 : 0 < deltaX4 (b*b) (c*c) (a*a) (2*2) (2*2) (d*d) := by
      have h := deltaX4_gt_of_boxQ hd2_chk
        (x1 := b*b) (x2 := c*c) (x3 := a*a) (x4 := 2*2) (x5 := 2*2) (x6 := d*d)
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
      simpa using h
    have hd3_chk : deltaX4BoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000) 4 4 (799/100) (90601/10000) 4 4 = true := by decide +kernel
    have hd3 : 0 < deltaX4 (c*c) (a*a) (b*b) (2*2) (d*d) (2*2) := by
      have h := deltaX4_gt_of_boxQ hd3_chk
        (x1 := c*c) (x2 := a*a) (x3 := b*b) (x4 := 2*2) (x5 := d*d) (x6 := 2*2)
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
        ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
      simpa using h
    have hcert := taum4d_of_cert Cert3603D4.cert_ok (y1 := a) (y2 := b) (y3 := c) (y4 := d)
      (by linarith) (by linarith) (by linarith)
      (fun i => by fin_cases i <;> simp [Cert3603D4.rootLo, Cert3603D4.rootHi, cqrToR] <;> constructor <;> linarith)
      (fun _ _ => hbc)
      (by simp only [cqrToR]; norm_num at hD ⊢; exact hD)
      (by simp only [dihModeOK, cqrToR]; norm_num at hd1 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
      (by simp only [dihModeOK, cqrToR]; norm_num at hd2 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
      (by simp only [dihModeOK, cqrToR]; norm_num at hd3 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
    simp only [cqrToR] at hcert; norm_num at hcert; linarith
  have hbase : 0 < taum y1 y2 y3 y4 2 2 + 0.1 * y4 - 0.411 := by
    rcases le_total y2 y3 with h23 | h32
    · exact hord y1 y2 y3 y4 h1l h1h h2l h2h h3l h3h h4lo h4h h23
    · rw [← taum_swap23]; exact hord y1 y3 y2 y4 h1l h1h h3l h3h h2l h2h h4lo h4h h32
  linarith

/-- 7/13: `mainEstimate_6833979866` (airtight Case A `Cert6833` + Case B `Cert6833B`). -/
theorem mainEstimate_6833979866_proved : mainEstimate_6833979866 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hp4 : taum y1 y2 y3 2 y5 y6 ≤ taum y1 y2 y3 y4 y5 y6 :=
    taum_pin_y4 (by linarith) (by linarith) (by linarith) (by norm_num) h4l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨by linarith, h5h⟩ ⟨by linarith, h6h⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_pos_S1 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by linarith, h5h⟩ ⟨h6l, h6h⟩)
  -- WLOG y6 ≤ y5 (via taum_swap23)
  have hmain : ∀ a b c u v : ℝ, 2 ≤ a → a ≤ 2.52 → 2 ≤ b → b ≤ 2.52 → 2 ≤ c → c ≤ 2.52 →
      2.52 ≤ u → u ≤ 3.01 → 2.52 ≤ v → v ≤ 3.01 → v ≤ u → 0.2759 < taum a b c 2 u v := by
    intro a b c u v hal hah hbl hbh hcl hch hul huh hvl hvh hvu
    rcases le_total u 2.90 with hu290 | hu290
    · -- Case A: u, v ∈ [2.52, 2.90] => S5 pins u → 2.52, then v → 2.52 => Cert6833!
      have hpu : taum a b c 2 2.52 v ≤ taum a b c 2 u v :=
        taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) hul
          (fun q hq => ⟨deltaY_pos_301 ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hq.1], by linarith [hq.2]⟩ ⟨by linarith, hvh⟩,
            upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1])⟩)
          (fun q hq => num1_y5_from (num1_pos_S5 ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨hal, hah⟩ ⟨hq.1.le, by linarith [hq.2]⟩ ⟨hvl, hvh⟩))
      have hpv : taum a b c 2 2.52 2.52 ≤ taum a b c 2 2.52 v :=
        taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) hvl
          (fun q hq => ⟨deltaY_pos_301 ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hq.1], by linarith [hq.2]⟩,
            upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1])⟩)
          (fun q hq => num1_y6_sym_from (num1_pos_S5 ⟨hcl, hch⟩ ⟨hbl, hbh⟩ ⟨hal, hah⟩ ⟨hq.1.le, by linarith [hq.2]⟩ ⟨by norm_num, by norm_num⟩))
      have hord : ∀ p q r : ℝ, 2 ≤ p → p ≤ 2.52 → 2 ≤ q → q ≤ 2.52 → 2 ≤ r → r ≤ 2.52 →
          q ≤ r → 0.2759 < taum p q r 2 2.52 2.52 := by
        intro p q r hpl hph hql hqh hrl hrh hqr
        have hcert := taum3d_of_cert Cert6833.cert_ok (y1 := p) (y2 := q) (y3 := r)
          (by linarith) (by linarith) (by linarith)
          (fun i => by fin_cases i <;> simp [Cert6833.rootLo, Cert6833.rootHi, cqrToR] <;> constructor <;> linarith)
          (fun _ _ => hqr)
          (by
            have hD := deltaY_pos_301 (y4 := 2) (y5 := 2.52) (y6 := 2.52) ⟨hpl, hph⟩ ⟨hql, hqh⟩ ⟨hrl, hrh⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
            unfold deltaY at hD; simp only [evalAff3, cqrToR]; norm_num at hD ⊢; exact hD)
          trivial trivial trivial
        simp only [evalAff3, cqrToR] at hcert; norm_num at hcert; linarith
      have hbase : 0.2759 < taum a b c 2 2.52 2.52 := by
        rcases le_total b c with hbc | hcb
        · exact hord a b c hal hah hbl hbh hcl hch hbc
        · rw [← taum_swap23]; exact hord a c b hal hah hcl hch hbl hbh hcb
      linarith
    · -- Case B: u ∈ [2.90, 3.01] => S6 pins v → 2.52, then swap12 => Cert6833B!
      have hpv : taum a b c 2 u 2.52 ≤ taum a b c 2 u v :=
        taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) hvl
          (fun q hq => ⟨deltaY_pos_301 ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hcl, hch⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith, huh⟩ ⟨by linarith [hq.1], by linarith [hq.2]⟩,
            upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hq.1]) (by linarith [hq.2]) (by linarith [hq.1]) (by linarith [hq.1])⟩)
          (fun q hq => num1_y6_from (num1_pos_S6 ⟨hcl, hch⟩ ⟨hal, hah⟩ ⟨hbl, hbh⟩ ⟨hq.1.le, by linarith [hq.2]⟩ ⟨hu290, huh⟩))
      have hcert := taum4d_of_cert Cert6833B.cert_ok (y1 := b) (y2 := a) (y3 := c) (y4 := u)
        (by linarith) (by linarith) (by linarith)
        (fun i => by fin_cases i <;> simp [Cert6833B.rootLo, Cert6833B.rootHi, cqrToR] <;> constructor <;> linarith)
        trivial
        (by
          have hD := deltaY_pos_301 (y4 := u) (y5 := 2) (y6 := 2.52) ⟨hbl, hbh⟩ ⟨hal, hah⟩ ⟨hcl, hch⟩ ⟨by linarith, huh⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          unfold deltaY at hD; simp only [cqrToR]; norm_num at hD ⊢; exact hD)
        trivial trivial trivial
      simp only [cqrToR] at hcert; norm_num at hcert
      rw [← taum_swap12] at hpv; linarith
  have hres : 0.2759 < taum y1 y2 y3 2 y5 y6 := by
    rcases le_total y6 y5 with h65 | h56
    · exact hmain y1 y2 y3 y5 y6 h1l h1h h2l h2h h3l h3h h5l h5h h6l h6h h65
    · rw [← taum_swap23]; exact hmain y1 y3 y2 y6 y5 h1l h1h h3l h3h h2l h2h h6l h6h h5l h5h h56
  linarith

/-- 8/13: `mainEstimate_9563139965_e` (3D cert `Cert9563e`, S1 pins `y5 → 2.467, y6 → 2`). -/
theorem mainEstimate_9563139965_e_proved : mainEstimate_9563139965_e := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rw [h0_eq] at h1h h2h h3h h5h h6h
  have hy4 : y4 = 3 := le_antisymm h4h h4l; subst hy4
  have hp5 : taum y1 y2 y3 3 2.467 y6 ≤ taum y1 y2 y3 3 y5 y6 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨h6l, by linarith⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_from (num1_pos_S1 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h1l, h1h⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨h6l, by linarith⟩ ⟨by norm_num, by norm_num⟩))
  have hp6 : taum y1 y2 y3 3 2.467 2 ≤ taum y1 y2 y3 3 2.467 y6 :=
    taum_pin_y6 (by linarith) (by linarith) (by linarith) (by norm_num) h6l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y6_sym_from (num1_pos_S1 ⟨h3l, h3h⟩ ⟨h2l, h2h⟩ ⟨h1l, h1h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
  have hcert := taum3d_of_cert Cert9563e.cert_ok (y1 := y1) (y2 := y2) (y3 := y3)
    (by linarith) (by linarith) (by linarith)
    (fun i => by fin_cases i <;> simp [Cert9563e.rootLo, Cert9563e.rootHi, cqrToR] <;> constructor <;> linarith)
    trivial
    (by
      have hD := deltaY_pos_301 (y4 := 3) (y5 := 2.467) (y6 := 2) ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      unfold deltaY at hD; simp only [evalAff3, cqrToR]; norm_num at hD ⊢; exact hD)
    trivial trivial trivial
  simp only [evalAff3, cqrToR] at hcert; norm_num at hcert; linarith

/-- 9/13: `mainEstimate_2445657182` (3D Möbius cert `Cert2445`, S1 pins `y4,y5 → 2`). -/
theorem mainEstimate_2445657182_proved : mainEstimate_2445657182 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy6 : y6 = 3.01 := le_antisymm h6h h6l; subst hy6
  have hp4 : taum y1 y2 y3 2 y5 3.01 ≤ taum y1 y2 y3 y4 y5 3.01 :=
    taum_pin_y4 (by linarith) (by linarith) (by linarith) (by norm_num) h4l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨h5l, by linarith⟩ ⟨by norm_num, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_pos_S1 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨h5l, by linarith⟩ ⟨by norm_num, by norm_num⟩)
  have hp5 : taum y1 y2 y3 2 2 3.01 ≤ taum y1 y2 y3 2 y5 3.01 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_sym_from (num1_pos_S1 ⟨h2l, h2h⟩ ⟨h1l, h1h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
  have hD := deltaY_pos_301 (y4 := 2) (y5 := 2) (y6 := 3.01) ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  unfold deltaY at hD
  have hd1_chk : deltaX4BoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000) 4 4 4 4 (90601/10000) (90601/10000) = true := by decide +kernel
  have hd1 : 0 < deltaX4 (y1*y1) (y2*y2) (y3*y3) (2*2) (2*2) (3.01*3.01) := by
    have h := deltaX4_gt_of_boxQ hd1_chk
      (x1 := y1*y1) (x2 := y2*y2) (x3 := y3*y3) (x4 := 2*2) (x5 := 2*2) (x6 := 3.01*3.01)
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    simpa using h
  have hd2_chk : deltaX4BoxGtQ 0 4 (63504/10000) 4 (63504/10000) 4 (63504/10000) 4 4 (90601/10000) (90601/10000) 4 4 = true := by decide +kernel
  have hd2 : 0 < deltaX4 (y2*y2) (y3*y3) (y1*y1) (2*2) (3.01*3.01) (2*2) := by
    have h := deltaX4_gt_of_boxQ hd2_chk
      (x1 := y2*y2) (x2 := y3*y3) (x3 := y1*y1) (x4 := 2*2) (x5 := 3.01*3.01) (x6 := 2*2)
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩
      ⟨by norm_num; nlinarith, by norm_num; nlinarith⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    simpa using h
  have hd3 : deltaX4 (y3*y3) (y1*y1) (y2*y2) (3.01*3.01) (2*2) (2*2) < 0 := by
    have := deltaX4_44_neg (x1 := y3*y3) (x2 := y1*y1) (x3 := y2*y2) (x4 := 3.01*3.01)
      (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by norm_num)
    simpa [show (2 : ℝ)*2 = 4 by norm_num] using this
  have hcert := taum3d_of_cert Cert2445.cert_ok (y1 := y1) (y2 := y2) (y3 := y3)
    (by linarith) (by linarith) (by linarith)
    (fun i => by fin_cases i <;> simp [Cert2445.rootLo, Cert2445.rootHi, cqrToR] <;> constructor <;> linarith)
    trivial
    (by simp only [evalAff3, cqrToR]; norm_num at hD ⊢; exact hD)
    (by simp only [dihModeOK, evalAff3, cqrToR]; norm_num at hd1 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
    (by simp only [dihModeOK, evalAff3, cqrToR]; norm_num at hd2 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
    (by simp only [dihModeOK, evalAff3, cqrToR]; norm_num at hd3 hD ⊢; have := Real.sqrt_pos.mpr hD; nlinarith)
  simp only [evalAff3, cqrToR] at hcert; norm_num at hcert; linarith

/-- 10/13: `mainEstimate_9096461391` (3D cert `Cert9096`, S1 pins `y4 → 2`, S3 pins `y5 → 2.52`). -/
theorem mainEstimate_9096461391_proved : mainEstimate_9096461391 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hy6 : y6 = 3.01 := le_antisymm h6h h6l; subst hy6
  have hp4 : taum y1 y2 y3 2 y5 3.01 ≤ taum y1 y2 y3 y4 y5 3.01 :=
    taum_pin_y4 (by linarith) (by linarith) (by linarith) (by norm_num) h4l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1, by linarith [hc.2]⟩ ⟨by linarith, h5h⟩ ⟨by norm_num, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_pos_S1 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by linarith, h5h⟩ ⟨by norm_num, by norm_num⟩)
  have hp5 : taum y1 y2 y3 2 2.52 3.01 ≤ taum y1 y2 y3 2 y5 3.01 :=
    taum_pin_y5 (by linarith) (by linarith) (by linarith) (by norm_num) h5l
      (fun c hc => ⟨deltaY_pos_301 ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩,
        upsX_pos_of_tri (by linarith) (by linarith) (by linarith [hc.1]) (by linarith [hc.2]) (by linarith [hc.1]) (by linarith [hc.1])⟩)
      (fun c hc => num1_y5_from (num1_pos_S3 ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨h1l, h1h⟩ ⟨hc.1.le, by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩))
  have hcert := taum3d_of_cert Cert9096.cert_ok (y1 := y1) (y2 := y2) (y3 := y3)
    (by linarith) (by linarith) (by linarith)
    (fun i => by fin_cases i <;> simp [Cert9096.rootLo, Cert9096.rootHi, cqrToR] <;> constructor <;> linarith)
    trivial
    (by
      have hD := deltaY_pos_301 (y4 := 2) (y5 := 2.52) (y6 := 3.01) ⟨h1l, h1h⟩ ⟨h2l, h2h⟩ ⟨h3l, h3h⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      unfold deltaY at hD; simp only [evalAff3, cqrToR]; norm_num at hD ⊢; exact hD)
    trivial trivial trivial
  simp only [evalAff3, cqrToR] at hcert; norm_num at hcert; linarith

/-! ## Kernel-verified negative control for Batch A2b1 -/

/-- Negative control: `Cert4010` with threshold bumped from `0.476` to `0.600` (`-3/5`) MUST fail. -/
theorem nc_a2b1_bad_thresh_4010 :
    checkTree
      (fun _ sq => mkTaum3DDag ⟨⟨⟨63, 24⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
        ⟨⟨63, 24⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨63, 24⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
        ⟨⟨-3, 4⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, .plain, .plain, .plain⟩ sq)
      .ord123 Cert4010.rootLo Cert4010.rootHi Cert4010.tree = false := by
  decide +kernel

end Kepler.Nli.T11Direct.CloseA2b1
