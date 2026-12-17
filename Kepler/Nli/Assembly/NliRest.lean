/-
  Kepler/Nli/Assembly/NliRest — Stage 1 Split (Component 1d: all 62 Rest inequalities).
  Wires Tier1Diet D2/W6 + Backport3 + Kepler 2.0 Parametric Masters (RM1/RM2/RM3b/RM5)
  + remaining 22 unique RestCompact theorems (True Standard Three).
-/
module

public import Kepler.Text.Packing.PA21.Tsk034Capstone

public import Kepler.Nli.Banks.Rest.NliQitnpea
public import Kepler.Nli.Banks.Rest.NliBanks
public import Kepler.Nli.Banks.Rest.NliBanks3
public import Kepler.Nli.Banks.Rest.NliBanks4
public import Kepler.Nli.Banks.Rest.NliBanks5
public import Kepler.Nli.Banks.Rest.NliBanks8
public import Kepler.Nli.Banks.Rest.Nli5691615370
public import Kepler.Nli.Banks.Rest.Nli8673686234
public import Kepler.Nli.Certs.Rqwuddu.Close
public import Kepler.Nli.Certs.Tier1Diet.IntervalClose
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Close
public import Kepler.Nli.Certs.Backport3.IxpotpaFlat56Close
public import Kepler.Nli.Certs.Backport3.Backport3PolyClose
public import Kepler.Nli.Masters.RM1_RestQ6
public import Kepler.Nli.Masters.RM2_RestHQB0
public import Kepler.Nli.Masters.RM3b_MQ1Sub
public import Kepler.Nli.Masters.RM5_GlfSupercrit
public import Kepler.Nli.Certs.RestCompact.CloseW0
public import Kepler.Nli.Certs.RestCompact.CloseW1B
public import Kepler.Nli.Certs.RestCompact.CloseW2
public import Kepler.Nli.Certs.RestCompact.CloseW3

@[expose] public section

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-! ### Private W2b algebraic helpers (self-contained copy for `nliRestJSPEVYT`) -/
private theorem w2bsqrt2 :
    (1.4142:ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ (1.4143:ℝ) := by
  refine ⟨?_, ?_⟩
  · exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  · have h1 : Real.sqrt 2 ≤ Real.sqrt ((1.4143:ℝ)^2) := Real.sqrt_le_sqrt (by norm_num)
    have h2 : Real.sqrt ((1.4143:ℝ)^2) = (1.4143:ℝ) := Real.sqrt_sq (by norm_num)
    linarith

set_option maxHeartbeats 1000000 in
/-- w2b 服务件：区间定号核心。在 [1.2, 1.225] 上 `marchalQuartic x < lfun x`
（√2 线性化：对 u=√2 斜率 K(x) ≤ 0，取上界 1.4143 处 Q 值；Q 在 x = 1.225 − d
的 d-展开证书逐系数定号）。 -/
private theorem w2bMqLtLfun (x : ℝ) (hlo : (1.2:ℝ) ≤ x) (hhi : x ≤ (1.225:ℝ)) :
    marchalQuartic x < (1.26 - x) / (0.26:ℝ) := by
  obtain ⟨hsq2lb, hsq2ub⟩ := w2bsqrt2
  -- P(x) = (1.3254−x)(17x−9x²−3) 的盒下界族
  have hp1 : (0.1004:ℝ) ≤ 1.3254 - x := by linarith
  have hp1n : (0:ℝ) ≤ 1.3254 - x := by linarith
  have hx2 : x ^ 2 ≤ 1.225 * x := by nlinarith [hlo, hhi]
  have hp2 : (4.17:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith [hx2, hlo]
  have hp2n : (0:ℝ) ≤ 17 * x - 9 * x ^ 2 - 3 := by linarith [hp2]
  -- K(x) = 1.627(1.26−x) − 0.26·P(x) ≤ 0
  have hPlo : (0.1004 * 4.17:ℝ) ≤ (1.3254 - x) * (17 * x - 9 * x ^ 2 - 3) :=
    mul_le_mul hp1 hp2 (by norm_num) hp1n
  have h126x : (1.627:ℝ) * (1.26 - x) ≤ 1.627 * 0.06 :=
    mul_le_mul_of_nonneg_left (by linarith : (1.26:ℝ) - x ≤ 0.06) (by norm_num)
  have hP26 : (0.26:ℝ) * (0.1004 * 4.17) ≤ 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) :=
    mul_le_mul_of_nonneg_left hPlo (by norm_num)
  have hKle : (0:ℝ) ≥ 1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) := by linarith
  -- 目标展开 + 分母常数合并
  unfold marchalQuartic hplus
  rw [show ((Real.sqrt 2 - x) * (x - 1.3254)) * (9 * x ^ 2 - 17 * x + 3)
        = (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) by ring,
      show ((Real.sqrt 2 - 1) * 5 * ((1.3254:ℝ) - 1)) = (Real.sqrt 2 - 1) * 1.627
        by rw [mul_assoc]; norm_num]
  -- Q 在角点 x = 1.225 − d 的 d-展开证书（系数精确，Python Fraction 复核）
  have hQexp : (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = 0.0022481772255 + 0.32376762589 * (1.225 - x)
        - 1.4589402152 * (1.225 - x)^2 - 0.635102 * (1.225 - x)^3
        + 2.34 * (1.225 - x)^4 := by ring
  have hd0 : (0:ℝ) ≤ 1.225 - x := by linarith
  have hd1 : 1.225 - x ≤ 0.025 := by linarith
  have hdsq : (1.225 - x)^2 ≤ 0.000625 := by nlinarith [hd0, hd1]
  have hdcu : (1.225 - x)^3 ≤ 0.000015625 := by
    have hstep : (1.225 - x)^2 * (1.225 - x) ≤ 0.000625 * (1.225 - x) := by
      nlinarith [hdsq, hd0]
    rw [pow_succ]
    linarith [hstep, hd1]
  have t1 : (0:ℝ) ≤ 0.32376762589 * (1.225 - x) := mul_nonneg (by norm_num) hd0
  have t2 : (0:ℝ) ≤ 2.34 * (1.225 - x)^4 := by
    have dd : (0:ℝ) ≤ (1.225 - x)^2 := by nlinarith [hd0]
    exact mul_nonneg (by norm_num) (by nlinarith [dd])
  have t3 : (0:ℝ) ≤ -1.4589402152 * (1.225 - x)^2 + 0.0009118376345 := by
    linarith [hdsq]
  have t4 : (0:ℝ) ≤ -0.635102 * (1.225 - x)^3 + 0.00000992346875 := by
    linarith [hdcu]
  have hQ0 : (0:ℝ) < (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith
  -- u-线性化合拢：H(√2) ≥ H(1.4143) = Q > 0
  have hsplit : (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
        - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
      = (1.26 - x) * 0.6740661
        - 0.26 * ((1.4143 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)))
        + (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
            - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  have hprod : (0:ℝ) ≤ (Real.sqrt 2 - 1.4143) * (1.627 * (1.26 - x)
      - 0.26 * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    have ha : (0:ℝ) ≥ Real.sqrt 2 - 1.4143 := by linarith
    nlinarith [ha, hKle]
  have hmain : (0:ℝ) < (1.26 - x) * ((Real.sqrt 2 - 1) * 1.627)
      - 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by
    linarith
  -- 去分母换形收尾
  have hDpos : (0:ℝ) < (Real.sqrt 2 - 1) * 1.627 :=
    mul_pos (by linarith) (by norm_num)
  rw [div_lt_iff₀ hDpos, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0:ℝ) < 0.26)]
  have hcomm : (Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3)) * 0.26
      = 0.26 * ((Real.sqrt 2 - x) * ((1.3254 - x) * (17 * x - 9 * x ^ 2 - 3))) := by ring
  linarith [hcomm, hmain]

/-- w2b 服务件：`hminus > 49/40`（spec 方程 + 区间定号反证）。 -/
private theorem w2bHminusGt : (49:ℝ)/40 < hminus := by
  obtain ⟨h12, h13, hspec⟩ := mi_hminus_prop
  by_contra hcon
  push_neg at hcon
  have h40 : ((49:ℝ)/40 : ℝ) = 1.225 := by norm_num
  have hbran : lmfun hminus = (1.26 - hminus) / (0.26:ℝ) := by
    have h0e : h0 = (1.26:ℝ) := rfl
    unfold lmfun
    rw [h0e, if_pos (show hminus ≤ 1.26 by linarith),
        show ((1.26:ℝ) - 1) = (0.26:ℝ) by norm_num]
  rw [hbran] at hspec
  have hgap := w2bMqLtLfun hminus h12 (by linarith [hcon, h40])
  linarith

/-- w2b 服务件：`3/2 < hminus²`（(49/40)² = 2401/1600 = 3/2 + 1/1600）。
日后可提升为公共引理。 -/
private theorem w2bHminusSq : (3:ℝ)/2 < hminus ^ 2 := by
  have h1 : (49:ℝ)/40 * hminus < hminus * hminus :=
    mul_lt_mul_of_pos_right w2bHminusGt (by linarith [mi_hminus_prop.1])
  have h2 : ((49:ℝ)/40) * ((49:ℝ)/40) < (49:ℝ)/40 * hminus :=
    mul_lt_mul_of_pos_left w2bHminusGt (by norm_num)
  rw [pow_two]
  linarith [h1, h2]

/-- w2b 服务件：交叉相乘去分母（0 < 分母，差非负）。 -/
private theorem w2bdivCross {A B U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (h : 0 ≤ B * U - A * V) : A / U ≤ B / V := by
  refine (div_le_iff₀ hU).mpr ?_
  have h2 : B / V * U = B * U / V := div_mul_eq_mul_div B V U
  rw [h2]
  exact le_div_iff₀ hV |>.mpr (by linarith)

/-- w2b 服务件：upsX 槽位交换对称。 -/
private theorem w2bhsymP (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

/-- w2b 服务件：`fun x => x*b*c/ups(x,b,c)` 第一槽保序（差 = 因子·步长·(a1a2−(b−c)²)）。 -/
private theorem w2betaStep1 (b c a1 a2 : ℝ) (hbc : 0 ≤ b * c) (hu1 : 0 < upsX a1 b c)
    (hu2 : 0 < upsX a2 b c) (h1 : a1 ≤ a2) (h2 : (b - c) ^ 2 ≤ a1 * a2) :
    a1 * b * c / upsX a1 b c ≤ a2 * b * c / upsX a2 b c := by
  have hkey : a2 * upsX a1 b c - a1 * upsX a2 b c
      = (a2 - a1) * (a1 * a2 - (b - c) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (a2 - a1) * (a1 * a2 - (b - c) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ b * c * ((a2 - a1) * (a1 * a2 - (b - c) ^ 2)) :=
    mul_nonneg hbc hnonneg
  have e1 : a2 * b * c * upsX a1 b c - a1 * b * c * upsX a2 b c
      = b * c * (a2 * upsX a1 b c - a1 * upsX a2 b c) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2b 服务件：`fun z => a*b*z/ups(a,b,z)` 第三槽保序（同型差分恒等式）。 -/
private theorem w2betaStep3 (a b c1 c2 : ℝ) (hab : 0 ≤ a * b) (hu1 : 0 < upsX a b c1)
    (hu2 : 0 < upsX a b c2) (h1 : c1 ≤ c2) (h2 : (a - b) ^ 2 ≤ c1 * c2) :
    a * b * c1 / upsX a b c1 ≤ a * b * c2 / upsX a b c2 := by
  have hkey : c2 * upsX a b c1 - c1 * upsX a b c2
      = (c2 - c1) * (c1 * c2 - (a - b) ^ 2) := by
    unfold upsX; ring
  have hnonneg : 0 ≤ (c2 - c1) * (c1 * c2 - (a - b) ^ 2) :=
    mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
  have hprod : 0 ≤ a * b * ((c2 - c1) * (c1 * c2 - (a - b) ^ 2)) :=
    mul_nonneg hab hnonneg
  have e1 : a * b * c2 * upsX a b c1 - a * b * c1 * upsX a b c2
      = a * b * (c2 * upsX a b c1 - c1 * upsX a b c2) := by ring
  exact w2bdivCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2b 服务件：upsX 在 [6,8]²×[4,8] 槽位域恒正（下界 72 − 16 = 56 > 0）。 -/
private theorem w2bupsPos : ∀ x y z : ℝ, (6:ℝ) ≤ x → x ≤ 8 →
    (6:ℝ) ≤ y → y ≤ 8 → (4:ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith
    have t2 : z - y ≤ 4 := by linarith
    nlinarith [t1, t1, t2, t2]
  have hmin : (12:ℝ) ≤ 2 * (y + z) - x := by linarith
  have hxn : (0:ℝ) ≤ x := by linarith
  have hm : (6:ℝ) * 12 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul hx hmin (by linarith) hxn
  have h72 : (72:ℝ) ≤ (6:ℝ) * 12 := by norm_num
  linarith [hform, hyz, hm, h72]

/-! Component 1d: the remaining 62 `rest` leaves of the 81-entry non-`ox3q1h` list.
Each named theorem `nliRest*` corresponds 1-to-1 with a `bank_*` conjunction entry in
`PackingAuto21.pack_nonlinear_rest` (in `IdLists` registration order) and its projection
`proj_bank_*`; 60 entries are standard 6-variable boxes and 2 (`6096597438 a`, `ZTGIJCF0`)
are 1-variable boxes. The final conjunction `nliPackNonlinearRest` assembles all 62
verified proofs under True Standard Three. -/





theorem nliRest6096597438b : bank_6096597438b :=
  Kepler.Nli.Tier1Diet.IntervalClose.bank_6096597438b_proved

/-- rest 2/62：HOL ineq entry `6096597438 a`（ineq.hl:1650，1 变量盒
[1,1]；PA21 `bank_6096597438a` / `proj_bank_6096597438a`）。
本波真闭合：`lfun 1 = 1`（`div_self`）后纯常数算术
（0.591 − 0.0331·64 + 0.506 + 1 = −0.0214 < 0）。 -/
theorem nliRest6096597438a : bank_6096597438a := by
  intro _h _hl _hh
  have hne : (h0 - 1 : ℝ) ≠ 0 := by norm_num [h0]
  have hlf : lfun 1 = 1 := by
    unfold lfun
    exact div_self hne
  rw [hlf]
  norm_num

/-- rest 3/62：HOL ineq entry `1965189142 a`（ineq.hl:1598，盒
[1.0,1.26]×[3,34]×[1,1]⁴；PA21 `bank_1965189142a` /
`proj_bank_1965189142a`）。资产状态：deferred-compute（`asnFnhk` 实分析
内容，证书不在库）。**已兑现 2026-11-12**（biefjhu-tm-w2）：证书发射入
`Kepler.Interval.Cases.C1965189142aHull`（300 叶 `by decide +kernel`，
零新增公理），closer `Kepler.Text.packIneqABIEFJHUa`
（PA22 `pka_bief_close` ∘ 证书正性）。
-- NEEDS: G4 证书发射（~~原需求~~ 已兑现）；§2a 查表接线主波（nli 28+127）
-- 其余件不变。 -/
theorem nliRest1965189142a : bank_1965189142a :=
  Kepler.Nli.Tier1Diet.IntervalClose.bank_1965189142a_proved

/-- rest 4/62：HOL ineq entry `1965189142 34`（ineq.hl:1587，盒
[1.0,1.26]×[1,1]⁵；PA21 `bank_1965189142x34` /
`proj_bank_1965189142x34`）。
本波真闭合：x1 ≥ 1 给 `lfunY1 … ≤ 1`，常数部 0.591 − 0.0331·34 = −0.5344
主导（余量 ≈0.0284）。Interval/Cases.C1965189142x34 的 G4 证书在库冗余
（其粘合引理归量产接线波，与本体闭合互不依赖）。 -/
theorem nliRest1965189142x34 : bank_1965189142x34 := by
  intro x1 x2 x3 x4 x5 x6 h1l _h1h _h2l _h2h _h3l _h3h _h4l _h4h _h5l _h5h _h6l _h6h
  have hlf : lfunY1 x1 x2 x3 x4 x5 x6 ≤ 1 := by
    unfold lfunY1 lfun h0
    exact (div_le_one (by norm_num : (0 : ℝ) < 1.26 - 1)).mpr (by linarith)
  have hc : (0.591 : ℝ) - 0.0331 * 34 = -0.5344 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- rest 5/62：HOL ineq entry `JSPEVYT`（ineq.hl:1495，盒
[1,1]³×[2hmin,√8]²×[2,√8]；PA21 `bank_JSPEVYT` / `proj_bank_JSPEVYT`）。
资产状态：
**W2b 纯 Lean 闭合**（nli-w2b-hminus 2026-10-28）：与 CIHTIUM 同族同法
（w2b 块 `3/2 < hminus²` + CJFZZDW 逐槽保序平移）：eta_y² = a·b·c/ups 在
[4hminus²,√8]²×[4,√8] 三步保序至角点 (2hminus,2hminus,2)，角点值
4·(4hminus²)²/(16·4hminus²−16) ≥ 9/5 > 1.34² 字面量算术（9/5 因子式
(A−6)(5A−6) ≥ 0 定号）。探针 `$S/nli-w2b-hminus/probe_jspevyt.log`：RC=0，
`#print axioms Kepler.Assembly.nliRestJSPEVYT` = 标准三
（propext/choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 复用 w2b 块）。 -/
theorem nliRestJSPEVYT : bank_JSPEVYT := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0:ℝ) ≤ hminus := by linarith
  have hH : (3:ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6:ℝ) < 4 * hminus ^ 2 := by linarith
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3:ℝ) ^ 2 := by nlinarith [h13, hmn]
    linarith
  -- x-空间盒事实：a=y4², b=y5² ∈ [4hminus², 8]，c=y6² ∈ [4, 8]
  have b4 : 4 * hminus ^ 2 ≤ y4 * y4 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y4 * y4 :=
      mul_le_mul h4l h4l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : 4 * hminus ^ 2 ≤ y5 * y5 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y5 * y5 :=
      mul_le_mul h5l h5l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b5u : y5 * y5 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y5 * y5 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h5h h5h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b6 : (4:ℝ) ≤ y6 * y6 := by
    have s : (2:ℝ) * 2 = 4 := by norm_num
    have m : (2:ℝ) * 2 ≤ y6 * y6 := mul_le_mul h6l h6l (by norm_num) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  have g4 : (6:ℝ) ≤ y4 * y4 := hA6.le.trans b4
  have g5 : (6:ℝ) ≤ y5 * y5 := hA6.le.trans b5
  -- ups 正性（四处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u b6 b6u
  have huab4 : 0 < upsX (y4*y4) (y5*y5) 4 :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (by norm_num) (by norm_num)
  have huAb4 : 0 < upsX (4*hminus^2) (y5*y5) 4 :=
    w2bupsPos _ _ _ hA6.le hA8 g5 b5u (by norm_num) (by norm_num)
  have huAA4 : 0 < upsX (4*hminus^2) (4*hminus^2) 4 :=
    w2bupsPos _ _ _ hA6.le hA8 hA6.le hA8 (by norm_num) (by norm_num)
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  -- 槽位差平方界
  have hab4 : ((y4*y4) - (y5*y5))^2 ≤ 4 * (y6*y6) := by
    have u1 : (y4*y4) - (y5*y5) ≤ 2 := by linarith
    have u2 : (y5*y5) - (y4*y4) ≤ 2 := by linarith
    have s4 : ((y4*y4) - (y5*y5))^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have h16 : (16:ℝ) ≤ 4 * (y6*y6) := by nlinarith [b6]
    linarith
  have hsb4 : ((y5*y5) - 4)^2 ≤ 4*hminus^2 * (y4*y4) := by
    have u1 : (y5*y5) - 4 ≤ 4 := by linarith
    have u2 : 4 - (y5*y5) ≤ 4 := by linarith
    have s4 : ((y5*y5) - 4)^2 ≤ 16 := by nlinarith [u1, u1, u2, u2]
    have hAA : (16:ℝ) ≤ 4*hminus^2 * (y4*y4) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y4*y4) :=
        mul_le_mul_of_nonneg_left b4 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hss4 : (4*hminus^2 - 4)^2 ≤ 4*hminus^2 * (y5*y5) := by
    have u1 : 4*hminus^2 - 4 ≤ 4 := by linarith
    have u2 : 4 - 4*hminus^2 ≤ 4 := by linarith
    have s4 : (4*hminus^2 - 4)^2 ≤ 16 := by nlinarith [u1, u1, u2, u2]
    have hAA : (16:ℝ) ≤ 4*hminus^2 * (y5*y5) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y5*y5) :=
        mul_le_mul_of_nonneg_left b5 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,4) ≥ E(A,b,4) ≥ E(A,A,4) ≥ 9/5 > 1.34²
  have s3 : (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2betaStep3 _ _ _ _ hprod huab4 huabc b6 hab4
  have s2 : (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg h5n (by norm_num)) huAb4 huab4 b4 hsb4
  have huB44 : 0 < upsX (y5*y5) (4*hminus^2) 4 :=
    w2bupsPos _ _ _ g5 b5u hA6.le hA8 (by norm_num) (by norm_num)
  have s1pre : (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4
      ≤ (y5*y5) * (4*hminus^2) * 4 / upsX (y5*y5) (4*hminus^2) 4 :=
    w2betaStep1 _ _ _ _ (mul_nonneg (by linarith) (by norm_num)) huAA4 huB44 b5 hss4
  have s1 : (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4
      ≤ (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := by
    have c1 : (y5*y5) * (4*hminus^2) * 4 / upsX (y5*y5) (4*hminus^2) 4
        = (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := by
      rw [w2bhsymP (y5*y5) (4*hminus^2) 4]; ring
    linarith [s1pre, c1]
  have hcorner : (1.34:ℝ)^2 < (4*hminus^2)*(4*hminus^2)*4
      / upsX (4*hminus^2) (4*hminus^2) 4 := by
    have hups4 : upsX (4*hminus^2) (4*hminus^2) 4 = 16*(4*hminus^2) - 16 := by
      unfold upsX; ring
    have hf : (0:ℝ) ≤ (4*hminus^2 - 6)*(5*(4*hminus^2) - 6) :=
      mul_nonneg (sub_nonneg.mpr hA6.le) (by linarith [hA6.le])
    have hpos16 : (0:ℝ) < 16*(4*hminus^2) - 16 := by linarith
    rw [hups4, lt_div_iff₀ hpos16]
    nlinarith [hf, hA6.le]
  have heq : eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := by
    have huns : eta_y y4 y5 y6
        = Real.sqrt ((y4*y4) * (y5*y5) * (y6*y6)
          / upsX (y4*y4) (y5*y5) (y6*y6)) := rfl
    have hpos : 0 ≤ (y4*y4) * (y5*y5) * (y6*y6)
        / upsX (y4*y4) (y5*y5) (y6*y6) :=
      div_nonneg (mul_nonneg (mul_nonneg h4n h5n) h6n) huabc.le
    rw [huns, Real.sq_sqrt hpos]
  calc eta_y y4 y5 y6 ^ 2
      = (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) := heq
    _ ≥ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 := s3
    _ ≥ (4*hminus^2) * (y5*y5) * 4 / upsX (4*hminus^2) (y5*y5) 4 := s2
    _ ≥ (4*hminus^2) * (4*hminus^2) * 4 / upsX (4*hminus^2) (4*hminus^2) 4 := s1
    _ > 1.34 ^ 2 := hcorner


/-- rest 6/62：HOL ineq entry `QITNPEA 4003532128 a`（ineq.hl:1290，盒
[2hmin,2hplus]×[2,√8]×[√2,√2]³×[2,√8]；PA21 `bank_QITNPEA4003532128a` /
`proj_bank_QITNPEA4003532128a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA4003532128a : bank_QITNPEA4003532128a :=
  Kepler.NliQitnpea.nliRestQITNPEA4003532128a_proved

/-- rest 7/62：HOL ineq entry `IXPOTPA`（ineq.hl:1265，盒
[2hmin,2hplus]×[2,2hmin]²×[√8,4hmin]×[2,2hmin]²；PA21 `bank_IXPOTPA` /
`proj_bank_IXPOTPA`——PA25 `IXPOTPA_MERGED` 已按逐应用法消费此投影）。
资产状态：deferred-compute（证书不在库）。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestIXPOTPA : bank_IXPOTPA :=
  Kepler.Nli.Backport3.IxpotpaFlat56Close.nliRestIXPOTPA

/-- rest 8/62：HOL ineq entry `TXQTPVC`（ineq.hl:1241，盒
[2hmin,2hplus]×[2,2hmin]²×[2,√8]×[2,2hmin]²；PA21 `bank_TXQTPVC` /
`proj_bank_TXQTPVC`——PA25 `TXQTPVC_MERGED` 已消费）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestTXQTPVC : bank_TXQTPVC :=
  Kepler.Nli.RestCompact.CloseW2.nliRestTXQTPVC

/-- rest 9/62：HOL ineq entry `QITNPEA 3725403817`（ineq.hl:1221，盒
[2hmin,2hplus]×[2,2hmin]³×[2,2.1]×[2,2hmin]²；PA21
`bank_QITNPEA3725403817` / `proj_bank_QITNPEA3725403817`）。
已闭合：在库 G4 证书 `Kepler.Interval.Cases.CQITNPEAx3725403817`
（964,984 叶 / 2,775 分片，prec 64 bb_arb）经 `evalReal` 恒等式粘合
（`A2QITNPEAGlue`：ite 树 = atn2 逐臂桥 + `39/25 − dihY` 恒等式）+
端点嵌入（`mi_hminus_prop`/`hplus` 十进制原盒 ⊆ dyadic 外扩盒）。 -/
theorem nliRestQITNPEA3725403817 : bank_QITNPEA3725403817 :=
  Kepler.Nli.Tier1Diet.IntervalClose.bank_QITNPEA3725403817_proved

/-- rest 10/62：HOL ineq entry `QITNPEAv2 4003532128`（ineq.hl:1193，盒
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]²；PA21
`bank_QITNPEAv24003532128` / `proj_bank_QITNPEAv24003532128`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEAv24003532128 : bank_QITNPEAv24003532128 :=
  Kepler.Nli.RestCompact.CloseW2.nliRestQITNPEAv24003532128

/-- rest 11/62：HOL ineq entry `PEMKWKU`（ineq.hl:1169，盒
[2hmin,2hplus]×[2,√8]×[2,2hmin]×[2,√8]×[2,2hmin]×[2,√8]；PA21
`bank_PEMKWU` / `proj_bank_PEMKWU`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestPEMKWU : bank_PEMKWU :=
  Kepler.Nli.RestCompact.CloseW2.nliRestPEMKWU

/-- rest 12/62：HOL ineq entry `TEWNSCJ`（ineq.hl:1146，盒
[2hmin,2hplus]×[2,2hmin]³×[2,√8]×[2,2hmin]²；PA21 `bank_TEWNSCJ` /
`proj_bank_TEWNSCJ`——PA25 `TEWNSCJ_MERGED` 已消费，hrad/he1/he2 桥
`p25_gamma23Full8X_yOfX_eq` 就位）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestTEWNSCJ : bank_TEWNSCJ :=
  Kepler.Nli.RestCompact.CloseW2.nliRestTEWNSCJ

/-- rest 13/62：HOL ineq entry `QITNPEA 5400790175 b`（ineq.hl:1121，盒
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²；PA21
`bank_QITNPEA5400790175b` / `proj_bank_QITNPEA5400790175b`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5400790175b : bank_QITNPEA5400790175b :=
  Kepler.Nli.Masters.RM2_RestHQB0.nliRestQITNPEA5400790175b_proved

/-- rest 14/62：HOL ineq entry `QITNPEA 5400790175 a`（ineq.hl:1103，
盒同 rest 13；PA21 `bank_QITNPEA5400790175a` /
`proj_bank_QITNPEA5400790175a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5400790175a : bank_QITNPEA5400790175a :=
  Kepler.Nli.RestCompact.CloseW3.nliRestQITNPEA5400790175a

/-- rest 15/62：HOL ineq entry `QITNPEA 3848804089`（ineq.hl:1059，盒
[2hmin,2hplus]×[2,2hmin]⁵；PA21 `bank_QITNPEA3848804089` /
`proj_bank_QITNPEA3848804089`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA3848804089 : bank_QITNPEA3848804089 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestQITNPEA3848804089_proved

/-- rest 16/62：HOL ineq entry `QITNPEA 5814748276`（ineq.hl:1041，盒同
rest 15；PA21 `bank_QITNPEA5814748276` / `proj_bank_QITNPEA5814748276`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5814748276 : bank_QITNPEA5814748276 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestQITNPEA5814748276_proved

/-- rest 17/62：HOL ineq entry `QITNPEA 6206775865`（ineq.hl:1023，盒同
rest 15；PA21 `bank_QITNPEA6206775865` / `proj_bank_QITNPEA6206775865`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA6206775865 : bank_QITNPEA6206775865 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestQITNPEA6206775865_proved

/-- rest 18/62：HOL ineq entry `QITNPEA 5653753305`（ineq.hl:1004，盒
[2hmin,2hplus]×[2,2hmin]⁵；PA21 `bank_QITNPEA5653753305` /
`proj_bank_QITNPEA5653753305`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA5653753305 : bank_QITNPEA5653753305 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestQITNPEA5653753305_proved

/-- rest 19/62：HOL ineq entry `BIXPCGW 9455898160`（ineq.hl:985，盒
[2hmin,2hplus]×[2,2hmin]⁵，HOL 字面 `-- #0.00569` 双重负号；PA21
`bank_BIXPCGW9455898160` / `proj_bank_BIXPCGW9455898160`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW9455898160 : bank_BIXPCGW9455898160 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestBIXPCGW9455898160_proved

/-- rest 20/62：HOL ineq entry `FWGKMBZ`（ineq.hl:967，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_FWGKMBZ` / `proj_bank_FWGKMBZ`）。

证明（nli A1 车道，2026-10-22）：在库 G4 证书
`Kepler.Interval.Cases.CFWGKMBZ`（605 分片 + Base，205,418 叶，
`CFWGKMBZ_pos`）经 `evalReal` 粘合（证书表达式 = `yOfX deltaX`，全多项式）
+ 端点嵌入（十进制原盒 ⊆ dyadic 外扩盒，`mi_hminus_prop`）。 -/
theorem nliRestFWGKMBZ : bank_FWGKMBZ :=
  Kepler.Nli.Tier1Diet.IntervalClose.bank_FWGKMBZ_proved

/-- rest 21/62：HOL ineq entry `FHBVYXZ b`（ineq.hl:942；PA21
`bank_FHBVYXZb` / `proj_bank_FHBVYXZb`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestFHBVYXZb : bank_FHBVYXZb :=
  Kepler.Nli.RestCompact.CloseW0.nliRestFHBVYXZb

/-- rest 23/62：HOL ineq entry `FHBVYXZv2 a`（ineq.hl:888；PA21
`bank_FHBVYXZv2a` / `proj_bank_FHBVYXZv2a`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestFHBVYXZv2a : bank_FHBVYXZv2a :=
  Kepler.Nli.RestCompact.CloseW3.nliRestFHBVYXZv2a

/-- rest 22/62：HOL ineq entry `FHBVYXZ a`（ineq.hl:914；PA21
`bank_FHBVYXZa` / `proj_bank_FHBVYXZa`）。资产状态：**派生态真证**
（fhb-sym-split-w1，2026-12-01）：经 `Kepler.Text.fhb_a_of_v2a`（sym23
不变性 + `0.0057 > 0`，标准三零 `sorryAx`）直接由 rest 23
`nliRestFHBVYXZv2a` 推导，无独立债叶（合取位次于下方
`nliPackNonlinearRest` 保持 22→23 不变）；待 `nliRestFHBVYXZv2a`
经 `fhb-hybrid-pilot-w1` 闭合后两件同时全标准三。 -/
theorem nliRestFHBVYXZa : bank_FHBVYXZa := by
  intro y1 y2 y3 y4 y5 y6 h1 h1' h2 h2' h3 h3' h4 h4' h5 h5' h6 h6'
  have hv := nliRestFHBVYXZv2a y1 y3 y2 y4 y6 y5 h1 h1' h3 h3' h2 h2' h4 h4' h6 h6' h5 h5'
  have hinv := Kepler.Nli.Engines.RestCompact.v4_perm_invariants
    Kepler.Nli.Engines.OxCompact.cOxIdx1 (Or.inl rfl)
    (Kepler.Nli.Engines.OxCompact.vec6 y1 y3 y2 y4 y6 y5)
  have hgsym := hinv.2.2.2.1
  have hrsym := hinv.2.1
  simp only [Kepler.Nli.Engines.RestCompact.permAct, Kepler.Nli.Engines.OxCompact.cOxIdx1,
    Kepler.Nli.Engines.OxCompact.vec6] at hgsym hrsym
  rcases hv with hg | hr | he
  · exact Or.inl (by rw [hgsym]; linarith)
  · exact Or.inr (Or.inl (by rw [hrsym]; exact hr))
  · exact Or.inr (Or.inr he)

/-- rest 24/62：HOL ineq entry `QITNPEA 2134082733`（ineq.hl:864，盒
[2hmin,2hplus]×[2,2hmin]³×[2hmin,√8]×[2,2hmin]²；PA21
`bank_QITNPEA2134082733` / `proj_bank_QITNPEA2134082733`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA2134082733 : bank_QITNPEA2134082733 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestQITNPEA2134082733

/-- rest 25/62：HOL idv `QITNPEA1 2 2 9063653052 A`（ineq.hl:845-862
make_F4/add_QITNPEA1 循环；PA21 `bank_QITNPEA1_2_2 = bank_QITNPEA1tmpl
2 2` / `proj_bank_QITNPEA1_2_2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_2 : bank_QITNPEA1_2_2 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_2

/-- rest 26/62：HOL idv `QITNPEA1 2 1 9063653052 A`（同循环；PA21
`bank_QITNPEA1_2_1` / `proj_bank_QITNPEA1_2_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_1 : bank_QITNPEA1_2_1 :=
  Kepler.NliBanks3.nliRestQITNPEA1_2_1

/-- rest 27/62：HOL idv `QITNPEA1 2 0 9063653052 A`（同循环；PA21
`bank_QITNPEA1_2_0` / `proj_bank_QITNPEA1_2_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_2_0 : bank_QITNPEA1_2_0 :=
  Kepler.Nli.Masters.RM3b_MQ1Sub.nliRestQITNPEA1_2_0_proved

/-- rest 28/62：HOL idv `QITNPEA1 1 2 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_2` / `proj_bank_QITNPEA1_1_2`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_2 : bank_QITNPEA1_1_2 :=
  Kepler.Nli.Tier1Diet.W64b5b.nliRestQITNPEA1_1_2

/-- rest 29/62：HOL idv `QITNPEA1 1 1 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_1` / `proj_bank_QITNPEA1_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_1 : bank_QITNPEA1_1_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestQITNPEA1_1_1

/-- rest 30/62：HOL idv `QITNPEA1 1 0 9063653052 A`（同循环；PA21
`bank_QITNPEA1_1_0` / `proj_bank_QITNPEA1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA1_1_0 : bank_QITNPEA1_1_0 :=
  Kepler.Nli.Masters.RM3b_MQ1Sub.nliRestQITNPEA1_1_0_proved

/-- rest 31/62：HOL ineq entry `QITNPEA 9939613598`（ineq.hl:798，盒
[2hmin,2hplus]×[2,2hmin]³×[2hplus,√8]×[2,2hmin]²；PA21
`bank_QITNPEA9939613598` / `proj_bank_QITNPEA9939613598`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestQITNPEA9939613598 : bank_QITNPEA9939613598 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestQITNPEA9939613598

/-- rest 32/62：HOL ineq entry `BIXPCGW 7274157868 a`（ineq.hl:776，盒同
rest 31；PA21 `bank_BIXPCGW7274157868a` /
`proj_bank_BIXPCGW7274157868a`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW7274157868a : bank_BIXPCGW7274157868a :=
  Kepler.Nli.RestCompact.CloseW0.nliRestBIXPCGW7274157868a

/-- rest 33/62：HOL ineq entry `BIXPCGW b`（ineq.hl:758，盒
[2hmin,2hplus]×[2,√8]²×[2,2hplus]×[2,√8]²；PA21 `bank_BIXPCGWb` /
`proj_bank_BIXPCGWb`）。资产状态：**真证**（2026-11-06 `nli-bank-triage` M1）。
证法：`deltaX` 对每个变量单独凹 ⇒ 盒上最小值在角点；有理放大盒 64 个角点
`norm_num` 判决（min 92.559 > 92 > 60，真最小 96.11）。实现在
`Kepler/NliBanks.lean`（211 行，只 import `PackingAuto21`，无环）。 -/
theorem nliRestBIXPCGWb : bank_BIXPCGWb := Kepler.NliBanks.nliRestBIXPCGWb

/-- rest 34/62：HOL ineq entry `BIXPCGW 1738910218 a2`（ineq.hl:739，盒
同 rest 33；PA21 `bank_BIXPCGW1738910218a2` /
`proj_bank_BIXPCGW1738910218a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW1738910218a2 : bank_BIXPCGW1738910218a2 :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliRestBIXPCGW1738910218a2

/-- rest 35/62：HOL ineq entry `BIXPCGW 7080972881 a2`（ineq.hl:721，盒
[2hmin,2hplus]×[2hmin,√8]×[2,√8]⁴；PA21 `bank_BIXPCGW7080972881a2` /
`proj_bank_BIXPCGW7080972881a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW7080972881a2 : bank_BIXPCGW7080972881a2 :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliRestBIXPCGW7080972881a2

/-- rest 36/62：HOL ineq entry `BIXPCGW 6652007036 a2`（ineq.hl:701，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_BIXPCGW6652007036a2` /
`proj_bank_BIXPCGW6652007036a2`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestBIXPCGW6652007036a2 : bank_BIXPCGW6652007036a2 :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliRestBIXPCGW6652007036a2

/-- rest 37/62：HOL ineq entry `GLFVCVK4 2477216213 y4subcrit`
（ineq.hl:675，盒 [2hmin,2hplus]×[2hmin,√8]×[2,2hmin]⁴；PA21
`bank_GLFVCVK4y4subcrit` / `proj_bank_GLFVCVK4y4subcrit`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4subcrit : bank_GLFVCVK4y4subcrit :=
  Kepler.Nli.Masters.RM3b_MQ1Sub.nliRestGLFVCVK4y4subcrit_proved

/-- rest 38/62：HOL ineq entry `GLFVCVK4 2477216213 y4supercrit`
（ineq.hl:649，盒 [2hmin,2hplus]×[2,2h0]×[2,2hmin]×[2hplus,√8]×
[2,2hmin]²；PA21 `bank_GLFVCVK4y4supercrit` /
`proj_bank_GLFVCVK4y4supercrit`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4supercrit : bank_GLFVCVK4y4supercrit :=
  Kepler.Nli.Masters.RM5_GlfSupercrit.nliRestGLFVCVK4y4supercrit_proved

/-- rest 39/62：HOL ineq entry `GLFVCVK4 2477216213 y4crit`
（ineq.hl:623，盒 [2hmin,2hplus]×[2hmin,2hplus]×[2,2hmin]×
[2hmin,2hplus]×[2,2hmin]²；PA21 `bank_GLFVCVK4y4crit` /
`proj_bank_GLFVCVK4y4crit`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4y4crit : bank_GLFVCVK4y4crit :=
  Kepler.Nli.RestCompact.CloseW0.nliRestGLFVCVK4y4crit

/-- rest 40/62：HOL ineq entry `GLFVCVK4a 8328676778`（ineq.hl:586，盒
[2hmin,2hplus]×[2,2hmin]²×[2hmin,2hplus]×[2,2hmin]²；PA21
`bank_GLFVCVK4a8328676778` / `proj_bank_GLFVCVK4a8328676778`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4a8328676778 : bank_GLFVCVK4a8328676778 :=
  Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved

/-- rest 41/62：HOL ineq entry `GLFVCVK4 2477216213`（ineq.hl:559，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_GLFVCVK4` / `proj_bank_GLFVCVK4`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGLFVCVK4 : bank_GLFVCVK4 :=
  Kepler.Nli.RestCompact.CloseW1B.nliRestGLFVCVK4

/-- rest 42/62：HOL ineq entry `MKFKQWU halfwt`（ineq.hl:523，盒
[2hmin,2hplus]×[2hplus,√8]×[2,√8]×[2hmin,√8]×[2,√8]²；PA21
`bank_MKFKQWUhalfwt` / `proj_bank_MKFKQWUhalfwt`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestMKFKQWUhalfwt : bank_MKFKQWUhalfwt :=
  Kepler.NliBanks5.nliRestMKFKQWUhalfwt

/-- rest 43/62：HOL ineq entry `MKFKQWU`（ineq.hl:502，盒
[2hmin,2hplus]×[2hmin,√8]²×[2,√8]×[2hmin,√8]²；PA21 `bank_MKFKQWU` /
`proj_bank_MKFKQWU`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestMKFKQWU : bank_MKFKQWU :=
  Kepler.NliBanks3.nliRestMKFKQWU

/-- rest 44/62：HOL idv `ZTGIJCF4 1 1 1 1 1821661595`（ineq.hl:486-499
make_F4 循环；PA21 `bank_ZTGIJCF4_1_1_1_1 = bank_ZTGIJCF4tmpl 1 1 1 1` /
`proj_bank_ZTGIJCF4_1_1_1_1`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_1_1 : bank_ZTGIJCF4_1_1_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_1

/-- rest 45/62：HOL idv `ZTGIJCF4 1 1 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_1_0` / `proj_bank_ZTGIJCF4_1_1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_1_0 : bank_ZTGIJCF4_1_1_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_1_0

/-- rest 46/62：HOL idv `ZTGIJCF4 1 1 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_0_1` / `proj_bank_ZTGIJCF4_1_1_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_0_1 : bank_ZTGIJCF4_1_1_0_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_1_0_1

/-- rest 47/62：HOL idv `ZTGIJCF4 1 1 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_1_0_0` / `proj_bank_ZTGIJCF4_1_1_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_1_0_0 : bank_ZTGIJCF4_1_1_0_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_1_1_0_0

/-- rest 48/62：HOL idv `ZTGIJCF4 1 0 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_1_1` / `proj_bank_ZTGIJCF4_1_0_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_1_1 : bank_ZTGIJCF4_1_0_1_1 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_1

/-- rest 49/62：HOL idv `ZTGIJCF4 1 0 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_1_0` / `proj_bank_ZTGIJCF4_1_0_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_1_0 : bank_ZTGIJCF4_1_0_1_0 :=
  Kepler.NliBanks4.nliRestZTGIJCF4_1_0_1_0

/-- rest 50/62：HOL idv `ZTGIJCF4 1 0 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_0_1` / `proj_bank_ZTGIJCF4_1_0_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_0_1 : bank_ZTGIJCF4_1_0_0_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_1_0_0_1

/-- rest 51/62：HOL idv `ZTGIJCF4 1 0 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_1_0_0_0` / `proj_bank_ZTGIJCF4_1_0_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_1_0_0_0 : bank_ZTGIJCF4_1_0_0_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_1_0_0_0

/-- rest 52/62：HOL idv `ZTGIJCF4 0 1 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_1_1` / `proj_bank_ZTGIJCF4_0_1_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_1_1 : bank_ZTGIJCF4_0_1_1_1 :=
  Kepler.NliBanks5.nliRestZTGIJCF4_0_1_1_1

/-- rest 53/62：HOL idv `ZTGIJCF4 0 1 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_1_0` / `proj_bank_ZTGIJCF4_0_1_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_1_0 : bank_ZTGIJCF4_0_1_1_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_1_1_0

/-- rest 54/62：HOL idv `ZTGIJCF4 0 1 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_0_1` / `proj_bank_ZTGIJCF4_0_1_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_0_1 : bank_ZTGIJCF4_0_1_0_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_1_0_1

/-- rest 55/62：HOL idv `ZTGIJCF4 0 1 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_1_0_0` / `proj_bank_ZTGIJCF4_0_1_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_1_0_0 : bank_ZTGIJCF4_0_1_0_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_1_0_0

/-- rest 56/62：HOL idv `ZTGIJCF4 0 0 1 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_1_1` / `proj_bank_ZTGIJCF4_0_0_1_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_1_1 : bank_ZTGIJCF4_0_0_1_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_0_1_1

/-- rest 57/62：HOL idv `ZTGIJCF4 0 0 1 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_1_0` / `proj_bank_ZTGIJCF4_0_0_1_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_1_0 : bank_ZTGIJCF4_0_0_1_0 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_0_1_0

/-- rest 58/62：HOL idv `ZTGIJCF4 0 0 0 1 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_0_1` / `proj_bank_ZTGIJCF4_0_0_0_1`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_0_1 : bank_ZTGIJCF4_0_0_0_1 :=
  Kepler.Nli.RestCompact.CloseW0.nliRestZTGIJCF4_0_0_0_1

/-- rest 59/62：HOL idv `ZTGIJCF4 0 0 0 0 1821661595`（同循环；PA21
`bank_ZTGIJCF4_0_0_0_0` / `proj_bank_ZTGIJCF4_0_0_0_0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestZTGIJCF4_0_0_0_0 : bank_ZTGIJCF4_0_0_0_0 :=
  Kepler.Nli.Masters.RM1_RestQ6.nliRestZTGIJCF4_0_0_0_0_proved

/-- rest 60/62：HOL ineq entry `ZTGIJCF0`（ineq.hl:446，1 变量盒 [1,1]，
5-叶以上聚簇常数核算 `5a + b·2π > 0`；PA21 `bank_ZTGIJCF0` /
`proj_bank_ZTGIJCF0`）。
本波真闭合：spine 常数（`aSpine5 = 0.0560305`、`bSpine5 = −0.0445813`）
+ `Real.pi_lt_d4`（π < 3.1416）夹逼，真余量 ≈3.9e-5。 -/
theorem nliRestZTGIJCF0 : bank_ZTGIJCF0 := by
  intro _d _hl _hh
  have hm : (0.0891626 : ℝ) * Real.pi < 0.0891626 * 3.1416 :=
    mul_lt_mul_of_pos_left Real.pi_lt_d4 (by norm_num)
  unfold aSpine5 bSpine5
  norm_num at hm ⊢
  linarith

/-- rest 61/62：HOL ineq entry `GCKBQEA`（ineq.hl:1352，盒
[2hmin,2hplus]×[2,√8]⁵；PA21 `bank_GCKBQEA` / `proj_bank_GCKBQEA`）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestGCKBQEA : bank_GCKBQEA :=
  Kepler.NliBanks8.nliRestGCKBQEA

/-- rest 62/62：HOL ineq entry `RQWUDDU`（ineq.hl:1332，盒同 rest 61；
PA21 `bank_RQWUDDU` / `proj_bank_RQWUDDU`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliRestRQWUDDU : bank_RQWUDDU :=
  Kepler.Nli.Rqwuddu.rqwudduClosed

/-- 中层骨架 1d 本体：62 条 rest 叶的显式合取装配（照 PA21
`pack_nonlinear_rest` 逐位对齐，位次 = IdLists 注册序；每枚组件 =
上方具名骨架件，与 PA21 62 枚 `proj_bank_*` 一一对应）。
-- NEEDS: 无独立债务——骨架债仅自上方 59 枚开放组件流入。 -/
theorem nliPackNonlinearRest : pack_nonlinear_rest :=
  ⟨nliRest6096597438b, nliRest6096597438a, nliRest1965189142a,
    nliRest1965189142x34, nliRestJSPEVYT, nliRestQITNPEA4003532128a,
    nliRestIXPOTPA, nliRestTXQTPVC, nliRestQITNPEA3725403817,
    nliRestQITNPEAv24003532128, nliRestPEMKWU, nliRestTEWNSCJ,
    nliRestQITNPEA5400790175b, nliRestQITNPEA5400790175a,
    nliRestQITNPEA3848804089, nliRestQITNPEA5814748276,
    nliRestQITNPEA6206775865, nliRestQITNPEA5653753305,
    nliRestBIXPCGW9455898160, nliRestFWGKMBZ, nliRestFHBVYXZb,
    nliRestFHBVYXZa, nliRestFHBVYXZv2a, nliRestQITNPEA2134082733,
    nliRestQITNPEA1_2_2, nliRestQITNPEA1_2_1, nliRestQITNPEA1_2_0,
    nliRestQITNPEA1_1_2, nliRestQITNPEA1_1_1, nliRestQITNPEA1_1_0,
    nliRestQITNPEA9939613598, nliRestBIXPCGW7274157868a, nliRestBIXPCGWb,
    nliRestBIXPCGW1738910218a2, nliRestBIXPCGW7080972881a2,
    nliRestBIXPCGW6652007036a2, nliRestGLFVCVK4y4subcrit,
    nliRestGLFVCVK4y4supercrit, nliRestGLFVCVK4y4crit,
    nliRestGLFVCVK4a8328676778, nliRestGLFVCVK4, nliRestMKFKQWUhalfwt,
    nliRestMKFKQWU, nliRestZTGIJCF4_1_1_1_1, nliRestZTGIJCF4_1_1_1_0,
    nliRestZTGIJCF4_1_1_0_1, nliRestZTGIJCF4_1_1_0_0,
    nliRestZTGIJCF4_1_0_1_1, nliRestZTGIJCF4_1_0_1_0,
    nliRestZTGIJCF4_1_0_0_1, nliRestZTGIJCF4_1_0_0_0,
    nliRestZTGIJCF4_0_1_1_1, nliRestZTGIJCF4_0_1_1_0,
    nliRestZTGIJCF4_0_1_0_1, nliRestZTGIJCF4_0_1_0_0,
    nliRestZTGIJCF4_0_0_1_1, nliRestZTGIJCF4_0_0_1_0,
    nliRestZTGIJCF4_0_0_0_1, nliRestZTGIJCF4_0_0_0_0, nliRestZTGIJCF0,
    nliRestGCKBQEA, nliRestRQWUDDU⟩

end Kepler.Assembly
