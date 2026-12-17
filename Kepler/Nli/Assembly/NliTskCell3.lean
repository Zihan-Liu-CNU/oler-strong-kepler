/-
  Kepler/Nli/Assembly/NliTskCell3 — Stage 1 Split (Component 1a/1b/1c: Cell3 + Tsk + Grk).
  Preserves exact `Kepler.Assembly` theorem names & types with True Standard Three.
-/
module

public import Kepler.Text.Packing.PA21.Tsk034Capstone

public import Kepler.Nli.Certs.TskCell3.TskGxsa
public import Kepler.Nli.Certs.TskCell3.TskRibSharp
public import Kepler.Nli.Certs.TskCell3.Cell3Sound
public import Kepler.Nli.Certs.TskCell3.Cell3Close
public import Kepler.Nli.Certs.TskCell3.WkgXllClose
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.W6Close
public import Kepler.Nli.Certs.Backport3.IyouSharpV2Close
public import Kepler.Nli.Certs.Backport3.Backport3PolyClose
public import Kepler.Nli.Certs.RestCompact.CloseW1A

@[expose] public section

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-! #### Component 1/6 `pack_nonlinear_non_ox3q1h` (81 entries: 7 `cell3` + 10 `TSKAJXY` + 2 `GRKIBMP` + 62 `rest`) -/

/-! Per-entry decomposition of Components 1a (`cell3_bank`, 7 entries) and 1b (`tsk_bank`,
10 entries). Each named theorem `nliCell3<NAME>` / `nliTsk<NAME>` corresponds 1-to-1 with
its `bank_*` definition in `PackingAuto21` in exact conjunction order (`cell3_hyp` and
`tsk_hyp` from `merge_ineq.hl`), all closed under True Standard Three. -/

/-- 1a 1/7：HOL ineq entry `QZECFIC wt0`（ineq.hl:1372；PA21
`bank_QZECFICwt0`，盒 [1,1]³×[2.01,2hmin]×[2,2hmin]²）。资产状态：**真证**
（wt0-land-432-w1，2026-11-30）：8 cell 全量证书树（cell0 + 7 sib，w-form
t>1 DEF-FIX 后 cell2/4/5/6/7 无假设）+ R1 公式桥 + 八盒覆盖 ⇒ 无假设
`Kepler.Text.TaylorSecond.Wt0Sib7.nliCell3QZECFICwt0_uncond`
（`Kepler.Text.TaylorSecond.Wt0W.BankWt0W`，标准三、零 sorryAx）。 -/
theorem nliCell3QZECFICwt0 : bank_QZECFICwt0 :=
  Kepler.Nli.Tier1Diet.W64b5b.nliCell3QZECFICwt0

/-- 1a 2/7：HOL ineq entry `QZECFIC wt0 corner`（ineq.hl:1389；PA21
`bank_QZECFICwt0corner`，盒 [1,1]³×[2,2.01]³）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliCell3QZECFICwt0corner : bank_QZECFICwt0corner :=
  Kepler.Nli.TskCell3.nliCell3QZECFICwt0corner

/-- 1a 3/7：HOL ineq entry `QZECFIC wt0 sqrt8`（ineq.hl:1406；PA21
`bank_QZECFICwt0sqrt8`，盒 [1,1]³×[2hplus,√8]×[2,2hmin]²，析取第二支
`eta_y y4 y5 y6 ^ 2 > 2`）。资产状态：真证（10-leaf `MatanCore` 证书，
`Kepler.Nli.TskCell3.nliCell3QZECFICwt0sqrt8`）。 -/
theorem nliCell3QZECFICwt0sqrt8 : bank_QZECFICwt0sqrt8 :=
  Kepler.Nli.TskCell3.nliCell3QZECFICwt0sqrt8

/-- 1a 4/7：HOL ineq entry `QZECFIC wt1`（ineq.hl:1425；PA21
`bank_QZECFICwt1`，盒 [√2,√2]³×[2hmin,2hplus]×[2,2hmin]²，`h0cut y4`
参数化双支）。资产状态：**已证**（2026-11-26）：D1=221 箱全量 DC 证书
（`W1DC_*` 221 模块，每箱 8 条 axioms 标准三）+ 端点单调组装
`W1DCAssemblyFinal.wt1_bank = bank_QZECFICwt1_of_core wt1_hcore`
（9 个 `W1DCAssembly<case>.case_pos` 经 `Wt1Glue.cover_all_flat` 覆盖）。 -/
theorem nliCell3QZECFICwt1 : bank_QZECFICwt1 :=
  Kepler.Nli.Tier1Diet.W64b5b.nliCell3QZECFICwt1

/-- 1a 5/7：HOL ineq entry `QZECFIC wt2 A`（ineq.hl:1443；PA21
`bank_QZECFICwt2A`，盒 [√2,√2]³×[2hmin,√8]²×[2,2hmin]，`h0cut y4/y5`
参数化双支）。资产状态：真证（27-leaf `MatanCore` 证书 + 精确有理 `eta_y² > 2`
角点裁剪，`Kepler.Nli.TskCell3.nliCell3QZECFICwt2A`）。 -/
theorem nliCell3QZECFICwt2A : bank_QZECFICwt2A :=
  Kepler.Nli.TskCell3.nliCell3QZECFICwt2A


/-! ## W2b Helpers: Lower Bound on `hminus` and Slot-Wise Monotonicity of `eta_y^2` on `[2*hminus, sqrt 8]` -/

/-- w2b 服务件：√2 双侧有理界（自足版；`Kepler.Interval.sqrt2_bounds` 在
探针 import 闭包外，此处按同法自证）。 -/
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

set_option maxHeartbeats 1000000 in
/-- 1a 6/7：HOL ineq entry `CIHTIUM`（ineq.hl:1462；PA21 `bank_CIHTIUM`，
盒 [1,1]³×[2hmin,√8]³，结论 `eta_y y4 y5 y6 ^ 2 > 2`）。资产状态：
**W2b 纯 Lean 闭合**（nli-w2b-hminus 2026-10-28）：`hminus` 是 ε-定义
（PA2 :473-475），spec 三合一由 PA21 `mi_hminus_prop`（:1892）暴露；本件先由
spec 方程 `marchalQuartic hminus = lmfun hminus` 反证定号 `49/40 < hminus`
（[1.2,1.225] 上 marchalQuartic−lfun 恒负：√2 ∈ [1.4142,1.4143] 线性化 +
角点 1.225 处 d-展开证书，全 ring/linarith/nlinarith 级），得 `3/2 < hminus²`
（2401/1600 = 3/2 + 1/1600），再平移 CJFZZDW 逐槽保序模式：eta_y² = a·b·c/ups
在 [4hminus²,√8]³ 三步保序至角点 (2hminus,2hminus,2hminus)，角点值
4hminus²/3 > 2 字面量算术。探针 `$S/nli-w2b-hminus/probe_cihtium.log`：RC=0，
`#print axioms Kepler.Assembly.nliCell3CIHTIUM` = 标准三
（propext/choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 9 枚 private w2b 前缀服务引理，见下方 w2b 块）。 -/
theorem nliCell3CIHTIUM : bank_CIHTIUM := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  obtain ⟨h12, h13, _⟩ := mi_hminus_prop
  have hmn : (0:ℝ) ≤ hminus := by linarith
  have hH : (3:ℝ)/2 < hminus ^ 2 := w2bHminusSq
  have hA6 : (6:ℝ) < 4 * hminus ^ 2 := by linarith
  have hA8 : 4 * hminus ^ 2 ≤ 8 := by
    have hsq : hminus ^ 2 < (1.3:ℝ) ^ 2 := by nlinarith [h13, hmn]
    linarith
  -- x-空间盒事实：a=y4², b=y5², c=y6² ∈ [4hminus², 8]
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
  have b6 : 4 * hminus ^ 2 ≤ y6 * y6 := by
    have s : (2 * hminus) * (2 * hminus) = 4 * hminus ^ 2 := by ring
    have m : (2 * hminus) * (2 * hminus) ≤ y6 * y6 :=
      mul_le_mul h6l h6l (by linarith) (by linarith)
    rw [s] at m; exact m
  have b6u : y6 * y6 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y6 * y6 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h6h h6h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have h4n : (0:ℝ) ≤ y4 * y4 := by linarith
  have h5n : (0:ℝ) ≤ y5 * y5 := by linarith
  have h6n : (0:ℝ) ≤ y6 * y6 := by linarith
  -- 6-下界（喂 w2bupsPos）
  have g4 : (6:ℝ) ≤ y4 * y4 := hA6.le.trans b4
  have g5 : (6:ℝ) ≤ y5 * y5 := hA6.le.trans b5
  have g6 : (6:ℝ) ≤ y6 * y6 := hA6.le.trans b6
  -- ups 正性（四处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (show (4:ℝ) ≤ y6*y6 by linarith) b6u
  have huabA : 0 < upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ g4 b4u g5 b5u (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have huAbA : 0 < upsX (4*hminus^2) (y5*y5) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 g5 b5u (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have huAAA : 0 < upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ hA6.le hA8 hA6.le hA8 (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  -- 槽位差平方界
  have hab2 : ((y4*y4) - (y5*y5))^2 ≤ 4*hminus^2 * (y6*y6) := by
    have u1 : (y4*y4) - (y5*y5) ≤ 2 := by linarith
    have u2 : (y5*y5) - (y4*y4) ≤ 2 := by linarith
    have s4 : ((y4*y4) - (y5*y5))^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have hAA : (4:ℝ) ≤ 4*hminus^2 * (y6*y6) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y6*y6) :=
        mul_le_mul_of_nonneg_left b6 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hsb2 : ((y5*y5) - 4*hminus^2)^2 ≤ 4*hminus^2 * (y4*y4) := by
    have u1 : (y5*y5) - 4*hminus^2 ≤ 2 := by linarith
    have u2 : 4*hminus^2 - (y5*y5) ≤ 2 := by linarith
    have s4 : ((y5*y5) - 4*hminus^2)^2 ≤ 4 := by nlinarith [u1, u1, u2, u2]
    have hAA : (4:ℝ) ≤ 4*hminus^2 * (y4*y4) := by
      have hml : (4*hminus^2) * (4*hminus^2) ≤ 4*hminus^2 * (y4*y4) :=
        mul_le_mul_of_nonneg_left b4 (by linarith)
      have h36 : (36:ℝ) ≤ (4*hminus^2) * (4*hminus^2) := by nlinarith [hA6.le]
      linarith
    linarith
  have hss0 : (4*hminus^2 - 4*hminus^2)^2 ≤ 4*hminus^2 * (y5*y5) := by
    have hz : (4*hminus^2 - 4*hminus^2)^2 = 0 := by ring
    have hp : (0:ℝ) ≤ 4*hminus^2 * (y5*y5) :=
      mul_nonneg (by linarith) h5n
    rw [hz]; linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,A) ≥ E(A,b,A) ≥ E(A,A,A) = 4hminus²/3 > 2
  have s3 : (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2betaStep3 _ _ _ _ hprod huabA huabc b6 hab2
  have s2 : (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2)
      ≤ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg h5n (by linarith)) huAbA huabA b4 hsb2
  have huBAA : 0 < upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2bupsPos _ _ _ g5 b5u hA6.le hA8 (show (4:ℝ) ≤ 4*hminus^2 by linarith) hA8
  have s1pre : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (y5*y5) * (4*hminus^2) * (4*hminus^2) / upsX (y5*y5) (4*hminus^2) (4*hminus^2) :=
    w2betaStep1 _ _ _ _ (mul_nonneg (by linarith) (by linarith)) huAAA huBAA b5 hss0
  have s1 : (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
        / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
      ≤ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
    have c1 : (y5*y5) * (4*hminus^2) * (4*hminus^2)
        / upsX (y5*y5) (4*hminus^2) (4*hminus^2)
        = (4*hminus^2) * (y5*y5) * (4*hminus^2)
          / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := by
      rw [w2bhsymP (y5*y5) (4*hminus^2) (4*hminus^2)]; ring
    linarith [s1pre, c1]
  have hcorner : (2:ℝ) < (4*hminus^2)*(4*hminus^2)*(4*hminus^2)
      / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := by
    have hups : upsX (4*hminus^2) (4*hminus^2) (4*hminus^2)
        = 3*((4*hminus^2)*(4*hminus^2)) := by unfold upsX; ring
    have hAne : (0:ℝ) < (4*hminus^2)*(4*hminus^2) := by nlinarith [hA6.le]
    have hDne : (0:ℝ) < 3*((4*hminus^2)*(4*hminus^2)) :=
      mul_pos (by norm_num) hAne
    have hkey : (6:ℝ)*((4*hminus^2)*(4*hminus^2))
        < (4*hminus^2)*(4*hminus^2)*(4*hminus^2) := by
      nlinarith [hA6, hAne.le]
    rw [hups, lt_div_iff₀ hDne]
    linarith [hkey]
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
    _ ≥ (y4*y4) * (y5*y5) * (4*hminus^2) / upsX (y4*y4) (y5*y5) (4*hminus^2) := s3
    _ ≥ (4*hminus^2) * (y5*y5) * (4*hminus^2) / upsX (4*hminus^2) (y5*y5) (4*hminus^2) := s2
    _ ≥ (4*hminus^2) * (4*hminus^2) * (4*hminus^2)
          / upsX (4*hminus^2) (4*hminus^2) (4*hminus^2) := s1
    _ > 2 := hcorner


/-- w2 服务件：交叉相乘去分母（0 < 分母，差非负）。 -/
private theorem w2divCross {A B U V : ℝ} (hU : 0 < U) (hV : 0 < V)
    (h : 0 ≤ B * U - A * V) : A / U ≤ B / V := by
  refine (div_le_iff₀ hU).mpr ?_
  have h2 : B / V * U = B * U / V := div_mul_eq_mul_div B V U
  rw [h2]
  exact le_div_iff₀ hV |>.mpr (by linarith)

/-- w2 服务件：`fun x => x*b*c/ups(x,b,c)` 第一槽保序（差 = 因子·步长·(a1a2−(b−c)²)）。 -/
private theorem w2etaStep1 (b c a1 a2 : ℝ) (hbc : 0 ≤ b * c) (hu1 : 0 < upsX a1 b c)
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
  exact w2divCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2 服务件：`fun z => a*b*z/ups(a,b,z)` 第三槽保序（同型差分恒等式）。 -/
private theorem w2etaStep3 (a b c1 c2 : ℝ) (hab : 0 ≤ a * b) (hu1 : 0 < upsX a b c1)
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
  exact w2divCross hu1 hu2 (by rw [e1, hkey]; exact hprod)

/-- w2 服务件：upsX 在本盒槽位域上恒正（下界 98 − 16 = 82 > 0，纯区间算术）。 -/
private theorem w2upsPos : ∀ x y z : ℝ, (7.02674064:ℝ) ≤ x → x ≤ 8 →
    (7.02674064:ℝ) ≤ y → y ≤ 8 → (4:ℝ) ≤ z → z ≤ 8 → 0 < upsX x y z := by
  intro x y z hx hxu hy hyu hz hzu
  have hform : upsX x y z = x * (2 * (y + z) - x) - (y - z) ^ 2 := by
    unfold upsX; ring
  have hyz : (y - z) ^ 2 ≤ 16 := by
    have t1 : y - z ≤ 4 := by linarith
    have t2 : z - y ≤ 4 := by linarith
    nlinarith [t1, t1, t2, t2]
  have hmin : (14.05:ℝ) ≤ 2 * (y + z) - x := by linarith
  have hxn : (0:ℝ) ≤ x := by linarith
  have hm : (7.02674064:ℝ) * 14.05 ≤ x * (2 * (y + z) - x) :=
    mul_le_mul (show (7.02674064:ℝ) ≤ x by exact hx) hmin (by norm_num) hxn
  have h98 : (98:ℝ) ≤ (7.02674064:ℝ) * 14.05 := by norm_num
  linarith [hform, hyz, hm, h98]

/-- w2 服务件：upsX 槽位交换对称。 -/
private theorem w2hsymP (p q r : ℝ) : upsX p q r = upsX q p r := by
  unfold upsX; ring

set_option maxHeartbeats 1000000 in
/-- 1a 7/7：HOL ineq entry `CJFZZDW`（ineq.hl:1479；PA21 `bank_CJFZZDW`，
盒 [1,1]³×[2hplus,√8]²×[2,√8]，结论同 CIHTIUM）。资产状态：
**W2 纯 Lean 闭合**（nli-w2-screen 2026-10-28）：eta_y² = a·b·c/ups(a,b,c)
在盒上是逐槽位保序有理函数（差分恒等式 = 因子·步长·(两数积−其余二数平方差)，
全 ring/linarith/nlinarith 级），角点值 eta_y(2hplus,2hplus,2)² = 2.0481… > 2
纯字面量算术。探针 `/tmp/nliw2/logs/probe_cjfzzdw.log`：RC=0，
`#print axioms Kepler.Assembly.nliCell3CJFZZDW` = 标准三
（propext/Classical.choice/Quot.sound，零 sorryAx/native_decide）。
陈述逐字未动（只加证明 + 5 枚 private w2 前缀服务引理）。 -/
theorem nliCell3CJFZZDW : bank_CJFZZDW := by
  intro y1 y2 y3 y4 y5 y6 _ _ _ _ _ _ h4l h4h h5l h5h h6l h6h
  have hhp : hplus = 1.3254 := rfl
  -- x-空间盒事实：a=y4²∈[7.02674064,8]，b=y5²∈[7.02674064,8]，c=y6²∈[4,8]
  have b4 : (7.02674064:ℝ) ≤ y4 * y4 := by
    have t : (2 * hplus:ℝ) ≤ y4 := by linarith [h4l, hhp]
    have s : (2 * hplus) * (2 * hplus) = (7.02674064:ℝ) := by rw [hhp]; norm_num
    have m : (2 * hplus) * (2 * hplus) ≤ y4 * y4 :=
      mul_le_mul t t (by linarith) (by linarith)
    rw [s] at m; exact m
  have b4u : y4 * y4 ≤ 8 := by
    have s : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
    have m : y4 * y4 ≤ Real.sqrt 8 * Real.sqrt 8 :=
      mul_le_mul h4h h4h (by linarith) (Real.sqrt_nonneg 8)
    rw [s] at m; exact m
  have b5 : (7.02674064:ℝ) ≤ y5 * y5 := by
    have t : (2 * hplus:ℝ) ≤ y5 := by linarith [h5l, hhp]
    have s : (2 * hplus) * (2 * hplus) = (7.02674064:ℝ) := by rw [hhp]; norm_num
    have m : (2 * hplus) * (2 * hplus) ≤ y5 * y5 :=
      mul_le_mul t t (by linarith) (by linarith)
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
  -- ups 正性（五处实例）
  have huabc : 0 < upsX (y4*y4) (y5*y5) (y6*y6) := w2upsPos _ _ _ b4 b4u b5 b5u b6 b6u
  have huab4 : 0 < upsX (y4*y4) (y5*y5) 4 :=
    w2upsPos _ _ _ b4 b4u b5 b5u (by norm_num) (by norm_num)
  have hull4 : 0 < upsX 7.02674064 (y5*y5) 4 :=
    w2upsPos _ _ _ (by norm_num) (by norm_num) b5 b5u (by norm_num) (by norm_num)
  have hulll4 : 0 < upsX 7.02674064 7.02674064 4 :=
    w2upsPos _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hubl4 : 0 < upsX (y5*y5) 7.02674064 4 := by
    rw [w2hsymP (y5*y5) 7.02674064 4]; exact hull4
  -- 符号事实
  have hprod : 0 ≤ (y4*y4) * (y5*y5) := mul_nonneg h4n h5n
  have hprodL : 0 ≤ (7.02674064:ℝ) * 4 := by norm_num
  -- 平方事实
  have hsqb4 : ((y5*y5) - 4)^2 ≤ (7.02674064:ℝ) * (y4*y4) := by
    have t1 : (y5*y5) - 4 ≤ 4 := by linarith
    have s16 : ((y5*y5) - 4)^2 ≤ 16 := by nlinarith [t1, t1]
    have hm : (7.02674064:ℝ) * (7.02674064:ℝ) ≤ (7.02674064:ℝ) * (y4*y4) :=
      mul_le_mul (le_refl _) b4 (by norm_num) (by norm_num)
    have h16 : (16:ℝ) ≤ (7.02674064:ℝ) * (7.02674064:ℝ) := by norm_num
    linarith
  have hsql4 : ((7.02674064:ℝ) - 4)^2 ≤ (7.02674064:ℝ) * (y5*y5) := by
    have h9 : ((7.02674064:ℝ) - 4)^2 ≤ 10 := by norm_num
    have hm : (7.02674064:ℝ) * (7.02674064:ℝ) ≤ (7.02674064:ℝ) * (y5*y5) :=
      mul_le_mul (le_refl _) b5 (by norm_num) (by norm_num)
    have h10 : (10:ℝ) ≤ (7.02674064:ℝ) * (7.02674064:ℝ) := by norm_num
    linarith
  have hsab : ((y4*y4) - (y5*y5))^2 ≤ 4 * (y6*y6) := by
    have t1 : (y4*y4) - (y5*y5) ≤ 1 := by linarith
    have t2 : (y5*y5) - (y4*y4) ≤ 1 := by linarith
    have s1' : ((y4*y4) - (y5*y5))^2 ≤ 1 := by nlinarith [t1, t1, t2, t2]
    have h16 : (16:ℝ) ≤ 4 * (y6*y6) := by nlinarith [b6]
    linarith
  -- 单调链：E(a,b,c) ≥ E(a,b,4) ≥ E(A,b,4) ≥ E(A,A,4) = 2.048… > 2
  have s3 : (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * (y6*y6) / upsX (y4*y4) (y5*y5) (y6*y6) :=
    w2etaStep3 _ _ _ _ hprod huab4 huabc b6 hsab
  have s1 : (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4
      ≤ (y4*y4) * (y5*y5) * 4 / upsX (y4*y4) (y5*y5) 4 :=
    w2etaStep1 _ _ _ _ (mul_nonneg h5n (by norm_num)) hull4 huab4 b4 hsqb4
  have s2pre : (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4
      ≤ (y5*y5) * 7.02674064 * 4 / upsX (y5*y5) 7.02674064 4 :=
    w2etaStep1 _ _ _ _ hprodL hulll4 hubl4 b5 hsql4
  have hcorner : (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4 > 2 := by
    unfold upsX; norm_num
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
    _ ≥ (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4 := s1
    _ ≥ (7.02674064:ℝ) * 7.02674064 * 4 / upsX 7.02674064 7.02674064 4 := by
        have c1 : (y5*y5) * 7.02674064 * 4 / upsX (y5*y5) 7.02674064 4
            = (7.02674064:ℝ) * (y5*y5) * 4 / upsX 7.02674064 (y5*y5) 4 := by
          rw [w2hsymP (y5*y5) 7.02674064 4]; ring
        linarith [s2pre, c1]
    _ > 2 := hcorner

/-- 中层骨架 1a 本体：cell3 七条的显式合取装配（照 PA21 `cell3_bank` def
逐位对齐；每枚组件 = 上方具名骨架件）。
-- NEEDS: 无独立债务——骨架债仅自上方 7 枚开放组件流入。 -/
theorem nliCell3Bank : cell3_bank :=
  ⟨nliCell3QZECFICwt0, nliCell3QZECFICwt0corner, nliCell3QZECFICwt0sqrt8,
    nliCell3QZECFICwt1, nliCell3QZECFICwt2A, nliCell3CIHTIUM, nliCell3CJFZZDW⟩

/-- 1b 1/10：HOL ineq entry `TSKAJXY-GXSABWC DIV`（ineq.hl:359；PA21
`bank_TSKAJXYGXSA`，x-空间盒 [2.8²,8]×[4,2.01²]²×[2.8²,8]×[4,2.01²]²，
solEuler/ldih 四项和折减 `1/12`，析取第二支 `deltaX < 0`）。资产状态：
deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskGXSA : bank_TSKAJXYGXSA :=
  Kepler.Nli.TskCell3.nliTskGXSA

/-- 1b 2/10：HOL ineq entry `TSKAJXY-IYOUOBF sharp v2`（ineq.hl:242；PA21
`bank_TSKAJXYIYOUOBFsharpv2`，盒 [2hplus,√8]×[2,2.001]²×[2,2hmin]×
[2,2.001]²）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskIYOUOBFsharpv2 : bank_TSKAJXYIYOUOBFsharpv2 :=
  Kepler.Nli.Backport3.IyouSharpV2Close.nliTskIYOUOBFsharpv2

/-- 1b 3/10：HOL ineq entry `TSKAJXY-IYOUOBF sym`（ineq.hl:223；PA21
`bank_TSKAJXYIYOUOBFsym`，盒 [2hplus,√8]×[2.001,2hmin]×[2,2hmin]⁴，析取
三排序支 `y2 < y3/y5/y6`）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskIYOUOBFsym : bank_TSKAJXYIYOUOBFsym :=
  Kepler.Nli.RestCompact.CloseW1A.nliTskIYOUOBFsym

/-- 1b 4/10：HOL ineq entry `TSKAJXY-RIBCYXU sharp`（ineq.hl:165；PA21
`bank_TSKAJXYRIBCYXUsharp`，盒 [2,2.001]⁶）。

**2026-11-05 真证（`gamma4-w4` 车道）**：证书路线对本件不可能（角点恰为 0），走
坐标单调性：`Kepler.Text.Gamma4Feed.g4d_bank_RIBCYXUsharp` 在 `[2,2.001]⁶` 上
给出 `∂gamma4fgcy/∂yᵢ ≥ 0.0207 > 0`（六槽），经 PA21
`bank_TSKAJXYRIBCYXUsharp_of_mono` 装配；`#print axioms` = 标准三。
支撑层 8 模块 2,228 行（`Gamma4EnvAtoms/Env/EnvNum/Mono0/Mono/Mono2/VolY/Feed`）。 -/
theorem nliTskRIBCYXUsharp : bank_TSKAJXYRIBCYXUsharp :=
  Kepler.Nli.TskCell3.nliTskRIBCYXUsharp

/-- 1b 5/10：HOL ineq entry `TSKAJXY-RIBCYXU sym`（ineq.hl:183；PA21
`bank_TSKAJXYRIBCYXUsym`，盒 [2.001,2hmin]×[2,2hmin]⁵，析取八排序支）。
资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym :=
  Kepler.Nli.RestCompact.CloseW1A.nliTskRIBCYXUsym

/-- 1b 6/10：HOL ineq entry `TSKAJXY-TADIAMB`（ineq.hl:127；PA21
`bank_TSKAJXYTADIAMB`，盒 [2hplus,√8]²×[2,√8]⁴，结论
`2 < yOfX rad2X …`（外接半径平方））。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskTADIAMB : bank_TSKAJXYTADIAMB :=
  Kepler.Nli.Backport3.Backport3PolyClose.nliTskTADIAMB

/-- 1b 7/10：HOL ineq entry `TSKAJXY-WKGUESB sym`（ineq.hl:281；PA21
`bank_TSKAJXYWKGUESBsym`，盒 [2hplus,√8]×[2.01,2hmin]×[2,2hmin]×
[2hplus,√8]×[2,2hmin]²，析取四排序支）。资产状态：deferred-compute。
-- NEEDS: G4 证书发射 + 粘合入 §2a 查表（nli 28+127 接线主波）。 -/
theorem nliTskWKGUESBsym : bank_TSKAJXYWKGUESBsym :=
  Kepler.Nli.TskCell3.nliTskWKGUESBsym

/-- 1b 8/10：HOL ineq entry `TSKAJXY-XLLIPLS`（ineq.hl:304；PA21
`bank_TSKAJXYXLLIPLS`，盒 [2hplus,√8]×[2,2.01]²×[2hplus,2.8]×[2,2.01]²）。
资产状态：真证（0-`sqrt`/0-`atan` Padé `[3,2]` + 143 叶 2D `Flat56` 证书，
`Kepler.Nli.TskCell3.nliTskXLLIPLS`）。 -/
theorem nliTskXLLIPLS : bank_TSKAJXYXLLIPLS :=
  Kepler.Nli.TskCell3.nliTskXLLIPLS

/-- 1b 9/10：HOL ineq entry `TSKAJXY-delta_x4`（ineq.hl:341；PA21
`bank_TSKAJXYdx4`，x-空间盒 [4,2.01²]²×[2.8²,8]×[4,2.01²]²×[2.8²,8]）。
本波真闭合：`deltaX4` 二次型逐单项盒区间算术——`mul_le_mul` 十枚单项界
（x1² ≤ 4.0401²、x2x3/x5x6 ≤ 4.0401·8、x3x6 ≥ 2.8²·2.8² 等）+ linarith，
最坏角组合下界 ≈58.58 > 0（常数余量）。 -/
theorem nliTskdx4 : bank_TSKAJXYdx4 := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h1h' : x1 ≤ 4.0401 := by linarith [h1h, e]
  have h2h' : x2 ≤ 4.0401 := by linarith [h2h, e]
  have h4h' : x4 ≤ 4.0401 := by linarith [h4h, e]
  have h5h' : x5 ≤ 4.0401 := by linarith [h5h, e]
  have n1 : (0 : ℝ) ≤ x1 := by linarith
  have n2 : (0 : ℝ) ≤ x2 := by linarith
  have n3 : (0 : ℝ) ≤ x3 := by linarith
  have n4 : (0 : ℝ) ≤ x4 := by linarith
  have n5 : (0 : ℝ) ≤ x5 := by linarith
  have n6 : (0 : ℝ) ≤ x6 := by linarith
  have p11 : x1 * x1 ≤ 4.0401 * 4.0401 := mul_le_mul h1h' h1h' n1 (by norm_num)
  have p12 : (4 : ℝ) * 4 ≤ x1 * x2 := mul_le_mul h1l h2l (by norm_num) n1
  have p13 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x3 :=
    mul_le_mul h1l h3l (by norm_num) n1
  have p14 : x1 * x4 ≤ 4.0401 * 4.0401 :=
    mul_le_mul h1h' h4h' n4 (by norm_num)
  have p15 : (4 : ℝ) * 4 ≤ x1 * x5 := mul_le_mul h1l h5l (by norm_num) n1
  have p16 : (4 : ℝ) * (2.8 : ℝ) ^ 2 ≤ x1 * x6 :=
    mul_le_mul h1l h6l (by norm_num) n1
  have p23 : x2 * x3 ≤ 4.0401 * 8 := mul_le_mul h2h' h3h n3 (by norm_num)
  have p25 : (4 : ℝ) * 4 ≤ x2 * x5 := mul_le_mul h2l h5l (by norm_num) n2
  have p36 : (2.8 : ℝ) ^ 2 * (2.8 : ℝ) ^ 2 ≤ x3 * x6 :=
    mul_le_mul h3l h6l (by norm_num) n3
  have p56 : x5 * x6 ≤ 4.0401 * 8 := mul_le_mul h5h' h6h n6 (by norm_num)
  unfold deltaX4
  linarith [p11, p12, p13, p14, p15, p16, p23, p25, p36, p56]

/-- 1b 10/10：HOL ineq entry `TSKAJXY-eulerA`（ineq.hl:324；PA21
`bank_TSKAJXYeulerA`，x-空间盒 [2.8²,8]×[4,2.01²]²×[2.8²,8]×[4,2.01²]²）。
本波真闭合：√ 单调性（`Real.le_sqrt`：√x1 ≥ 2.8、√x2/√x3 ≥ 2）+ 常数
区间算术——`eulerAX` 四项逐项下界 11.2 + 0 + 7.7999 + 7.7999（首项
√x1√x2√x3 ≥ 2.8·2·2；第二项线性因子 x2+x3−x4 ≥ 0；三/四项线性因子
x1+x3−x5、x1+x2−x6 ≥ 7.84+4−4.0401），真余量 ≈26.8。 -/
theorem nliTskeulerA : bank_TSKAJXYeulerA := by
  intro x1 x2 x3 x4 x5 x6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have e : (2.01 : ℝ) ^ 2 = 4.0401 := by norm_num
  have h5h' : x5 ≤ 4.0401 := by linarith [h5h, e]
  have h6h' : x6 ≤ 4.0401 := by linarith [h6h, e]
  have r1 : (2.8 : ℝ) ≤ Real.sqrt x1 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr h1l
  have r2 : (2 : ℝ) ≤ Real.sqrt x2 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have r3 : (2 : ℝ) ≤ Real.sqrt x3 :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hsx1 : (0 : ℝ) ≤ Real.sqrt x1 := Real.sqrt_nonneg x1
  have hsx2 : (0 : ℝ) ≤ Real.sqrt x2 := Real.sqrt_nonneg x2
  have hsx3 : (0 : ℝ) ≤ Real.sqrt x3 := Real.sqrt_nonneg x3
  have t2 : (0 : ℝ) ≤ x2 + x3 - x4 := by linarith
  have t3 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x3 - x5 := by
    have e1 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
    linarith [e1, h1l, h3l, h5h']
  have t4 : (7.84 : ℝ) + 4 - 4.0401 ≤ x1 + x2 - x6 := by
    have e1 : (2.8 : ℝ) ^ 2 = 7.84 := by norm_num
    linarith [e1, h1l, h2l, h6h']
  have p12 : (2.8 : ℝ) * 2 ≤ Real.sqrt x1 * Real.sqrt x2 :=
    mul_le_mul r1 r2 (by norm_num) hsx1
  have p123 : (2.8 : ℝ) * 2 * 2 ≤ Real.sqrt x1 * Real.sqrt x2 * Real.sqrt x3 :=
    mul_le_mul p12 r3 (by norm_num) (mul_nonneg hsx1 hsx2)
  have z2 : (0 : ℝ) ≤ Real.sqrt x1 * (x2 + x3 - x4) :=
    mul_nonneg hsx1 t2
  have q3 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x2 * (x1 + x3 - x5) :=
    mul_le_mul r2 t3 (by linarith [t3]) hsx2
  have q4 : (2 : ℝ) * ((7.84 : ℝ) + 4 - 4.0401) ≤ Real.sqrt x3 * (x1 + x2 - x6) :=
    mul_le_mul r3 t4 (by linarith [t4]) hsx3
  unfold eulerAX
  linarith [p12, p123, z2, q3, q4]

/-- 中层骨架 1b 本体：TSKAJXY 十条的显式合取装配（照 PA21 `tsk_bank` def
逐位对齐 = merge_ineq.hl:1370-1377 string 序）。
-- NEEDS: 无独立债务——骨架债仅自上方 8 枚开放组件流入。 -/
theorem nliTskBank : tsk_bank :=
  ⟨nliTskGXSA, nliTskIYOUOBFsharpv2, nliTskIYOUOBFsym, nliTskRIBCYXUsharp,
    nliTskRIBCYXUsym, nliTskTADIAMB, nliTskWKGUESBsym, nliTskXLLIPLS,
    nliTskdx4, nliTskeulerA⟩

/-- 中层骨架 1c：GRKIBMP 切片组（merge_ineq.hl:3795 add_hyp 序；
PackingAuto21.lean:389，`GRKIBMP A V2` + `GRKIBMP B V2`，ineq.hl:1520/1537）。
资产状态：**两半均已 PA21 解析手证闭合**（2026-10-12：A V2 =
`bank_GRKIBMPAV2_proof` h0cut 三分+三倍角 arccos 种子+mm1 双侧围闭；
B V2 = `bank_GRKIBMPBV2_proof` 因式分解+单调+mm1<4/3 种子——尖锐边界组
两枚 residue16 销账，81 条记账"1c 两条"清零）。
-- RESOLVED: nliGrkBank := ⟨A V2, B V2⟩ 一行装配（编排者机械收口）。 -/
theorem nliGrkBank : grk_bank :=
  ⟨bank_GRKIBMPAV2_proof, bank_GRKIBMPBV2_proof⟩

end Kepler.Assembly
