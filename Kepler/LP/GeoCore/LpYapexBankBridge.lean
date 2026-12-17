/-
  Kepler.Text.LP.GeoCore.LpYapexBankBridge — `yapex` 的数据库条目桥
  （lane `hlp-modelsatx-yapex-guard-w1`，2026-12-10；pure addition）。

  ## 内容

  `YapexBankEntries`（`LpYapexGuardBounds`）的 4 条目 = HOL
  `LEMMA_8673686234` 前件的数据库条目 `6170936724` / `8673686234 a/b/c`。
  这些条目在 Lean 侧早已以 **`Assembly.lpIneqStatement_NN`** 的守卫形存在
  （`LpIneqProps.lean:1371/1381/1392/1403`，编号 118/119/120/121，
  与 `ineq.hl:1950/1932/1914/1896` 逐字），并通过标准载体
  `Kepler.Assembly.LpIneqs`（`∀ id ∈ idsLpIneqs, lpIneqProp id`）供给。

  本件把守卫形转成 `ineq_p11` 形并组装 `YapexBankEntries`：
  * `deltaX1_bridge`：`Assembly.deltaX1 = deltaX1f_p11`（`ring`）；
  * `ineq_p11_of_guards`：守卫形 `p ≤ x → x ≤ q → … → u` ⇒ `ineq_p11` 形；
  * `YapexBankEntries_of_lpIneqs`：`LpIneqs` ⇒ `YapexBankEntries`；
  * `YapexFanCore_of_lpIneqs_guard` / `mSatRX_yapex_of_lpIneqs_guard`：
    把 row 的条件收缩到 `LpIneqs` + 3 条几何前提（`YapexGuardCore`）。

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpYapexGuardBounds
public import Kepler.LP.StaticBridge.LpIneqProps

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Text.LP.GeoCore.ModelX.YapexIvt

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Graphs
open Kepler.Assembly (LpIneqs lpIneqProp idsLpIneqs deltaX1 lpIneqStatement_118
  lpIneqStatement_119 lpIneqStatement_120 lpIneqStatement_121)
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt
open Kepler.Text.LP.GeoCore.ModelX.GapDict

/-! ## §1 Bridge Between the Two Transcriptions of `delta_x1` -/

/-- `Assembly.deltaX1` 与 `deltaX1f_p11` 是同一多项式（`ring`）。 -/
theorem deltaX1_bridge : Kepler.Assembly.deltaX1 = deltaX1f_p11 := by
  funext x1 x2 x3 x4 x5 x6
  simp only [Kepler.Assembly.deltaX1, deltaX1f_p11]
  ring

/-! ## §2 Guarded Form to `ineq_p11` Form and `3.0`/`3` Literal Bridge -/

/-- 六条守卫的蕴含式（逐条）⇒ `ineq_p11` 列表形（`ineq_p11_six_p11` 的逆）。 -/
theorem ineq_p11_of_guards_p11
    {p1 x1 q1 p2 x2 q2 p3 x3 q3 p4 x4 q4 p5 x5 q5 p6 x6 q6 : ℝ} {u : Prop}
    (h : p1 ≤ x1 → x1 ≤ q1 → p2 ≤ x2 → x2 ≤ q2 → p3 ≤ x3 → x3 ≤ q3 →
      p4 ≤ x4 → x4 ≤ q4 → p5 ≤ x5 → x5 ≤ q5 → p6 ≤ x6 → x6 ≤ q6 → u) :
    ineq_p11 [(p1, x1, q1), (p2, x2, q2), (p3, x3, q3), (p4, x4, q4),
      (p5, x5, q5), (p6, x6, q6)] u := by
  rw [ineq_p11_iff_exists_p11]
  by_cases hv : ∃ e ∈ ([(p1, x1, q1), (p2, x2, q2), (p3, x3, q3), (p4, x4, q4),
      (p5, x5, q5), (p6, x6, q6)] : List (ℝ × ℝ × ℝ)),
      (e.2.1 < e.1 ∨ e.2.2 < e.2.1)
  · exact Or.inl hv
  push_neg at hv
  right
  have g1 := hv (p1, x1, q1) (by simp)
  have g2 := hv (p2, x2, q2) (by simp)
  have g3 := hv (p3, x3, q3) (by simp)
  have g4 := hv (p4, x4, q4) (by simp)
  have g5 := hv (p5, x5, q5) (by simp)
  have g6 := hv (p6, x6, q6) (by simp)
  exact h g1.1 g1.2 g2.1 g2.2 g3.1 g3.2 g4.1 g4.2 g5.1 g5.2 g6.1 g6.2

/-- `x ≤ 3` ⇒ `x ≤ 3.0`（`lpIneqStatement_*` 的十进制字形）。 -/
theorem le_30_of_le_3 {x : ℝ} (h : x ≤ 3) : x ≤ 3.0 := by
  rw [show (3.0 : ℝ) = 3 from by norm_num]; exact h

/-- `3 ≤ x` ⇒ `3.0 ≤ x`。 -/
theorem ge_30_of_ge_3 {x : ℝ} (h : 3 ≤ x) : (3.0 : ℝ) ≤ x := by
  rw [show (3.0 : ℝ) = 3 from by norm_num]; exact h

/-- `3.0 ≤ x` ⇒ `3 ≤ x`。 -/
theorem le_3_of_le_30 {x : ℝ} (h : (3.0 : ℝ) ≤ x) : 3 ≤ x := by
  rw [show (3.0 : ℝ) = 3 from by norm_num] at h; exact h

/-! ## §3 `YapexBankEntries` From `LpIneqs` -/

/-- **4 条数据库条目从 `LpIneqs`**：`6170936724`（118）、`8673686234 a`
（121）、`b`（120）、`c`（119）。 -/
theorem YapexBankEntries_of_lpIneqs (hlpineq : Kepler.Assembly.LpIneqs) :
    YapexBankEntries := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 6170936724 = lpIneqStatement_118（数值字形与 bank 条目逐字一致）
    intro y1 y2 y3 y4 y5 y6
    have hst : Kepler.Assembly.lpIneqStatement_118 :=
      hlpineq "6170936724" (by decide)
    have hg := hst y1 y2 y3 y4 y5 y6
    rw [deltaX1_bridge] at hg
    exact ineq_p11_of_guards_p11 (u := yOfX deltaX1f_p11 y1 y2 y3 y4 y5 y6 < 0)
      (fun g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' g6 g6' =>
        hg ⟨g1, g1'⟩ ⟨g2, g2'⟩ ⟨g3, g3'⟩ ⟨g4, g4'⟩ ⟨g5, g5'⟩ ⟨g6, g6'⟩)
  · -- 8673686234 a = lpIneqStatement_121（y1 上界 `3.0` ⇒ `3`）
    intro y1 y2 y3 y4 y5 y6
    have hst : Kepler.Assembly.lpIneqStatement_121 :=
      hlpineq "8673686234 a" (by decide)
    exact ineq_p11_of_guards_p11 (u := _)
      (fun g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' g6 g6' =>
        hst y1 y2 y3 y4 y5 y6 ⟨g1, le_30_of_le_3 g1'⟩ ⟨g2, g2'⟩ ⟨g3, g3'⟩
          ⟨g4, g4'⟩ ⟨g5, g5'⟩ ⟨g6, g6'⟩)
  · -- 8673686234 b = lpIneqStatement_120（y4 两端 `3.0`）
    intro y1 y2 y3 y4 y5 y6
    have hst : Kepler.Assembly.lpIneqStatement_120 :=
      hlpineq "8673686234 b" (by decide)
    exact ineq_p11_of_guards_p11 (u := _)
      (fun g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' g6 g6' =>
        hst y1 y2 y3 y4 y5 y6 ⟨g1, le_30_of_le_3 g1'⟩ ⟨g2, g2'⟩ ⟨g3, g3'⟩
          ⟨ge_30_of_ge_3 g4, le_30_of_le_3 g4'⟩ ⟨g5, g5'⟩ ⟨g6, g6'⟩)
  · -- 8673686234 c = lpIneqStatement_119（y1 / y4 上界 `3.0`）
    intro y1 y2 y3 y4 y5 y6
    have hst : Kepler.Assembly.lpIneqStatement_119 :=
      hlpineq "8673686234 c" (by decide)
    exact ineq_p11_of_guards_p11 (u := _)
      (fun g1 g1' g2 g2' g3 g3' g4 g4' g5 g5' g6 g6' =>
        hst y1 y2 y3 y4 y5 y6 ⟨g1, le_30_of_le_3 g1'⟩ ⟨g2, g2'⟩ ⟨g3, g3'⟩
          ⟨g4, le_30_of_le_3 g4'⟩ ⟨g5, g5'⟩ ⟨g6, g6'⟩)

/-! ## §4 Row Supply (`LpIneqs` + Three Geometric Premises) -/

/-- **`YapexFanCore` 从 `LpIneqs` + 几何前提**。 -/
theorem YapexFanCore_of_lpIneqs_guard (ctx : Kepler.Text.LP.GeoCore.Bridge.LpGeoCtx)
    (hE : ctx.E = ESTD ctx.V) (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hg : YapexGuardCore ctx i) :
    YapexFanCore ctx i :=
  YapexFanCore_of_guard ctx hE hi (YapexBankEntries_of_lpIneqs hlpineq) hg

/-- **行探针**：`yapex_sup_flat` 行由 `LpIneqs` + 3 条几何前提
（`YapexGuardCore`）供给。 -/
theorem mSatRX_yapex_of_lpIneqs_guard (ctx : Kepler.Text.LP.GeoCore.Bridge.LpGeoCtx)
    (hE : ctx.E = ESTD ctx.V) (hlpineq : Kepler.Assembly.LpIneqs) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hg : YapexGuardCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) :=
  mSatRX_yapex_of_guard ctx hE hi (YapexBankEntries_of_lpIneqs hlpineq) hg

end Kepler.Text.LP.GeoCore.ModelX.YapexIvt

