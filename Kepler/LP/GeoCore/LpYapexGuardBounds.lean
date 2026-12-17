/-
  Kepler.Text.LP.GeoCore.LpYapexGuardBounds — `yapex_sup_flat` 的 fan 几何
  guard 供给（lane `hlp-modelsatx-yapex-guard-w1`，2026-12-10；pure addition）。

  ## 归约内容（S3 `mSatRX_yapex_of_plain` 的上一环）

  `LpModelSatXYapexSupply` 已把 `yapex_sup_flat` 行降到「一条纯不等式」；
  本件把那条不等式的前件（HOL `yapex_sup_flat_fan` 的 14 条 guard +
  4 条数据库条目）按处置分成两堆：

  **TRUE（无条件，来自已落 TameLp/Part02 + std 层）**：
  * `y6_fan d ≤ 2h0`、`y5_fan d ≤ 2h0`、`y4_fan d ≤ 3`（HOL `in_std` /
    `y4_hi_std`，`LpYapexGuardBounds.y6Fan_le_2h0` 等）；
  * `2 ≤ y5_fan d`、`2 ≤ y6_fan d`（HOL `y5_lo`/`y6_lo`，Packing）；
  * d2 侧同四条（`yapexD2_mem`：`d2 = f⁻¹ (e (f d)) ∈ dart1`，
    经 `yk_fd_in` + `dart1OfFan_swap` + `yk_ifd_in`）；
  * `ye_fan (FST d, FST d2) ≤ 4h0`（三角不等式 + `norm_v`，
    同 `y4pFan_le_4h0` 的路线）。

  **显式前提（`YapexGuardCore`，3 条；每条都带闭包计划）**：
  * `sqrt8 ≤ y4_fan d` —— LP apex 分裂假设（HOL `yapex_sup_flat_fan` 的
    section guard；闭包 = `darts_k 3` + apex 极值分裂，见 REPORT §3）；
  * `y4_fan d ≤ ye_fan (FST d, FST d2)` —— 同上（HOL guard 逐字）；
  * `0 ≤ delta_y (…六值…)` —— `Collect_geom.DELTA_POS_4POINTS`；
    Lean 无条件件 `DELTA_Y_POS_4POINTS_B`（LocalAuto38Bridge:521）已落，
    闭包 = 六值与四点距离的槽位对齐（(1 4)(3 6) 对称 + `ys_eq_alt`/
    `wk_fan3` 重写链，见 REPORT §3）。

  **显式前提（`YapexBankEntries`，4 条数据库银行条目）**：
  `6170936724`、`8673686234 a/b/c`（HOL `Sections.add_section_hyp`）。

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpModelSatXYapexSupply

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.ModelX.YapexIvt

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Graphs
open Kepler.Assembly (LpIneqs lpIneqProp idsLpIneqs)
open Kepler.Text.LP.G5
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.OrbitSums Kepler.Text.LP.GeoCore.StdNonlin
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2
open Kepler.Text.LP.GeoCore.CondTemplate Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelX
open Kepler.Text.LP.GeoCore.ModelX.Debt
open Kepler.Text.LP.GeoCore.ModelX.GapDict

/-! ## §1 `d2` membership in `dart1OfFan` -/

/-- `dart1OfFan` 对换分量封闭（`{a,b} = {b,a}`）。 -/
theorem dart1OfFan_swap {V : Set V3} {E : Set (Set V3)} {a b : V3}
    (h : (a, b) ∈ dart1OfFan V E) : (b, a) ∈ dart1OfFan V E := by
  show {b, a} ∈ E
  rw [Set.pair_comm]
  exact h

/-- `d2 = f⁻¹ (e (f d)) ∈ dart1`（HOL `INVERSE_F_IN_DART1_OF_FAN` 两次 +
`e_fan_pair` 的交换封闭）。 -/
theorem yapexD2_mem (ctx : LpGeoCtx) {i : Nat}
    (hd : ctx.g (dk ctx.gdata 3 i) ∈ dart1OfFan ctx.V ctx.E) :
    yapexD2 ctx i ∈ dart1OfFan ctx.V ctx.E := by
  unfold yapexD2
  have hfd : fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
      ∈ dart1OfFan ctx.V ctx.E := yk_fd_in ctx.hfan hd
  have he : eFanPairExt ctx.V ctx.E
        (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
      = ((fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))).2,
          (fFanPairExt 0 ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))).1) := by
    unfold eFanPairExt eFanPair
    rw [if_pos hfd]
  rw [he]
  exact yk_ifd_in ctx.hfan (dart1OfFan_swap hfd)

/-! ## §2 `y`-bounds at a dart (HOL `in_std` / `y4_hi_std` / `y5_lo` / `y6_lo`) -/

/-- HOL `y6_hi_std2`（`in_std` 直接）：`y6_fan d = dist d ≤ 2h0`。 -/
theorem y6Fan_le_2h0 {V : Set V3} {E : Set (Set V3)} (hE : E = ESTD V)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : y6Fan d ≤ 2 * h0 :=
  (yk_in_std hE hd).1

/-- HOL `y5_hi_std2`：`y5_fan d = dist (f⁻¹ d) ≤ 2h0`。 -/
theorem y5Fan_le_2h0 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y5Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).1

/-- HOL `y4_hi_std2`：`y4_fan d = dist (f d) ≤ 2h0`。 -/
theorem y4Fan_le_2h0 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y4Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

/-- HOL `y4_hi_std`：`y4_fan d ≤ 3`。 -/
theorem y4Fan_le_3 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y4Fan V E d ≤ 3 :=
  y4_hi_std hfan hE hd

/-- HOL `y5_lo`：`2 ≤ y5_fan d`（`Packing`）。 -/
theorem y5Fan_ge_2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hpack : Packing V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (2 : ℝ) ≤ y5Fan V E d :=
  y5_lo hfan hpack hd

/-- HOL `y6_lo`：`2 ≤ y6_fan d`（`Packing`）。 -/
theorem y6Fan_ge_2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hpack : Packing V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (2 : ℝ) ≤ y6Fan d :=
  y6_lo hfan hpack hd

/-! ## §3 `ye_fan (FST d, FST d2) ≤ 4h0` (Triangle Inequality) -/

/-- `ye_fan (FST d, FST d2) = dist d.1 d2.1 ≤ 4h0`（两个端点都在
`ballAnnulus` 内；同 `y4pFan_le_4h0` 的路线）。 -/
theorem yapexYe_le_4h0 (ctx : LpGeoCtx) {i : Nat}
    (hd : ctx.g (dk ctx.gdata 3 i) ∈ dart1OfFan ctx.V ctx.E) :
    lpyeFan ((ctx.g (dk ctx.gdata 3 i)).1, (yapexD2 ctx i).1) ≤ 4 * h0 := by
  have hsub : ctx.V ⊆ ballAnnulus := ctx.hlpfan.2.2.2.1
  have h1 : ‖(ctx.g (dk ctx.gdata 3 i)).1‖ ≤ 2 * h0 :=
    (yk_norm_v hsub (yk_in_dart_inV ctx.hfan hd).1).2
  have h2m : yapexD2 ctx i ∈ dart1OfFan ctx.V ctx.E := yapexD2_mem ctx hd
  have h2 : ‖(yapexD2 ctx i).1‖ ≤ 2 * h0 :=
    (yk_norm_v hsub (yk_in_dart_inV ctx.hfan h2m).1).2
  show dist (ctx.g (dk ctx.gdata 3 i)).1 (yapexD2 ctx i).1 ≤ 4 * h0
  calc dist (ctx.g (dk ctx.gdata 3 i)).1 (yapexD2 ctx i).1
      ≤ ‖(ctx.g (dk ctx.gdata 3 i)).1‖ + ‖(yapexD2 ctx i).1‖ :=
        dist_le_norm_add_norm _ _
    _ ≤ 2 * h0 + 2 * h0 := add_le_add h1 h2
    _ = 4 * h0 := by ring

/-! ## §4 Database Bank Entries (Four Entries, Explicit Premises) -/

/-- HOL `LEMMA_8673686234` 前件的四条数据库条目（`6170936724`、
`8673686234 a/b/c`），与 `LEMMA_8673686234_p11` 的 `h1`–`h4` 逐字同型。 -/
def YapexBankEntries : Prop :=
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
    [(3, y1, 3), (2, y2, 2.52), (2, y3, 2.52), (Real.sqrt 8, y4, 4 * h0),
      (2, y5, 2.52), (2, y6, 2.52)]
    (yOfX deltaX1f_p11 y1 y2 y3 y4 y5 y6 < 0)) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
    [(Real.sqrt 8, y1, 3), (2, y2, 2.07), (2, y3, 2.07), (Real.sqrt 8, y4, 4 * h0),
      (2, y5, 2.07), (2, y6, 2.07)]
    (y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6
      > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8))) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
    [(Real.sqrt 8, y1, 3), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
      (3, y4, 3), (2, y5, 2 * h0), (2, y6, 2 * h0)]
    (y2 + y3 + y5 + y6 - 7.99 > 2.75 * (y1 - Real.sqrt 8) ∨
      deltaY y1 y2 y3 y4 y5 y6 < 0)) ∧
  (∀ y1 y2 y3 y4 y5 y6 : ℝ, ineq_p11
    [(Real.sqrt 8, y1, 3), (2.07, y2, 2 * h0), (2, y3, 2 * h0),
      (Real.sqrt 8, y4, 3), (2, y5, 2 * h0), (2, y6, 2 * h0)]
    (y2 + y3 + y5 + y6 - 7.99 > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
      y2 + y3 + y5 + y6 - 7.99 - 0.00385 * deltaY y1 y2 y3 y4 y5 y6
        > 2.75 * ((y1 + y4) / 2 - Real.sqrt 8) ∨
      deltaY y1 y2 y3 y4 y5 y6 < 0))

/-! ## §5 Three Explicit Geometric Premises and `YapexFanCore` Supply -/

/-- `yapex_sup_flat_fan` 剩下的三条几何前提（每条都带闭包计划，见 REPORT §3）：

1. `sqrt8 ≤ y4_fan d`（LP apex 分裂的间隙假设）；
2. `y4_fan d ≤ ye_fan (FST d, FST d2)`（HOL guard 逐字）；
3. `0 ≤ delta_y`（`DELTA_Y_POS_4POINTS`；Lean 无条件件
   `DELTA_Y_POS_4POINTS_B` 已落，只差槽位对齐）。 -/
def YapexGuardCore (ctx : LpGeoCtx) (i : Nat) : Prop :=
  sqrt8 ≤ y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ∧
  y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) ≤
    lpyeFan ((ctx.g (dk ctx.gdata 3 i)).1, (yapexD2 ctx i).1) ∧
  (0 : ℝ) ≤ deltaY (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
    (y5Fan ctx.V ctx.E (yapexD2 ctx i))
    (y6Fan (ctx.g (dk ctx.gdata 3 i)))
    (lpyeFan ((ctx.g (dk ctx.gdata 3 i)).1, (yapexD2 ctx i).1))
    (y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
    (y6Fan (yapexD2 ctx i))

/-- **`YapexFanCore` 供给**：4 条银行条目 + 3 条几何前提 ⇒ `YapexFanCore`
（12 条盒子界中 9 条由 §2/§3 无条件供给，`√8 ≤ ye` 由 1+2 传递）。 -/
theorem YapexFanCore_of_guard (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hb : YapexBankEntries) (hg : YapexGuardCore ctx i) :
    YapexFanCore ctx i := by
  obtain ⟨hs8, h14, hdy⟩ := hg
  have hd1 : ctx.g (dk ctx.gdata 3 i) ∈ dart1OfFan ctx.V ctx.E :=
    ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have h2m : yapexD2 ctx i ∈ dart1OfFan ctx.V ctx.E := yapexD2_mem ctx hd1
  have hpack : Packing ctx.V := ctx.hlpfan.2.2.2.2
  have hplain := yapex_8673686234_plain_p11 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (y1 := y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
    (y2 := y5Fan ctx.V ctx.E (yapexD2 ctx i))
    (y3 := y6Fan (ctx.g (dk ctx.gdata 3 i)))
    (y4 := lpyeFan ((ctx.g (dk ctx.gdata 3 i)).1, (yapexD2 ctx i).1))
    (y5 := y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)))
    (y6 := y6Fan (yapexD2 ctx i))
    hs8 (y4Fan_le_3 ctx.hfan hE hd1)
    (y5Fan_ge_2 ctx.hfan hpack h2m) (y5Fan_le_2h0 ctx.hfan hE h2m)
    (y6Fan_ge_2 ctx.hfan hpack hd1) (y6Fan_le_2h0 hE hd1)
    (le_trans hs8 h14) (yapexYe_le_4h0 ctx hd1)
    (y5Fan_ge_2 ctx.hfan hpack hd1) (y5Fan_le_2h0 ctx.hfan hE hd1)
    (y6Fan_ge_2 ctx.hfan hpack h2m) (y6Fan_le_2h0 hE h2m)
    hdy h14
  unfold YapexFanCore
  change (2.75 : ℝ) *
      (y4Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i)) - Real.sqrt 8) ≤
    y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 3 i))
    + y6Fan (ctx.g (dk ctx.gdata 3 i))
    + y5Fan ctx.V ctx.E (yapexD2 ctx i)
    + y6Fan (yapexD2 ctx i) - 7.99
  linarith

/-- **行探针**：`yapex_sup_flat` 行由 4 条银行条目 + 3 条几何前提供给。 -/
theorem mSatRX_yapex_of_guard (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V) {i : Nat}
    (hi : i ∈ famIndicesX ctx.gdata .yapex_sup_flat)
    (hb : YapexBankEntries) (hg : YapexGuardCore ctx i) :
    mSatRX ctx.P (modelOfReal ctx.gdata .yapex_sup_flat i) :=
  mSatRX_yapex_of_fanCore ctx hi (YapexFanCore_of_guard ctx hE hi hb hg)

end Kepler.Text.LP.GeoCore.ModelX.YapexIvt

