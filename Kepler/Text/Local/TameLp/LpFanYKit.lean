module

public import Kepler.Text.Local.TameLp.ListHypermap

@[expose] public section

/-!
# `y_fan` Kit, `sol0` Bounds, and Restricted Face-Orbit Agreement

`y_fan` geometric coordinate kit and face-orbit localization ported from
Flyspeck `MQMSMAB-compiled.hl`, `lp_ineqs_defs.hl`, `lp_ineqs_proofs-compiled.hl`,
`CFYXFTY.hl`, and `LVDUCXU.hl`:
* Certified `sol0` lower bound and `4π - 20·sol0 < tgt`.
* `y_fan` definitions, explicit inverse face map, `ys_eq`, `y4'_eq_y4`, and
  `AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`.
* Face-reversal orbit bookkeeping (`yk2_*`) and `LOCALIZE_PRESERVE_FACE`
  agreement (`yk7_*`) between full-fan and restricted-fan face orbits.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

/-! ## 1. `MQMSMAB` Constant Seeds and `y_fan` Kit (`MQMSMAB-compiled.hl` & `lp_ineqs_defs.hl`) -/

/-! ### 1a. Certified `sol0` Lower Bound and `4π - 20·sol0 < tgt` -/

/-- 半角数值种子：`0.816497 ≤ cos 0.6154772`（六阶 Taylor 下界 + 有理收口；
0.6154772 = 1.2309544 的半角）。 -/
private theorem cos_6154772_ge : (816497 / 10 ^ 6 : ℝ) ≤ Real.cos (6154772 / 10 ^ 7) := by
  have hlo := taylor_cos_lo (6154772 / 10 ^ 7) (by norm_num) (by norm_num)
  have h2 : (816497 / 10 ^ 6 : ℝ) ≤ 1 - (6154772 / 10 ^ 7 : ℝ) * (6154772 / 10 ^ 7) / 2
      + (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7)
        * (6154772 / 10 ^ 7) / 24
      - (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7)
        * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) * (6154772 / 10 ^ 7) / 720 := by
    norm_num
  exact le_trans h2 hlo

/-- 数值：`1/3 ≤ cos 1.2309544`（半角倍角恒等式 + 上条；倍角界
2·(816497/10⁶)² − 1 = 0.66666812… ≥ 1/3 余量充足）。 -/
private theorem cos_12309544_ge_third : (1 / 3 : ℝ) ≤ Real.cos (12309544 / 10 ^ 7) := by
  have hhalf := cos_6154772_ge
  have hsq : (816497 / 10 ^ 6 : ℝ) ^ 2 ≤ Real.cos (6154772 / 10 ^ 7) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hhalf 2
  have h2t : (2 : ℝ) * (6154772 / 10 ^ 7) = 12309544 / 10 ^ 7 := by norm_num
  rw [← h2t, Real.cos_two_mul (6154772 / 10 ^ 7)]
  have hr : (1 / 3 + 1 : ℝ) ≤ 2 * (816497 / 10 ^ 6 : ℝ) ^ 2 := by norm_num
  linarith [hsq, hr]

/-- 数值：`arccos(1/3) ≥ 1.2309544`（cos antitone；1.2309544 < π 经
`Real.pi_gt_d4`）。 -/
private theorem arccos_one_third_ge_12309544 :
    (12309544 / 10 ^ 7 : ℝ) ≤ Real.arccos (1 / 3) := by
  have hc := cos_12309544_ge_third
  have hmem : 12309544 / 10 ^ 7 ≤ Real.pi := by linarith [Real.pi_gt_d4]
  rw [← Real.arccos_cos (by norm_num) hmem]
  exact Real.arccos_le_arccos hc

/-- Flyspeck 常数算术（`Flyspeck_constants.bounds` 弱化消费版）：`0.55127 < sol0`。
（HOL 原件用 `0.551285 < sol0`；0.55127 已足收口 4π−20sol0 < tgt，
诚实例化注记：下游如需 0.551285 需六阶以上 Taylor。） -/
private theorem sol0_gt_55127 : (0.55127 : ℝ) < sol0 := by
  have hA := arccos_one_third_ge_12309544
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hdef : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  linarith

/-- Flyspeck 常数算术（MQMSMAB 步 18 `Flyspeck_constants.bounds` + arith_tac 的
Lean 落地）：`4π − 20·sol0 < tgt`。 -/
theorem four_pi_sub_20_sol0_lt_tgt : 4 * Real.pi - 20 * sol0 < tgt := by
  have h1 := sol0_gt_55127
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have h3 : tgt = 1.541 := rfl
  linarith

-- Legacy `setSum_setOfTrianglesMeetingNode_eq`, `MQMSMAB_adm2`, `MQMSMAB_adm3`
-- retired by Wave 3B `B7` (`Kepler.Text.Tame.Tight.{StarAtoms,StarAgg,VertexStarLP}`).


/-! ## 2. `y_fan` Definition Layer (`lp_ineqs_proofs` Fan/Dart/StdDart/Nonlinear-Y) -/

/-! ### 2a. `y_fan` Definitions (`lp_ineqs_defs.hl`:16–23, 34) -/

/-- HOL `y1_fan`（lp_ineqs_defs.hl:16）：dart 第一分量范数。 -/
noncomputable def y1Fan (d : V3 × V3) : ℝ := ‖d.1‖

/-- HOL `y2_fan`（lp_ineqs_defs.hl:17）：dart 第二分量范数。 -/
noncomputable def y2Fan (d : V3 × V3) : ℝ := ‖d.2‖

/-- HOL `y3_fan`（lp_ineqs_defs.hl:18）：`inverse f` 第一分量范数
（apex 0 烤定，同 lp_ineqs 无参形）。 -/
noncomputable def y3Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  ‖(Function.invFun (fFanPairExt 0 V E) d).1‖

/-- HOL `y4_fan`（lp_ineqs_defs.hl:19）：`f d` 的二元组距离。 -/
noncomputable def y4Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2

/-- HOL `y5_fan`（lp_ineqs_defs.hl:20）：`inverse f d` 的二元组距离。 -/
noncomputable def y5Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (Function.invFun (fFanPairExt 0 V E) d).1
    (Function.invFun (fFanPairExt 0 V E) d).2

/-- HOL `y6_fan`（lp_ineqs_defs.hl:21）：dart 二元组距离。 -/
noncomputable def y6Fan (d : V3 × V3) : ℝ := dist d.1 d.2

/-- HOL `y4'_fan`（lp_ineqs_defs.hl:34）：`dist (SND x, FST (inverse f x))`。 -/
noncomputable def y4pFan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist d.2 (Function.invFun (fFanPairExt 0 V E) d).1

/-- HOL `y8_fan`（lp_ineqs_defs.hl:22）：`y5_fan (inverse f x)`。 -/
noncomputable def y8Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  y5Fan V E (Function.invFun (fFanPairExt 0 V E) d)

/-- HOL `y9_fan`（lp_ineqs_defs.hl:23）：`dist (f d)`（与 y4_fan 逐字同式，
HOL 保留双名，此处忠实镜像）。 -/
noncomputable def y9Fan (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  dist (fFanPairExt 0 V E d).1 (fFanPairExt 0 V E d).2

/-! ### 2b. Explicit Inverse Face Map (`INVERSE_F_FAN_PAIR_EXT_EXPLICIT`) -/

/-- HOL `INVERSE_F_FAN_PAIR_EXT_EXPLICIT`（hypermap_and_fan.hl:519）的逐点形：
`f_fan_pair_ext` 的函数逆在 dart1 上 = `(σ_v w, v)`，在 dart1 外 = 恒等
（HOL 全函数等式 `inverse (f_fan_pair_ext (V,E)) =
res ((v,w). σ_(vec 0) v w, v) (dart1_of_fan (V,E))` 的 funext 拆开形；
Lean `Function.invFun` 即 HOL `inverse`）。 -/
theorem yk_invFunFFanPairExt_apply (hfan : FAN 0 V E) (d : V3 × V3) :
    Function.invFun (fFanPairExt 0 V E) d =
      if d ∈ dart1OfFan V E then (sigmaFan 0 V E d.1 d.2, d.1) else d := by
  have hfg : ∀ e : V3 × V3, fFanPairExt 0 V E
        (if e ∈ dart1OfFan V E then (sigmaFan 0 V E e.1 e.2, e.1) else e) = e := by
    intro e
    by_cases he : e ∈ dart1OfFan V E
    · rw [if_pos he]
      -- (σ e.1 e.2, e.1) ∈ dart1，且 f 作用其上回到 e
      have hmemV := FAN_in_setOfEdge 0 V E e.1 e.2 hfan he
      have hsoe : e.2 ∈ setOfEdge e.1 V E := hmemV.2.2.1
      have hs : sigmaFan 0 V E e.1 e.2 ∈ setOfEdge e.1 V E :=
        sigma_fan_in_setOfEdge hfan hsoe
      have hge1 : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E := by
        have h := (properties_of_setOfEdge_fan 0 V E e.1
          (sigmaFan 0 V E e.1 e.2) hfan).mpr hs
        rwa [Set.pair_comm] at h
      have hfe : fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1)
          = fFanPair 0 V E (sigmaFan 0 V E e.1 e.2, e.1) := by
        simp only [fFanPairExt]
        exact if_pos hge1
      have hinv : inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2) = e.2 := by
        have hcomp := (inverse_sigma_fan_comp hfan hsoe).1
        have hext : extensionSigmaFan 0 V E e.1 e.2 = sigmaFan 0 V E e.1 e.2 := by
          simp only [extensionSigmaFan, if_neg (not_not.mpr hsoe)]
        rw [← hext]
        exact congrFun hcomp e.2
      show fFanPairExt 0 V E (sigmaFan 0 V E e.1 e.2, e.1) = e
      rw [hfe]
      show (e.1, inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2)) = e
      rw [hinv]
    · rw [if_neg he]
      have hfe : fFanPairExt 0 V E e = e := by
        simp only [fFanPairExt, if_neg he]
      rw [hfe]
  have hgf : ∀ e : V3 × V3,
      (if fFanPairExt 0 V E e ∈ dart1OfFan V E
        then (sigmaFan 0 V E (fFanPairExt 0 V E e).1 (fFanPairExt 0 V E e).2,
          (fFanPairExt 0 V E e).1)
        else fFanPairExt 0 V E e) = e := by
    intro e
    by_cases he : e ∈ dart1OfFan V E
    · have hfe : fFanPairExt 0 V E e = (e.2, inverseSigmaFan 0 V E e.2 e.1) := by
        simp only [fFanPairExt, if_pos he]
        rfl
      have hfp : fFanPair 0 V E e = (e.2, inverseSigmaFan 0 V E e.2 e.1) := rfl
      have hf1 : (e.2, inverseSigmaFan 0 V E e.2 e.1) ∈ dart1OfFan V E := by
        rw [← hfp]
        exact fFanPair_mem_dart1 hfan he
      have hσ : sigmaFan 0 V E e.2 (inverseSigmaFan 0 V E e.2 e.1) = e.1 :=
        (inverseSigmaFan_eq hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he).2.2.2
          rfl).2
      rw [hfe, if_pos hf1]
      show (sigmaFan 0 V E e.2 (inverseSigmaFan 0 V E e.2 e.1), e.2) = e
      rw [hσ]
    · have hfe : fFanPairExt 0 V E e = e := by
        simp only [fFanPairExt, if_neg he]
      rw [hfe, if_neg he]
  have hfq : fFanPairExt 0 V E (Function.invFun (fFanPairExt 0 V E) d) = d :=
    Function.invFun_eq
      ⟨if d ∈ dart1OfFan V E then (sigmaFan 0 V E d.1 d.2, d.1) else d, hfg d⟩
  have hinj : Function.Injective (fFanPairExt 0 V E) :=
    Function.LeftInverse.injective
      (g := fun e =>
        if e ∈ dart1OfFan V E then (sigmaFan 0 V E e.1 e.2, e.1) else e)
      hgf
  apply hinj
  rw [hfq]
  exact (hfg d).symm

/-- HOL `fd_in`（lp_ineqs_proofs:1511，dart1 折算形）：dart1 在
`f_fan_pair_ext` 下封闭（Fan.lean `fFanPair_mem_dart1` 的 ext 版）。 -/
theorem yk_fd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPairExt 0 V E d ∈ dart1OfFan V E := by
  rw [show fFanPairExt 0 V E d = fFanPair 0 V E d from by
    simp only [fFanPairExt, if_pos hd]]
  exact fFanPair_mem_dart1 hfan hd

/-- HOL `ifd_in`（lp_ineqs_proofs:1518，dart1 折算形）：dart1 在函数逆下封闭
（逆在 dart1 上 = `(σ_v w, v)`，仍为 dart1）。 -/
theorem yk_ifd_in (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    Function.invFun (fFanPairExt 0 V E) d ∈ dart1OfFan V E := by
  rw [yk_invFunFFanPairExt_apply hfan d, if_pos hd]
  have hmemV := FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd
  have hs : sigmaFan 0 V E d.1 d.2 ∈ setOfEdge d.1 V E :=
    sigma_fan_in_setOfEdge hfan hmemV.2.2.1
  have h := (properties_of_setOfEdge_fan 0 V E d.1
    (sigmaFan 0 V E d.1 d.2) hfan).mpr hs
  rwa [Set.pair_comm] at h

/-- dart 的两个分量都在 V 中（HOL `in_dart_inV`/`PAIR_IN_DART_OF_FAN`，
dart1 折算形；fst 侧同 §2c `dartOfFan_fst_mem`）。 -/
theorem yk_in_dart_inV (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).1,
    (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.1⟩

/-! ### 2c. Supporting Norm, Dart, and Packing Estimates -/

/-- HOL `norm_v`（lp_ineqs_proofs:1204）：V 中向量范数 ∈ [2, 2h0]。 -/
theorem yk_norm_v (hsub : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V) :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  have hmem : v ∈ ballAnnulus := hsub hv
  have hlow := two_le_norm_of_mem_ballAnnulus hmem
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball] at hmem
  have h2 : dist v 0 = ‖v‖ := by rw [dist_eq_norm, sub_zero]
  refine ⟨hlow, ?_⟩
  rw [← h2]
  exact hmem.1

/-- HOL `dart1_eq`（lp_ineqs_proofs:1178 的 FullySurrounded 形，经
add_triangle-compiled.hl:207 `fully_surrounded_dart_of_fan_eq`）：
FullySurrounded 下无孤立点。 -/
theorem yk_dart1_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    dartOfFan V E = dart1OfFan V E := by
  refine dartOfFan_eq_dart1_of_surrounded hfan (fun v hv => ?_)
  have h := SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv
    (fun d hd _ => hfs d hd)
  omega

/-- HOL `pack_dist`（lp_ineqs_proofs:1219，dart1 折算形）：dart1 对的二元组
距离 ≥ 2（packing 下界，经 `edge_ne_of_fan` + `Packing.dist_ge_two`）。 -/
theorem yk_pack_dist (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : 2 ≤ dist d.1 d.2 := by
  have hmem := FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd
  exact Packing.dist_ge_two hpack hmem.1 hmem.2.1 (edge_ne_of_fan hfan hd)

/-- HOL `in_std`（lp_ineqs_proofs:1539，dart1 折算形）：E = ESTD V 时 dart
二元组距离 ≤ 2h0（= 2.52）且 ≤ 3（`IN_ESTD` 的 dist ≤ 2h0 + 算术）。 -/
theorem yk_in_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    dist d.1 d.2 ≤ 2 * h0 ∧ dist d.1 d.2 ≤ 3 := by
  rw [hE] at hd
  obtain ⟨v, w, he, -, -, -, hle⟩ := hd
  have h23 : (2 : ℝ) * h0 ≤ 3 := by norm_num [h0]
  rcases Set.pair_eq_pair_iff.mp he with h | h
  · rw [h.1, h.2]
    exact ⟨hle, le_trans hle h23⟩
  · rw [h.1, h.2, dist_comm]
    exact ⟨hle, le_trans hle h23⟩

/-! ### 2d. `y1..y6` Bounds (`Dart`, `DartMore`, and `StdDart`/`Inner` Sections) -/

/-- HOL `y1_lo`（lp_ineqs_proofs:1421）。 -/
theorem y1_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y1Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).1

/-- HOL `y1_hi`（lp_ineqs_proofs:1435）。 -/
theorem y1_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y1Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).1).2

/-- HOL `y2_lo`（lp_ineqs_proofs:1428）。 -/
theorem y2_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y2Fan d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).1

/-- HOL `y2_hi`（lp_ineqs_proofs:1442）。 -/
theorem y2_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y2Fan d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan hd).2).2

/-- HOL `y6_lo`（lp_ineqs_proofs:1449）。 -/
theorem y6_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y6Fan d :=
  yk_pack_dist hfan hpack hd

/-- HOL `y3_lo`（lp_ineqs_proofs:1715）：经 `ifd_in` + `in_dart_inV` +
`norm_v`。 -/
theorem y3_lo (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y3Fan V E d :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).1

/-- HOL `y3_hi`（lp_ineqs_proofs:1722）。 -/
theorem y3_hi (hfan : FAN 0 V E) (hsub : V ⊆ ballAnnulus) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y3Fan V E d ≤ 2 * h0 :=
  (yk_norm_v hsub (yk_in_dart_inV hfan (yk_ifd_in hfan hd)).1).2

/-- HOL `y4_lo`（lp_ineqs_proofs:1729）：经 `fd_in` + `pack_dist`。 -/
theorem y4_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y4Fan V E d :=
  yk_pack_dist hfan hpack (yk_fd_in hfan hd)

/-- HOL `y5_lo`（lp_ineqs_proofs:1736）：经 `ifd_in` + `pack_dist`。 -/
theorem y5_lo (hfan : FAN 0 V E) (hpack : Packing V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : (2 : ℝ) ≤ y5Fan V E d :=
  yk_pack_dist hfan hpack (yk_ifd_in hfan hd)

/-- HOL `y4_hi_std`（lp_ineqs_proofs:1556）：E = ESTD V 时 y4 ≤ 3。 -/
theorem y4_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_fd_in hfan hd)).2

/-- HOL `y5_hi_std`（lp_ineqs_proofs:1563）。 -/
theorem y5_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 3 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).2

/-- HOL `y6_hi_std`（lp_ineqs_proofs:1570）。 -/
theorem y6_hi_std (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 3 :=
  (yk_in_std hE hd).2

/-- HOL `y8_hi_std`（lp_ineqs_proofs:1578）：y8 = y5∘inv f ≤ 2h0
（`ifd_in` 两次 + `in_std`）。 -/
theorem y8_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y8Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan (yk_ifd_in hfan hd))).1

/-- HOL `y9_hi_std`（lp_ineqs_proofs:1586）：经 `fd_in` + `in_std`。 -/
theorem y9_hi_std (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y9Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

/-- HOL `y4_hi_std2`（lp_ineqs_proofs:1598）。 -/
theorem y4_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y4Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_fd_in hfan hd)).1

/-- HOL `y5_hi_std2`（lp_ineqs_proofs:1605）。 -/
theorem y5_hi_std2 (hfan : FAN 0 V E) (hE : E = ESTD V) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : y5Fan V E d ≤ 2 * h0 :=
  (yk_in_std hE (yk_ifd_in hfan hd)).1

/-- HOL `y6_hi_std2`（lp_ineqs_proofs:1612）。 -/
theorem y6_hi_std2 (hE : E = ESTD V) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y6Fan d ≤ 2 * h0 :=
  (yk_in_std hE hd).1

/-! ### 2e. `ys_eq` (`Nonlinear-Y` Section, `lp_ineqs_proofs`:2184–2259) -/

/-- HOL `ys_eq`（lp_ineqs_proofs:2187，dart1 折算形）：y1..y6 在 dart
`(v, w)` 上全部显式化——核心 = `yk_invFunFFanPairExt_apply`。 -/
theorem ys_eq (hfan : FAN 0 V E) {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    y1Fan (v, w) = ‖v‖ ∧ y2Fan (v, w) = ‖w‖ ∧
      y3Fan V E (v, w) = ‖sigmaFan 0 V E v w‖ ∧
      y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) ∧
      y5Fan V E (v, w) = dist v (sigmaFan 0 V E v w) ∧
      y6Fan (v, w) = dist v w := by
  have hinv : Function.invFun (fFanPairExt 0 V E) (v, w)
      = (sigmaFan 0 V E v w, v) := by
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hvw]
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩
  · show ‖(Function.invFun (fFanPairExt 0 V E) (v, w)).1‖
      = ‖sigmaFan 0 V E v w‖
    rw [hinv]
  · show dist (v, w).2 (Function.invFun (fFanPairExt 0 V E) (v, w)).1
      = dist w (sigmaFan 0 V E v w)
    rw [hinv]
  · show dist (Function.invFun (fFanPairExt 0 V E) (v, w)).1
      (Function.invFun (fFanPairExt 0 V E) (v, w)).2
      = dist v (sigmaFan 0 V E v w)
    rw [hinv, dist_comm]

/-- HOL `ys_eq_alt`（lp_ineqs_proofs:2241，投影形）。 -/
theorem ys_eq_alt (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    y1Fan d = ‖d.1‖ ∧ y2Fan d = ‖d.2‖ ∧
      y3Fan V E d = ‖sigmaFan 0 V E d.1 d.2‖ ∧
      y4pFan V E d = dist d.2 (sigmaFan 0 V E d.1 d.2) ∧
      y5Fan V E d = dist d.1 (sigmaFan 0 V E d.1 d.2) ∧
      y6Fan d = dist d.1 d.2 := by
  obtain ⟨v, w⟩ := d
  exact ys_eq hfan hd

/-! ### 2f. `y4'_eq_y4` (`Dart3` Section, `lp_ineqs_proofs`:1478–1509) -/

/-- HOL `y4'_eq_y4`（lp_ineqs_proofs:1497，Dart3 节）：`y4'_fan = y4_fan` 在
`d ∈ darts_k 3` 上（`f_fan_pair3` 路线）。 -/
theorem y4p_eq_y4 (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dartsK 3 (hypermapOfFanTl V E hfan)) :
    y4pFan V E d = y4Fan V E d := by
  obtain ⟨hdarts, hcard3⟩ := hd
  obtain ⟨v, w⟩ := d
  have hd1 : (v, w) ∈ dart1OfFan V E := dartsTl_mem hdarts
  obtain ⟨-, hfeq, -, -, -, -, -, -⟩ := wk_fan3 hfan hd1 hcard3
  have hp : y4pFan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    simp only [y4pFan]
    rw [yk_invFunFFanPairExt_apply hfan (v, w), if_pos hd1]
  have hq : y4Fan V E (v, w) = dist w (sigmaFan 0 V E v w) := by
    have h7 : y4Fan V E (v, w)
        = dist (fFanPair 0 V E (v, w)).1 (fFanPair 0 V E (v, w)).2 := by
      simp only [y4Fan, fFanPairExt, if_pos hd1]
    rw [h7, ← faceMapTl_apply (V := V) (E := E) (hfan := hfan) hd1, hfeq]
  rw [hp, hq]

/-! ### 2g. `AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN` (`CFYXFTY.hl`:982–1022) -/

/-- 密度胶水（W4·W1 私件）：开扇 `affGt {x} {u, w}` 含于三点开锥
`affGt {x} {v, u, w}` 的闭包。HOL CFYXFTY.hl:940
`CLOSURE_AFF_GT_1_3_EQ_AFF_GE_1_3`（closure(aff_gt) = aff_ge，需非共面）
的替代：本包含对任意点成立，只需 Disjoint（去重求和的显式系数形条件）。
构造：内点 p = (x+v+u+w)/4 ∈ affGt {x} {v,u,w}（v 侧系数 1/4 > 0），
逼近点 y' = (1-t)•y + t•p 的 u/w 侧锥系数 (1-t)·t + t/4 > 0（t ≤ 1）。 -/
private theorem wk_affGt12_subset_closure_affGt13 {x u v w : V3}
    (hdis12 : Disjoint ({x} : Set V3) ({u, w} : Set V3))
    (hdis13 : Disjoint ({x} : Set V3) ({v, u, w} : Set V3)) :
    affGt ({x} : Set V3) ({u, w} : Set V3) ⊆
      closure (affGt ({x} : Set V3) ({v, u, w} : Set V3)) := by
  intro z hz
  rw [aff_gt_1_2 hdis12] at hz
  obtain ⟨t1, t2, t3, ht2, ht3, hsum, hzeq⟩ := hz
  rw [AFF_GT_1_3 x v u w hdis13, Metric.mem_closure_iff]
  intro ε hε
  set p : V3 := (1 / 4 : ℝ) • x + (1 / 4 : ℝ) • v + (1 / 4 : ℝ) • u + (1 / 4 : ℝ) • w
    with hpdef
  have hpmem : p ∈ affGt ({x} : Set V3) ({v, u, w} : Set V3) := by
    rw [AFF_GT_1_3 x v u w hdis13, Set.mem_setOf_eq]
    exact ⟨1 / 4, 1 / 4, 1 / 4, 1 / 4, by norm_num, by norm_num, by norm_num,
      by norm_num, rfl⟩
  set t : ℝ := min (1 / 2) (ε / (2 * (‖z - p‖ + 1))) with htdef
  have hN : 0 ≤ ‖z - p‖ := norm_nonneg _
  have ht0 : 0 < t := by
    rw [htdef]
    exact lt_min (by norm_num) (div_pos hε (by linarith))
  have ht1 : t ≤ 1 := by
    rw [htdef]
    exact le_trans (min_le_left _ _) (by norm_num)
  have htmin : t ≤ ε / (2 * (‖z - p‖ + 1)) := by rw [htdef]; exact min_le_right _ _
  refine ⟨(1 - t) • z + t • p, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨(1 - t) * t1 + t / 4, t / 4, (1 - t) * t2 + t / 4, (1 - t) * t3 + t / 4,
      ?_, by positivity, ?_, ?_, ?_⟩
    · have h10 : 0 ≤ 1 - t := by linarith
      have h20 : 0 ≤ (1 - t) * t2 := mul_nonneg h10 ht2.le
      linarith
    · have h10 : 0 ≤ 1 - t := by linarith
      have h30 : 0 ≤ (1 - t) * t3 := mul_nonneg h10 ht3.le
      linarith
    · linear_combination (1 - t) * hsum
    · rw [hzeq, hpdef]
      module
  · rw [dist_eq_norm]
    have hsub : z - ((1 - t) • z + t • p) = t • (z - p) := by
      rw [hzeq, hpdef]
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    calc t * ‖z - p‖ ≤ ε / (2 * (‖z - p‖ + 1)) * ‖z - p‖ :=
          mul_le_mul_of_nonneg_right htmin hN
      _ < ε := by
          have hpos : 0 < 2 * (‖z - p‖ + 1) := by linarith
          have hlt : ε / (2 * (‖z - p‖ + 1)) * ‖z - p‖
              < ε / (2 * (‖z - p‖ + 1)) * (‖z - p‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos hε hpos)
          have heq : ε / (2 * (‖z - p‖ + 1)) * (‖z - p‖ + 1) = ε / 2 := by
            field_simp
          linarith [hlt, half_lt_self hε]

/-- HOL CFYXFTY.hl:982 `Cfyxfty.AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`：
FAN + 邻数 > 1 + fan80 + f 为 hypermap_of_fan 的面 + e ∈ f，则
`affGt {x} {e.1, e.2} ⊆ closure (dartsetLeadsIntoFan x V E f)`。
W4·W1 主件（Lane AA 2026-10-23）；证明链见 §9g 头注。
面成员取边技巧照抄
PlanarityComponent.dartset_leads_into_is_topological_component_yfan
（faceSet → darts = dart1OfFan → {e.1, e.2} ∈ E）。
Using the canonical `instDecidableEqProd` instance matching `DARTSET_LEADS_INTO_FAN`. -/
theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN
    (x : V3) (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN x V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 x V E)
    (hf : f ∈ @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) (he : e ∈ f) :
    affGt ({x} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan x V E f) := by
  have hdarts : (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E := by
    change (↑(finite_dart1_fan hfan).toFinset : Set (V3 × V3)) = dart1OfFan V E
    exact (finite_dart1_fan hfan).coe_toFinset
  have he_darts : e ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) := by
    have heU : e ∈ ⋃₀ @Hypermap.faceSet (V3 × V3)
        (fun a b => instDecidableEqProd a b) (hypermapOfFan x V E hfan) :=
      Set.mem_sUnion.mpr ⟨f, hf, he⟩
    have hsu := sUnion_setOfOrbits
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan))
    change e ∈ (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3))
    rw [hsu]
    simpa [Hypermap.faceSet] using heU
  have he_dart1 : e ∈ dart1OfFan V E := by rw [← hdarts]; exact he_darts
  have hvw : ({e.1, e.2} : Set V3) ∈ E := by simpa [dart1OfFan] using he_dart1
  have he2S : e.2 ∈ setOfEdge e.1 V E :=
    (properties_of_setOfEdge_fan x V E e.1 e.2 hfan).mp hvw
  have hσS : sigmaFan x V E e.1 e.2 ∈ setOfEdge e.1 V E :=
    sigma_fan_in_setOfEdge hfan he2S
  have huv' : ({e.1, sigmaFan x V E e.1 e.2} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan x V E e.1 (sigmaFan x V E e.1 e.2) hfan).mpr hσS
  have hpair : ({e.1, sigmaFan x V E e.1 e.2} : Set V3)
      = ({sigmaFan x V E e.1 e.2, e.1} : Set V3) := by
    ext a; simp; tauto
  have huv : ({sigmaFan x V E e.1 e.2, e.1} : Set V3) ∈ E := by rwa [hpair] at huv'
  have hnc : ¬ Collinear3 x e.1 e.2 := fan_not_collinear hfan hvw
  have hxe1 : x ≠ e.1 :=
    fun heq => hnc (collinear3_of_eq (v := x) (w := e.1) (w1 := e.2) heq.symm)
  have hxe2 : x ≠ e.2 :=
    fun heq => hnc (collinear3_pair_left (v0 := x) (v1 := e.1) heq.symm)
  have hncσ : ¬ Collinear3 x (sigmaFan x V E e.1 e.2) e.1 := fan_not_collinear hfan huv
  have hxσ : x ≠ sigmaFan x V E e.1 e.2 :=
    fun heq => hncσ (collinear3_of_eq (v := x) (w := sigmaFan x V E e.1 e.2)
      (w1 := e.1) heq.symm)
  have hdis12 : Disjoint ({x} : Set V3) ({e.1, e.2} : Set V3) := by
    rw [Set.disjoint_left]
    intro a ha hb
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with h | h
    · exact hxe1 h
    · exact hxe2 h
  have hdis13 : Disjoint ({x} : Set V3)
      ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3) := by
    rw [Set.disjoint_left]
    intro a ha hb
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with h | h | h
    · exact hxσ h
    · exact hxe1 h
    · exact hxe2 h
  calc affGt ({x} : Set V3) ({e.1, e.2} : Set V3)
      ⊆ closure (affGt ({x} : Set V3)
          ({sigmaFan x V E e.1 e.2, e.1, e.2} : Set V3)) :=
        wk_affGt12_subset_closure_affGt13 hdis12 hdis13
    _ ⊆ closure (dartLeadsInto x V E e.1 e.2) :=
        closure_mono (aff_gt_1_3_subset_dart_leads_into_fan x V E
          (sigmaFan x V E e.1 e.2) e.1 e.2 hfan huv hvw rfl hcard hfan80)
    _ = closure (dartsetLeadsIntoFan x V E f) := by
        rw [DARTSET_LEADS_INTO_FAN hfan hcard hfan80 hf e he]

/-- `hypermapOfFanTl`-indexed variant of `AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN`. -/
theorem AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl
    (V : Set V3) (E : Set (Set V3)) (f : Set (V3 × V3)) (e : V3 × V3)
    (hfan : FAN 0 V E) (hcard : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard)
    (hfan80 : fan80 0 V E)
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) (he : e ∈ f) :
    affGt ({0} : Set V3) ({e.1, e.2} : Set V3) ⊆
      closure (dartsetLeadsIntoFan 0 V E f) := by
  have hfs : (hypermapOfFanTl V E hfan).faceSet =
      @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan) := by
    unfold Hypermap.faceSet
    rw [dartsTl_eq, faceMapTl_eq]
  refine AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN 0 V E f e hfan hcard hfan80
    (hfs ▸ hf) he


/-! ## 3. Face-Orbit Bookkeeping and Restricted-Fan Agreement (`LVDUCXU.hl`) -/
/-! ### 3a. Local `hypermapOfFan` Projection Helpers -/

variable {V : Set V3} {E : Set (Set V3)} {x : V3}

/-! ### 3b. Pointwise `darts`, `nodeMap`, `faceMap`, and `edgeMap` Evaluations -/

theorem yk2_darts_coe (hfan : FAN x V E) :
    (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) = dart1OfFan V E :=
  (finite_dart1_fan hfan).coe_toFinset

theorem yk2_mem_darts_iff (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) ↔ d ∈ dart1OfFan V E := by
  constructor
  · intro hmem
    have h2 : d ∈ (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) := Finset.mem_coe.mpr hmem
    rw [yk2_darts_coe hfan] at h2
    exact h2
  · intro hmem
    have h2 : d ∈ (↑(@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) : Set (V3 × V3)) := by
      rw [yk2_darts_coe hfan]
      exact hmem
    exact Finset.mem_coe.mp h2

theorem yk2_apply_nodeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then nFanPair x V E d else d := by
  show (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan)) d = _
  unfold hypermapOfFan extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(finite_dart1_fan hfan).coe_toFinset]

theorem yk2_apply_faceMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  show (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan)) d = _
  unfold hypermapOfFan extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(finite_dart1_fan hfan).coe_toFinset]

theorem yk2_apply_edgeMap (hfan : FAN x V E) (d : V3 × V3) :
    (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan)) d =
      if d ∈ dart1OfFan V E then eFanPair V E d else d := by
  show (@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
    (hypermapOfFan x V E hfan)) d = _
  unfold hypermapOfFan extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(finite_dart1_fan hfan).coe_toFinset]

/-! ### 3c. `dart1` Swap Closure and `edgeMap` Involution -/

theorem yk2_mem_dart1_pair_comm {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (d.2, d.1) ∈ dart1OfFan V E := by
  have hE : ({d.1, d.2} : Set V3) ∈ E := hd
  have hswap : ({d.2, d.1} : Set V3) = ({d.1, d.2} : Set V3) := by
    ext a; simp; tauto
  show ({d.2, d.1} : Set V3) ∈ E
  rw [hswap]
  exact hE

theorem yk2_edgeMap_involutive (hfan : FAN x V E) :
    @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan)
      * @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan) = 1 := by
  refine Equiv.Perm.ext fun d => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hd : d ∈ dart1OfFan V E
  · have he : (d.2, d.1) ∈ dart1OfFan V E := yk2_mem_dart1_pair_comm hd
    rw [yk2_apply_edgeMap hfan d, if_pos hd,
      show (eFanPair V E d : V3 × V3) = (d.2, d.1) from rfl,
      yk2_apply_edgeMap hfan (d.2, d.1), if_pos he]
    rfl
  · rw [yk2_apply_edgeMap hfan d, if_neg hd,
      yk2_apply_edgeMap hfan d, if_neg hd]

/-! ### 3d. General Orbit-Intertwining Identity -/

/-! ### 3e. Face-Orbit Closure and `vPrime`/`ePrime` Bookkeeping -/

/-- 面轨道缩写（@-钉定实例；b = 基 dart）。 -/
noncomputable def yk2_faceOrbit (x : V3) (V : Set V3) (E : Set (Set V3)) (hfan : FAN x V E)
    (b : V3 × V3) : Set (V3 × V3) :=
  orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan)) b

theorem yk2_faceOrbit_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d ∈ yk2_faceOrbit x V E hfan b := by
  obtain ⟨n, hn⟩ := hd
  refine ⟨n + 1, ?_⟩
  rw [pow_succ', Equiv.Perm.mul_apply, hn]

theorem yk2_faceOrbit_symm_closure (hfan : FAN x V E) {b d : V3 × V3}
    (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ yk2_faceOrbit x V E hfan b := by
  have hperm : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  obtain ⟨k, hk⟩ := hd
  obtain ⟨j, hj⟩ := hperm.exists_pow_eq_inv
  have hjs : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm
      = @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) ^ j := hj
  refine ⟨j + k, ?_⟩
  rw [pow_add, Equiv.Perm.mul_apply, hk, hjs]

/-! ### 3f. Image Swap and Endpoint Membership -/

/-- 面轨道 ⊆ dart1（face_subset_darts + coe 桥）。 -/
theorem yk2_faceOrbit_subset_dart1 (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) : yk2_faceOrbit x V E hfan b ⊆ dart1OfFan V E := by
  intro d hd
  have hx' : b ∈ @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) := (yk2_mem_darts_iff hfan b).mpr hb
  have hsub := @Hypermap.face_subset_darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
    b (hypermapOfFan x V E hfan) hx'
  exact (yk2_mem_darts_iff hfan d).mp (Finset.mem_coe.mp (hsub hd))

/-! ### 3g. `FAN` Inheritance and `setOfEdge` Characterization on `(vPrime, ePrime)` -/

/-- dart 两端 ∈ V（FAN_in_setOfEdge 折算）。 -/
theorem yk2_dart_fst_snd_mem_V (hfan : FAN x V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : d.1 ∈ V ∧ d.2 ∈ V :=
  ⟨(FAN_in_setOfEdge x V E d.1 d.2 hfan hd).1,
    (FAN_in_setOfEdge x V E d.1 d.2 hfan hd).2.1⟩

/-- 面轨道 dart 的第一端 ∈ vPrime（w 侧见证 = dart 本身）。 -/
theorem yk2_face_fst_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.1 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) := by
  refine ⟨(yk2_dart_fst_snd_mem_V hfan
    (yk2_faceOrbit_subset_dart1 hfan b hb hd)).1, ⟨d.2, hd⟩⟩

/-- 面轨道 dart 的第二端 ∈ vPrime（w 侧见证 = faceMap 的像；
这就是 AA 所指"w 侧成员"簿记：内容 = faceMap 轨道闭包，非 reversal）。 -/
theorem yk2_face_snd_mem_vPrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    d.2 ∈ vPrime_p2 V (yk2_faceOrbit x V E hfan b) := by
  have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
  refine ⟨(yk2_dart_fst_snd_mem_V hfan hd1).2, ?_⟩
  refine ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan) d).2, ?_⟩
  have hfc : @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d = (d.2, inverseSigmaFan x V E d.2 d.1) := by
    rw [yk2_apply_faceMap hfan d, if_pos hd1]
    rfl
  rw [hfc]
  show (d.2, inverseSigmaFan x V E d.2 d.1) ∈ yk2_faceOrbit x V E hfan b
  exact hfc ▸ yk2_faceOrbit_closure hfan hd

/-- 面轨道 dart 的底边 ∈ ePrime。 -/
theorem yk2_face_dart_mem_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) {d : V3 × V3} (hd : d ∈ yk2_faceOrbit x V E hfan b) :
    ({d.1, d.2} : Set V3) ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b) := by
  refine ⟨d.1, d.2, rfl, ?_, hd⟩
  exact yk2_faceOrbit_subset_dart1 hfan b hb hd

/-- fan7 大集成员转移（并集形）：ePrime ∪ singletons(vPrime) ⊆ E ∪ singletons(V)。 -/
private theorem yk2_mem_E_singletons_transfer (hfan : FAN x V E) {f : Set (V3 × V3)}
    {e : Set V3} (he : e ∈ ePrime_p2 E f ∪ {s | ∃ v ∈ vPrime_p2 V f, s = {v}}) :
    e ∈ E ∪ {s | ∃ v ∈ V, s = {v}} := by
  rcases (Set.mem_union _ _ _).mp he with h | h
  · rcases Set.mem_setOf_eq.mp h with ⟨v, w, heq, hEe, -⟩
    exact Set.mem_union_left _ (by rw [heq]; exact hEe)
  · obtain ⟨v, hv, rfl⟩ := h
    exact Set.mem_union_right _ (Set.mem_setOf_eq.mpr ⟨v, hv.1, rfl⟩)

/-- **FAN x (vPrime, ePrime) 继承**（HOL IMP_FAN_V_PRIME_E_PRIME 的 Lean 折算，
checkpoint 1 capstone）。 -/
theorem yk2_FAN_vPrime_ePrime (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    FAN x (vPrime_p2 V f) (ePrime_p2 E f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ⋃₀ ePrime ⊆ vPrime：每条 ePrime 边 = {v,w}，(v,w) ∈ f，两端经轨道簿记入 vPrime
    rw [hf]
    intro e he
    rcases Set.mem_sUnion.mp he with ⟨t, ht, het⟩
    rcases Set.mem_setOf_eq.mp ht with ⟨v, w, heq, hEe, hvwf⟩
    have hd1 : (v, w) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hvwf
    have hV := yk2_dart_fst_snd_mem_V hfan hd1
    have hfc : @Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
        (hypermapOfFan x V E hfan) (v, w)
        = (w, inverseSigmaFan x V E w v) := by
      rw [yk2_apply_faceMap hfan (v, w), if_pos hd1]
      rfl
    rw [heq] at het
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at het
    rcases het with hev | hew
    · rw [hev]
      exact ⟨hV.1, ⟨w, hvwf⟩⟩
    · rw [hew]
      refine ⟨hV.2, ⟨(@Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
        (hypermapOfFan x V E hfan) (v, w)).2, ?_⟩⟩
      rw [hfc]
      exact hfc ▸ yk2_faceOrbit_closure hfan hvwf
  · -- Graph ePrime：边作为集合从 Graph E 直传
    intro e he
    rcases Set.mem_setOf_eq.mp he with ⟨v, w, heq, hEe, -⟩
    subst heq
    obtain ⟨hfin, hcard⟩ := hfan.2.1 {v, w} hEe
    exact ⟨hfin, hcard⟩
  · -- fan1：有限（vPrime ⊆ V）非空（b.1 ∈ vPrime）
    refine ⟨Set.Finite.subset hfan.2.2.1.1 (fun v hv => hv.1), ?_⟩
    rw [hf]
    refine Set.nonempty_iff_ne_empty.mp ?_
    refine ⟨b.1, ?_⟩
    have hb_orb : b ∈ yk2_faceOrbit x V E hfan b := mem_orbitMap_self _ _
    refine ⟨(yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb hb_orb)).1, ⟨b.2, ?_⟩⟩
    show b ∈ yk2_faceOrbit x V E hfan b
    exact hb_orb
  · -- fan2：vPrime ⊆ V 且 x ∉ V
    intro h0
    exact hfan.2.2.2.1 h0.1
  · -- fan6：边从 E 直传
    intro e he
    rcases Set.mem_setOf_eq.mp he with ⟨v, w, heq, hEe, -⟩
    rw [heq]
    exact hfan.2.2.2.2.1 {v, w} hEe
  · -- fan7：大集含入后从原 fan7 直传（结论不含 V/E）
    intro e1 he1 e2 he2
    exact hfan.2.2.2.2.2 e1 (yk2_mem_E_singletons_transfer hfan he1)
      e2 (yk2_mem_E_singletons_transfer hfan he2)


/-! ### 3h. Abstract Orbit Extension and Restricted Dartset Decomposition -/

/-- **受限扇 setOfEdge 刻画**：vPrime/ePrime 的邻居集 = {u | u ∈ V ∧
((v,u) ∈ f ∨ (u,v) ∈ f)}。⊆ 侧零轨道假设；⊇ 用 faceMap 轨道闭包
（AA "w 侧成员"的真内容）。 -/
theorem yk2_setOfEdge_ePrime_eq (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (v : V3) :
    setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      = {u | u ∈ V ∧ ((v, u) ∈ f ∨ (u, v) ∈ f)} := by
  rw [hf]
  ext u
  simp only [setOfEdge, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hep, hvp⟩
    rcases Set.mem_setOf_eq.mp hep with ⟨a, c, heq, hEe, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨hvp.1, Or.inl ?_⟩
      rw [h1, h2]
      exact hac
    · refine ⟨hvp.1, Or.inr ?_⟩
      rw [h1, h2]
      exact hac
  · rintro ⟨huV, hd | hd⟩
    · have hd1 : (v, u) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
      exact ⟨Set.mem_setOf_eq.mpr ⟨v, u, rfl, hd1, hd⟩,
        yk2_face_snd_mem_vPrime hfan b hb hd⟩
    · have hd1 : (u, v) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
      refine ⟨Set.mem_setOf_eq.mpr ⟨u, v, ?_, hd1, hd⟩,
        yk2_face_fst_mem_vPrime hfan b hb hd⟩
      ext a; simp; tauto

/-- 抽象轨道入闭：fc′ 把 f 映入 f 且 b ∈ f 时，fc′-幂轨道留在 f。 -/
theorem yk2_orbit_subset_of_closed {α : Type*} [DecidableEq α]
    {fc' : Equiv.Perm α} {f : Set α} {b : α} (hb : b ∈ f)
    (hclosed : ∀ d ∈ f, fc' d ∈ f) : ∀ n : ℕ, (fc' ^ n) b ∈ f := by
  intro n
  induction n with
  | zero => simpa using hb
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hclosed _ ih

/-- 抽象幂一致：fc-轨道 f 上逐点一致则幂迭代逐点一致。 -/
private theorem yk2_pow_agree {α : Type*} [DecidableEq α] {fc fc' : Equiv.Perm α}
    {f : Set α} {b : α} (hbf : orbitMap fc b = f)
    (hagree : ∀ d ∈ f, fc' d = fc d) : ∀ n : ℕ, (fc' ^ n) b = (fc ^ n) b := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    have hmem : (fc ^ m) b ∈ f := by rw [← hbf]; exact pow_apply_mem_orbitMap fc m b
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    exact hagree _ hmem

/-- 抽象轨道外延：fc-轨道 f 上 fc′ 与 fc 逐点一致且把 f 映入 f 时，
基点 b 的 fc′-轨道 = f（LOCALIZE_PRESERVE_FACE 的无几何骨架）。 -/
private theorem yk2_orbit_ext_of_agree {α : Type*} [DecidableEq α] {fc fc' : Equiv.Perm α}
    {f : Set α} {b : α} (hbf : orbitMap fc b = f) (hb : b ∈ f)
    (hagree : ∀ d ∈ f, fc' d = fc d) (hclosed : ∀ d ∈ f, fc' d ∈ f) :
    orbitMap fc' b = f := by
  refine Set.Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨n, hn⟩ := hy
    rw [← hn]
    exact yk2_orbit_subset_of_closed hb hclosed n
  · intro y hy
    rw [← hbf] at hy
    obtain ⟨n, hn⟩ := hy
    rw [← hn, ← yk2_pow_agree hbf hagree n]
    exact pow_apply_mem_orbitMap fc' n b

/-- **受限 dartset 分解**：dart1OfFan (vPrime, ePrime) = f ∪ reverse f
（Dih2k 的 card = 2·K 内容的集合层前置；分解本身零单射性/相异性假设）。 -/
theorem yk2_dart1_ePrime_eq_union_swap (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      = f ∪ (fun d => (d.2, d.1)) '' f := by
  rw [hf]
  ext d
  simp only [dart1OfFan, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  constructor
  · intro hd
    obtain ⟨a, c, heq, hEe, hac⟩ := Set.mem_setOf_eq.mp hd
    rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hda : d = (a, c) := by
        apply Prod.ext
        · exact h1
        · exact h2
      rw [hda]
      exact Or.inl hac
    · have hda : d = (c, a) := by
        apply Prod.ext
        · exact h1
        · exact h2
      refine Or.inr ⟨(a, c), hac, ?_⟩
      rw [hda]
  · rintro (hd | ⟨d', hd', hd_eq⟩)
    · have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb hd
      exact Set.mem_setOf_eq.mpr ⟨d.1, d.2, rfl, hd1, hd⟩
    · obtain ⟨a, c, heq, hEe, hac⟩ := Set.mem_setOf_eq.mp
        (yk2_face_dart_mem_ePrime hfan b hb hd' : ({d'.1, d'.2} : Set V3)
          ∈ ePrime_p2 E (yk2_faceOrbit x V E hfan b))
      refine Set.mem_setOf_eq.mpr ⟨a, c, ?_, hEe, hac⟩
      rw [← hd_eq]
      rw [show ({(d'.2, d'.1).1, (d'.2, d'.1).2} : Set V3)
          = ({d'.1, d'.2} : Set V3) from by ext a; simp; tauto]
      exact heq

/-! Orbit-agreement reduction checklist (closed in Section 3i below). -/

-- §9h.1 NEEDS 处置（Lane AG 2026-10-23，ykit7）：下方 §9h.2 已消除 ②（σ′ 一致）。
-- 路线勘误：② 不走 simple_hypermap（|N′(w)| = 2 / 面圈顶点两两相异不必先行），
-- 直接复刻 HOL IN_FF_FACE_MAP_IDE（LVDUCXU.hl:191-459）核心：H.faceMap d = (c,t)
-- ∈ f（轨道闭包）把 t 压进受限邻集，SIGMA_FAN 极小性嵌套互夹 + azim 唯一性
-- 给 σ′_c t = σ_c t。simple_hypermap 路线在 HOL 原文也只服务其后的
-- 2 < CARD FF（local_fan/Dih2k）合取，属 checkpoint 3。

/-! ### 3i. Restricted `sigmaFan` Agreement and `LOCALIZE_PRESERVE_FACE` (`LVDUCXU.hl`:460) -/

/-! #### Finite Pigeonhole Principle (`V3` Specialization) -/

theorem yk7_finite_surjOf_inj {f : V3 → V3} {S : Set V3} (hfin : S.Finite)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    ∀ b ∈ S, ∃ a ∈ S, f a = b := by
  have hinj' : Set.InjOn f S := fun a ha b hb hab => hinj a ha b hb hab
  have hcard : (f '' S).ncard = S.ncard := hinj'.ncard_image
  have hle : f '' S ⊆ S := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := hy
    exact hmaps a ha
  intro b hb
  by_contra hnb
  have hsub2 : f '' S ⊆ S \ {b} := by
    intro y hy
    refine ⟨hle hy, ?_⟩
    intro hyb
    rw [Set.mem_singleton_iff] at hyb
    obtain ⟨a, haS, hay⟩ := (Set.mem_image f S y).mp hy
    rw [hyb] at hay
    exact hnb ⟨a, haS, hay⟩
  have hpsub : S \ {b} ⊂ S := by
    refine ⟨fun y hy => hy.1, ?_⟩
    intro heq
    have hmem : b ∈ S \ {b} := heq hb
    exact absurd hmem.2 (by simp)
  have h2 : (S \ {b}).ncard < S.ncard := Set.ncard_lt_ncard hpsub hfin
  have hfin2 : (S \ {b}).Finite := hfin.subset (fun y hy => hy.1)
  have h3 : (f '' S).ncard ≤ (S \ {b}).ncard := Set.ncard_le_ncard hsub2 hfin2
  omega

/-! #### `invFun` Characterization for `extensionSigmaFan`-Type Permutations -/

/-- f 把 S 映入 S、S 上单射、S 外恒等，且 x ∈ S、y ∈ S、f x = y 时
`Function.invFun f y = x`（y 的唯一 S 内前驱就是 invFun 的值）。 -/
theorem yk7_invFun_eq_of_apply {f : V3 → V3} {S : Set V3}
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hout : ∀ a ∉ S, f a = a) {x y : V3} (hx : x ∈ S) (hy : y ∈ S)
    (hfx : f x = y) : Function.invFun f y = x := by
  have hfx' : f (Function.invFun f y) = y := Function.invFun_eq ⟨x, hfx⟩
  have hmem : Function.invFun f y ∈ S := by
    by_contra hcon
    rw [hout (Function.invFun f y) hcon] at hfx'
    apply hcon
    rw [hfx']
    exact hy
  exact hinj _ hmem x hx (hfx'.trans hfx.symm)

/-! #### Nested-Neighborhood `sigmaFan` Agreement (`IDENTIFY_AZIM_CYCLE`) -/

/-- 嵌套邻集的 σ 一致：受限扇 w-邻集 ⊆ 全扇 w-邻集，u 在受限邻集中，
且全扇 σ_full(w) u 也落在受限邻集中，则两 σ 在 u 处取值相同。
（两邻集皆非单点时 SIGMA_FAN 极小性互夹 + `unique_azim_point_fan`；
单点情形按 sigmaFan 定义直接折叠。） -/
private theorem yk7_sigma_agree {V' : Set V3} {E' : Set (Set V3)} {w u : V3}
    (hfan : FAN x V E) (hfan' : FAN x V' E')
    (hsub : ∀ p : V3, p ∈ setOfEdge w V' E' → p ∈ setOfEdge w V E)
    (hu : u ∈ setOfEdge w V' E')
    (hσ : sigmaFan x V E w u ∈ setOfEdge w V' E') :
    sigmaFan x V E w u = sigmaFan x V' E' w u := by
  by_cases hSfull : setOfEdge w V E = {u}
  · -- 全扇邻集单点：两 σ 皆 = u
    have hσu : sigmaFan x V E w u = u := by rw [sigmaFan, if_pos hSfull]
    have huin : u ∈ setOfEdge w V' E' := by rw [← hσu]; exact hσ
    have hSrst : setOfEdge w V' E' = {u} := by
      apply Set.ext
      intro a
      constructor
      · intro ha
        have ha' : a ∈ setOfEdge w V E := hsub a ha
        rw [hSfull] at ha'
        simpa using ha'
      · intro ha
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
        exact huin
    rw [hσu, sigmaFan, if_pos hSrst]
  · -- 全扇邻集非单点：极小性互夹 + azim 唯一性
    obtain ⟨hσS, hσne, hσmin⟩ := SIGMA_FAN hSfull hfan (hsub u hu)
    by_cases hSrst : setOfEdge w V' E' = {u}
    · -- 受限邻集单点：σ_full u ∈ S_rst = {u} 与 σ_full ≠ u 矛盾
      exfalso
      have hmem : sigmaFan x V E w u = u := by
        have h1 : sigmaFan x V E w u ∈ ({u} : Set V3) := hSrst ▸ hσ
        simpa using h1
      exact hσne hmem
    · obtain ⟨hσS', hσne', hσmin'⟩ := SIGMA_FAN hSrst hfan' hu
      have hwu : {w, u} ∈ E :=
        (properties_of_setOfEdge_fan x V E w u hfan).mpr (hsub u hu)
      have hfullE : {w, sigmaFan x V E w u} ∈ E :=
        (properties_of_setOfEdge_fan x V E w _ hfan).mpr hσS
      have hrstfull : sigmaFan x V' E' w u ∈ setOfEdge w V E := hsub _ hσS'
      have hrstE : {w, sigmaFan x V' E' w u} ∈ E :=
        (properties_of_setOfEdge_fan x V E w _ hfan).mpr hrstfull
      have hle1 : azim x w u (sigmaFan x V E w u)
          ≤ azim x w u (sigmaFan x V' E' w u) := hσmin _ hrstfull hσne'
      have hle2 : azim x w u (sigmaFan x V' E' w u)
          ≤ azim x w u (sigmaFan x V E w u) := hσmin' _ hσ hσne
      exact unique_azim_point_fan hfan hwu hfullE hrstE (le_antisymm hle1 hle2)

/-! #### Restricted Neighborhood Inclusion -/

/-- 受限扇（vPrime, ePrime）的 c-邻集 ⊆ 全扇 c-邻集
（yk2_setOfEdge_ePrime_eq + 面轨道 ⊆ dart1）。 -/
private theorem yk7_setOfEdge_rst_subset (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (c : V3) :
    setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) ⊆ setOfEdge c V E := by
  intro u hu
  rw [yk2_setOfEdge_ePrime_eq hfan b hb f hf c] at hu
  obtain ⟨_huV, hd | hd⟩ := Set.mem_setOf_eq.mp hu
  · have hd1 : (c, u) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
    exact (properties_of_setOfEdge_fan x V E c u hfan).mp hd1
  · have hd1 : (u, c) ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
    have hucE : ({u, c} : Set V3) ∈ E := hd1
    have hce : ({u, c} : Set V3) = ({c, u} : Set V3) := by
      ext p; simp; tauto
    rw [hce] at hucE
    exact (properties_of_setOfEdge_fan x V E c u hfan).mp hucE

/-! #### Pointwise `sigma'` Agreement on the Face Orbit -/

/-- **σ′ 逐点一致（HOL IN_FF_FACE_MAP_IDE 的 TameLp/y-kit 形式，
LOCALIZE_PRESERVE_FACE 的 ②）**：受限扇超图 H′ 的 faceMap 与全扇超图 H 的
faceMap 在面轨道 f 上逐点一致。核心：d = (a,c) ∈ f 时 H.faceMap d = (c,t)
（t = σ_c⁻¹ a）且 (c,t) ∈ f（轨道闭包），由此 t ∈ 受限 c-邻集
（yk2_setOfEdge_ePrime_eq）；σ_full c t = a ∈ 受限集，经 `yk7_sigma_agree`
得 σ_rst c t = a，再由受限侧 invFun 唯一前驱刻画收口。 -/
private theorem yk7_hagree (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f)) (d : V3 × V3)
    (hd : d ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      = (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)) d := by
  obtain ⟨a, c⟩ := d
  -- 全扇侧 faceMap 显式值
  have hd1 : (a, c) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
  have hH : (@Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
      (hypermapOfFan x V E hfan)) (a, c) = (c, inverseSigmaFan x V E c a) := by
    rw [yk2_apply_faceMap hfan (a, c), if_pos hd1]
    rfl
  -- (c, t) ∈ f（t := inverseSigmaFan x V E c a）：轨道闭包
  have hct : (c, inverseSigmaFan x V E c a) ∈ f := by
    rw [← hH, hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd)
  have hct1 : (c, inverseSigmaFan x V E c a) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hct)
  -- t ∈ V、t ∈ 全扇 c-邻集、t ∈ 受限 c-邻集
  have htinV : inverseSigmaFan x V E c a ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan hct1).2
  have hctE : {c, inverseSigmaFan x V E c a} ∈ E := hct1
  have htSfull : inverseSigmaFan x V E c a ∈ setOfEdge c V E :=
    (properties_of_setOfEdge_fan x V E c _ hfan).mp hctE
  have htSrst : inverseSigmaFan x V E c a
      ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) := by
    rw [yk2_setOfEdge_ePrime_eq hfan b hb f hf c]
    exact Set.mem_setOf_eq.mpr ⟨htinV, Or.inl hct⟩
  -- 全扇 σ_c t = a（invFun 谱：permutes_sigma_fan + 抽屉给存在性）
  have hainV : a ∈ V := (yk2_dart_fst_snd_mem_V hfan hd1).1
  have hacE : ({c, a} : Set V3) = ({a, c} : Set V3) := by
    ext p; simp; tauto
  have hcaE : ({c, a} : Set V3) ∈ E := by
    rw [hacE]
    exact hd1
  have haSfull : a ∈ setOfEdge c V E :=
    (properties_of_setOfEdge_fan x V E c a hfan).mp hcaE
  have hpermF := permutes_sigma_fan hfan htSfull
  obtain ⟨s, _hsS, hsf⟩ := yk7_finite_surjOf_inj
    (remark_finite_fan1 c V E hfan.2.2.1.1) hpermF.1 hpermF.2.1 a haSfull
  have hFt : extensionSigmaFan x V E c (inverseSigmaFan x V E c a) = a :=
    Function.invFun_eq ⟨s, hsf⟩
  -- a ∈ 受限 c-邻集（(a,c) ∈ f 本身给）
  have haSrst : a ∈ setOfEdge c (vPrime_p2 V f) (ePrime_p2 E f) := by
    rw [yk2_setOfEdge_ePrime_eq hfan b hb f hf c]
    exact Set.mem_setOf_eq.mpr ⟨hainV, Or.inr hd⟩
  -- σ′ 一致于 t（yk7_sigma_agree：σ_full c t = a 落在受限集）
  have hσext : sigmaFan x V E c (inverseSigmaFan x V E c a)
      = extensionSigmaFan x V E c (inverseSigmaFan x V E c a) := by
    rw [extensionSigmaFan, if_neg (by simpa using htSfull)]
  have hσagree : sigmaFan x V E c (inverseSigmaFan x V E c a)
      = sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c
        (inverseSigmaFan x V E c a) := by
    refine yk7_sigma_agree hfan hfan'
      (yk7_setOfEdge_rst_subset hfan b hb f hf c) htSrst ?_
    rw [hσext, hFt, yk2_setOfEdge_ePrime_eq hfan b hb f hf c]
    exact Set.mem_setOf_eq.mpr ⟨hainV, Or.inr hd⟩
  -- 受限侧：σ_rst c t = a ⟹ invFun（受限 extension）a = t
  have ht' : inverseSigmaFan x V E c a
      = inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a := by
    refine (yk7_invFun_eq_of_apply
      ((permutes_sigma_fan hfan' htSrst).1)
      ((permutes_sigma_fan hfan' htSrst).2.1)
      ((permutes_sigma_fan hfan' htSrst).2.2) htSrst haSrst ?_).symm
    rw [extensionSigmaFan, if_neg (by simpa using htSrst), ← hσagree, hσext, hFt]
  -- 装配：H′.faceMap (a,c) = (c, t) = H.faceMap (a,c)
  have hd1' : (a, c) ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have hmemE : ({a, c} : Set V3) ∈ ePrime_p2 E f := by
      have h0 := yk2_face_dart_mem_ePrime hfan b hb (hf ▸ hd)
      rw [← hf] at h0
      exact h0
    exact hmemE
  have hfinal : (@Hypermap.faceMap (V3 × V3) (fun a' b' => instDecidableEqProd a' b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')) (a, c)
      = (c, inverseSigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) c a) := by
    rw [yk2_apply_faceMap hfan' (a, c), if_pos hd1']
    rfl
  rw [hfinal, hH, ht']

/-! #### Restricted Face Orbit Equals Full-Fan Face Orbit -/

/-- **受限面轨道 = 全扇面轨道（HOL LOCALIZE_PRESERVE_FACE，LVDUCXU.hl:460
第一合取）**：受限扇超图 H′ 的 faceMap-基轨道 = 全扇 faceMap-轨道 f。
装配 = `yk2_orbit_ext_of_agree`（hbf 定义性 + hagree = `yk7_hagree` +
hclosed 随之）。checkpoint 2 闭环。 -/
theorem yk7_FF_eq_faceOrbit (hfan : FAN x V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f)
          (yk2_FAN_vPrime_ePrime hfan b hb f hf))) b = f := by
  refine @yk2_orbit_ext_of_agree (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan))
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f)
        (yk2_FAN_vPrime_ePrime hfan b hb f hf))) f b ?_ ?_ ?_ ?_
  · rw [hf]
    rfl
  · rw [hf]
    exact mem_orbitMap_self _ _
  · intro d hd
    rw [yk7_hagree hfan b hb f hf (yk2_FAN_vPrime_ePrime hfan b hb f hf) d hd]
  · intro d hd
    rw [yk7_hagree hfan b hb f hf (yk2_FAN_vPrime_ePrime hfan b hb f hf) d hd, hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd)


end Kepler.Text.TameLp
