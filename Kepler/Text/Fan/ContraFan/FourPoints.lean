module

public import Kepler.Text.Fan.ContraFan.ContinuousCross
public import Kepler.Nli.Kernels.TextBridges.IneqClosureDefs

/-!
# Kepler.Text.Fan.ContraFan.FourPoints

Four-point rotation chains, `etaY` box bound, circumcenter identity, and the
terminal contradiction proving `cf4_LEMMA_4_POINTS_FINAL`.

HOL provenance: `tame/CKQOWSA_4.hl:2870-4096`, `tame/Inequalities.hl:356-372`.
-/

@[expose] public section

set_option maxHeartbeats 800000

open Kepler.Geom
open Kepler.Text
open Kepler.Text.ContraFan
open Set Metric Classical

namespace Kepler.Text.ContraFanDeep

/-! ## Circumcenter Setup (`lemma_4_points_circumcenter` Preliminaries)

Constructs the triangle circumcenter via Mathlib's `EuclideanGeometry.circumcenter`
and establishes the inner-product characterization `cf4_dot_of_dist2` for
equidistant points. -/

/-! ## Four-Point Rotation Chain I: Separation Plane, `dot_of_dist2`, and `rotation1`

HOL provenance: `CKQOWSA_4.hl:2870-3265` (`separation_plane_4_points`,
`dot_of_dist2`, `lemma_4_points_rotation1`, `lemma_4_points_rotation1_full`). -/

/-- 环带成员的构造方向（`inBallAnnulus` 之逆）：`‖z‖ ≤ 2h0 ∧ 2 ≤ ‖z‖`。 -/
private theorem cf4_ballAnnulus_mk {z : V3} (h1 : ‖z‖ ≤ 2 * h0) (h2 : 2 ≤ ‖z‖) :
    z ∈ ballAnnulus := by
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right]
  exact ⟨h1, fun hcon => lt_irrefl (2:ℝ) (lt_of_le_of_lt h2 hcon)⟩

/-- HOL `dot_of_dist2` 场景特形（CKQOWSA_4.hl:3870-3882，终局外心件首子目标）：
两"单位配置"（‖v‖ = 2、dist v w = 2）下距离平方展开直接给出内积值。 -/
private theorem cf4_dot_of_dist2 {v w : V3} (hv : ‖v‖ = 2) (hd : dist v w = 2) :
    inner ℝ v w = ‖w‖ ^ 2 / 2 := by
  have h2 : dist v w ^ 2 = ‖v - w‖ ^ 2 := by rw [dist_eq_norm]
  rw [hd, norm_sub_sq_real, hv] at h2
  linarith

/-- HOL `separation_plane_4_points`（CKQOWSA_4.hl:2870-3002）重装：环带四点、
两条对边 ≤ 2h0、四条连接边与长对角 ≥ 2、segment[v1,v3] 穿锥 {v2,v4} ⟹
存在分离法向 n（v2, v4 ⊥ n，v1·n 与 v3·n 反号）。途径：n := ±(v2 × v4)
（`cf4Cross` kit）；`LEMMA_3_POINTS_FINAL` 四次反用排四点入对面锥；
v1·n = 0 的余支用 `cf4_segment_intersects_aff_ge` / `cf4_segment_inter_aff_ge_ends`
（经 `cf4_mem_affSpan3_of_inner_eq` 把 v1、v3 拉进平面）排空。 -/
private theorem cf4_separation_plane_4_points {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd24 : 2 ≤ dist v2 v4) (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ n : V3, n ≠ 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ v4 n = 0 ∧
      inner ℝ v1 n < 0 ∧ 0 < inner ℝ v3 n := by
  have hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  have hnb : (0:V3) ∉ segment ℝ v1 v3 := cf4_not_between_estd hb1 hb3 hd13l
  -- n := ±(v2 × v4)：正交 v2、v4，取号使 v1·n ≤ 0
  obtain ⟨n, hn0, h2n, h4n, h1n0⟩ :
      ∃ n : V3, n ≠ 0 ∧ inner ℝ v2 n = 0 ∧ inner ℝ v4 n = 0 ∧ inner ℝ v1 n ≤ 0 := by
    rcases le_or_gt (inner ℝ v1 (cf4Cross v2 v4)) 0 with hle | hgt
    · exact ⟨cf4Cross v2 v4, cf4Cross_ne_zero hcol, cf4Cross_dot_left v2 v4,
        cf4Cross_dot_right v2 v4, hle⟩
    · refine ⟨-cf4Cross v2 v4, neg_ne_zero.2 (cf4Cross_ne_zero hcol), ?_, ?_, ?_⟩
      · rw [inner_neg_right, cf4Cross_dot_left, neg_zero]
      · rw [inner_neg_right, cf4Cross_dot_right, neg_zero]
      · rw [inner_neg_right]; linarith
  -- LEMMA_3_POINTS_FINAL 反用：四点均不落对面锥
  have hv1ncone : v1 ∉ affGe {0} ({v2, v4} : Set V3) := fun hmem =>
    LEMMA_3_POINTS_FINAL (v1 := v2) (v2 := v4) (v3 := v1) hmem hb2 hb4 hb1 hd24l
      (by rw [dist_comm]; exact hd12) (by rw [dist_comm]; exact hd14)
  have hv3ncone : v3 ∉ affGe {0} ({v2, v4} : Set V3) := fun hmem =>
    LEMMA_3_POINTS_FINAL (v1 := v2) (v2 := v4) (v3 := v3) hmem hb2 hb4 hb3 hd24l hd23
      (by rw [dist_comm]; exact hd34)
  have hv2ncone : v2 ∉ affGe {0} ({v1, v3} : Set V3) := fun hmem =>
    LEMMA_3_POINTS_FINAL (v1 := v1) (v2 := v3) (v3 := v2) hmem hb1 hb3 hb2 hd13l hd12
      (by rw [dist_comm]; exact hd23)
  have hv4ncone : v4 ∉ affGe {0} ({v1, v3} : Set V3) := fun hmem =>
    LEMMA_3_POINTS_FINAL (v1 := v1) (v2 := v3) (v3 := v4) hmem hb1 hb3 hb4 hd13l hd14 hd34
  -- v1·n = 0 与穿锥假设矛盾（两支分别排空）
  rcases eq_or_ne (inner ℝ v1 n) 0 with hz | hv1nne
  · exfalso
    have hindep : LinearIndependent ℝ ![v2, v4] := cf4_linearIndependent_pair hcol
    have hv1span : v1 ∈ affineSpan ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
      cf4_mem_affSpan3_of_inner_eq hindep hn0 h2n h4n hz
    rcases eq_or_ne (inner ℝ v3 n) 0 with hz3 | hne3
    · have hv3span : v3 ∈ affineSpan ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
        cf4_mem_affSpan3_of_inner_eq hindep hn0 h2n h4n hz3
      have hdisj := cf4_segment_intersects_aff_ge hcol hnb hv1span hv3span hcross
      exact Or.elim hdisj (fun hc1 => hv1ncone hc1)
        (fun hc23 => Or.elim hc23 (fun hc2 => hv2ncone hc2) (fun hc3 => hv4ncone hc3))
    · exact hv1ncone
        (cf4_segment_inter_aff_ge_ends (v1 := v2) (v2 := v4) hv20 hv40 hv24 h2n h4n hz hne3
          hcross)
  refine ⟨n, hn0, h2n, h4n, lt_of_le_of_ne h1n0 hv1nne, ?_⟩
  have hv1nlt : inner ℝ v1 n < 0 := lt_of_le_of_ne h1n0 hv1nne
  rcases lt_trichotomy (inner ℝ v3 n) 0 with h3l | h3e | h3g
  · -- v3·n < 0：交点 dot 同时为零（锥侧）与负（段侧），矛盾
    exfalso
    obtain ⟨x, hxseg, hxcone⟩ := hcross
    obtain ⟨u, u', hu, hu', huu, hxueq⟩ := hxseg
    obtain ⟨t1, t2, ht1, ht2, hxceq⟩ := (affGe_0_2_char hv20 hv40 hv24 x).1 hxcone
    have kcone : inner ℝ x n = 0 := by
      rw [hxceq, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, h4n]
      ring
    have kseg : inner ℝ x n = u * inner ℝ v1 n + u' * inner ℝ v3 n := by
      rw [← hxueq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le hu with hu0 | hup
    · subst hu0
      have hu'1 : u' = 1 := by linarith
      rw [kseg] at kcone
      rw [zero_mul, zero_add, hu'1] at kcone
      linarith
    · have e1 : u * inner ℝ v1 n < 0 := mul_neg_of_pos_of_neg hup hv1nlt
      have e2 : u' * inner ℝ v3 n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu' (le_of_lt h3l)
      rw [kseg] at kcone
      linarith
  · exfalso
    -- v3·n = 0：换端点引理把 v3 拉进对面锥
    refine hv3ncone
      (cf4_segment_inter_aff_ge_ends (v1 := v2) (v2 := v4) hv20 hv40 hv24 h2n h4n h3e hv1nne ?_)
    rw [segment_symm]
    exact hcross
  · exact h3g

/-- HOL `lemma_4_points_rotation1`（CKQOWSA_4.hl:3003-3202）：绕轴 ℝ•v2 转动 v1
（保 ‖·‖、保到轴上点距离），落点 v1' 与 v4 距离恰为 2，且 segment[v1',v3] 仍穿锥
{v2,v4}。途径：分离法向 n（W1a）+ `cf4_rotation_about_axis`（轴上点距全保）
+ `cf4_continuous_lemma_aff_ge` 交不变量传递 + `cf4_ivt_first_dec` 打靶
dist(·,v4) = 2 + `LEMMA_3_POINTS_FINAL` 排掉首穿点三支与全程有交支。 -/
private theorem cf4_rotation_1 {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ v1' : V3, v1' ∈ ballAnnulus ∧ ‖v1'‖ = ‖v1‖ ∧ dist v1' v3 ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = 2 ∧
      (segment ℝ v1' v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  have hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  obtain ⟨n, hn0, h2n, h4n, h1n, h3n⟩ :=
    cf4_separation_plane_4_points hb1 hb2 hb3 hb4 hd13l hd24l hd24 hd12 hd14 hd23 hd34 hcross
  -- 轴投影差非零：v1−proj·v2、v3−proj·v2 的 dot n 分别 < 0 / > 0
  have hvw0 : v1 - (inner ℝ v1 v2 / ‖v2‖ ^ 2) • v2 ≠ 0 := by
    intro hzero
    have hz : inner ℝ (v1 - (inner ℝ v1 v2 / ‖v2‖ ^ 2) • v2) n = 0 := by
      rw [hzero]; simp
    rw [inner_sub_left, real_inner_smul_left, h2n, mul_zero, sub_zero] at hz
    linarith
  have hww0 : v3 - (inner ℝ v3 v2 / ‖v2‖ ^ 2) • v2 ≠ 0 := by
    intro hzero
    have hz : inner ℝ (v3 - (inner ℝ v3 v2 / ‖v2‖ ^ 2) • v2) n = 0 := by
      rw [hzero]; simp
    rw [inner_sub_left, real_inner_smul_left, h2n, mul_zero, sub_zero] at hz
    linarith
  obtain ⟨f, a, b, hap, hfcont, hf0, hf1, hfdist, hfdec⟩ :=
    cf4_rotation_about_axis (d := v2) (v := v1) (w := v3) hv20 hvw0 hww0
  have hnormft : ∀ t : ℝ, ‖f t‖ = ‖v1‖ := by
    intro t
    have h5 := hfdist t 0
    rw [zero_smul, dist_zero_right, dist_zero_right] at h5
    exact h5
  have hba : ∀ t : ℝ, f t ∈ ballAnnulus := by
    intro t
    obtain ⟨hz1, hz2⟩ := inBallAnnulus hb1
    exact cf4_ballAnnulus_mk (by rw [hnormft t]; exact hz2) (by rw [hnormft t]; exact hz1)
  have hfub : ∀ t ∈ Set.Icc 0 1, dist (f t) v3 ≤ 2 * h0 := fun t ht =>
    le_trans (hfdec t ht) hd13l
  rcases cf4_continuous_lemma_aff_ge (v1 := v2) (v2 := v4) (w := v3) f 1 (by norm_num)
      hfcont.continuousOn (by rw [hf0]; exact hcross)
      (fun t ht => cf4_not_between_estd (hba t) hb3 (hfub t ht)) hcol with
    hall | ⟨x, hx0, hx1, hallx, hdisj⟩
  · -- 全程有交支：f 1 = a•v3 + b•v2（a > 0）在分离面正侧，交点 dot 矛盾
    exfalso
    obtain ⟨x0, hx0seg, hx0cone⟩ := hall 1 (Set.mem_Icc.2 ⟨zero_le_one, le_refl 1⟩)
    obtain ⟨t1, t2, ht1, ht2, hxceq⟩ := (affGe_0_2_char hv20 hv40 hv24 x0).1 hx0cone
    obtain ⟨u, u', hu, hu', huu, hxueq⟩ := hx0seg
    have kcone : inner ℝ x0 n = 0 := by
      rw [hxceq, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, h4n]
      ring
    have kf1 : 0 < inner ℝ (f 1) n := by
      rw [hf1, inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, mul_zero,
        add_zero]
      exact mul_pos hap h3n
    have kseg : inner ℝ x0 n = u * inner ℝ (f 1) n + u' * inner ℝ v3 n := by
      rw [← hxueq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases eq_or_lt_of_le hu with hu0 | hup
    · subst hu0
      have hu'1 : u' = 1 := by linarith
      rw [kseg] at kcone
      rw [zero_mul, zero_add, hu'1] at kcone
      linarith
    · have e1 : 0 < u * inner ℝ (f 1) n := mul_pos hup kf1
      have e2 : 0 ≤ u' * inner ℝ v3 n := mul_nonneg hu' (le_of_lt h3n)
      rw [kseg] at kcone
      linarith
  · -- 首穿支：dist(f x, v4) < 2 经三支排空，IVT 打靶恰等 2
    have hxd2 : dist (f x) v2 = dist v1 v2 := by
      have h5 := hfdist x 1
      rw [one_smul] at h5
      exact h5
    have hfx2 : dist (f x) v4 < 2 := by
      by_contra hge
      push_neg at hge
      rcases hdisj with hd1 | hd2 | hd3
      · exact LEMMA_3_POINTS_FINAL (v1 := v2) (v2 := v4) (v3 := f x) hd1 hb2 hb4 (hba x)
          hd24l (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact hge)
      · exact LEMMA_3_POINTS_FINAL (v1 := f x) (v2 := v3) (v3 := v2) hd2 (hba x) hb3 hb2
          (le_trans (hfdec x (Set.mem_Icc.2 ⟨hx0, hx1⟩)) hd13l) (by linarith)
          (by rw [dist_comm]; exact hd23)
      · exact LEMMA_3_POINTS_FINAL (v1 := f x) (v2 := v3) (v3 := v4) hd3 (hba x) hb3 hb4
          (le_trans (hfdec x (Set.mem_Icc.2 ⟨hx0, hx1⟩)) hd13l) hge hd34
    obtain ⟨s, hs0, hsx, hsd, -⟩ :=
      cf4_ivt_first_dec (fun t => dist (f t) v4) 2 x hx0
        ((hfcont.dist continuous_const).continuousOn)
        (by show (2:ℝ) ≤ dist (f 0) v4; rw [hf0]; exact hd14)
        (by show dist (f x) v4 ≤ 2; exact le_of_lt hfx2)
    refine ⟨f s, hba s, hnormft s,
      le_trans (hfdec s (Set.mem_Icc.2 ⟨hs0, le_trans hsx hx1⟩)) hd13l, ?_, hsd,
      hallx s (Set.mem_Icc.2 ⟨hs0, hsx⟩)⟩
    have h5 := hfdist s 1
    rw [one_smul] at h5
    exact h5

/-- HOL `lemma_4_points_rotation1_full`（CKQOWSA_4.hl:3203-3265）：rotation1 四次
（v1 绕 v2、v1' 绕 v4；v3 绕 v2、v3' 绕 v4），四条交叉距离全部打成恰 2，范数保持，
穿锥交不变量保持。 -/
private theorem cf4_rotation_1_full {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty) :
    ∃ v1' v3' : V3, v1' ∈ ballAnnulus ∧ v3' ∈ ballAnnulus ∧
      ‖v1'‖ = ‖v1‖ ∧ ‖v3'‖ = ‖v3‖ ∧ dist v1' v3' ≤ 2 * h0 ∧
      dist v1' v2 = 2 ∧ dist v1' v4 = 2 ∧ dist v2 v3' = 2 ∧ dist v3' v4 = 2 ∧
      (segment ℝ v1' v3' ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  -- 第 1 次：v1 绕 v2 转
  obtain ⟨w1, hw1b, hw1n, hw1d13, hw1d2, hw1d4, hw1cross⟩ :=
    cf4_rotation_1 hb1 hb2 hb3 hb4 hd13l hd24l hd12 hd14 hd23 hd34 hd24 hcross
  -- 第 2 次：w1 绕 v4 转
  obtain ⟨w2, hw2b, hw2n, hw2d13, hw2d4, hw2d2, hw2cross⟩ :=
    cf4_rotation_1 hw1b hb4 hb3 hb2 hw1d13 (by rw [dist_comm]; exact hd24l)
      (by linarith [hw1d4]) (by linarith [hw1d2, hd12])
      (by rw [dist_comm]; exact hd34) (by rw [dist_comm]; exact hd23)
      (by rw [dist_comm]; exact hd24)
      (by rw [Set.pair_comm]; exact hw1cross)
  -- 第 3 次：v3 绕 v2 转
  obtain ⟨w3, hw3b, hw3n, hw3d13, hw3d2, hw3d4, hw3cross⟩ :=
    cf4_rotation_1 hb3 hb2 hw2b hb4 (by rw [dist_comm]; exact hw2d13) hd24l
      (by rw [dist_comm]; exact hd23) hd34
      (by rw [dist_comm]; linarith [hw2d2]) (by linarith [hw2d4, hw1d4]) hd24
      (by rw [segment_symm, Set.pair_comm]; exact hw2cross)
  -- 第 4 次：w3 绕 v4 转
  obtain ⟨w4, hw4b, hw4n, hw4d13, hw4d4, hw4d2, hw4cross⟩ :=
    cf4_rotation_1 hw3b hb4 hw2b hb2 hw3d13 (by rw [dist_comm]; exact hd24l)
      (by linarith [hw3d4]) (by linarith [hw3d2, hd23, dist_comm v2 v3])
      (by rw [dist_comm]; linarith [hw2d4, hw1d4]) (by linarith [hw2d2])
      (by rw [dist_comm]; exact hd24)
      (by rw [Set.pair_comm]; exact hw3cross)
  refine ⟨w2, w4, hw2b, hw4b, hw2n.trans hw1n, hw4n.trans hw3n,
    ?_, hw2d2, ?_, ?_, ?_, ?_⟩
  · rw [dist_comm]; exact hw4d13
  · linarith [hw2d4, hw1d4]
  · rw [dist_comm]; exact hw4d2
  · linarith [hw4d4, hw3d4]
  · rw [segment_symm, Set.pair_comm]; exact hw4cross


/-! ## Four-Point Rotation Chain II: Projection, `segment_inter_conv`, and `rotation2`

HOL provenance: `PROJECTION_DIST_SPECIAL_LE` (`CKQOWSA_4.hl:267-283`),
`segment_inter_conv` (`:3266-3378`), `lemma_4_points_rotation2(_full)` (`:3379-3865`),
and `rotation_lemma_segments` (`:1395-1675`). -/

/-- 轴向正交投影残差（HOL `projection d w`，CKQOWSA_4.hl:135 附近定义）：
`y` 去掉沿 `d` 的影子后的 ⊥ 分量。 -/
private noncomputable def cf4Proj (d y : V3) : V3 := y - (inner ℝ y d / ‖d‖ ^ 2) • d

private theorem cf4Proj_orth {d y : V3} : inner ℝ (cf4Proj d y) d = 0 := by
  rcases eq_or_ne d 0 with h0 | hne
  · subst h0
    simp [cf4Proj]
  · have hd2 : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
    rw [cf4Proj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring

private theorem cf4Proj_self {d : V3} (hd : d ≠ 0) : cf4Proj d d = 0 := by
  have hd2 : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hd) 2
  have h1 : inner ℝ d d / ‖d‖ ^ 2 = 1 := by
    rw [real_inner_self_eq_norm_sq, pow_two]
    field_simp
  rw [cf4Proj, h1, one_smul, sub_self]

private theorem cf4Proj_add {d y z : V3} :
    cf4Proj d (y + z) = cf4Proj d y + cf4Proj d z := by
  rw [cf4Proj, cf4Proj, cf4Proj, inner_add_left]
  module

private theorem cf4Proj_smul {d y : V3} (c : ℝ) :
    cf4Proj d (c • y) = c • cf4Proj d y := by
  rw [cf4Proj, cf4Proj, real_inner_smul_left]
  module

private theorem cf4Proj_dot_n {d n y : V3} (h : inner ℝ d n = 0) :
    inner ℝ (cf4Proj d y) n = inner ℝ y n := by
  rw [cf4Proj, inner_sub_left, real_inner_smul_left, h, mul_zero, sub_zero]

/-- HOL `PROJECTION_DIST_SPECIAL_LE`（CKQOWSA_4.hl:267-283）：`x ⊥ d` 且
`x` 到 `w` 的残差不大于 `v` 到 `w` 的残差 ⟹ 把 `v` 平移到 `d` 的影子（`v1+ 影子`）
后到 `w` 的距离不增。证法：残差-影子正交分解 + 勾股恒等式（同
`cf4_rotation_about_axis` 的 s1/s2 模式）。 -/
private theorem cf4_projection_dist_le {d x v w : V3} (hd : d ≠ 0) (hxd : inner ℝ x d = 0)
    (hle : dist x (cf4Proj d w) ≤ dist (cf4Proj d v) (cf4Proj d w)) :
    dist (x + (inner ℝ v d / ‖d‖ ^ 2) • d) w ≤ dist v w := by
  have hd2 : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hd) 2
  -- 残差抽象化：qv + lam•d = v、qw + mu•d = w（残差 ⊥ d；lam/mu 即影子系数）
  obtain ⟨qv, lam, hlam, hqvadd, hqvd⟩ :
      ∃ q : V3, ∃ lam : ℝ, lam = inner ℝ v d / ‖d‖ ^ 2 ∧
        q + lam • d = v ∧ inner ℝ q d = 0 :=
    ⟨cf4Proj d v, inner ℝ v d / ‖d‖ ^ 2, rfl, by
      rw [cf4Proj]; module, cf4Proj_orth⟩
  obtain ⟨qw, mu, hmu, hqwadd, hqwd⟩ :
      ∃ q : V3, ∃ mu : ℝ, mu = inner ℝ w d / ‖d‖ ^ 2 ∧
        q + mu • d = w ∧ inner ℝ q d = 0 :=
    ⟨cf4Proj d w, inner ℝ w d / ‖d‖ ^ 2, rfl, by
      rw [cf4Proj]; module, cf4Proj_orth⟩
  rw [← hlam]
  simp only [cf4Proj] at hle
  rw [← hlam, ← hmu] at hle
  have eqw : w - mu • d = qw := by rw [← hqwadd]; module
  have eqv : v - lam • d = qv := by rw [← hqvadd]; module
  rw [eqw, eqv] at hle
  -- 勾股恒等式
  have pyth : ∀ (y z : V3) (a b : ℝ), inner ℝ y d = 0 → inner ℝ z d = 0 →
      ‖(y - z) + (a - b) • d‖ ^ 2 = ‖y - z‖ ^ 2 + (a - b) ^ 2 * ‖d‖ ^ 2 := by
    intro y z a b hyd hzd
    have h1 : ‖(y - z) + (a - b) • d‖ ^ 2
        = inner ℝ ((y - z) + (a - b) • d) ((y - z) + (a - b) • d) :=
      (real_inner_self_eq_norm_sq _).symm
    rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (y - z) d, inner_sub_left y z d, hyd, hzd,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have e1 : dist (x + lam • d) w = ‖(x - qw) + (lam - mu) • d‖ := by
    rw [dist_eq_norm]
    refine congrArg norm ?_
    rw [← hqwadd]
    module
  have e2 : dist v w = ‖(qv - qw) + (lam - mu) • d‖ := by
    rw [dist_eq_norm]
    refine congrArg norm ?_
    rw [← hqvadd, ← hqwadd]
    module
  refine nonneg_le_nonneg_of_sq_le_sq dist_nonneg ?_
  rw [← pow_two, ← pow_two]
  rw [e1, pyth x qw lam mu hxd hqwd, e2, pyth qv qw lam mu hqvd hqwd]
  have hsq : ‖x - qw‖ ^ 2 ≤ ‖qv - qw‖ ^ 2 := by
    rw [← dist_eq_norm x qw, ← dist_eq_norm qv qw]
    exact pow_le_pow_left₀ dist_nonneg hle 2
  linarith

/-- 三点凸包成员的系数提取（`Finset.mem_convexHull'` + `fin_sum_three`）：
`z ∈ convex hull {0, v2, v4}` ⟹ `z = t2•v2 + t4•v4`、t2 t4 ≥ 0、t2+t4 ≤ 1。 -/
private theorem cf4_mem_convexHull3 {v2 v4 z : V3} (hv2 : v2 ≠ 0) (hv4 : v4 ≠ 0)
    (h24 : v2 ≠ v4)
    (hz : z ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))) :
    ∃ t2 t4 : ℝ, 0 ≤ t2 ∧ 0 ≤ t4 ∧ t2 + t4 ≤ 1 ∧ z = t2 • v2 + t4 • v4 := by
  have hS : (insert (0:V3) ({v2, v4} : Set V3))
      = (({0, v2, v4} : Finset V3) : Set V3) := by
    ext y
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hS] at hz
  rw [Finset.mem_convexHull'] at hz
  obtain ⟨w, hw0, hw1, hwx⟩ := hz
  have hsum : ∑ y ∈ ({0, v2, v4} : Finset V3), w y = w (0:V3) + w v2 + w v4 := by
    rw [fin_sum_three (g := fun y => w y) (fun h => hv2 h.symm) (fun h => hv4 h.symm) h24]
  have hx : ∑ y ∈ ({0, v2, v4} : Finset V3), w y • y
      = w v2 • v2 + w v4 • v4 := by
    rw [fin_sum_three (g := fun y => w y • y) (fun h => hv2 h.symm) (fun h => hv4 h.symm) h24]
    simp
  have hw00 : 0 ≤ w (0:V3) := hw0 (0:V3) (by simp)
  have hw02 : 0 ≤ w v2 := hw0 v2 (by simp)
  have hw04 : 0 ≤ w v4 := hw0 v4 (by simp)
  refine ⟨w v2, w v4, hw02, hw04, ?_, ?_⟩
  · have h1 : w (0:V3) + w v2 + w v4 = 1 := by
      rw [← hsum]; exact hw1
    linarith
  · rw [← hx, hwx]

/-- `b = c•a` 时 `{0, a, b}` 共线（`cf4_not_collinear_smul` 的反向构造）。 -/
private theorem cf4_collinear_mk_smul {a b : V3} (c : ℝ) (h : b = c • a) :
    Collinear ℝ (insert (0:V3) ({a, b} : Set V3)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0:V3), a, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | hz
  · exact ⟨0, by rw [zero_smul, vadd_eq_add, add_zero]⟩
  rcases hz with rfl | hz
  · exact ⟨1, by rw [one_smul, vadd_eq_add, add_zero]⟩
  · rw [hz, h]
    exact ⟨c, by rw [vadd_eq_add, add_zero]⟩

/-- W2 checkpoint（HOL `rotation_lemma_segments` CKQOWSA_4.hl:1395-1675 的非退化支，
「任意连续族不变量」范式的投影平面实例）：`d⊥` 平面内旋转族——保范、保轴正交、
到两投影点距离不增、segment[g t, qw] 恒穿射线 cone{pu}。途经
`cf4_rotation_family_special`（族 + dist-to-pu + 锥成员）+ `cf4_rotation_dist_decrease`
（dist-to-qw；τ=0 退化支 qw = κ•qv、κ ≤ 0 走 C–S 直接界）+
`cf4_aff_ge_inter_segments`（穿越不变量传递）。 -/
private theorem cf4_rotation_2_family {d qv qw pu : V3} (hd : d ≠ 0)
    (hqv : qv ≠ 0) (hqw : qw ≠ 0) (hpu : pu ≠ 0)
    (hqvd : inner ℝ qv d = 0) (hpwd : inner ℝ qw d = 0) (hpud : inner ℝ pu d = 0)
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({qv, pu} : Set V3)))
    (hcr : ∃ σ τ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ 0 ≤ τ ∧ (1 - σ) • qv + σ • qw = τ • pu) :
    ∃ g : ℝ → V3, Continuous g ∧ g 0 = qv ∧ g 1 = (‖qv‖ / ‖pu‖) • pu ∧
      (∀ t, ‖g t‖ = ‖qv‖ ∧ inner ℝ (g t) d = 0) ∧
      (∀ t ∈ Set.Icc 0 1, dist (g t) pu ≤ dist qv pu) ∧
      (∀ t ∈ Set.Icc 0 1, dist (g t) qw ≤ dist qv qw) ∧
      (∀ t ∈ Set.Icc 0 1,
        (segment ℝ (g t) qw ∩ affGe {0} ({pu} : Set V3)).Nonempty) := by
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdist, hgcone⟩ :=
    cf4_rotation_family_special (v := qv) (w := pu) (n := d) hqv hpu hqvd hpud
  obtain ⟨σ, τ, hσ0, hσ1, hτ0, hcr⟩ := hcr
  have hqvp : qv ≠ pu := by
    intro he
    refine hcol ?_
    have hset : (insert (0:V3) ({qv, pu} : Set V3)) = ({0, pu} : Set V3) := by
      rw [he]
      ext z
      simp
    rw [hset]
    exact collinear_pair ℝ (0:V3) pu
  have hcrossray : (segment ℝ qv qw ∩ affGe {0} ({pu} : Set V3)).Nonempty :=
    ⟨(1 - σ) • qv + σ • qw, ⟨1 - σ, σ, by linarith, hσ0, by ring, rfl⟩,
      (affGe_0_1_char pu _).2 ⟨τ, hτ0, hcr⟩⟩
  refine ⟨g, hgcont, hg0, hg1, hgprop, fun t ht => hgdist t ht, ?_, ?_⟩
  · -- dist(g t, qw) ≤ dist(qv, qw)
    intro t ht
    rcases eq_or_lt_of_le hτ0 with hτ | hτp
    · -- τ = 0 退化支：qw = κ•qv、κ ≤ 0，C–S 直接界
      have hcr0 : (1 - σ) • qv + σ • qw = (0:V3) := by
        rw [← hτ, zero_smul] at hcr
        exact hcr
      have hσpos : 0 < σ := by
        rcases eq_or_lt_of_le hσ0 with h | h
        · exfalso
          rw [← h, sub_zero, zero_smul, add_zero, one_smul] at hcr0
          exact hqv hcr0
        · exact h
      have hσlt : σ < 1 := by
        rcases eq_or_lt_of_le hσ1 with h | h
        · exfalso
          rw [h, sub_self, zero_smul, zero_add, one_smul] at hcr0
          exact hqw hcr0
        · exact h
      have hκ : qw = ((σ - 1) / σ) • qv := by
        have h2 : σ • qw = (σ - 1) • qv := by
          linear_combination (norm := module) hcr0
        have h3 := congrArg (fun z : V3 => (σ:ℝ)⁻¹ • z) h2
        rw [inv_smul_smul₀ hσpos.ne', smul_smul] at h3
        field_simp at h3
        exact h3
      have hκle : (σ - 1) / σ ≤ 0 := by
        rw [div_le_iff₀ hσpos]
        linarith
      have hR : dist qv qw = (1 - (σ - 1) / σ) * ‖qv‖ := by
        rw [hκ, dist_eq_norm]
        have h5 : qv - ((σ - 1) / σ) • qv = (1 - (σ - 1) / σ) • qv := by module
        rw [h5, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith :
          (0:ℝ) ≤ 1 - (σ - 1) / σ)]
      have hcs : inner ℝ (g t) qv ≤ ‖qv‖ ^ 2 := by
        have h3 := abs_real_inner_le_norm (g t) qv
        have h4 : inner ℝ (g t) qv ≤ |inner ℝ (g t) qv| := le_abs_self _
        rw [(hgprop t).1, ← pow_two] at h3
        linarith
      have hkey : ‖g t - ((σ - 1) / σ) • qv‖ ^ 2
          ≤ ((1 - (σ - 1) / σ) * ‖qv‖) ^ 2 := by
        have h6 : ‖g t - ((σ - 1) / σ) • qv‖ ^ 2
            = ‖qv‖ ^ 2 - 2 * ((σ - 1) / σ) * inner ℝ (g t) qv
              + ((σ - 1) / σ) ^ 2 * ‖qv‖ ^ 2 := by
          rw [cf4_norm_sq_sub, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonpos hκle, (hgprop t).1]
          ring
        have h7 : ((1 - (σ - 1) / σ) * ‖qv‖) ^ 2
            = (1 - (σ - 1) / σ) ^ 2 * ‖qv‖ ^ 2 := by
          rw [mul_pow]
        have h8 : inner ℝ (g t) qv - ‖qv‖ ^ 2 ≤ 0 := by linarith
        have h9 : (2:ℝ) * ((σ - 1) / σ) ≤ 0 := by linarith
        have hprod : (2:ℝ) * ((σ - 1) / σ) * (inner ℝ (g t) qv - ‖qv‖ ^ 2) ≥ 0 := by
          nlinarith [h8, h9]
        rw [h6, h7]
        nlinarith [hprod]
      rw [hR, hκ, dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).1 hkey
    · -- 主支：pu ∈ cone{qv,qw} ⟹ g t ∈ cone{qv,qw} ⟹ 距离不增
      have hqvw : qv ≠ qw := by
        intro he
        have h1 : (1 - σ) • qv + σ • qv = τ • pu := by rw [← he] at hcr; exact hcr
        have h2 : qv = τ • pu := by
          rw [← add_smul] at h1
          have h5 : (1:ℝ) - σ + σ = 1 := by ring
          rw [h5, one_smul] at h1
          exact h1
        have h3 : pu = (τ:ℝ)⁻¹ • qv := by
          have h4 := congrArg (fun z : V3 => (τ:ℝ)⁻¹ • z) h2
          rw [inv_smul_smul₀ hτp.ne'] at h4
          exact h4.symm
        exact hcol (cf4_collinear_mk_smul (τ:ℝ)⁻¹ h3)
      have hpuexp : pu = ((1 - σ) / τ) • qv + (σ / τ) • qw := by
        have h2 := congrArg (fun z : V3 => (τ:ℝ)⁻¹ • z) hcr
        rw [inv_smul_smul₀ hτp.ne', smul_add, smul_smul, smul_smul] at h2
        field_simp at h2
        exact h2.symm
      obtain ⟨a, b, ha, hb2, hgp⟩ :=
        (affGe_0_2_char hqv hpu hqvp (g t)).1 (hgcone hcol t ht)
      have hd1p : 0 ≤ (1 - σ) / τ := div_nonneg (by linarith : 0 ≤ 1 - σ) hτp.le
      have hd2p : 0 ≤ σ / τ := div_nonneg hσ0 hτp.le
      have hmem : g t ∈ affGe {0} ({qv, qw} : Set V3) :=
        (affGe_0_2_char hqv hqw hqvw (g t)).2 ⟨a + b * ((1 - σ) / τ), b * (σ / τ),
          by nlinarith [ha, hb2, hd1p], by nlinarith [hb2, hd2p],
          by rw [hgp, hpuexp]; module⟩
      exact cf4_rotation_dist_decrease hqv hqw hmem (hgprop t).1
  · -- 穿越不变量：aff_ge_inter_segments 传递
    intro t ht
    exact cf4_aff_ge_inter_segments hcol (hgcone hcol t ht) hcrossray

/-- HOL `segment_inter_conv`（CKQOWSA_4.hl:3266-3378）：锥交 + 投影段-射线穿越 ⟹
凸包交。证法：交点 x 的双表示给恒等式 u•(v1−v2) + u'•(v3−v2) = t4•d + (1−t2−t4)(−v2)，
投影到 d⊥ 后与投影段穿越点的 dot 方程联立（两侧参数同为 v1·n/(v1·n−v3·n)），
再由 pu ≠ 0 得 tp = 1−t2−t4 ≥ 0，x 以 (t2, t4) 入凸包。 -/
private theorem cf4_segment_inter_conv {v1 v2 v3 v4 n : V3}
    (hv2 : v2 ≠ 0) (hv4 : v4 ≠ 0) (h24 : v2 ≠ v4)
    (hpu : cf4Proj (v4 - v2) (-v2) ≠ 0)
    (hcross : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (h1n : inner ℝ v1 n < 0) (h3n : 0 < inner ℝ v3 n)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hproj : (segment ℝ (cf4Proj (v4 - v2) (v1 - v2)) (cf4Proj (v4 - v2) (v3 - v2)) ∩
        affGe {0} ({cf4Proj (v4 - v2) (-v2)} : Set V3)).Nonempty) :
    (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty := by
  have hd : v4 - v2 ≠ 0 := fun hcon => h24 (eq_of_sub_eq_zero hcon).symm
  have hdnn : inner ℝ (v4 - v2) n = 0 := by rw [inner_sub_left, h4n, h2n, sub_zero]
  have e1n : inner ℝ (v1 - v2) n = inner ℝ v1 n := by rw [inner_sub_left, h2n, sub_zero]
  have e3n : inner ℝ (v3 - v2) n = inner ℝ v3 n := by rw [inner_sub_left, h2n, sub_zero]
  have eun : inner ℝ (-v2) n = 0 := by rw [inner_neg_left, h2n, neg_zero]
  obtain ⟨x, hxseg, hxcone⟩ := hcross
  obtain ⟨u, u', hu, hu', huu, hxueq⟩ := hxseg
  obtain ⟨t2, t4, ht2, ht4, hxeq⟩ := (affGe_0_2_char hv2 hv4 h24 x).1 hxcone
  -- 恒等式 (A) 与其投影
  have iA : u • (v1 - v2) + u' • (v3 - v2)
      = t4 • (v4 - v2) + (1 - t2 - t4) • (-v2) := by
    have h1 : u • (v1 - v2) + u' • (v3 - v2)
        = (u • v1 + u' • v3) - (u + u') • v2 := by module
    rw [h1, huu, hxueq, hxeq]
    module
  have iProj : u • cf4Proj (v4 - v2) (v1 - v2) + u' • cf4Proj (v4 - v2) (v3 - v2)
      = (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2) := by
    have h0 : cf4Proj (v4 - v2) (v4 - v2) = 0 := cf4Proj_self hd
    have h := congrArg (cf4Proj (v4 - v2)) iA
    rw [cf4Proj_add, cf4Proj_smul, cf4Proj_smul, cf4Proj_add, cf4Proj_smul,
      cf4Proj_smul, h0, smul_zero, zero_add] at h
    exact h
  have keyA : u * inner ℝ v1 n + u' * inner ℝ v3 n = 0 := by
    have h := congrArg (fun z : V3 => inner ℝ z n) iProj
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      cf4Proj_dot_n hdnn, cf4Proj_dot_n hdnn, cf4Proj_dot_n hdnn, e1n, e3n, eun,
      mul_zero] at h
    linarith
  -- 投影段穿越点的 dot 方程
  obtain ⟨px, hpxseg, hpxray⟩ := hproj
  obtain ⟨up, up', hup, hup', hupu, hpxueq⟩ := hpxseg
  obtain ⟨tp, htp, hpxeq⟩ := (affGe_0_1_char _ _).1 hpxray
  have keyB : up * inner ℝ v1 n + up' * inner ℝ v3 n = 0 := by
    have h := congrArg (fun z : V3 => inner ℝ z n) hpxueq
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      cf4Proj_dot_n hdnn, cf4Proj_dot_n hdnn, e1n, e3n, hpxeq, real_inner_smul_left,
      cf4Proj_dot_n hdnn, eun, mul_zero] at h
    linarith
  -- 两侧参数一致（同解 v1·n/(v1·n − v3·n)）
  have hu_eq : u = up := by
    have h3 : (u - up) * (inner ℝ v1 n - inner ℝ v3 n) = 0 := by
      have h9 : (u - up) * (inner ℝ v1 n - inner ℝ v3 n)
          = (u * inner ℝ v1 n + u' * inner ℝ v3 n)
            - (up * inner ℝ v1 n + up' * inner ℝ v3 n) := by
        have h10 : (1:ℝ) - u = u' := by linarith
        have h11 : (1:ℝ) - up = up' := by linarith
        rw [← h10, ← h11]
        ring
      rw [h9, keyA, keyB]
      ring
    have hne : inner ℝ v1 n - inner ℝ v3 n ≠ 0 :=
      ne_of_lt (show inner ℝ v1 n - inner ℝ v3 n < 0 by linarith)
    have h4 : u - up = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · exact h5
      · exact absurd h5 hne
    linarith
  -- tp = 1 − t2 − t4 ≥ 0
  have hpxproj : px = (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2) := by
    have h2 : up' = u' := by linarith
    rw [← hpxueq, h2, hu_eq.symm, iProj]
  have htp_eq : tp = 1 - t2 - t4 := by
    have h6 : (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2)
        = tp • cf4Proj (v4 - v2) (-v2) := by
      rw [← hpxeq, hpxproj]
    have h7 : (1 - t2 - t4 - tp) • cf4Proj (v4 - v2) (-v2) = 0 := by
      have h8 : (1 - t2 - t4 - tp) • cf4Proj (v4 - v2) (-v2)
          = (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2)
            - tp • cf4Proj (v4 - v2) (-v2) := by module
      rw [h8, h6, sub_self]
    rcases smul_eq_zero.1 h7 with h9 | h9
    · linarith
    · exact absurd h9 hpu
  refine ⟨x, ⟨u, u', hu, hu', huu, hxueq⟩, cf4_smul_mem_convexHull3 ht2 ht4 ?_ hxeq.symm⟩
  linarith

/-- 勾股恒等式（⊥ d 的 y 与沿 d 的平移）：`‖y + a•d‖² = ‖y‖² + a²‖d‖²`。 -/
private theorem cf4_pyth_axis {d y : V3} (a : ℝ) (hyd : inner ℝ y d = 0) :
    ‖y + a • d‖ ^ 2 = ‖y‖ ^ 2 + a ^ 2 * ‖d‖ ^ 2 := by
  have h1 : ‖y + a • d‖ ^ 2 = inner ℝ (y + a • d) (y + a • d) :=
    (real_inner_self_eq_norm_sq _).symm
  rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm y d, hyd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- HOL `lemma_4_points_rotation2`（CKQOWSA_4.hl:3379-3813）：绕平移轴 v2 + ℝ(v4−v2)
转动 v1（保到 v2、v4 两点距离），把 ‖v1‖ 打到恰 2，交不变量换成凸包形。途经：
凸包分解（u, t2, t4）+ 分离法向（早应用于 v1）+ 残差正交分解（cf4Proj）+
checkpoint 旋转族（cf4_rotation_2_family）+ 平移距离双保（`cf4_pyth_axis`）+
`cf4_projection_dist_le`（‖f t‖ ≤ ‖v1‖ 与 dist(f t,v3) ≤ dist(v1,v3)）+
`cf4_ivt_first_dec`（‖·‖ 下穿 2 打靶）+ `cf4_continuous_lemma_aff_ge`
（交不变量传递，s 处存续）+ 分离法向（再应用于 f s）+ `cf4_segment_inter_conv` 收尾。 -/
private theorem cf4_rotation_2 {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty) :
    ∃ v1' : V3, v1' ∈ ballAnnulus ∧ ‖v1'‖ = 2 ∧ dist v1' v3 ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = dist v1 v4 ∧
      (segment ℝ v1' v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty := by
  -- §0 基本非退化
  have hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  have hd : v4 - v2 ≠ 0 := fun hcon => hv24 (eq_of_sub_eq_zero hcon).symm
  -- §1 凸包分解
  obtain ⟨x, hxseg, hxhull⟩ := hcross
  obtain ⟨u, u', hu, hu', huu, hxueq⟩ := id hxseg
  obtain ⟨t2, t4, ht2, ht4, hsum, hxeq⟩ :=
    cf4_mem_convexHull3 hv20 hv40 hv24 hxhull
  -- §2 锥形式 + 分离法向（早应用于 v1）
  have hxcone : x ∈ affGe {0} ({v2, v4} : Set V3) :=
    (affGe_0_2_char hv20 hv40 hv24 x).2 ⟨t2, t4, ht2, ht4, hxeq⟩
  obtain ⟨n, hn0, h2n, h4n, h1n, h3n⟩ :=
    cf4_separation_plane_4_points hb1 hb2 hb3 hb4 hd13l hd24l hd24 hd12 hd14 hd23 hd34
      ⟨x, hxseg, hxcone⟩
  -- §3 残差与 dot 事实
  have hdnn : inner ℝ (v4 - v2) n = 0 := by rw [inner_sub_left, h4n, h2n, sub_zero]
  have e1n : inner ℝ (v1 - v2) n = inner ℝ v1 n := by rw [inner_sub_left, h2n, sub_zero]
  have e3n : inner ℝ (v3 - v2) n = inner ℝ v3 n := by rw [inner_sub_left, h2n, sub_zero]
  have eun : inner ℝ (-v2) n = 0 := by rw [inner_neg_left, h2n, neg_zero]
  have hqv0 : cf4Proj (v4 - v2) (v1 - v2) ≠ 0 := by
    intro hzero
    have h1 : inner ℝ (cf4Proj (v4 - v2) (v1 - v2)) n = 0 := by
      rw [hzero, inner_zero_left]
    rw [cf4Proj_dot_n hdnn, e1n] at h1
    rw [h1] at h1n
    norm_num at h1n
  have hqw0 : cf4Proj (v4 - v2) (v3 - v2) ≠ 0 := by
    intro hzero
    have h1 : inner ℝ (cf4Proj (v4 - v2) (v3 - v2)) n = 0 := by
      rw [hzero, inner_zero_left]
    rw [cf4Proj_dot_n hdnn, e3n] at h1
    rw [h1] at h3n
    norm_num at h3n
  have hpu0 : cf4Proj (v4 - v2) (-v2) ≠ 0 := by
    intro hzero
    rw [cf4Proj] at hzero
    have hneg2 : -v2 = (inner ℝ (-v2) (v4 - v2) / ‖v4 - v2‖ ^ 2) • (v4 - v2) :=
      eq_of_sub_eq_zero hzero
    have h5 := congrArg (fun z : V3 => -z) hneg2
    rw [neg_neg, ← neg_smul] at h5
    obtain ⟨k, hk⟩ : ∃ k : ℝ, v2 = k • (v4 - v2) :=
      ⟨-(inner ℝ (-v2) (v4 - v2) / ‖v4 - v2‖ ^ 2), h5⟩
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, zero_smul] at hk
      exact hv20 hk
    · have h6 : (k:ℝ)⁻¹ • v2 = v4 - v2 := by
        have h6' := congrArg (fun z : V3 => (k:ℝ)⁻¹ • z) hk
        rw [inv_smul_smul₀ hk0] at h6'
        exact h6'
      apply hv24ne ((k:ℝ)⁻¹ + 1)
      have h8 : (k:ℝ)⁻¹ • v2 + v2 = v4 := by rw [h6]; module
      calc v4 = (k:ℝ)⁻¹ • v2 + v2 := h8.symm
        _ = ((k:ℝ)⁻¹ + 1) • v2 := by module
  have hcolqp : ¬ Collinear ℝ (insert (0:V3)
      ({cf4Proj (v4 - v2) (v1 - v2), cf4Proj (v4 - v2) (-v2)} : Set V3)) := by
    intro hcoll
    obtain ⟨c, hc⟩ := cf4_collinear_smul hqv0 hcoll
    have h1 : inner ℝ (cf4Proj (v4 - v2) (-v2)) n
        = c * inner ℝ (cf4Proj (v4 - v2) (v1 - v2)) n := by
      rw [hc, real_inner_smul_left]
    rw [cf4Proj_dot_n hdnn, cf4Proj_dot_n hdnn, eun, e1n] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · rw [h3, zero_smul] at hc
      exact hpu0 hc
    · rw [h3] at h1n
      norm_num at h1n
  -- §4 恒等式 (A) 与其投影（checkpoint 的 segment 穿越）
  have iA : u • (v1 - v2) + u' • (v3 - v2)
      = t4 • (v4 - v2) + (1 - t2 - t4) • (-v2) := by
    have h1 : u • (v1 - v2) + u' • (v3 - v2)
        = (u • v1 + u' • v3) - (u + u') • v2 := by module
    rw [h1, huu, hxueq, hxeq]
    module
  have iProj : u • cf4Proj (v4 - v2) (v1 - v2) + u' • cf4Proj (v4 - v2) (v3 - v2)
      = (1 - t2 - t4) • cf4Proj (v4 - v2) (-v2) := by
    have h0 : cf4Proj (v4 - v2) (v4 - v2) = 0 := cf4Proj_self hd
    have h := congrArg (cf4Proj (v4 - v2)) iA
    rw [cf4Proj_add, cf4Proj_smul, cf4Proj_smul, cf4Proj_add, cf4Proj_smul,
      cf4Proj_smul, h0, smul_zero, zero_add] at h
    exact h
  -- §5 checkpoint 旋转族
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdistp, hgdistq, hgcross⟩ :=
    cf4_rotation_2_family (d := v4 - v2) hd hqv0 hqw0 hpu0 cf4Proj_orth cf4Proj_orth
      cf4Proj_orth hcolqp
      ⟨u', 1 - t2 - t4, hu', by linarith, by linarith, by
        rw [show (1:ℝ) - u' = u from by linarith]
        exact iProj⟩
  -- §6 f 的定义与基本性质（平移 + 距离双保 + W2a 两界）
  obtain ⟨lam, hlamv, hlamlam⟩ : ∃ lam : ℝ,
      lam • (v4 - v2) + cf4Proj (v4 - v2) (v1 - v2) = v1 - v2 ∧
      lam = inner ℝ (v1 - v2) (v4 - v2) / ‖v4 - v2‖ ^ 2 :=
    ⟨inner ℝ (v1 - v2) (v4 - v2) / ‖v4 - v2‖ ^ 2, by rw [cf4Proj]; module, rfl⟩
  have hfcont : Continuous (fun t => g t + lam • (v4 - v2) + v2) := by fun_prop
  have hf0 : g 0 + lam • (v4 - v2) + v2 = v1 := by
    rw [hg0]
    have h2 : cf4Proj (v4 - v2) (v1 - v2) + lam • (v4 - v2)
        = lam • (v4 - v2) + cf4Proj (v4 - v2) (v1 - v2) := add_comm _ _
    have h3 : lam • (v4 - v2) + cf4Proj (v4 - v2) (v1 - v2) + v2 = v1 := by
      rw [hlamv]
      module
    rw [h2, h3]
  have hf1n : inner ℝ (g 1 + lam • (v4 - v2) + v2) n = 0 := by
    rw [hg1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      cf4Proj_dot_n hdnn, eun, hdnn, h2n]
    ring
  have hdist2 : ∀ t, dist (g t + lam • (v4 - v2) + v2) v2 = dist v1 v2 := by
    intro t
    refine sq_eq_sq₀ dist_nonneg dist_nonneg |>.1 ?_
    have e1 : dist (g t + lam • (v4 - v2) + v2) v2 = ‖g t + lam • (v4 - v2)‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      module
    have e2 : dist v1 v2 = ‖cf4Proj (v4 - v2) (v1 - v2) + lam • (v4 - v2)‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      nth_rewrite 1 [← hlamv]
      module
    rw [e1, e2, cf4_pyth_axis lam ((hgprop t).2), cf4_pyth_axis lam cf4Proj_orth,
      (hgprop t).1]
  have hdist4 : ∀ t, dist (g t + lam • (v4 - v2) + v2) v4 = dist v1 v4 := by
    intro t
    refine sq_eq_sq₀ dist_nonneg dist_nonneg |>.1 ?_
    have e1 : dist (g t + lam • (v4 - v2) + v2) v4 = ‖g t + (lam - 1) • (v4 - v2)‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      module
    have e2 : dist v1 v4 = ‖cf4Proj (v4 - v2) (v1 - v2) + (lam - 1) • (v4 - v2)‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      have h9 : v1 - v4
          = lam • (v4 - v2) + cf4Proj (v4 - v2) (v1 - v2) - (v4 - v2) := by
        rw [hlamv]
        module
      rw [h9]
      module
    rw [e1, e2, cf4_pyth_axis (lam - 1) ((hgprop t).2),
      cf4_pyth_axis (lam - 1) cf4Proj_orth, (hgprop t).1]
  have hnormub : ∀ t ∈ Set.Icc 0 1,
      ‖g t + lam • (v4 - v2) + v2‖ ≤ ‖v1‖ := by
    intro t ht
    have h3 := cf4_projection_dist_le hd (hgprop t).2 (hgdistp t ht)
    rw [← hlamlam] at h3
    have h4 : ‖g t + lam • (v4 - v2) + v2‖
        = dist (g t + lam • (v4 - v2)) (-v2) := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      module
    have h5 : dist (v1 - v2) (-v2) = ‖v1‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      module
    rw [h4]
    exact le_trans h3 h5.le
  have hdist3 : ∀ t ∈ Set.Icc 0 1,
      dist (g t + lam • (v4 - v2) + v2) v3 ≤ 2 * h0 := by
    intro t ht
    have h3 := cf4_projection_dist_le hd (hgprop t).2 (hgdistq t ht)
    rw [← hlamlam] at h3
    have h4 : dist (g t + lam • (v4 - v2) + v2) v3
        = dist (g t + lam • (v4 - v2)) (v3 - v2) := by
      rw [dist_eq_norm, dist_eq_norm]
      refine congrArg norm ?_
      module
    have h5 : dist (v1 - v2) (v3 - v2) = dist v1 v3 := by
      rw [dist_eq_norm, dist_eq_norm]
      refine congrArg norm ?_
      module
    rw [h4]
    exact le_trans h3 (le_trans h5.le hd13l)
  -- §7 情形 A（全程 ‖f t‖ ≥ 2）反证
  have hba : ∀ t ∈ Set.Icc 0 1, 2 ≤ ‖g t + lam • (v4 - v2) + v2‖ →
      g t + lam • (v4 - v2) + v2 ∈ ballAnnulus := by
    intro t ht h2
    obtain ⟨hz1, hz2⟩ := inBallAnnulus hb1
    exact cf4_ballAnnulus_mk (le_trans (hnormub t ht) hz2) h2
  have hnb_gen : ∀ t ∈ Set.Icc 0 1, 2 ≤ ‖g t + lam • (v4 - v2) + v2‖ →
      (0:V3) ∉ segment ℝ (g t + lam • (v4 - v2) + v2) v3 := fun t ht h2 =>
    cf4_not_between_estd (hba t ht h2) hb3 (hdist3 t ht)
  have hstart : (segment ℝ (g 0 + lam • (v4 - v2) + v2) v3
      ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
    rw [hf0]
    exact ⟨x, hxseg, hxcone⟩
  by_cases hall2 : ∀ t ∈ Set.Icc 0 1, 2 ≤ ‖g t + lam • (v4 - v2) + v2‖
  · exfalso
    rcases cf4_continuous_lemma_aff_ge (v1 := v2) (v2 := v4) (w := v3)
        (fun t => g t + lam • (v4 - v2) + v2) 1 (by norm_num) hfcont.continuousOn
        hstart (fun t ht => hnb_gen t ht (hall2 t ht)) hcol with
      hall | ⟨x0, hx00, hx01, hallx, hdisj⟩
    · -- 全程有交：f 1 · n = 0 ⟹ f 1 ∈ 锥（cf4_segment_inter_aff_ge_ends）⟹ L3PF
      obtain ⟨x1, hx1seg, hx1cone⟩ := hall 1 (Set.mem_Icc.2 ⟨zero_le_one, le_refl 1⟩)
      exact LEMMA_3_POINTS_FINAL (v1 := v2) (v2 := v4)
        (v3 := g 1 + lam • (v4 - v2) + v2)
        (cf4_segment_inter_aff_ge_ends (v1 := v2) (v2 := v4) hv20 hv40 hv24 h2n h4n
          hf1n (ne_of_gt h3n) ⟨x1, hx1seg, hx1cone⟩)
        hb2 hb4
        (hba 1 (Set.mem_Icc.2 ⟨zero_le_one, le_refl 1⟩)
          (hall2 1 (Set.mem_Icc.2 ⟨zero_le_one, le_refl 1⟩))) hd24l
        (by rw [dist_comm, hdist2]; exact hd12)
        (by rw [dist_comm, hdist4]; exact hd14)
    · -- 首穿支三支 L3PF 排空
      have hfx0 : 2 ≤ ‖g x0 + lam • (v4 - v2) + v2‖ :=
        hall2 x0 (Set.mem_Icc.2 ⟨hx00, hx01⟩)
      rcases hdisj with hd1 | hd2 | hd3
      · exact LEMMA_3_POINTS_FINAL (v1 := v2) (v2 := v4)
          (v3 := g x0 + lam • (v4 - v2) + v2) hd1 hb2 hb4
          (hba x0 (Set.mem_Icc.2 ⟨hx00, hx01⟩) hfx0) hd24l
          (by rw [dist_comm, hdist2]; exact hd12)
          (by rw [dist_comm, hdist4]; exact hd14)
      · exact LEMMA_3_POINTS_FINAL (v1 := g x0 + lam • (v4 - v2) + v2) (v2 := v3)
          (v3 := v2) hd2 (hba x0 (Set.mem_Icc.2 ⟨hx00, hx01⟩) hfx0) hb3 hb2
          (hdist3 x0 (Set.mem_Icc.2 ⟨hx00, hx01⟩))
          (by rw [hdist2]; exact hd12) (by rw [dist_comm]; exact hd23)
      · exact LEMMA_3_POINTS_FINAL (v1 := g x0 + lam • (v4 - v2) + v2) (v2 := v3)
          (v3 := v4) hd3 (hba x0 (Set.mem_Icc.2 ⟨hx00, hx01⟩) hfx0) hb3 hb4
          (hdist3 x0 (Set.mem_Icc.2 ⟨hx00, hx01⟩))
          (by rw [hdist4]; exact hd14) hd34
  -- §8 IVT：‖f·‖ 下穿 2 打靶 s
  push_neg at hall2
  obtain ⟨h, hhI, hhl⟩ := hall2
  obtain ⟨s, hs0, hsh, hsn, hsl⟩ :=
    cf4_ivt_first_dec (fun t => ‖g t + lam • (v4 - v2) + v2‖) 2 h hhI.1
      ((hfcont.norm).continuousOn) (by rw [hf0]; exact (inBallAnnulus hb1).1)
      (le_of_lt hhl)
  have hs1 : s ≤ 1 := le_trans hsh hhI.2
  -- §9 continuous_lemma 在 h := s：好分支存续、首穿支排空
  have hge2 : ∀ t ∈ Set.Icc 0 s, 2 ≤ ‖g t + lam • (v4 - v2) + v2‖ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · rw [heq]
      exact le_of_eq hsn.symm
    · exact le_of_lt (hsl t ⟨ht.1, hlt⟩)
  have hbas : ∀ t ∈ Set.Icc 0 s, g t + lam • (v4 - v2) + v2 ∈ ballAnnulus := by
    intro t ht
    exact hba t (Set.mem_Icc.2 ⟨ht.1, le_trans ht.2 hs1⟩) (hge2 t ht)
  rcases cf4_continuous_lemma_aff_ge (v1 := v2) (v2 := v4) (w := v3)
      (fun t => g t + lam • (v4 - v2) + v2) s hs0
      (hfcont.continuousOn.mono (fun z hz => Set.mem_Icc.2 ⟨hz.1, le_trans hz.2 hs1⟩))
      hstart
      (fun t ht => hnb_gen t (Set.mem_Icc.2 ⟨ht.1, le_trans ht.2 hs1⟩) (hge2 t ht))
      hcol with
    hall | ⟨x0, hx00, hx01, hallx, hdisj⟩
  · -- 好分支：s 处存续交不变量
    obtain ⟨x1, hx1seg, hx1cone⟩ := hall s ⟨hs0, le_refl s⟩
    obtain ⟨n', hn0', h2n', h4n', hfsn, h3n'⟩ :=
      cf4_separation_plane_4_points (hbas s ⟨hs0, le_refl s⟩) hb2 hb3 hb4
        (hdist3 s (Set.mem_Icc.2 ⟨hs0, le_trans (le_refl s) hs1⟩)) hd24l hd24
        (by rw [hdist2]; exact hd12) (by rw [hdist4]; exact hd14) hd23 hd34
        ⟨x1, hx1seg, hx1cone⟩
    have hprojcross : (segment ℝ (cf4Proj (v4 - v2)
          (g s + lam • (v4 - v2) + v2 - v2)) (cf4Proj (v4 - v2) (v3 - v2))
        ∩ affGe {0} ({cf4Proj (v4 - v2) (-v2)} : Set V3)).Nonempty := by
      have h1 : cf4Proj (v4 - v2) (g s + lam • (v4 - v2) + v2 - v2) = g s := by
        have h0 : g s + lam • (v4 - v2) + v2 - v2 = g s + lam • (v4 - v2) := by module
        rw [h0, cf4Proj]
        have hd2p : (0:ℝ) < ‖v4 - v2‖ ^ 2 := pow_pos (norm_pos_iff.2 hd) 2
        have hd2n : ‖v4 - v2‖ ^ 2 ≠ 0 := ne_of_gt hd2p
        have h2 : inner ℝ (g s + lam • (v4 - v2)) (v4 - v2)
            = inner ℝ (g s) (v4 - v2) + lam * ‖v4 - v2‖ ^ 2 := by
          rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        rw [h2, (hgprop s).2, zero_add]
        have hexp : (lam * ‖v4 - v2‖ ^ 2) / ‖v4 - v2‖ ^ 2 = lam := by field_simp
        rw [hexp]
        module
      rw [h1]
      exact hgcross s (Set.mem_Icc.2 ⟨hs0, le_trans hsh hhI.2⟩)
    refine ⟨g s + lam • (v4 - v2) + v2, hbas s ⟨hs0, le_refl s⟩, hsn,
      hdist3 s (Set.mem_Icc.2 ⟨hs0, le_trans (le_refl s) hs1⟩), hdist2 s, hdist4 s, ?_⟩
    exact cf4_segment_inter_conv hv20 hv40 hv24 hpu0 ⟨x1, hx1seg, hx1cone⟩ hfsn h3n'
      h2n' h4n' hprojcross
  · exfalso
    -- 首穿支三支 L3PF 排空
    have hx01' : x0 ∈ Set.Icc 0 1 := ⟨hx00, le_trans hx01 hs1⟩
    have hfx0 : 2 ≤ ‖g x0 + lam • (v4 - v2) + v2‖ := hge2 x0 ⟨hx00, hx01⟩
    rcases hdisj with hd1 | hd2 | hd3
    · exact LEMMA_3_POINTS_FINAL (v1 := v2) (v2 := v4)
        (v3 := g x0 + lam • (v4 - v2) + v2) hd1 hb2 hb4 (hba x0 hx01' hfx0) hd24l
        (by rw [dist_comm, hdist2]; exact hd12)
        (by rw [dist_comm, hdist4]; exact hd14)
    · exact LEMMA_3_POINTS_FINAL (v1 := g x0 + lam • (v4 - v2) + v2) (v2 := v3)
        (v3 := v2) hd2 (hba x0 hx01' hfx0) hb3 hb2 (hdist3 x0 hx01')
        (by rw [hdist2]; exact hd12) (by rw [dist_comm]; exact hd23)
    · exact LEMMA_3_POINTS_FINAL (v1 := g x0 + lam • (v4 - v2) + v2) (v2 := v3)
        (v3 := v4) hd3 (hba x0 hx01' hfx0) hb3 hb4
        (hdist3 x0 hx01')
        (by rw [hdist4]; exact hd14) hd34


/-- HOL `lemma_4_points_rotation2_full`（CKQOWSA_4.hl:3814-3865）：rotation2 两次
（v1 绕平移轴打 ‖·‖ 恰 2、v3 绕同一轴打 ‖·‖ 恰 2），四条到 v2/v4 的距离全部原值保持，
交不变量换成锥形（凸包交点以 (s2, s4) 系数入锥）。 -/
private theorem cf4_rotation_2_full {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus) (hb3 : v3 ∈ ballAnnulus)
    (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd24 : 2 ≤ dist v2 v4)
    (hcross : (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty) :
    ∃ v1' v3' : V3, v1' ∈ ballAnnulus ∧ v3' ∈ ballAnnulus ∧ ‖v1'‖ = 2 ∧ ‖v3'‖ = 2 ∧
      dist v1' v3' ≤ 2 * h0 ∧
      dist v1' v2 = dist v1 v2 ∧ dist v1' v4 = dist v1 v4 ∧
      dist v2 v3' = dist v2 v3 ∧ dist v3' v4 = dist v3 v4 ∧
      (segment ℝ v1' v3' ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty := by
  have hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  obtain ⟨hv20, hv40, hv24ne⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hv24ne 1 (by rw [he, one_smul])
  -- 第 1 次：v1 绕平移轴
  obtain ⟨w1, hw1b, hw1n2, hw1d13, hw1d2, hw1d4, hw1cross⟩ :=
    cf4_rotation_2 hb1 hb2 hb3 hb4 hd13l hd24l hd12 hd14 hd23 hd34 hd24 hcross
  -- 第 2 次：v3 绕同一平移轴（w1 作对侧点）
  obtain ⟨w3, hw3b, hw3n2, hw3d13, hw3d2, hw3d4, hw3cross⟩ :=
    cf4_rotation_2 hb3 hb2 hw1b hb4
      (by rw [dist_comm]; exact hw1d13) hd24l (by rw [dist_comm]; exact hd23) hd34
      (by rw [dist_comm, hw1d2]; exact hd12)
      (by rw [hw1d4]; exact hd14)
      hd24
      (by rw [segment_symm]; exact hw1cross)
  refine ⟨w1, w3, hw1b, hw3b, hw1n2, hw3n2, ?_, hw1d2, hw1d4, ?_, hw3d4, ?_⟩
  · rw [dist_comm]
    exact hw3d13
  · rw [dist_comm v2 w3, hw3d2, dist_comm v3 v2]
  · -- 锥交：凸包交点提取系数入锥
    obtain ⟨y, hyseg, hyhull⟩ := hw3cross
    obtain ⟨s2, s4, hs2, hs4, hsum, hyeq2⟩ := cf4_mem_convexHull3 hv20 hv40 hv24 hyhull
    refine ⟨y, ?_, (affGe_0_2_char hv20 hv40 hv24 y).2 ⟨s2, s4, hs2, hs4, hyeq2⟩⟩
    rw [segment_symm]
    exact hyseg


/-! ## Four-Point Capstone: `etaY` Box Bound, Circumcenter Identity, and Contradiction

HOL provenance: `lemma_4_points_circumcenter` (`CKQOWSA_4.hl:3866-4027`),
`PARALLELOGRAM_LAW` (`:4028-4034`), `lemma_4_points_contradiction` (`:4035-4092`),
`ETA_Y_4_POINTS_INEQ` (`tame/Inequalities.hl:356-372`), and
`LEMMA_4_POINTS_FINAL` (`CKQOWSA_4.hl:4093-4096`). -/

/-- **W3a 核心**（HOL `ETA_Y_4_POINTS_INEQ` 的盒式内核，Inequalities.hl:356-372）：
`P a b c := (11/5)·upsX a b c − a·b·c` 在盒 `[4, 6.3504]³` 上非负
（`6.3504 = (2·h0)²`）。`P` 全对称且对每个变元是首项 −11/5 的凹二次，
凹函数最小值在端点 ⟹ 逐变量归结到 8 角点。单体重排恒等式（记 `D := 6.3504 − 4`）：
`D³·P(a,b,c) = Σ_角点 权重·P(角点) + (11/5)·D³·Σ_{u∈{a,b,c}} (u−4)(R−u)`
（由一维恒等式 `p(x) = 弦(x) + q(x−l)(r−x)` 三级迭代而得；ring 验证）。
权重与修正项全部非负、8 个角点值 `norm_num` 收口。 -/
private theorem cf4_etaP_box (a b c : ℝ) (ha : a ∈ Icc (4:ℝ) 6.3504)
    (hb : b ∈ Icc (4:ℝ) 6.3504) (hc : c ∈ Icc (4:ℝ) 6.3504) :
    0 ≤ (11 / 5) * upsX a b c - a * b * c := by
  have wa : 0 ≤ 6.3504 - a := by linarith [ha.2]
  have wap : 0 ≤ a - 4 := by linarith [ha.1]
  have wb : 0 ≤ 6.3504 - b := by linarith [hb.2]
  have wbp : 0 ≤ b - 4 := by linarith [hb.1]
  have wc : 0 ≤ 6.3504 - c := by linarith [hc.2]
  have wcp : 0 ≤ c - 4 := by linarith [hc.1]
  -- 8 个角点值（纯数值）
  have k1 : 0 ≤ (11 / 5) * upsX (4:ℝ) 4 4 - 4 * 4 * 4 := by norm_num [upsX]
  have k2 : 0 ≤ (11 / 5) * upsX (4:ℝ) 4 6.3504 - 4 * 4 * 6.3504 := by norm_num [upsX]
  have k3 : 0 ≤ (11 / 5) * upsX (4:ℝ) 6.3504 4 - 4 * 6.3504 * 4 := by norm_num [upsX]
  have k4 : 0 ≤ (11 / 5) * upsX (6.3504:ℝ) 4 4 - 6.3504 * 4 * 4 := by norm_num [upsX]
  have k5 : 0 ≤ (11 / 5) * upsX (4:ℝ) 6.3504 6.3504 - 4 * 6.3504 * 6.3504 := by
    norm_num [upsX]
  have k6 : 0 ≤ (11 / 5) * upsX (6.3504:ℝ) 4 6.3504 - 6.3504 * 4 * 6.3504 := by
    norm_num [upsX]
  have k7 : 0 ≤ (11 / 5) * upsX (6.3504:ℝ) 6.3504 4 - 6.3504 * 6.3504 * 4 := by
    norm_num [upsX]
  have k8 : 0 ≤ (11 / 5) * upsX (6.3504:ℝ) 6.3504 6.3504 - 6.3504 * 6.3504 * 6.3504 := by
    norm_num [upsX]
  -- 单体插值恒等式（角点值在 simp only [upsX] 后全部折叠为数值系数）
  have key : (6.3504 - 4) ^ 3 * ((11 / 5) * upsX a b c - a * b * c)
      = (6.3504 - a) * (6.3504 - b) * (6.3504 - c)
          * ((11 / 5) * upsX (4:ℝ) 4 4 - 4 * 4 * 4)
      + (a - 4) * (6.3504 - b) * (6.3504 - c)
          * ((11 / 5) * upsX (6.3504:ℝ) 4 4 - 6.3504 * 4 * 4)
      + (6.3504 - a) * (b - 4) * (6.3504 - c)
          * ((11 / 5) * upsX (4:ℝ) 6.3504 4 - 4 * 6.3504 * 4)
      + (6.3504 - a) * (6.3504 - b) * (c - 4)
          * ((11 / 5) * upsX (4:ℝ) 4 6.3504 - 4 * 4 * 6.3504)
      + (a - 4) * (b - 4) * (6.3504 - c)
          * ((11 / 5) * upsX (6.3504:ℝ) 6.3504 4 - 6.3504 * 6.3504 * 4)
      + (a - 4) * (6.3504 - b) * (c - 4)
          * ((11 / 5) * upsX (6.3504:ℝ) 4 6.3504 - 6.3504 * 4 * 6.3504)
      + (6.3504 - a) * (b - 4) * (c - 4)
          * ((11 / 5) * upsX (4:ℝ) 6.3504 6.3504 - 4 * 6.3504 * 6.3504)
      + (a - 4) * (b - 4) * (c - 4)
          * ((11 / 5) * upsX (6.3504:ℝ) 6.3504 6.3504
            - 6.3504 * 6.3504 * 6.3504)
      + (11 / 5) * (6.3504 - 4) ^ 3
          * ((a - 4) * (6.3504 - a) + (b - 4) * (6.3504 - b)
            + (c - 4) * (6.3504 - c)) := by
    simp only [upsX]
    ring
  -- 角点项（权重 × 角点值，双双非负）
  have p1 : 0 ≤ (6.3504 - a) * (6.3504 - b) * (6.3504 - c)
      * ((11 / 5) * upsX (4:ℝ) 4 4 - 4 * 4 * 4) :=
    mul_nonneg (mul_nonneg (mul_nonneg wa wb) wc) k1
  have p2 : 0 ≤ (a - 4) * (6.3504 - b) * (6.3504 - c)
      * ((11 / 5) * upsX (6.3504:ℝ) 4 4 - 6.3504 * 4 * 4) :=
    mul_nonneg (mul_nonneg (mul_nonneg wap wb) wc) k4
  have p3 : 0 ≤ (6.3504 - a) * (b - 4) * (6.3504 - c)
      * ((11 / 5) * upsX (4:ℝ) 6.3504 4 - 4 * 6.3504 * 4) :=
    mul_nonneg (mul_nonneg (mul_nonneg wa wbp) wc) k3
  have p4 : 0 ≤ (6.3504 - a) * (6.3504 - b) * (c - 4)
      * ((11 / 5) * upsX (4:ℝ) 4 6.3504 - 4 * 4 * 6.3504) :=
    mul_nonneg (mul_nonneg (mul_nonneg wa wb) wcp) k2
  have p5 : 0 ≤ (a - 4) * (b - 4) * (6.3504 - c)
      * ((11 / 5) * upsX (6.3504:ℝ) 6.3504 4 - 6.3504 * 6.3504 * 4) :=
    mul_nonneg (mul_nonneg (mul_nonneg wap wbp) wc) k7
  have p6 : 0 ≤ (a - 4) * (6.3504 - b) * (c - 4)
      * ((11 / 5) * upsX (6.3504:ℝ) 4 6.3504 - 6.3504 * 4 * 6.3504) :=
    mul_nonneg (mul_nonneg (mul_nonneg wap wb) wcp) k6
  have p7 : 0 ≤ (6.3504 - a) * (b - 4) * (c - 4)
      * ((11 / 5) * upsX (4:ℝ) 6.3504 6.3504 - 4 * 6.3504 * 6.3504) :=
    mul_nonneg (mul_nonneg (mul_nonneg wa wbp) wcp) k5
  have p8 : 0 ≤ (a - 4) * (b - 4) * (c - 4)
      * ((11 / 5) * upsX (6.3504:ℝ) 6.3504 6.3504
        - 6.3504 * 6.3504 * 6.3504) :=
    mul_nonneg (mul_nonneg (mul_nonneg wap wbp) wcp) k8
  have corr : 0 ≤ (11 / 5) * (6.3504 - 4) ^ 3
      * ((a - 4) * (6.3504 - a) + (b - 4) * (6.3504 - b)
        + (c - 4) * (6.3504 - c)) := by
    have h1c : (0:ℝ) ≤ (11:ℝ) / 5 * ((6.3504:ℝ) - 4) ^ 3 := by norm_num
    have h2c : 0 ≤ (a - 4) * (6.3504 - a) := mul_nonneg wap wa
    have h3c : 0 ≤ (b - 4) * (6.3504 - b) := mul_nonneg wbp wb
    have h4c : 0 ≤ (c - 4) * (6.3504 - c) := mul_nonneg wcp wc
    exact mul_nonneg h1c (add_nonneg (add_nonneg h2c h3c) h4c)
  -- 收口：D³ > 0 消去因子
  have hd3 : (0:ℝ) < ((6.3504:ℝ) - 4) ^ 3 := by norm_num
  have hzero : 0 ≤ (6.3504 - 4) ^ 3 * ((11 / 5) * upsX a b c - a * b * c) := by
    linarith [key, p1, p2, p3, p4, p5, p6, p7, p8, corr]
  rcases lt_or_ge ((11 / 5) * upsX a b c - a * b * c) 0 with hneg | hge
  · exfalso
    have hmul : (6.3504 - 4) ^ 3 * ((11 / 5) * upsX a b c - a * b * c) < 0 := by
      have h1 := mul_lt_mul_of_pos_left hneg hd3
      rwa [mul_zero] at h1
    linarith
  · exact hge

/-- **W3a**（HOL `ETA_Y_4_POINTS_INEQ`，Inequalities.hl:356-372）：
`y₁, y₂, y₃ ∈ [2, 2·h0]` ⟹ `etaY y₁ y₂ y₃ ^ 2 ≤ 11 / 5`（= 2.2）。
x_i := y_i² ∈ [4, 6.3504]（mul_le_mul 两侧平方 + `2·h0 = 2.52`），盒不等式
x₁x₂x₃ ≤ (11/5)·upsX x₁x₂x₃（`cf4_etaP_box`），etaY² = x₁x₂x₃/upsX
（etaX/etaY 定义展开 + `Real.sqrt_sq`）。 -/
private theorem cf4_etaY_box (y1 y2 y3 : ℝ) (hy1 : y1 ∈ Icc (2:ℝ) (2 * h0))
    (hy2 : y2 ∈ Icc (2:ℝ) (2 * h0)) (hy3 : y3 ∈ Icc (2:ℝ) (2 * h0)) :
    etaY y1 y2 y3 ^ 2 ≤ 11 / 5 := by
  have hsq : (2:ℝ) * h0 * (2 * h0) = 6.3504 := by rw [two_h0]; norm_num
  have h1m : y1 * y1 ∈ Icc (4:ℝ) 6.3504 := by
    constructor
    · have h := le_trans (mul_le_mul_of_nonneg_left hy1.1 (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_right hy1.1 (le_trans (by norm_num : (0:ℝ) ≤ 2) hy1.1))
      norm_num at h
      exact h
    · have h := le_trans (mul_le_mul_of_nonneg_right hy1.2
          (le_trans (by norm_num : (0:ℝ) ≤ 2) hy1.1))
        (mul_le_mul_of_nonneg_left hy1.2 (by norm_num [h0]))
      rwa [hsq] at h
  have h2m : y2 * y2 ∈ Icc (4:ℝ) 6.3504 := by
    constructor
    · have h := le_trans (mul_le_mul_of_nonneg_left hy2.1 (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_right hy2.1 (le_trans (by norm_num : (0:ℝ) ≤ 2) hy2.1))
      norm_num at h
      exact h
    · have h := le_trans (mul_le_mul_of_nonneg_right hy2.2
          (le_trans (by norm_num : (0:ℝ) ≤ 2) hy2.1))
        (mul_le_mul_of_nonneg_left hy2.2 (by norm_num [h0]))
      rwa [hsq] at h
  have h3m : y3 * y3 ∈ Icc (4:ℝ) 6.3504 := by
    constructor
    · have h := le_trans (mul_le_mul_of_nonneg_left hy3.1 (by norm_num : (0:ℝ) ≤ 2))
        (mul_le_mul_of_nonneg_right hy3.1 (le_trans (by norm_num : (0:ℝ) ≤ 2) hy3.1))
      norm_num at h
      exact h
    · have h := le_trans (mul_le_mul_of_nonneg_right hy3.2
          (le_trans (by norm_num : (0:ℝ) ≤ 2) hy3.1))
        (mul_le_mul_of_nonneg_left hy3.2 (by norm_num [h0]))
      rwa [hsq] at h
  have hPpos : 0 < y1 * y1 * (y2 * y2) * (y3 * y3) :=
    mul_pos (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2:ℝ)) hy1.1)
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2:ℝ)) hy1.1))
      (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2:ℝ)) hy2.1)
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2:ℝ)) hy2.1)))
      (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2:ℝ)) hy3.1)
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < (2:ℝ)) hy3.1))
  have hbox : 0 ≤ (11 / 5) * upsX (y1 * y1) (y2 * y2) (y3 * y3)
      - y1 * y1 * (y2 * y2) * (y3 * y3) :=
    cf4_etaP_box (y1 * y1) (y2 * y2) (y3 * y3) h1m h2m h3m
  have hQpos : 0 < upsX (y1 * y1) (y2 * y2) (y3 * y3) := by
    by_contra hcon
    push_neg at hcon
    have h2 : (11 / 5) * upsX (y1 * y1) (y2 * y2) (y3 * y3) ≤ 0 := by
      calc (11 / 5) * upsX (y1 * y1) (y2 * y2) (y3 * y3)
          ≤ (11 / 5) * 0 := mul_le_mul_of_nonneg_left hcon (by norm_num)
        _ = 0 := by ring
    linarith
  have hdiv : y1 * y1 * (y2 * y2) * (y3 * y3)
      / upsX (y1 * y1) (y2 * y2) (y3 * y3) ≤ 11 / 5 := by
    rw [div_le_iff₀ hQpos]
    linarith
  have hetasq : etaY y1 y2 y3 ^ 2
      = y1 * y1 * (y2 * y2) * (y3 * y3)
        / upsX (y1 * y1) (y2 * y2) (y3 * y3) := by
    simp only [etaY, etaX]
    exact Real.sq_sqrt (div_nonneg hPpos.le hQpos.le)
  rwa [hetasq]

/-- **W3b**（HOL `lemma_4_points_circumcenter`，CKQOWSA_4.hl:3866-4027）：
`{0, v2, v4}` 非共线、segment[v1,v3] 穿锥 {v2,v4}、‖v1‖ = ‖v3‖ = 2、四条交叉
距离恰 2 ⟹ `‖v1 + v3‖ = 2·etaY ‖v2‖ ‖v4‖ (dist v2 v4)`（中点
`m := (v1+v3)/2` 为三角形 {0,v2,v4} 的外心，‖m‖ 即外接圆半径 = etaY 式）。

途径（对 HOL 的显式重排）：cf4_dot_of_dist2 ×4 ⟹ `m·v2 = ‖v2‖²/2`、
`m·v4 = ‖v4‖²/2`；交点 `x` 两种表示的内积比较给 `(4 − ⟨v1,v3⟩)·(u − u′) = 0`：
`u = u′` 主支 `m = x` 入锥；`⟨v1,v3⟩ = 4` 退化支经 cf4_norm_sq_sub 归零得
`v1 = v3` 仍 `m = x`。半径式：`m = s₂•v2 + s₄•v4` 与两条 dot 方程线性组合解出
`s₂·2g = b(a−cv)`、`s₄·2g = a(b−cv)`（`g := a·b − cv² > 0`，平行性由非共线
排除），得 `‖m‖²·4g = a·b·(a+b−2cv)`；`upsX a b (a+b−2cv) = 4g` 收口。 -/
private theorem cf4_4pts_circumcenter {v1 v2 v3 v4 : V3}
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)))
    (hseg : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hn1 : ‖v1‖ = 2) (hn3 : ‖v3‖ = 2)
    (hd12 : dist v1 v2 = 2) (hd14 : dist v1 v4 = 2)
    (hd32 : dist v3 v2 = 2) (hd34 : dist v3 v4 = 2) :
    ‖v1 + v3‖ = 2 * etaY ‖v2‖ ‖v4‖ (dist v2 v4) := by
  obtain ⟨hv20, hv40, hpar⟩ := cf4_not_collinear_smul hcol
  have hv24 : v2 ≠ v4 := fun he => hpar 1 (by rw [he, one_smul])
  -- 四条交叉距离的 dot 事实（HOL :3870-3882 首子目标，cf4_dot_of_dist2 ×4）
  have d12 := cf4_dot_of_dist2 hn1 hd12
  have d14 := cf4_dot_of_dist2 hn1 hd14
  have d32 := cf4_dot_of_dist2 hn3 hd32
  have d34 := cf4_dot_of_dist2 hn3 hd34
  -- 中点 m 与两条 dot 恒等式
  obtain ⟨m, hm⟩ : ∃ z : V3, z = ((1:ℝ) / 2) • (v1 + v3) := ⟨_, rfl⟩
  have hA2 : inner ℝ m v2 = ‖v2‖ ^ 2 / 2 := by
    rw [hm, real_inner_smul_left, inner_add_left, d12, d32]
    ring
  have hA4 : inner ℝ m v4 = ‖v4‖ ^ 2 / 2 := by
    rw [hm, real_inner_smul_left, inner_add_left, d14, d34]
    ring
  -- m 落锥：交点 x 的 segment 表示与锥表示的内积比较（HOL :3940-3990）
  obtain ⟨x, hxseg, hxcone⟩ := hseg
  obtain ⟨u, u', hu, hu', huu, hxeq⟩ := hxseg
  obtain ⟨t2, t4, ht2, ht4, hxc⟩ := (affGe_0_2_char hv20 hv40 hv24 x).1 hxcone
  have eX1 : inner ℝ x v1 = u * 4 + u' * inner ℝ v1 v3 := by
    rw [← hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn1, real_inner_comm v3 v1]
    ring
  have eX3 : inner ℝ x v3 = u * inner ℝ v1 v3 + u' * 4 := by
    rw [← hxeq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn3]
    ring
  have eC1 : inner ℝ x v1 = t2 * inner ℝ v2 v1 + t4 * inner ℝ v4 v1 := by
    rw [hxc, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have eC3 : inner ℝ x v3 = t2 * inner ℝ v2 v3 + t4 * inner ℝ v4 v3 := by
    rw [hxc, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hXX : inner ℝ x v1 = inner ℝ x v3 := by
    rw [eC1, eC3, real_inner_comm v1 v2, d12, real_inner_comm v1 v4, d14,
      real_inner_comm v3 v2, d32, real_inner_comm v3 v4, d34]
  have hkey : (4 - inner ℝ v1 v3) * (u - u') = 0 := by
    have h1 : inner ℝ x v1 - inner ℝ x v3 = (4 - inner ℝ v1 v3) * (u - u') := by
      rw [eX1, eX3]
      ring
    rw [← h1, hXX, sub_self]
  have hmcone : m ∈ affGe {0} ({v2, v4} : Set V3) := by
    rcases mul_eq_zero.1 hkey with hca | hcb
    · -- ⟨v1,v3⟩ = 4 退化支：v1 = v3（C–S 等号），仍 m = x
      have hAeq : inner ℝ v1 v3 = 4 := by linarith
      have hv13 : v1 = v3 := by
        have hzero : ‖v1 - v3‖ ^ 2 = 0 := by
          rw [cf4_norm_sq_sub, hn1, hn3, hAeq]
          ring
        exact eq_of_sub_eq_zero (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))
      have hxv1 : x = v1 := by
        rw [← hxeq, hv13, ← add_smul, huu, one_smul]
      have hmv1 : m = v1 := by
        rw [hm, hv13, smul_add, ← add_smul,
          show ((1:ℝ) / 2 + (1:ℝ) / 2) = 1 from by norm_num, one_smul]
      exact (affGe_0_2_char hv20 hv40 hv24 m).2
        ⟨t2, t4, ht2, ht4, by rw [hmv1, ← hxc, hxv1]⟩
    · -- u = u′ 主支：m = x = (1/2)•(v1+v3)
      have hcb' : u = u' := sub_eq_zero.1 hcb
      have hmx : m = x := by
        rw [hm, ← hxeq, ← hcb', ← smul_add,
          show u = (1:ℝ) / 2 from by linarith]
      exact (affGe_0_2_char hv20 hv40 hv24 m).2
        ⟨t2, t4, ht2, ht4, by rw [hmx]; exact hxc⟩
  -- 半径式：a := ‖v2‖², b := ‖v4‖², cv := ⟨v2,v4⟩, x3 := dist v2 v4²
  obtain ⟨a, ha⟩ : ∃ z, z = ‖v2‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ z, z = ‖v4‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ z, z = inner ℝ v2 v4 := ⟨_, rfl⟩
  obtain ⟨x3, hx3def⟩ : ∃ z, z = dist v2 v4 ^ 2 := ⟨_, rfl⟩
  have hn20 : ‖v2‖ ≠ 0 := fun he => hv20 (norm_eq_zero.1 he)
  have hn40 : ‖v4‖ ≠ 0 := fun he => hv40 (norm_eq_zero.1 he)
  have hap : 0 < a := by
    rw [ha, pow_two]
    exact mul_pos (lt_of_le_of_ne (norm_nonneg v2) (Ne.symm hn20))
      (lt_of_le_of_ne (norm_nonneg v2) (Ne.symm hn20))
  have hbp : 0 < b := by
    rw [hb, pow_two]
    exact mul_pos (lt_of_le_of_ne (norm_nonneg v4) (Ne.symm hn40))
      (lt_of_le_of_ne (norm_nonneg v4) (Ne.symm hn40))
  have hane : (a:ℝ) ≠ 0 := ne_of_gt hap
  -- x3 = a + b − 2·cv
  have hx3 : x3 = a + b - 2 * cv := by
    rw [hx3def, dist_eq_norm, cf4_norm_sq_sub, ← hcv, ← ha, ← hb]
    ring
  -- Gram 行列式 g := a·b − cv² > 0（缩放差向量恒等式，平行性由 hpar 排除）
  have hcomp3 : ‖(a:ℝ) • v4 - cv • v2‖ ^ 2 = a * (a * b - cv * cv) := by
    rw [cf4_norm_sq_sub]
    have e1 : ‖(a:ℝ) • v4‖ ^ 2 = a ^ 2 * b := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← hb]
    have e2 : ‖cv • v2‖ ^ 2 = cv ^ 2 * a := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← ha]
    have e3 : inner ℝ ((a:ℝ) • v4) (cv • v2) = a * cv * cv := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm v2 v4,
        ← hcv, mul_assoc]
    rw [e1, e3, e2]
    ring
  have hgg : 0 < a * b - cv * cv := by
    have hge : 0 ≤ a * b - cv * cv := by
      rcases lt_or_ge (a * b - cv * cv) 0 with hneg | hge0
      · exfalso
        have hsq : 0 ≤ ‖(a:ℝ) • v4 - cv • v2‖ ^ 2 := sq_nonneg _
        rw [hcomp3] at hsq
        have hneg' := mul_lt_mul_of_pos_left hneg hap
        rw [mul_zero] at hneg'
        linarith
      · exact hge0
    have hgne : a * b - cv * cv ≠ 0 := by
      intro h0
      have h2 : ‖(a:ℝ) • v4 - cv • v2‖ ^ 2 = 0 := by rw [hcomp3, h0, mul_zero]
      have h4 : (a:ℝ) • v4 - cv • v2 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 h2)
      have h6 : (a:ℝ) • v4 = cv • v2 := eq_of_sub_eq_zero h4
      -- v2 与 v4 平行 ⟹ 与线性无关矛盾（cf4_repr_unique 给 cv = 0 ∧ a = 0）
      have hlin : LinearIndependent ℝ ![v2, v4] := cf4_linearIndependent_pair hcol
      have hpair1 : (0:ℝ) • v2 + (a:ℝ) • v4 = cv • v2 := by
        rw [zero_smul, zero_add, h6]
      have hpair2 : cv • v2 + (0:ℝ) • v4 = cv • v2 := by
        rw [zero_smul, add_zero]
      exact hane (cf4_repr_unique hlin hpair1 hpair2).2
    exact lt_of_le_of_ne hge (Ne.symm hgne)
  -- m 的锥表示与两条 dot 方程
  obtain ⟨s2, s4, hs2, hs4, hme⟩ := (affGe_0_2_char hv20 hv40 hv24 m).1 hmcone
  have eq2 : s2 * a + s4 * cv = a / 2 := by
    have h1 : inner ℝ m v2 = s2 * inner ℝ v2 v2 + s4 * inner ℝ v4 v2 := by
      rw [hme, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hA2] at h1
    rw [real_inner_self_eq_norm_sq, ← ha] at h1
    rw [real_inner_comm v2 v4, ← hcv] at h1
    linarith
  have eq4 : s2 * cv + s4 * b = b / 2 := by
    have h1 : inner ℝ m v4 = s2 * inner ℝ v2 v4 + s4 * inner ℝ v4 v4 := by
      rw [hme, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [hA4] at h1
    rw [real_inner_self_eq_norm_sq, ← hb] at h1
    rw [← hcv] at h1
    linarith
  have eqm : ‖m‖ ^ 2 = s2 * (a / 2) + s4 * (b / 2) := by
    have h1 : inner ℝ m (s2 • v2 + s4 • v4) = s2 * (a / 2) + s4 * (b / 2) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hA2, ← ha, hA4, ← hb]
    rw [← hme] at h1
    rw [← real_inner_self_eq_norm_sq]
    exact h1
  -- 线性组合求解 s2、s4（2b·eq2 − 2cv·eq4 / 2a·eq4 − 2cv·eq2）
  have key1 : s2 * (2 * (a * b - cv * cv)) = b * (a - cv) := by
    linear_combination (2 * b) * eq2 - (2 * cv) * eq4
  have key2 : s4 * (2 * (a * b - cv * cv)) = a * (b - cv) := by
    linear_combination (2 * a) * eq4 - (2 * cv) * eq2
  have key3 : ‖m‖ ^ 2 * (4 * (a * b - cv * cv)) = a * b * x3 := by
    rw [eqm, hx3]
    linear_combination a * key1 + b * key2
  -- 收口：upsX a b x3 = 4g ⟹ ‖m‖² = a·b·x3 / upsX（= etaY²）
  have hups : upsX a b x3 = 4 * (a * b - cv * cv) := by
    rw [hx3]
    simp only [upsX]
    ring
  have hupspos : upsX a b x3 ≠ 0 := by
    rw [hups]
    exact ne_of_gt (mul_pos (by norm_num) hgg)
  have hsqm : ‖m‖ ^ 2 * upsX a b x3 = a * b * x3 := by
    rw [hups, key3]
  have hdiv : a * b * x3 / upsX a b x3 = ‖m‖ ^ 2 := by
    rw [div_eq_iff hupspos, hsqm]
  have hetasq : etaY ‖v2‖ ‖v4‖ (dist v2 v4) = ‖m‖ := by
    simp only [etaY, etaX]
    rw [show ‖v2‖ * ‖v2‖ = ‖v2‖ ^ 2 from (pow_two ‖v2‖).symm,
        show ‖v4‖ * ‖v4‖ = ‖v4‖ ^ 2 from (pow_two ‖v4‖).symm,
        show dist v2 v4 * dist v2 v4 = dist v2 v4 ^ 2 from (pow_two (dist v2 v4)).symm,
        ← ha, ← hb, ← hx3def, hdiv, Real.sqrt_sq (norm_nonneg m)]
  -- 终目标：‖v1+v3‖ = 2·‖m‖ = 2·etaY …
  have h2m : v1 + v3 = (2:ℝ) • m := by
    rw [hm, smul_smul, show (2:ℝ) * ((1:ℝ) / 2) = 1 from by norm_num, one_smul]
  rw [h2m, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2), hetasq]

/-- **W3c**（HOL `lemma_4_points_contradiction`，CKQOWSA_4.hl:4035-4092；
`PARALLELOGRAM_LAW` :4028-4034）：环带 v2、v4、`2 ≤ dist v2 v4 ≤ 2·h0`、
segment[v1,v3] 穿锥、‖v1‖ = ‖v3‖ = 2、四条交叉距离恰 2、dist v1 v3 ≤ 2·h0
⟹ False。平行四边形恒等式 `‖v1+v3‖² + ‖v1−v3‖² = 2(‖v1‖²+‖v3‖²) = 16`，
W3b 给 `‖v1+v3‖² = 4·etaY²`、W3a 给 `etaY² ≤ 11/5`、dist² ≤ (2·h0)² = 6.3504：
`4·(11/5) + 6.3504 = 15.1504 < 16` 矛盾。 -/
theorem cf4_4_points_contradiction {v1 v2 v3 v4 : V3}
    (hb2 : v2 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (hd24l : dist v2 v4 ≤ 2 * h0) (hd24 : 2 ≤ dist v2 v4)
    (hseg : (segment ℝ v1 v3 ∩ affGe {0} ({v2, v4} : Set V3)).Nonempty)
    (hn1 : ‖v1‖ = 2) (hn3 : ‖v3‖ = 2)
    (hd12 : dist v1 v2 = 2) (hd14 : dist v1 v4 = 2)
    (hd32 : dist v3 v2 = 2) (hd34 : dist v3 v4 = 2)
    (hd13l : dist v1 v3 ≤ 2 * h0) : False := by
  have hcol : ¬ Collinear ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    estd_non_collinear_lemma hb2 hb4 hd24 hd24l
  have hcc := cf4_4pts_circumcenter hcol hseg hn1 hn3 hd12 hd14 hd32 hd34
  obtain ⟨hv2, hv2u⟩ := inBallAnnulus hb2
  obtain ⟨hv4, hv4u⟩ := inBallAnnulus hb4
  have hbox := cf4_etaY_box ‖v2‖ ‖v4‖ (dist v2 v4) ⟨hv2, hv2u⟩ ⟨hv4, hv4u⟩
    ⟨hd24, hd24l⟩
  have h1 : ‖v1 + v3‖ ^ 2 ≤ 4 * (11 / 5) := by
    rw [hcc, show (2 * etaY ‖v2‖ ‖v4‖ (dist v2 v4)) ^ 2
      = 4 * (etaY ‖v2‖ ‖v4‖ (dist v2 v4)) ^ 2 from by ring]
    exact mul_le_mul_of_nonneg_left hbox (by norm_num)
  have hdn : dist v1 v3 = ‖v1 - v3‖ := dist_eq_norm v1 v3
  have h2 : ‖v1 - v3‖ ^ 2 ≤ 6.3504 := by
    have hd : ‖v1 - v3‖ ≤ 2 * h0 := by rw [← hdn]; exact hd13l
    have hs : ‖v1 - v3‖ * ‖v1 - v3‖ ≤ (2:ℝ) * h0 * (2 * h0) :=
      le_trans (mul_le_mul_of_nonneg_right hd (norm_nonneg (v1 - v3)))
        (mul_le_mul_of_nonneg_left hd (by norm_num [h0]))
    rw [← pow_two (‖v1 - v3‖), ← pow_two ((2:ℝ) * h0), two_h0] at hs
    norm_num at hs
    linarith
  have hpara : ‖v1 + v3‖ ^ 2 + ‖v1 - v3‖ ^ 2 = 16 := by
    have e1 : ‖v1 + v3‖ ^ 2 = ‖v1‖ ^ 2 + ‖v3‖ ^ 2 + 2 * inner ℝ v1 v3 := by
      rw [← real_inner_self_eq_norm_sq (v1 + v3), inner_add_left, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm v1 v3]
      ring
    have e2 := cf4_norm_sq_sub v1 v3
    have n1 : ‖v1‖ ^ 2 = 4 := by rw [hn1]; norm_num
    have n3 : ‖v3‖ ^ 2 = 4 := by rw [hn3]; norm_num
    linarith [e1, e2, n1, n3]
  have hle : ‖v1 + v3‖ ^ 2 + ‖v1 - v3‖ ^ 2 ≤ 4 * (11 / 5) + 6.3504 :=
    add_le_add h1 h2
  rw [hpara] at hle
  exact absurd hle (by norm_num)


/-- **W4 终件**（HOL `LEMMA_4_POINTS_FINAL`，CKQOWSA_4.hl:4093-4096）：环带中四点、
两组对边距离 ≤ 2·h0、六对距离 ≥ 2 ⟹ 双锥 `affGe {0} {v1,v3} ∩ affGe {0} {v2,v4}`
恰交于原点。装配四步（W3 交付 §5 的四步装配说明）：反设双锥交含非零点 p 后——
①`cf4_cone_inter_imp_segment_conv`（含 (v1,v3)↔(v2,v4) WLOG）把锥交换成
segment∩凸包形；②`cf4_rotation_2_full` 两次 rotation2 打 ‖·‖ 恰 2、四条交叉距
原值保持、穿凸包换成穿锥形；③`cf4_rotation_1_full` 四次 rotation1 把四条交叉距
打成恰 2（hd32 一处 `dist_comm` 定向）；④`cf4_4_points_contradiction` 收口为
False。 -/
theorem cf4_LEMMA_4_POINTS_FINAL {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus)
    (hb3 : v3 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd13 : 2 ≤ dist v1 v3) (hd24 : 2 ≤ dist v2 v4) :
    affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3) = {(0:V3)} := by
  -- 环带点非原点；对边距离 ≥ 2 给两对点互异（have 块内改写不伤外层假设）
  obtain ⟨ha1, -⟩ := inBallAnnulus hb1
  obtain ⟨ha2, -⟩ := inBallAnnulus hb2
  obtain ⟨ha3, -⟩ := inBallAnnulus hb3
  obtain ⟨ha4, -⟩ := inBallAnnulus hb4
  have hv1n : v1 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha1; norm_num at ha1
  have hv2n : v2 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha2; norm_num at ha2
  have hv3n : v3 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha3; norm_num at ha3
  have hv4n : v4 ≠ 0 := by
    intro h; rw [h, norm_zero] at ha4; norm_num at ha4
  have h13 : v1 ≠ v3 := by
    intro he; rw [he, dist_self] at hd13; norm_num at hd13
  have h24 : v2 ≠ v4 := by
    intro he; rw [he, dist_self] at hd24; norm_num at hd24
  ext p
  constructor
  · -- p ∈ 双锥交 ⟹ p = 0：反设 p ≠ 0，四步装配到 False
    rintro ⟨hp1, hp2⟩
    show p = (0:V3)
    by_contra hpn
    -- 步 1：锥交（非零点）⟹ segment∩凸包形（件 1，内含 WLOG 对换）
    obtain ⟨w1, w2, w3, w4, hw1b, hw2b, hw3b, hw4b, hw13l, hw24l, hw12, hw14, hw23,
      hw34, hw24, hcross⟩ :=
      cf4_cone_inter_imp_segment_conv hb1 hb2 hb3 hb4 h13 h24 hd13l hd24l hd12 hd14
        hd23 hd34 hd13 hd24 ⟨p, hpn, ⟨hp1, hp2⟩⟩
    -- 步 2：rotation2×2：‖·‖ 恰 2，四条交叉距原值保持，穿凸包换穿锥形
    obtain ⟨a1, a3, ha1b, ha3b, ha1n2, ha3n2, ha13l, ha12, ha14, ha23, ha34, hacross⟩ :=
      cf4_rotation_2_full hw1b hw2b hw3b hw4b hw13l hw24l hw12 hw14 hw23 hw34 hw24 hcross
    -- 步 3：rotation1×4：四条交叉距打成恰 2（距离用步 2 的原值保持桥接）
    obtain ⟨b1, b3, hb1c, hb3c, hb1n, hb3n, hb13l2, hb12, hb14, hb23, hb34, hbcross⟩ :=
      cf4_rotation_1_full ha1b hw2b ha3b hw4b ha13l hw24l
        (by rw [ha12]; exact hw12) (by rw [ha14]; exact hw14)
        (by rw [ha23]; exact hw23) (by rw [ha34]; exact hw34) hw24 hacross
    -- 步 4：终局矛盾（hd32 : dist b3 w2 = 2 经 dist_comm 定向）
    exact cf4_4_points_contradiction hw2b hw4b hw24l hw24 hbcross
      (hb1n.trans ha1n2) (hb3n.trans ha3n2) hb12 hb14
      (by rw [dist_comm]; exact hb23) hb34 hb13l2
  · -- 0 在两锥内：affGe_0_2_char 的零系数见证
    rintro rfl
    exact ⟨(affGe_0_2_char hv1n hv3n h13 (0:V3)).2 ⟨0, 0, le_refl 0, le_refl 0, by simp⟩,
      (affGe_0_2_char hv2n hv4n h24 (0:V3)).2 ⟨0, 0, le_refl 0, le_refl 0, by simp⟩⟩


end Kepler.Text.ContraFanDeep
