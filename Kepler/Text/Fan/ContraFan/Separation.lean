module

public import Kepler.Text.Fan.ContraFan.Basic

/-!
# Kepler.Text.Fan.ContraFan.Separation

Four-point cone-intersection reduction, separation-plane geometry, and axial
rotation lemmas for `LEMMA_4_POINTS_FINAL`, reusing `ContraFan.Basic` directly
without duplicating the three-point foundation.

HOL provenance: `tame/CKQOWSA_4.hl` (`separation_plane_4_points`, rotation family).
-/

@[expose] public section

set_option maxHeartbeats 800000

open Kepler.Geom
open Kepler.Text
open Kepler.Text.ContraFan
open Set Metric Classical

namespace Kepler.Text.ContraFanDeep

/-! ## Cone Intersection Implies Segment–Convex-Hull Intersection

HOL provenance: first subgoal of `LEMMA_4_POINTS_FINAL` (`CKQOWSA_4.hl:4093-4210`),
converting a nontrivial intersection of `affGe {0} {v1, v3}` and `affGe {0} {v2, v4}`
into a point in `segment ℝ v1 v3 ∩ convexHull ℝ {0, v2, v4}`. -/

/-- `CONVEX_HULL_3_ALT` 的易侧（显式凸组合属于凸包）：非负系数组
(a, b) 满足 a + b ≤ 1 时 `a•v2 + b•v4 ∈ convex hull {0, v2, v4}`。
两次 segment 嵌套：`z ∈ [0, (a/s)•v2 + (b/s)•v4]` 且中间点 ∈ `[v2,v4]` ⊆ hull
（`segment_subset_convexHull` + `convexHull_mono`；HOL 的方向是集合等式
`CONVEX_HULL_3_ALT`，CF-4a 只消费组合 ⟹ 成员一侧）。 -/
theorem cf4_smul_mem_convexHull3 {v2 v4 z : V3} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b ≤ 1) (hz : a • v2 + b • v4 = z) :
    z ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) := by
  have h0 : (0:V3) ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
    subset_convexHull _ _ (Set.mem_insert _ _)
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | habp
  · -- a = b = 0：z = 0
    have hab : a = 0 ∧ b = 0 := by
      have hab0' : a + b = 0 := hab0.symm
      rw [add_eq_zero_iff_of_nonneg ha hb] at hab0'
      exact hab0'
    rw [← hz, hab.1, hab.2, zero_smul, zero_smul, zero_add]
    exact h0
  · -- 一般情形：z ∈ [0, y]，y ∈ [v2,v4] ⊆ hull，hull 凸
    set s := a + b with hsd
    have hsp : s ≠ 0 := ne_of_gt habp
    have key : ∀ (x : V3) (c : ℝ), s • ((s⁻¹ * c) • x) = c • x := by
      intro x c
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hsp, one_mul]
    have hy : (s⁻¹ * a) • v2 + (s⁻¹ * b) • v4 ∈ segment ℝ v2 v4 := by
      refine ⟨s⁻¹ * a, s⁻¹ * b, mul_nonneg (inv_nonneg.2 habp.le) ha,
        mul_nonneg (inv_nonneg.2 habp.le) hb, ?_, rfl⟩
      rw [← mul_add, inv_mul_cancel₀ hsp]
    have hyH : (s⁻¹ * a) • v2 + (s⁻¹ * b) • v4
        ∈ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3)) :=
      segment_subset_convexHull (s := insert (0:V3) ({v2, v4} : Set V3))
        (by simp) (by simp) hy
    have hzseg : z ∈ segment ℝ (0:V3) ((s⁻¹ * a) • v2 + (s⁻¹ * b) • v4) := by
      refine ⟨1 - s, s, by linarith, habp.le, by ring, ?_⟩
      rw [smul_zero, zero_add, smul_add, key, key]
      exact hz
    exact Convex.segment_subset (convex_convexHull ℝ
      (insert (0:V3) ({v2, v4} : Set V3))) h0 hyH hzseg

/-- HOL `LEMMA_4_POINTS_FINAL` 第一个 SUBGOAL 的系数形（CKQOWSA_4.hl:4135-4185）：
p ≠ 0 的两锥表示 p = t1•v1 + t2•v3 = t1'•v2 + t2'•v4（系数全 ≥ 0）且
t1' + t2' ≤ t1 + t2 ⟹ segment[v1,v3] ∩ convex hull {0,v2,v4} ≠ ∅，
显式见证 `inv (t1+t2) • p`。 -/
private theorem cf4_segment_conv_aux {v1 v2 v3 v4 p : V3} (hp : p ≠ 0)
    {t1 t2 t1' t2' : ℝ} (h1 : 0 ≤ t1) (h2 : 0 ≤ t2) (h1' : 0 ≤ t1') (h2' : 0 ≤ t2')
    (he1 : t1 • v1 + t2 • v3 = p) (he2 : t1' • v2 + t2' • v4 = p)
    (hle : t1' + t2' ≤ t1 + t2) :
    (segment ℝ v1 v3 ∩ convexHull ℝ (insert (0:V3) ({v2, v4} : Set V3))).Nonempty := by
  have hs : 0 < t1 + t2 := by
    rcases lt_or_eq_of_le (add_nonneg h1 h2) with h | h
    · exact h
    · exfalso
      have hz : t1 + t2 = 0 := h.symm
      rw [add_eq_zero_iff_of_nonneg h1 h2] at hz
      rw [hz.1, hz.2, zero_smul, zero_smul, zero_add] at he1
      exact hp he1.symm
  have hsn : (0:ℝ) ≤ (t1 + t2)⁻¹ := inv_nonneg.2 hs.le
  have hsp : (t1 + t2)⁻¹ * (t1 + t2) = 1 := inv_mul_cancel₀ hs.ne'
  refine ⟨(t1 + t2)⁻¹ • p, ⟨(t1 + t2)⁻¹ * t1, (t1 + t2)⁻¹ * t2,
    mul_nonneg hsn h1, mul_nonneg hsn h2, by rw [← mul_add]; exact hsp, ?_⟩, ?_⟩
  · rw [← smul_smul, ← smul_smul, ← smul_add, he1]
  · refine cf4_smul_mem_convexHull3 (mul_nonneg hsn h1') (mul_nonneg hsn h2') ?_ ?_
    · have h1s : (t1 + t2)⁻¹ * (t1' + t2') ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left hle hsn) (le_of_eq hsp)
      rw [← mul_add]
      exact h1s
    · rw [← smul_smul, ← smul_smul, ← smul_add, he2]

/-- 件 1（CF-4a）：四点约束下，双锥 `affGe {0} {v1,v3} ∩ affGe {0} {v2,v4}`
含非零点 ⟹ 存在（可能整体对换 (v1,v3)↔(v2,v4) 的）四元组使
`segment [w1,w3] ∩ convex hull {0,w2,w4} ≠ ∅`。
HOL 锚点：CKQOWSA_4.hl:4116-4210（含 `ASM_CASES_TAC t1'+t2' <= t1+t2` 的
WLOG 对换，对换后由 `DIST_SYM` 复核各距离）。所有下游件（rotation2_full 等）
的假设清单在 (v1,v3)↔(v2,v4) 对换下不变，故此 ∃ 形即 HOL :4185 的 MP 形。 -/
theorem cf4_cone_inter_imp_segment_conv {v1 v2 v3 v4 : V3}
    (hb1 : v1 ∈ ballAnnulus) (hb2 : v2 ∈ ballAnnulus)
    (hb3 : v3 ∈ ballAnnulus) (hb4 : v4 ∈ ballAnnulus)
    (h13 : v1 ≠ v3) (h24 : v2 ≠ v4)
    (hd13l : dist v1 v3 ≤ 2 * h0) (hd24l : dist v2 v4 ≤ 2 * h0)
    (hd12 : 2 ≤ dist v1 v2) (hd14 : 2 ≤ dist v1 v4)
    (hd23 : 2 ≤ dist v2 v3) (hd34 : 2 ≤ dist v3 v4)
    (hd13 : 2 ≤ dist v1 v3) (hd24 : 2 ≤ dist v2 v4)
    (hp : ∃ p, p ≠ 0 ∧ p ∈ affGe {0} ({v1, v3} : Set V3) ∩ affGe {0} ({v2, v4} : Set V3)) :
    ∃ w1 w2 w3 w4 : V3,
      w1 ∈ ballAnnulus ∧ w2 ∈ ballAnnulus ∧ w3 ∈ ballAnnulus ∧ w4 ∈ ballAnnulus ∧
      dist w1 w3 ≤ 2 * h0 ∧ dist w2 w4 ≤ 2 * h0 ∧
      2 ≤ dist w1 w2 ∧ 2 ≤ dist w1 w4 ∧ 2 ≤ dist w2 w3 ∧ 2 ≤ dist w3 w4 ∧ 2 ≤ dist w2 w4 ∧
      (segment ℝ w1 w3 ∩ convexHull ℝ (insert (0:V3) ({w2, w4} : Set V3))).Nonempty := by
  obtain ⟨p, hpn, hp⟩ := hp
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
  obtain ⟨t1, t2, ht1, ht2, he1⟩ := (affGe_0_2_char hv1n hv3n h13 p).1 hp.1
  obtain ⟨t1', t2', ht1', ht2', he2⟩ := (affGe_0_2_char hv2n hv4n h24 p).1 hp.2
  rcases le_or_gt (t1' + t2') (t1 + t2) with hle | hlt
  · refine ⟨v1, v2, v3, v4, hb1, hb2, hb3, hb4, hd13l, hd24l, hd12, hd14, hd23, hd34,
      hd24, ?_⟩
    · exact cf4_segment_conv_aux hpn ht1 ht2 ht1' ht2' he1.symm he2.symm hle
  · -- WLOG 对换：(w1,w2,w3,w4) := (v2,v1,v4,v3)
    refine ⟨v2, v1, v4, v3, hb2, hb1, hb4, hb3, hd24l, hd13l, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_comm v2 v1]; exact hd12
    · exact hd23
    · exact hd14
    · rw [dist_comm v4 v3]; exact hd34
    · exact hd13
    · exact cf4_segment_conv_aux hpn ht1' ht2' ht1 ht2 he2.symm he1.symm hlt.le

/-! ## Separation Plane and Axial Rotation Lemmas

HOL provenance: `separation_plane_4_points` (`CKQOWSA_4.hl:2870-3003`),
`zero_not_between_estd`, `segment_inter_aff_ge_ends`, plane parameterization
`cf4_plane_repr`, and the axial rotation family (`cf4_rotation_lemma`,
`cf4_rotation_family_special`, `cf4_rotation_about_axis`). -/

/-- HOL `zero_not_between_estd`（CKQOWSA_4.hl:117-119）：annulus 中距离 ≤ 2h0
的两点，原点不落在线段上（HOL `between (vec 0) (v,w)` ⟿ 0 ∈ segment）。 -/
theorem cf4_not_between_estd {v w : V3} (hv : v ∈ ballAnnulus)
    (hw : w ∈ ballAnnulus) (hd : dist v w ≤ 2 * h0) : (0:V3) ∉ segment ℝ v w := by
  obtain ⟨hv2, -⟩ := inBallAnnulus hv
  obtain ⟨hw2, hwup⟩ := inBallAnnulus hw
  intro h0
  obtain ⟨a, b, ha, hb, hab, hvw⟩ := h0
  -- a • v + b • w = 0，a + b = 1：两端 > 0（否则端点为零），v = −(b/a)•w 反向
  have ha0 : 0 < a := by
    rcases lt_or_eq_of_le ha with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, zero_add] at hvw
      rcases smul_eq_zero.1 hvw with h' | h'
      · rw [← h, zero_add, h'] at hab
        norm_num at hab
      · rw [h', norm_zero] at hw2
        norm_num at hw2
  have hb0 : 0 < b := by
    rcases lt_or_eq_of_le hb with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero] at hvw
      rcases smul_eq_zero.1 hvw with h' | h'
      · rw [← h, add_zero, h'] at hab
        norm_num at hab
      · rw [h', norm_zero] at hv2
        norm_num at hv2
  have h1 : a • v = -(b • w) := eq_neg_iff_add_eq_zero.mpr hvw
  have hvw' : v = (-(b / a)) • w := by
    have h2 := congrArg (fun t : V3 => (a⁻¹) • t) h1
    rw [inv_smul_smul₀ ha0.ne', smul_neg, smul_smul] at h2
    have h3 : (a⁻¹ * b) = (b / a) := by field_simp
    rw [h2, h3, neg_smul]
  have hba : 0 < b / a := div_pos hb0 ha0
  have hnv : ‖v‖ = (b / a) * ‖w‖ := by
    rw [hvw', norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : (-(b / a)) < 0)]
    ring
  have hd1 : dist v w = (b / a) * ‖w‖ + ‖w‖ := by
    have h1' : dist v w = dist ((-(b / a)) • w) w := by rw [hvw']
    have h2' : dist ((-(b / a)) • w) w = ‖((-(b / a)) • w - w)‖ := dist_eq_norm _ _
    have h3' : (-(b / a)) • w - w = ((-(b / a) - 1)) • w := by module
    have h4' : ‖((-(b / a) - 1)) • w‖ = (b / a + 1) * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : (-(b / a) - 1) < 0)]
      ring
    have h5' : ‖((-(b / a)) • w)‖ = (b / a) * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : (-(b / a)) < 0)]
      ring
    rw [h1', h2', h3', h4']
    ring
  have h4 : (4:ℝ) ≤ dist v w := by rw [hd1, ← hnv]; linarith
  have h252 : (2:ℝ) * h0 = 2.52 := two_h0
  linarith

/-- HOL `zero_not_between`（CKQOWSA_4.hl:55-116）的结论形：0 ∉ segment[v,w]
⟹ 两端非零且异侧射线不相交（a < 0 < b ⟹ a•w ≠ b•v）。 -/
theorem cf4_zero_not_between {v w : V3} (h0 : (0:V3) ∉ segment ℝ v w) :
    v ≠ 0 ∧ w ≠ 0 ∧ ∀ a b : ℝ, a < 0 → 0 < b → a • w ≠ b • v := by
  refine ⟨fun he => h0 ?_, fun he => h0 ?_, ?_⟩
  · exact ⟨(1:ℝ), 0, by norm_num, by norm_num, by norm_num, by simp [he]⟩
  · exact ⟨0, (1:ℝ), by norm_num, by norm_num, by norm_num, by simp [he]⟩
  · intro a b ha hb hab
    -- hab : a • w = b • v（Ne 展开后的等式）；c := a/b < 0，v = c•w
    have hc : v = (a / b) • w := by
      have hb1 := congrArg (fun t : V3 => (b⁻¹) • t) hab
      rw [inv_smul_smul₀ hb.ne', smul_smul] at hb1
      rw [← hb1]
      field_simp
    apply h0
    have hnab : a / b < 0 := by rwa [div_lt_iff₀ hb, zero_mul]
    have hcpos : 0 < 1 - a / b := by linarith
    refine ⟨1 / (1 - a / b), -(a / b) / (1 - a / b),
      div_nonneg (by norm_num) (le_of_lt hcpos),
      div_nonneg (by linarith) (le_of_lt hcpos), ?_, ?_⟩
    · have hne : (1:ℝ) - a / b ≠ 0 := ne_of_gt hcpos
      have hkey : (1:ℝ) / (1 - a / b) + -(a / b) / (1 - a / b)
          = (1 - a / b) / (1 - a / b) := by
        rw [← add_div]
        ring
      rw [hkey, div_self hne]
    · rw [hc, smul_smul, ← add_smul]
      have hsc : (1 / (1 - a / b)) * (a / b) + (-(a / b) / (1 - a / b)) = 0 := by
        rw [div_mul_eq_mul_div, one_mul, neg_div, add_neg_cancel]
      rw [hsc, zero_smul]

/-- HOL `segment_inter_aff_ge_ends`（CKQOWSA_4.hl:373-407）：v 在平面 {x·n = 0}
内、w 不在、线段 [v,w] 穿锥 ⟹ v 在锥内（交点参数 u = 0）。 -/
theorem cf4_segment_inter_aff_ge_ends {v1 v2 v w n : V3}
    (h1 : v1 ≠ 0) (h2 : v2 ≠ 0) (h12 : v1 ≠ v2)
    (h1n : inner ℝ v1 n = 0) (h2n : inner ℝ v2 n = 0)
    (hvn : inner ℝ v n = 0) (hwn : inner ℝ w n ≠ 0)
    (hcross : (segment ℝ v w ∩ affGe {0} ({v1, v2} : Set V3)).Nonempty) :
    v ∈ affGe {0} ({v1, v2} : Set V3) := by
  obtain ⟨x, hxseg, hxcone⟩ := hcross
  obtain ⟨a, b, ha, hb, hab, hx⟩ := hxseg
  obtain ⟨t1, t2, ht1, ht2, hxc⟩ := (affGe_0_2_char h1 h2 h12 x).1 hxcone
  have hxin : inner ℝ x n = 0 := by
    rw [hxc, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1n, h2n]
    ring
  have hbin : inner ℝ x n = b * inner ℝ w n := by
    rw [← hx, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, mul_zero,
      zero_add]
  rw [hxin] at hbin
  have hb0 : b = 0 := by
    rcases mul_eq_zero.1 hbin.symm with h | h
    · exact h
    · exact absurd h hwn
  have ha1 : a = 1 := by rw [hb0, add_zero] at hab; exact hab
  have hxv : x = v := by
    rw [← hx, hb0, ha1, zero_smul, add_zero, one_smul]
  rw [← hxv]
  exact (affGe_0_2_char h1 h2 h12 x).2 ⟨t1, t2, ht1, ht2, hxc⟩

/-- `¬collinear {0,v,w}` 的展开：两端非零且 w 不在 v 的实倍数射线上
（HOL `COLLINEAR_LEMMA` 的组合形，CKQOWSA_4.hl:2916 处用法；
端点为零时三点集缩为两点集，用 `collinear_pair`）。 -/
theorem cf4_not_collinear_smul {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) :
    v ≠ 0 ∧ w ≠ 0 ∧ ∀ c : ℝ, w ≠ c • v := by
  have hv0 : v ≠ 0 := by
    intro he
    refine h ?_
    have hset : (insert (0:V3) ({v, w} : Set V3)) = ({0, w} : Set V3) := by
      rw [he]
      ext z
      simp
    rw [hset]
    exact collinear_pair ℝ (0:V3) w
  have hw0 : w ≠ 0 := by
    intro he
    refine h ?_
    have hset : (insert (0:V3) ({v, w} : Set V3)) = ({0, v} : Set V3) := by
      rw [he]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact collinear_pair ℝ (0:V3) v
  refine ⟨hv0, hw0, ?_⟩
  intro c hc
  refine h ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(0:V3), v, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | hx
  · exact ⟨0, by rw [zero_smul, vadd_eq_add, add_zero]⟩
  rcases hx with rfl | hx
  · exact ⟨1, by rw [one_smul, vadd_eq_add, add_zero]⟩
  · exact ⟨c, by rw [hx, hc, vadd_eq_add, add_zero]⟩

/-- 线性无关二元组（`¬collinear {0,v,w}` ⟹ `LinearIndependent ![v,w]`，
经 `LinearIndependent.pair_iff'`）。 -/
theorem cf4_linearIndependent_pair {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) : LinearIndependent ℝ ![v, w] := by
  obtain ⟨hv0, -, hc⟩ := cf4_not_collinear_smul h
  exact (LinearIndependent.pair_iff' hv0).2 fun a ha => hc a ha.symm

/-- 线性无关二元组下表示唯一（`LinearIndependent.pair_iff` 的直接推论）。 -/
theorem cf4_repr_unique {v w x : V3} (hindep : LinearIndependent ℝ ![v, w])
    {a b a' b' : ℝ} (h1 : a • v + b • w = x) (h2 : a' • v + b' • w = x) :
    a = a' ∧ b = b' := by
  have h3 : (a - a') • v + (b - b') • w = 0 := by
    have hstep : (a - a') • v + (b - b') • w
        = (a • v + b • w) - (a' • v + b' • w) := by module
    rw [hstep, h1, h2, sub_self]
  have h4 := LinearIndependent.pair_iff.1 hindep (a - a') (b - b') h3
  exact ⟨sub_eq_zero.mp h4.1, sub_eq_zero.mp h4.2⟩

/-- HOL `aff_ge_0_2_SUBSET`（CKQOWSA_4.hl:338-372）：锥 {a,b} 的两个成员生成的
锥含于原锥（系数双线性）。 -/
theorem cf4_cone_mono {a b v w : V3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    (hv : v ∈ affGe {0} ({a, b} : Set V3)) (hw : w ∈ affGe {0} ({a, b} : Set V3)) :
    affGe {0} ({v, w} : Set V3) ⊆ affGe {0} ({a, b} : Set V3) := by
  obtain ⟨t1, t2, ht1, ht2, hv'⟩ := (affGe_0_2_char ha hb hab v).1 hv
  obtain ⟨t3, t4, ht3, ht4, hw'⟩ := (affGe_0_2_char ha hb hab w).1 hw
  intro y hy
  obtain ⟨s1, s2, hs1, hs2, hy'⟩ := (affGe_0_2_char hv0 hw0 hvw y).1 hy
  refine (affGe_0_2_char ha hb hab y).2 ⟨s1 * t1 + s2 * t3, s1 * t2 + s2 * t4,
    by nlinarith, by nlinarith, ?_⟩
  rw [hy', hv', hw']
  module

/-- 线段中的点落在端点锥内（HOL 消费件 `in_segment_imp_in_aff_ge_0_2` 的形）。 -/
theorem cf4_segment_mem_cone {v w x : V3} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    (hx : x ∈ segment ℝ v w) : x ∈ affGe {0} ({v, w} : Set V3) := by
  obtain ⟨a, b, ha, hb, hab, hx'⟩ := hx
  exact (affGe_0_2_char hv hw hvw x).2 ⟨a, b, ha, hb, hx'.symm⟩

/-- V3 的 Pi 分量映射的注入性与数乘相容（WithLp 桥，供 cross 积件使用）。 -/
private theorem cf4_coe_inj {x y : V3} (h : (x : Fin 3 → ℝ) = (y : Fin 3 → ℝ)) : x = y := by
  rw [← WithLp.toLp_ofLp 2 x, ← WithLp.toLp_ofLp 2 y, h]

private theorem cf4_coe_smul (r : ℝ) (x : V3) :
    ((r • x : V3) : Fin 3 → ℝ) = r • ((x : V3) : Fin 3 → ℝ) :=
  WithLp.ofLp_smul (p := 2) r x

/-- V3 上的 cross 积（Pi 侧 `crossProduct` 经 WithLp 提升；HOL `CROSS`）。 -/
def cf4Cross (v w : V3) : V3 :=
  (WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)) : V3)

theorem cf4Cross_dot_left (v w : V3) : inner ℝ v (cf4Cross v w) = 0 := by
  rw [cf4Cross, inner_eq_dot, dot_toLp]
  exact dot_self_cross (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)

theorem cf4Cross_dot_right (v w : V3) : inner ℝ w (cf4Cross v w) = 0 := by
  rw [cf4Cross, inner_eq_dot, dot_toLp]
  exact dot_cross_self (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)

/-- HOL `CROSS_EQ_0` 的反向：非共线 ⟹ cross 积非零
（经 `crossProduct_ne_zero_iff_linearIndependent`，Pi 侧线性无关由
`LinearIndependent.pair_iff` + `cf4_not_collinear_smul` 的射线性直接验证）。 -/
theorem cf4Cross_ne_zero {v w : V3}
    (h : ¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3))) : cf4Cross v w ≠ 0 := by
  obtain ⟨hv0, hw0, hc⟩ := cf4_not_collinear_smul h
  have hindep : LinearIndependent ℝ ![(v : Fin 3 → ℝ), (w : Fin 3 → ℝ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    -- hst 是 Pi 侧方程；先转回 V3 侧
    have hv3 : (s • v + t • w : V3) = 0 := by
      apply cf4_coe_inj
      rw [WithLp.ofLp_add, cf4_coe_smul, cf4_coe_smul]
      simpa using hst
    rcases eq_or_ne s 0 with hs0 | hs0
    · -- s = 0：t • w = 0 ⟹ t = 0（t = 0 与本分支 t ≠ 0 矛盾）
      rw [hs0, zero_smul, zero_add, smul_eq_zero] at hv3
      rcases hv3 with h | h
      · exact ⟨hs0, h⟩
      · exact absurd h hw0
    · -- s ≠ 0：t = 0 时 v = 0 矛盾；t ≠ 0 时 w = −(s/t)•v 与 hc 矛盾
      rcases eq_or_ne t 0 with ht0 | ht0
      · rw [ht0, zero_smul, add_zero, smul_eq_zero] at hv3
        rcases hv3 with h | h
        · exact absurd h hs0
        · exact absurd h hv0
      · have hyw : w = (-(s / t)) • v := by
          have hst' : t • w = -(s • v) := eq_neg_iff_add_eq_zero.mpr
            (by rw [add_comm]; exact hv3)
          have h2 := congrArg (fun z : V3 => (t⁻¹) • z) hst'
          rw [inv_smul_smul₀ ht0, smul_neg, smul_smul] at h2
          have hsc : (t:ℝ)⁻¹ * s = s / t := by field_simp
          rw [h2, hsc, neg_smul]
        exact (hc (-(s / t)) hyw).elim
  intro hzero
  have hcne : crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ) ≠ 0 :=
    (crossProduct_ne_zero_iff_linearIndependent (v := (v : Fin 3 → ℝ))
      (w := (w : Fin 3 → ℝ))).mpr hindep
  have hcoe : ((cf4Cross v w : V3) : Fin 3 → ℝ)
      = crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ) := coe_toLp _
  rw [← hcoe, hzero] at hcne
  simpa using hcne

/-- 平面参数化（HOL `affine_hull_3_plane` :445-500 的显式化）：v2, v4 线性无关、
n ≠ 0、n ⊥ v2 ⊥ v4 时，x·n = 0 ⟹ x 可表为 v2, v4 的实系数组合。
途径：K := span{v2,v4}（finrank 2），n ∈ Kᗮ ⟹ Kᗮ = span{n}（finrank 计数），
x·n = 0 ⟹ x ∈ Kᗮᗮ = K（`Submodule.orthogonal_orthogonal`）。 -/
theorem cf4_plane_repr {v2 v4 n x : V3}
    (hindep : LinearIndependent ℝ ![v2, v4]) (hn : n ≠ 0)
    (h2n : inner ℝ v2 n = 0) (h4n : inner ℝ v4 n = 0)
    (hxn : inner ℝ x n = 0) : ∃ a b : ℝ, x = a • v2 + b • v4 := by
  have hKrank : Module.finrank ℝ (Submodule.span ℝ ({v2, v4} : Set V3)) = 2 := by
    have h1 : Submodule.span ℝ (Set.range ![v2, v4])
        = Submodule.span ℝ ({v2, v4} : Set V3) := by
      congr 1
      simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    rw [← h1, finrank_span_eq_card hindep]
    norm_num
  have hnK : n ∈ (Submodule.span ℝ ({v2, v4} : Set V3))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_span_pair] at hy
    obtain ⟨a, b, hy'⟩ := hy
    rw [← hy', inner_add_left, real_inner_smul_left, real_inner_smul_left, h2n, h4n]
    ring
  have hOrank : Module.finrank ℝ
      (Submodule.span ℝ ({v2, v4} : Set V3))ᗮ = 1 := by
    have hdim := Submodule.finrank_add_finrank_orthogonal
      (𝕜 := ℝ) (E := V3) (Submodule.span ℝ ({v2, v4} : Set V3))
    rw [hKrank] at hdim
    have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    linarith
  have hle : Submodule.span ℝ {n} ≤ (Submodule.span ℝ ({v2, v4} : Set V3))ᗮ := by
    intro y hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, hy'⟩ := hy
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [← hy', real_inner_smul_right,
      (Submodule.mem_orthogonal _ _).1 hnK z hz, mul_zero]
  have hKsp := Submodule.eq_of_le_of_finrank_le hle (by
    rw [hOrank, finrank_span_singleton hn])
  have hxJ : x ∈ ((Submodule.span ℝ ({v2, v4} : Set V3))ᗮ)ᗮ := by
    rw [← hKsp]
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, hy'⟩ := hy
    rw [← hy', real_inner_smul_left, real_inner_comm x n, hxn, mul_zero]
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_pair] at hxJ
  obtain ⟨a, b, hab⟩ := hxJ
  exact ⟨a, b, hab.symm⟩

/-- 范数平方差的展开。 -/
theorem cf4_norm_sq_sub (x y : V3) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (x - y), inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_comm y x, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

/-- 旋转不增对锥点的距离（HOL `rotation_dist_decrease_lemma` CKQOWSA_4.hl:624）：
u ∈ cone{v,w}、‖u‖ = ‖v‖ ⟹ dist(u,w) ≤ dist(v,w)。记 c := v·w、
g := u·w = t1c + t2‖w‖²，由模长约束 t2(t2‖w‖² + 2t1c) = ‖v‖²(1 − t1²) 得
g² − c² = (1 − t1²)(‖v‖²‖w‖² − c²)：t1 ≤ 1 时 c ≥ 0 ⟹ g ≥ 0 且 g² ≥ c²、
c < 0 ⟹ g ≥ t1c ≥ c；t1 > 1 时 c ≥ 0 ⟹ g ≥ t1c ≥ c、c < 0 ⟹ 若 g < c 则
g² > c² 矛盾。 -/
theorem cf4_rotation_dist_decrease {v w u : V3} (hv : v ≠ 0) (hw : w ≠ 0)
    (hcone : u ∈ affGe {0} ({v, w} : Set V3)) (hnorm : ‖u‖ = ‖v‖) :
    dist u w ≤ dist v w := by
  -- 证明骨架：u = t1•v + t2•w（t ≥ 0），模长约束给出
  --   t2(t2‖w‖² + 2t1c) = ‖v‖²(1 − t1²)（c := v·w），
  --   g² − c² = (1 − t1²)(‖v‖²‖w‖² − c²)（g := u·w = t1c + t2‖w‖²），
  --   ed(1−t1²) = d(t2²‖w‖² + 2t1t2c)（e := ‖v‖²，C–S 给 ed ≥ c²）。
  -- t1 ≤ 1：g² ≥ c² 且 (c ≥ 0 ⟹ g ≥ 0 ⟹ g ≥ c；c < 0 ⟹ g ≥ t1c ≥ c)；
  -- t1 > 1：g² ≤ c² 且 (c ≥ 0 ⟹ g ≥ t1c ≥ c；c ≤ 0 且 g < c ⟹ g² > c² 矛盾)。
  -- 最后 dist²(u,w) − dist²(v,w) = 2(c − g) ≤ 0。
  rcases eq_or_ne v w with hwv | hwv
  · -- v = w：{v,w} = {v}，u = t•v（t ≥ 0）且 ‖t•v‖ = ‖v‖ ⟹ t = 1 ⟹ u = v
    subst hwv
    rw [Set.pair_eq_singleton] at hcone
    obtain ⟨t, ht0, hu'⟩ := (affGe_0_1_char v u).1 hcone
    have hv2 : (0:ℝ) < ‖v‖ := norm_pos_iff.2 hv
    rw [hu', norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hnorm
    have ht1 : t = 1 := mul_right_cancel₀ hv2.ne' (by rw [one_mul]; exact hnorm)
    rw [hu', ht1, one_smul]
  · -- 主分支：二系数显式化 + 模长恒等式 + g²−c² 恒等式 + t1/c 符号四分
    obtain ⟨t1, t2, ht1, ht2, hu⟩ := (affGe_0_2_char hv hw hwv u).1 hcone
    set c := inner ℝ v w with hcd
    set d := ‖w‖ ^ 2 with hdd
    set e := ‖v‖ ^ 2 with hed
    have hd0 : (0:ℝ) ≤ d := by positivity
    have hun : ‖u‖ ^ 2 = e := by rw [hnorm, hed]
    have hunsq : inner ℝ u u = e := by rw [real_inner_self_eq_norm_sq, hun]
    have hg : inner ℝ u w = t1 * c + t2 * d := by
      rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, ← hcd, ← hdd]
    have hA : t2 * t2 * d + 2 * t1 * t2 * c + t1 * t1 * e = e := by
      have h4 : inner ℝ u u = t2 * t2 * d + 2 * t1 * t2 * c + t1 * t1 * e := by
        rw [hu, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm v w, ← hcd, ← hdd, ← hed]
        ring
      rw [hunsq] at h4
      exact h4.symm
    have hAd : t2 * t2 * (d * d) + 2 * t1 * t2 * c * d = e * (1 - t1 * t1) * d := by
      linear_combination d * hA
    have hid : inner ℝ u w * inner ℝ u w - c * c = (1 - t1 * t1) * (e * d - c * c) := by
      rw [hg]
      linear_combination hAd
    have habs : |c| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
    have h1 : (0:ℝ) ≤ ‖v‖ * ‖w‖ - |c| := by linarith
    have h2 : (0:ℝ) ≤ ‖v‖ * ‖w‖ + |c| := by
      linarith [norm_nonneg v, norm_nonneg w, abs_nonneg c]
    have h3 : (0:ℝ) ≤ (‖v‖ * ‖w‖ - |c|) * (‖v‖ * ‖w‖ + |c|) := mul_nonneg h1 h2
    have h4' : (0:ℝ) ≤ |c| * |c| - c * c := by
      have h5 : (0:ℝ) ≤ |c| - c := by
        rcases le_or_gt 0 c with hc | hc
        · rw [abs_of_nonneg hc]; linarith
        · rw [abs_of_neg hc]; linarith
      have h6 : (0:ℝ) ≤ |c| + c := by
        rcases le_or_gt 0 c with hc | hc
        · rw [abs_of_nonneg hc]; linarith
        · rw [abs_of_neg hc]; linarith
      nlinarith [mul_nonneg h5 h6]
    have hcs : (0:ℝ) ≤ e * d - c * c := by nlinarith [h3, h4']
    have hge : c ≤ inner ℝ u w := by
      rcases le_or_gt t1 1 with hle1 | hgt1
      · -- t1 ≤ 1：g² ≥ c²；(c < 0 ⟹ g ≥ t1c ≥ c；c ≥ 0 ⟹ g ≥ 0 且 g² ≥ c² ⟹ g ≥ c)
        have hsq1 : t1 * t1 ≤ 1 := by nlinarith [ht1, hle1]
        have hgd : (0:ℝ) ≤ inner ℝ u w * inner ℝ u w - c * c := by
          rw [hid]; exact mul_nonneg (by linarith) hcs
        rcases le_or_gt c 0 with hc0 | hc0
        · have hstep : c ≤ t1 * c := by nlinarith [hc0, hle1]
          have hg1 : t1 * c ≤ inner ℝ u w := by rw [hg]; nlinarith [ht2, hd0]
          linarith
        · have hg0 : (0:ℝ) ≤ inner ℝ u w := by rw [hg]; nlinarith [ht1, ht2, hc0, hd0]
          exact nonneg_le_nonneg_of_sq_le_sq hg0 (by linarith)
      · -- t1 > 1：g² ≤ c²；(c ≥ 0 ⟹ g ≥ t1c ≥ c；c ≤ 0 且 g < c ⟹ g² > c² 矛盾)
        have hge1 : (1:ℝ) ≤ t1 * t1 := by nlinarith
        have hgd2 : inner ℝ u w * inner ℝ u w - c * c ≤ 0 := by
          have h2' : (0:ℝ) ≤ (t1 * t1 - 1) * (e * d - c * c) :=
            mul_nonneg (by linarith) hcs
          rw [hid]
          nlinarith [h2']
        rcases le_or_gt c 0 with hc0 | hc0
        · by_contra hcon
          push_neg at hcon
          have hgc : inner ℝ u w + c < 0 := by linarith
          have hp1 : (0:ℝ) < c - inner ℝ u w := by linarith
          have hp2 : (c - inner ℝ u w) * (c + inner ℝ u w) < 0 := by nlinarith [hp1, hgc]
          have hp3 : (c - inner ℝ u w) * (c + inner ℝ u w)
              = c * c - inner ℝ u w * inner ℝ u w := by ring
          linarith
        · have hstep : c ≤ t1 * c := by nlinarith [hc0, hgt1]
          have hg1 : t1 * c ≤ inner ℝ u w := by rw [hg]; nlinarith [ht2, hd0]
          linarith
    -- g ≥ c ⟹ dist²(u,w) = e − 2g + d ≤ e − 2c + d = dist²(v,w)
    have hd1 : dist u w = ‖u - w‖ := dist_eq_norm u w
    have hd2 : dist v w = ‖v - w‖ := dist_eq_norm v w
    have e1 : ‖u - w‖ ^ 2 = e - 2 * inner ℝ u w + d := by rw [cf4_norm_sq_sub, hun, hdd]
    have e2 : ‖v - w‖ ^ 2 = e - 2 * c + d := by rw [cf4_norm_sq_sub, hed, ← hcd, hdd]
    have hsq : ‖u - w‖ ^ 2 ≤ ‖v - w‖ ^ 2 := by rw [e1, e2]; linarith
    refine nonneg_le_nonneg_of_sq_le_sq dist_nonneg ?_
    rw [hd1, hd2, ← pow_two, ← pow_two]
    exact hsq

/-- 系数换元：c > 0 时 cone{v,w} = cone{v, c•w}（HOL `aff_ge_eq_lemma`
CKQOWSA_3.hl:244，rotation_lemma_special 的末端归一化步骤）。 -/
private theorem cf4_aff_ge_eq_smul {v w : V3} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v ≠ w)
    {c : ℝ} (hvcw : v ≠ c • w) (hc : 0 < c) :
    affGe {0} ({v, c • w} : Set V3) = affGe {0} ({v, w} : Set V3) := by
  have hne : c • w ≠ 0 := by
    intro h
    have hw0 : w = 0 := by
      rw [← inv_smul_smul₀ (a := c) (x := w) (Ne.symm hc.ne), h, smul_zero]
    exact hw hw0
  ext y
  rw [affGe_0_2_char hv hw hvw y,
    affGe_0_2_char hv hne hvcw y]
  constructor
  · rintro ⟨t1, t2, ht1, ht2, rfl⟩
    exact ⟨t1, t2 * c, ht1, mul_nonneg ht2 hc.le, by rw [smul_smul]⟩
  · rintro ⟨t1, t2, ht1, ht2, rfl⟩
    exact ⟨t1, t2 / c, ht1, div_nonneg ht2 hc.le, by rw [smul_smul]; field_simp⟩

/-- HOL `rotation_lemma`（CKQOWSA_3.hl:828-1010）：非共线同范数对 (v, u) 的
连续圆弧。显式构造：φ := ∠(v,u) ∈ (0, π)（非共线 ⟹ sin φ > 0），
e := (sin φ)⁻¹•(u − cos φ•v)（⊥ v、‖e‖ = ‖v‖），
f t := cos(φ•t)•v + sin(φ•t)•e（2×2 旋转嵌入 span{v,e}）。
性质：f 0 = v、f 1 = u（sin φ•e = u − cos φ•v）、‖f t‖ = ‖v‖
（cos² + sin² = 1）、f t ∈ cone{v,u}（系数 sin(φ(1−t))/sinφ ≥ 0 与
sin(φt)/sinφ ≥ 0，φ(1−t) ∈ [0,π]）、连续。已闭合（Mathlib 侧
InnerProductGeometry.angle/cos_angle/sin_angle）。 -/
theorem cf4_rotation_lemma
    (hcol : ¬ Collinear ℝ (insert (0:V3) ({v, u} : Set V3))) (hnorm : ‖v‖ = ‖u‖) :
    ∃ f : ℝ → V3, f 0 = v ∧ f 1 = u ∧ (∀ t, ‖f t‖ = ‖v‖) ∧
      (∀ t ∈ Set.Icc 0 1, f t ∈ affGe {0} ({v, u} : Set V3)) ∧ Continuous f := by
  obtain ⟨hv0, hu0, hnc⟩ := cf4_not_collinear_smul hcol
  have hvu : v ≠ u := fun he => hnc 1 (by rw [he, one_smul])
  have hun : ‖u‖ ≠ 0 := ne_of_gt (norm_pos_iff.2 hu0)
  set φ : ℝ := InnerProductGeometry.angle v u with hφdef
  have hφ0 : 0 ≤ φ := InnerProductGeometry.angle_nonneg v u
  have hφpi : φ ≤ Real.pi := InnerProductGeometry.angle_le_pi v u
  have hφpos : 0 < φ := by
    rcases le_iff_eq_or_lt.mp hφ0 with h | h
    · exfalso
      have hz : φ = 0 := h.symm
      rw [hφdef, InnerProductGeometry.angle_eq_zero_iff] at hz
      exact hnc _ hz.2.choose_spec.2
    · exact h
  have hφlt : φ < Real.pi := by
    rcases le_iff_eq_or_lt.mp hφpi with h | h
    · exfalso
      have hz : φ = Real.pi := h
      rw [hφdef, InnerProductGeometry.angle_eq_pi_iff] at hz
      exact hnc _ hz.2.choose_spec.2
    · linarith
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφpos hφlt
  have hinn : inner ℝ v u = Real.cos φ * (‖v‖ * ‖v‖) := by
    have hcos : Real.cos φ = inner ℝ v u / (‖v‖ * ‖u‖) := by
      rw [hφdef, InnerProductGeometry.cos_angle]
    rw [hcos, hnorm]
    field_simp
  -- 圆弧的正交补方向 e：⊥ v、‖e‖ = ‖v‖、sin φ•e = u − cos φ•v
  obtain ⟨e, hev, hen, hsfe⟩ :
      ∃ e : V3, inner ℝ e v = 0 ∧ ‖e‖ = ‖v‖ ∧ Real.sin φ • e = u - Real.cos φ • v := by
    refine ⟨(Real.sin φ)⁻¹ • (u - Real.cos φ • v), ?_, ?_, ?_⟩
    · rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        real_inner_comm v u, hinn, real_inner_self_eq_norm_sq]
      ring
    · have h2 : ‖u - Real.cos φ • v‖ ^ 2 = (Real.sin φ * ‖v‖) ^ 2 := by
        have hsq : ‖u - Real.cos φ • v‖ ^ 2
            = inner ℝ (u - Real.cos φ • v) (u - Real.cos φ • v) :=
          (real_inner_self_eq_norm_sq _).symm
        rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm v u, hinn, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          ← hnorm]
        linear_combination -(‖v‖ * ‖v‖) * Real.sin_sq φ
      have h3 : ‖u - Real.cos φ • v‖ = Real.sin φ * ‖v‖ :=
        sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hsin.le (norm_nonneg _)) |>.1 h2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsin), h3, ← mul_assoc,
        inv_mul_cancel₀ (ne_of_gt hsin), one_mul]
    · rw [smul_inv_smul₀ (ne_of_gt hsin)]
  refine ⟨fun t => Real.cos (φ * t) • v + Real.sin (φ * t) • e, ?_, ?_, ?_, ?_, ?_⟩
  · show Real.cos (φ * 0) • v + Real.sin (φ * 0) • e = v
    rw [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  · show Real.cos (φ * 1) • v + Real.sin (φ * 1) • e = u
    rw [mul_one, hsfe]
    module
  · intro t
    have hcs : Real.sin (φ * t) ^ 2 + Real.cos (φ * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hftt : inner ℝ (Real.cos (φ * t) • v + Real.sin (φ * t) • e)
        (Real.cos (φ * t) • v + Real.sin (φ * t) • e) = inner ℝ v v := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right]
      simp only [real_inner_comm e v, hev, mul_zero, add_zero, zero_add,
        real_inner_self_eq_norm_sq, hen]
      linear_combination (‖v‖ * ‖v‖) * hcs
    have hsq : ‖Real.cos (φ * t) • v + Real.sin (φ * t) • e‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hftt
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 hsq
  · intro t ht
    have hφt0 : 0 ≤ φ * t := by nlinarith [hφpos, ht.1]
    have hφtφ : φ * t ≤ φ := by nlinarith [ht.2, hφ0]
    have hsinφt : 0 ≤ Real.sin (φ * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφt0 (le_trans hφtφ hφpi)
    have hsub0 : 0 ≤ φ - φ * t := by linarith
    have hsub1 : φ - φ * t ≤ Real.pi := by linarith
    have hsin2 : 0 ≤ Real.sin (φ - φ * t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hsub0 hsub1
    have hsplit : Real.sin (φ * t) • e
        = ((Real.sin φ)⁻¹ * Real.sin (φ * t)) • (u - Real.cos φ • v) := by
      have h1 : ((Real.sin φ)⁻¹ * Real.sin (φ * t)) • (u - Real.cos φ • v)
          = ((Real.sin φ)⁻¹ * Real.sin (φ * t)) • (Real.sin φ • e) := by
        rw [← hsfe]
      rw [h1, smul_smul, mul_assoc, mul_comm (Real.sin (φ * t)) (Real.sin φ),
        ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsin), one_mul]
    refine (affGe_0_2_char hv0 hu0 hvu _).2
      ⟨((Real.sin φ)⁻¹ * Real.sin (φ - φ * t)), ((Real.sin φ)⁻¹ * Real.sin (φ * t)),
        mul_nonneg (inv_nonneg.2 hsin.le) hsin2,
        mul_nonneg (inv_nonneg.2 hsin.le) hsinφt, ?_⟩
    show Real.cos (φ * t) • v + Real.sin (φ * t) • e
        = ((Real.sin φ)⁻¹ * Real.sin (φ - φ * t)) • v
          + ((Real.sin φ)⁻¹ * Real.sin (φ * t)) • u
    rw [hsplit, smul_sub, smul_smul, Real.sin_sub, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hsin), one_mul]
    module
  · fun_prop

/-- HOL `rotation_lemma_special`（CKQOWSA_4.hl:1012-1240）：v·n = w·n = 0 时
v 绕轴 n 转向 (‖v‖/‖w‖)•w 的连续族（保范、保轴正交性、不增距、保锥）。
非共线 {0,v,u} 情形由 `cf4_rotation_lemma` + `cf4_aff_ge_eq_smul`（cone 换元
u = (‖v‖/‖w‖)•w）+ `cf4_rotation_dist_decrease` 组装（经 min/max 夹逼延拓到全轴，
区间外取端点——端点亦 ⊥ n）；共线情形 v ∥ w（含 u = −v）经叉积取 ⊥ 补方向 e
作 π 旋转族，锥条件在该分支空缺。 -/
theorem cf4_collinear_smul {a b : V3} (ha : a ≠ 0)
    (h : Collinear ℝ (insert (0:V3) ({a, b} : Set V3))) : ∃ c : ℝ, b = c • a := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨p₀, z, hall⟩ := h
  obtain ⟨r₀, hr₀⟩ := hall (0:V3) (by simp)
  obtain ⟨r₁, hr₁⟩ := hall a (by simp)
  obtain ⟨r₂, hr₂⟩ := hall b (by simp)
  simp only [vadd_eq_add] at hr₀ hr₁ hr₂
  have hna : a = (r₁ - r₀) • z := by
    have h4 : p₀ = -(r₀ • z) := eq_neg_of_add_eq_zero_right hr₀.symm
    rw [hr₁, h4]
    module
  have hz0 : r₁ - r₀ ≠ 0 := by
    intro he
    rw [he, zero_smul] at hna
    exact ha hna
  refine ⟨(r₂ - r₀) * (r₁ - r₀)⁻¹, ?_⟩
  have h4 : p₀ = -(r₀ • z) := eq_neg_of_add_eq_zero_right hr₀.symm
  rw [hr₂, h4, hna, smul_smul]
  have hk : (r₂ - r₀) * (r₁ - r₀)⁻¹ * (r₁ - r₀) = r₂ - r₀ := by field_simp
  rw [hk, sub_smul]
  abel

/-- 非共线的显式充分条件：两端非零且 b 不是 a 的实倍数。 -/
private theorem cf4_not_collinear_mk {a b : V3} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : ∀ c : ℝ, b ≠ c • a) : ¬ Collinear ℝ (insert (0:V3) ({a, b} : Set V3)) := by
  intro h
  obtain ⟨c, hbc⟩ := cf4_collinear_smul ha h
  exact hc c hbc

/-- 正交对上的一般旋转范数式：a ⊥ b、‖b‖ = ‖a‖ 时
‖c•a + s•b‖² = (c² + s²)·‖a‖²。 -/
private theorem cf4_orth_pair_norm_sq {a b : V3} (hab : inner ℝ a b = 0) (hn : ‖b‖ = ‖a‖)
    (c s : ℝ) : ‖c • a + s • b‖ ^ 2 = (c * c + s * s) * ‖a‖ ^ 2 := by
  have h1 : ‖c • a + s • b‖ ^ 2
      = inner ℝ (c • a + s • b) (c • a + s • b) := (real_inner_self_eq_norm_sq _).symm
  rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]
  simp only [real_inner_comm a b, hab, mul_zero, add_zero, zero_add,
    real_inner_self_eq_norm_sq, hn]
  ring

/-- 正交对上的单位旋转：c² + s² = 1 时 ‖c•a + s•b‖ = ‖a‖。 -/
private theorem cf4_orth_pair_norm {a b : V3} (hab : inner ℝ a b = 0) (hn : ‖b‖ = ‖a‖)
    (c s : ℝ) (hpy : s * s + c * c = 1) : ‖c • a + s • b‖ = ‖a‖ :=
  sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 (by
    rw [cf4_orth_pair_norm_sq hab hn c s]
    linear_combination (‖a‖ * ‖a‖) * hpy)

/-- HOL `rotation_lemma_special`（CKQOWSA_4.hl:1012-1240）：v·n = w·n = 0 时
v 绕轴 n 转向 (‖v‖/‖w‖)•w 的连续族（保范、保轴正交性、不增距、保锥）。
CF-4c 已闭合。B1 非共线：`cf4_rotation_lemma`（v, u := (‖v‖/‖w‖)•w）+
min/max 夹逼延拓 g t = f (min (max t 0) 1)（⟪g t,n⟫ = 0 与 dist/锥三件全由
夹逼段 ∈ [0,1] 的锥表示经 `cf4_aff_ge_eq_smul`（cone{v,c•w} = cone{v,w}）
统一给出，无需三段分析；dist 用 `cf4_rotation_dist_decrease`）。
B2 共线（w = c•v）：c > 0 时 (‖v‖/‖w‖)•w = v 取常数族；c < 0 时 ⊥ 补方向
e := (‖v‖/‖cf4Cross v p‖)•cf4Cross v p（n ≠ 0 取 p = n：⟪v,n⟫ = 0 ⟹ v,n
不共线；n = 0 取 x ∉ span{v}），π 旋转族 f t = cos(πt)•v + sin(πt)•e，
范数/内积用 `cf4_orth_pair_norm(_sq)`，dist² 差 = ((cosπt−c)²+sin²−(1−c)²)·‖v‖² ≤ 0。 -/
theorem cf4_rotation_family_special {v w n : V3} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvn : inner ℝ v n = 0) (hwn : inner ℝ w n = 0) :
    ∃ f : ℝ → V3, Continuous f ∧ f 0 = v ∧ f 1 = (‖v‖ / ‖w‖) • w ∧
      (∀ t, ‖f t‖ = ‖v‖ ∧ inner ℝ (f t) n = 0) ∧
      (∀ t ∈ Set.Icc 0 1, dist (f t) w ≤ dist v w) ∧
      (¬ Collinear ℝ (insert (0:V3) ({v, w} : Set V3)) →
        ∀ t ∈ Set.Icc 0 1, f t ∈ affGe {0} ({v, w} : Set V3)) := by
  by_cases hcol : Collinear ℝ (insert (0:V3) ({v, w} : Set V3))
  · -- B2 共线分支：w = c•v
    obtain ⟨c, hwc⟩ := cf4_collinear_smul hv hcol
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, zero_smul] at hwc
      exact hw hwc
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · -- c < 0：w = -(‖w‖/‖v‖)•v，π 旋转族（⊥ 补方向 e 由叉积构造）
      obtain ⟨p, hpcol, hpinn⟩ : ∃ p : V3,
          ¬ Collinear ℝ (insert (0:V3) ({v, p} : Set V3)) ∧ inner ℝ n (cf4Cross v p) = 0 := by
        by_cases hn0 : n = 0
        · -- n = 0：任取 x ∉ span{v}，此时 ⟪n,·⟫ = 0 平凡
          have hsp : (Submodule.span ℝ ({v} : Set V3)) ≠ (⊤ : Submodule ℝ V3) := by
            intro htop
            have h1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set V3)) = 1 :=
              finrank_span_singleton hv
            rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
            norm_num at h1
          obtain ⟨x, hx⟩ := SetLike.exists_not_mem_of_ne_top _ hsp
          refine ⟨x, cf4_not_collinear_mk hv ?_ ?_, ?_⟩
          · intro hx0
            rw [hx0] at hx
            exact hx (Submodule.zero_mem _)
          · intro k hk
            exact hx (Submodule.mem_span_singleton.2 ⟨k, hk.symm⟩)
          · rw [hn0]
            exact inner_zero_left _
        · -- n ≠ 0：⟪v,n⟫ = 0 ⟹ v, n 不共线，p := n
          refine ⟨n, cf4_not_collinear_mk hv hn0 ?_, cf4Cross_dot_right v n⟩
          intro k hk
          have hvn' := hvn
          rw [hk, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvn'
          have hv2 : (0:ℝ) < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
          rcases mul_eq_zero.1 hvn' with hk0 | hk0
          · rw [hk0, zero_smul] at hk
            exact hn0 hk
          · exact absurd hk0 hv2.ne'
      obtain ⟨e, hev, hen, heinn⟩ :
          ∃ e : V3, inner ℝ v e = 0 ∧ ‖e‖ = ‖v‖ ∧ inner ℝ e n = 0 := by
        have hcz : cf4Cross v p ≠ 0 := cf4Cross_ne_zero hpcol
        refine ⟨(‖v‖ / ‖cf4Cross v p‖) • cf4Cross v p, ?_, ?_, ?_⟩
        · rw [real_inner_smul_right, cf4Cross_dot_left]
          ring
        · rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hcz))]
          field_simp
        · rw [real_inner_smul_left, real_inner_comm n (cf4Cross v p), hpinn]
          ring
      refine ⟨fun t => Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e,
        by fun_prop, ?_, ?_, ?_, ?_, fun hfalse => (hfalse hcol).elim⟩
      · show Real.cos (Real.pi * 0) • v + Real.sin (Real.pi * 0) • e = v
        rw [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
      · show Real.cos (Real.pi * 1) • v + Real.sin (Real.pi * 1) • e = (‖v‖ / ‖w‖) • w
        have hwn2 : ‖w‖ = -(c) * ‖v‖ := by
          rw [hwc, norm_smul, Real.norm_eq_abs, abs_of_neg hc]
        rw [mul_one, Real.cos_pi, neg_one_smul, Real.sin_pi, zero_smul, add_zero, hwn2,
          hwc, smul_smul]
        have h2 : (‖v‖ / (-(c) * ‖v‖)) * c = -1 := by field_simp
        rw [h2, neg_one_smul]
      · intro t
        show ‖Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e‖ = ‖v‖ ∧
          inner ℝ (Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e) n = 0
        refine ⟨cf4_orth_pair_norm hev hen _ _
          (by rw [← pow_two, ← pow_two]; exact Real.sin_sq_add_cos_sq _), ?_⟩
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, heinn]
        ring
      · intro t _
        have hcos : Real.cos (Real.pi * t) ≤ 1 := Real.cos_le_one _
        have hineq : (Real.cos (Real.pi * t) - c) ^ 2 + Real.sin (Real.pi * t) ^ 2
            ≤ (1 - c) ^ 2 := by
          have h1 : Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 = 1 :=
            Real.sin_sq_add_cos_sq _
          nlinarith [hcos, h1, le_of_lt hc]
        have h5 : v - c • v = (1 - c) • v := by module
        have hfw : Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e - w
            = (Real.cos (Real.pi * t) - c) • v + Real.sin (Real.pi * t) • e := by
          rw [hwc]
          module
        have hd1 : dist (Real.cos (Real.pi * t) • v + Real.sin (Real.pi * t) • e) w ^ 2
            = ((Real.cos (Real.pi * t) - c) ^ 2 + Real.sin (Real.pi * t) ^ 2) * ‖v‖ ^ 2 := by
          rw [dist_eq_norm, hfw, cf4_orth_pair_norm_sq hev hen]
          ring
        have hd2 : dist v w ^ 2 = (1 - c) ^ 2 * ‖v‖ ^ 2 := by
          rw [dist_eq_norm, hwc, h5, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith : (0:ℝ) < 1 - c)]
          ring
        refine nonneg_le_nonneg_of_sq_le_sq dist_nonneg ?_
        rw [← pow_two, ← pow_two, hd1, hd2]
        exact mul_le_mul_of_nonneg_right hineq (sq_nonneg ‖v‖)
    · -- c > 0：(‖v‖/‖w‖)•w = v，常数族 f t = v
      have hwn2 : ‖w‖ = c * ‖v‖ := by
        rw [hwc, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      refine ⟨fun _ => v, continuous_const, rfl, ?_, ?_, ?_, fun hfalse => (hfalse hcol).elim⟩
      · show v = (‖v‖ / ‖w‖) • w
        rw [hwn2, hwc, smul_smul]
        have h2 : (‖v‖ / (c * ‖v‖)) * c = 1 := by field_simp
        rw [h2, one_smul]
      · intro t
        exact ⟨rfl, hvn⟩
      · intro t _
        exact le_refl _
  · -- B1 非共线分支：rotation_lemma + min/max 夹逼延拓
    obtain ⟨-, hw0, hnc⟩ := cf4_not_collinear_smul hcol
    have hcpos : (0:ℝ) < ‖v‖ / ‖w‖ := div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hw)
    have hvw : v ≠ w := by
      intro he
      refine hcol ?_
      rw [he, Set.pair_eq_singleton]
      exact collinear_pair ℝ (0:V3) w
    have hncu : ¬ Collinear ℝ (insert (0:V3) ({v, (‖v‖ / ‖w‖) • w} : Set V3)) := by
      refine cf4_not_collinear_mk hv (smul_ne_zero hcpos.ne' hw0) ?_
      intro k hk
      refine hnc (k / (‖v‖ / ‖w‖)) ?_
      have h2 := congrArg (fun z : V3 => ((‖v‖ / ‖w‖)⁻¹ : ℝ) • z) hk
      rw [inv_smul_smul₀ hcpos.ne', smul_smul] at h2
      have h3 : (‖v‖ / ‖w‖)⁻¹ * k = k / (‖v‖ / ‖w‖) := by field_simp
      rw [h3] at h2
      exact h2
    have hwnz : ‖w‖ ≠ 0 := ne_of_gt (norm_pos_iff.2 hw)
    have hnormu : ‖v‖ = ‖(‖v‖ / ‖w‖) • w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
      field_simp
    obtain ⟨f, hf0, hf1, hfnorm, hfcone, hfcont⟩ := cf4_rotation_lemma hncu hnormu
    have hvcw : v ≠ (‖v‖ / ‖w‖) • w := by
      intro he
      refine hnc ((‖v‖ / ‖w‖)⁻¹) ?_
      have h2 := congrArg (fun z : V3 => ((‖v‖ / ‖w‖)⁻¹ : ℝ) • z) he
      rw [inv_smul_smul₀ hcpos.ne'] at h2
      exact h2.symm
    have hconeeq : affGe {0} ({v, (‖v‖ / ‖w‖) • w} : Set V3)
        = affGe {0} ({v, w} : Set V3) :=
      cf4_aff_ge_eq_smul hv hw hvw hvcw hcpos
    refine ⟨fun t => f (min (max t 0) 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hcl : Continuous fun t : ℝ => min (max t 0) (1:ℝ) :=
        Continuous.min (Continuous.max continuous_id continuous_const) continuous_const
      exact hfcont.comp hcl
    · show f (min (max 0 0) 1) = v
      rw [max_self, min_eq_left (by norm_num : (0:ℝ) ≤ 1)]
      exact hf0
    · show f (min (max 1 0) 1) = (‖v‖ / ‖w‖) • w
      rw [max_eq_left (by norm_num : (0:ℝ) ≤ 1), min_self]
      exact hf1
    · intro t
      show ‖f (min (max t 0) 1)‖ = ‖v‖ ∧ inner ℝ (f (min (max t 0) 1)) n = 0
      have hcl01 : min (max t 0) (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
        constructor
        · have hle : min (0:ℝ) 1 ≤ min (max t 0) (1:ℝ) :=
            min_le_min (le_max_right t 0) (le_refl (1:ℝ))
          rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1)] at hle
          exact hle
        · exact min_le_right _ _
      have hm : f (min (max t 0) 1) ∈ affGe {0} ({v, w} : Set V3) := by
        have h1 := hfcone _ hcl01
        rwa [hconeeq] at h1
      obtain ⟨a, b, -, -, hfab⟩ := (affGe_0_2_char hv hw hvw _).1 hm
      exact ⟨hfnorm _, by
        rw [hfab, inner_add_left, real_inner_smul_left, real_inner_smul_left, hvn, hwn]
        ring⟩
    · intro t ht
      show dist (f (min (max t 0) 1)) w ≤ dist v w
      have heq : min (max t 0) (1:ℝ) = t := by
        rw [max_eq_left ht.1, min_eq_left ht.2]
      rw [heq]
      have h1 := hfcone t ht
      rw [hconeeq] at h1
      exact cf4_rotation_dist_decrease hv hw h1 (hfnorm t)
    · intro _ t ht
      have heq : min (max t 0) (1:ℝ) = t := by
        rw [max_eq_left ht.1, min_eq_left ht.2]
      show f (min (max t 0) 1) ∈ affGe {0} ({v, w} : Set V3)
      rw [heq]
      have h1 := hfcone t ht
      rwa [hconeeq] at h1

/-- HOL `rotation_about_axis`（CKQOWSA_4.hl:1676-1758）：绕轴直线 ℝd 转动 v 到
a•w + b•d（a > 0 为正交分量的比例、b 由 d 分量决定），轴上点距离不变、
对 w 距离不增。构造：⊥ 分量 pv := v − (⟪v,d⟫/‖d‖²)•d 经
`cf4_rotation_family_special`（n := d）旋转至 (‖pv‖/‖pw‖)•pw，f t := g t +
(⟪v,d⟫/‖d‖²)•d；轴距不变由 ‖f t‖ = ‖pv‖ 与 ∥-分量不变合成。 -/
theorem cf4_rotation_about_axis {d v w : V3} (hd : d ≠ 0)
    (hvw : v - (inner ℝ v d / ‖d‖ ^ 2) • d ≠ 0)
    (hww : w - (inner ℝ w d / ‖d‖ ^ 2) • d ≠ 0) :
    ∃ f : ℝ → V3, ∃ a b : ℝ, 0 < a ∧ Continuous f ∧ f 0 = v ∧
      f 1 = a • w + b • d ∧
      (∀ t c : ℝ, dist (f t) (c • d) = dist v (c • d)) ∧
      (∀ t ∈ Set.Icc 0 1, dist (f t) w ≤ dist v w) := by
  have hd2 : (0:ℝ) < ‖d‖ ^ 2 := pow_pos (norm_pos_iff.2 hd) 2
  -- ⊥ 分量 + ∥ 分量系数的抽象化（lam/mu 不透明，绕开 rw 连带改写 inner ℝ v d）
  obtain ⟨pv, lam, hpvadd, hpvne, hpvd⟩ :
      ∃ pv : V3, ∃ lam : ℝ, pv + lam • d = v ∧ pv ≠ 0 ∧ inner ℝ pv d = 0 :=
    ⟨v - (inner ℝ v d / ‖d‖ ^ 2) • d, inner ℝ v d / ‖d‖ ^ 2, by module, hvw, by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
      ring⟩
  obtain ⟨pw, mu, hpwadd, hpwne, hpwd⟩ :
      ∃ pw : V3, ∃ mu : ℝ, pw + mu • d = w ∧ pw ≠ 0 ∧ inner ℝ pw d = 0 :=
    ⟨w - (inner ℝ w d / ‖d‖ ^ 2) • d, inner ℝ w d / ‖d‖ ^ 2, by module, hww, by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
      ring⟩
  obtain ⟨g, hgcont, hg0, hg1, hgprop, hgdist, -⟩ :=
    cf4_rotation_family_special (v := pv) (w := pw) (n := d) hpvne hpwne hpvd hpwd
  refine ⟨fun t => g t + lam • d, ‖pv‖ / ‖pw‖, lam - (‖pv‖ / ‖pw‖) * mu,
    div_pos (norm_pos_iff.2 hpvne) (norm_pos_iff.2 hpwne), by fun_prop, ?_, ?_, ?_, ?_⟩
  · show g 0 + lam • d = v
    rw [hg0, hpvadd]
  · show g 1 + lam • d =
      (‖pv‖ / ‖pw‖) • w + (lam - (‖pv‖ / ‖pw‖) * mu) • d
    have h2 : (‖pv‖ / ‖pw‖) * mu + (lam - (‖pv‖ / ‖pw‖) * mu) = lam := by ring
    rw [hg1, ← hpwadd, smul_add, smul_smul, add_assoc, ← add_smul, h2]
  · intro t c
    show dist (g t + lam • d) ((c:ℝ) • d) = dist v ((c:ℝ) • d)
    refine sq_eq_sq₀ dist_nonneg dist_nonneg |>.1 ?_
    have e1 : dist (g t + lam • d) ((c:ℝ) • d) = ‖g t + (lam - c) • d‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      module
    have e2 : dist v ((c:ℝ) • d) = ‖pv + (lam - c) • d‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      rw [← hpvadd]
      module
    have hgn : ‖g t‖ = ‖pv‖ := (hgprop t).1
    have hgd : inner ℝ (g t) d = 0 := (hgprop t).2
    have s1 : ‖g t + (lam - c) • d‖ ^ 2 = ‖g t‖ ^ 2 + (lam - c) ^ 2 * ‖d‖ ^ 2 := by
      have h1 : ‖g t + (lam - c) • d‖ ^ 2
          = inner ℝ (g t + (lam - c) • d) (g t + (lam - c) • d) :=
        (real_inner_self_eq_norm_sq _).symm
      rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (g t) d, hgd, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring
    have s2 : ‖pv + (lam - c) • d‖ ^ 2 = ‖pv‖ ^ 2 + (lam - c) ^ 2 * ‖d‖ ^ 2 := by
      have h1 : ‖pv + (lam - c) • d‖ ^ 2
          = inner ℝ (pv + (lam - c) • d) (pv + (lam - c) • d) :=
        (real_inner_self_eq_norm_sq _).symm
      rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm pv d, hpvd, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
      ring
    rw [e1, s1, hgn, ← s2, ← e2]
  · intro t ht
    show dist (g t + lam • d) w ≤ dist v w
    refine nonneg_le_nonneg_of_sq_le_sq dist_nonneg ?_
    have e1 : dist (g t + lam • d) w = ‖(g t - pw) + (lam - mu) • d‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      rw [← hpwadd]
      module
    have e2 : dist v w = ‖(pv - pw) + (lam - mu) • d‖ := by
      rw [dist_eq_norm]
      refine congrArg norm ?_
      rw [← hpvadd, ← hpwadd]
      module
    have hgd : inner ℝ (g t) d = 0 := (hgprop t).2
    have s1 : ‖(g t - pw) + (lam - mu) • d‖ ^ 2
        = ‖g t - pw‖ ^ 2 + (lam - mu) ^ 2 * ‖d‖ ^ 2 := by
      have h1 : ‖(g t - pw) + (lam - mu) • d‖ ^ 2
          = inner ℝ ((g t - pw) + (lam - mu) • d) ((g t - pw) + (lam - mu) • d) :=
        (real_inner_self_eq_norm_sq _).symm
      rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (g t - pw) d, inner_sub_left (g t) pw d,
        (hgprop t).2, hpwd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have s2 : ‖(pv - pw) + (lam - mu) • d‖ ^ 2
        = ‖pv - pw‖ ^ 2 + (lam - mu) ^ 2 * ‖d‖ ^ 2 := by
      have h1 : ‖(pv - pw) + (lam - mu) • d‖ ^ 2
          = inner ℝ ((pv - pw) + (lam - mu) • d) ((pv - pw) + (lam - mu) • d) :=
        (real_inner_self_eq_norm_sq _).symm
      rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (pv - pw) d, inner_sub_left pv pw d,
        hpvd, hpwd, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    have hle : ‖g t - pw‖ ^ 2 ≤ ‖pv - pw‖ ^ 2 := by
      have h := hgdist t ht
      rw [dist_eq_norm, dist_eq_norm] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [← pow_two, ← pow_two, e1, e2, s1, s2]
    linarith


end Kepler.Text.ContraFanDeep
