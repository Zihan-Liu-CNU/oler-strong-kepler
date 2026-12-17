module

public import Kepler.Text.Defs

@[expose] public section

/-!
# Annulus `scriptL` Maximizers and `ECTC` Surroundedness (`FNJLBXS` Preliminaries)

Provides the geometric and compactness preliminaries for `fcdjdot`:

1. `localAnnulusInequalityScriptL`: equivalence `localAnnulusInequality V ↔ scriptL V ≤ 12`.
2. `scriptLAttainsMaxInBallAnnulus`: attainment of the global maximum of `scriptL`
   among packings in `ballAnnulus` via configuration-space compactness.
3. `notSurroundedImpOnOneSideOfPlane`: separating half-space for any non-surrounded node
   via the `JBDNJJB` cross-product / `sin(azim)` sign bridge.
4. `isolatedNodeNormECTC` and `notSurroundedNodeNormECTC`: every isolated or
   non-surrounded `ECTC` node in a `scriptL`-maximizing packing lies on `‖v‖ = 2`.
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-! ## 1. Equivalence Between `localAnnulusInequality` and `scriptL V ≤ 12` -/

/-- 接口占位：HOL `Fnjlbxs.local_annulus_inequality_scriptL`（FNJLBXS-compiled.hl）。 -/
theorem localAnnulusInequalityScriptL (V : Set V3) :
    localAnnulusInequality V ↔ scriptL V ≤ 12 := by
  -- HOL FNJLBXS-compiled.hl:1758 的证明是定义性恒等：`hl [vec 0; v] = norm v / &2`
  -- （hl2 = radV_2，经 OAPVION2/CIRCUMCENTER_2；此处对应物 `RADV2`，PackingAuto25）
  -- + 求和约定（两侧同一 Finite 分支）。
  have hhl : ∀ v : V3, hl [0, v] = ‖v‖ / 2 := by
    intro v
    have hso : setOfList [0, v] = ({0, v} : Set V3) := by
      ext x; simp [setOfList]
    show radV (setOfList [0, v]) = ‖v‖ / 2
    rw [hso, RADV2 0 v, dist_zero_left]
    ring
  by_cases hV : V.Finite
  · have e1 : setSum V (fun v => lmfun (hl [0, v]))
        = Finset.sum hV.toFinset (fun v => lmfun (‖v‖ / 2)) := by
      simp only [setSum]
      rw [dif_pos hV]
      exact Finset.sum_congr rfl fun v _ => by rw [hhl]
    have e2 : scriptL V = Finset.sum hV.toFinset (fun v => lmfun (‖v‖ / 2)) := by
      rw [scriptL, dif_pos hV]
    simp only [localAnnulusInequality]
    rw [e1, e2]
  · simp only [localAnnulusInequality, setSum, scriptL, dif_neg hV]




/-- **annulus 有限性**（2026-10-12 A6 填证 lane 落地；HOL
`finite_packing_ball_annulus` 的替代路线）：packing + 含于 annulus ⟹ 有限
（annulus ⊆ closedBall 0 (2·h0) ⊆ ball 0 3，经 `Packing.finite_inter_ball`）。 -/
theorem packingFiniteOfBallAnnulus {V : Set V3} (hV : Packing V)
    (hsub : V ⊆ ballAnnulus) : V.Finite := by
  have hVb : V ⊆ Metric.ball 0 3 := by
    intro v hv
    have hmem : ‖v‖ ≤ 2 * h0 := by
      have hp := hsub hv
      simp only [ballAnnulus, Set.mem_sdiff] at hp
      have h'd := Metric.mem_closedBall.mp hp.1
      rw [dist_zero_right] at h'd
      exact h'd
    have hh0 : (2:ℝ) * h0 < 3 := by
      show (2:ℝ) * 1.26 < 3
      norm_num
    rw [Metric.mem_ball, dist_zero_right]
    linarith [hmem]
  have hveq : V = V ∩ Metric.ball 0 3 := (Set.inter_eq_left.mpr hVb).symm
  rw [hveq]
  exact hV.finite_inter_ball 3

/-- **card ≥ 13 下界**（2026-10-12 A6 填证 lane 落地；HOL
`LMFUN_INEQ_CENTER_IMP_13` + `fat_lemma1` 的消费侧内容）：annulus 中每点的
scriptL 贡献 `lmfun (‖v‖/2) ≤ 1`，故 `scriptL V > 12` 强制 `ncard V ≥ 13`。 -/
private theorem thirteenLeCardOfScriptLGt12 {V : Set V3} (hsub : V ⊆ ballAnnulus)
    (hfin : V.Finite) (hgt : 12 < scriptL V) : 13 ≤ V.ncard := by
  rw [scriptL, dif_pos hfin] at hgt
  have hterm : ∀ v ∈ V, lmfun (‖v‖ / 2) ≤ 1 := by
    intro v hv
    have hp := hsub hv
    simp only [ballAnnulus, Set.mem_sdiff] at hp
    have hlo : (2:ℝ) ≤ ‖v‖ := by
      have h' := hp.2
      rw [Metric.mem_ball, dist_zero_right] at h'
      exact le_of_not_gt h'
    have hup : ‖v‖ ≤ 2 * h0 := by
      have h'd := Metric.mem_closedBall.mp hp.1
      rw [dist_zero_right] at h'd
      exact h'd
    have hbranch : ‖v‖ / 2 ≤ h0 := by
      rw [div_le_iff₀ (show (0:ℝ) < 2 by norm_num)]
      linarith
    rw [lmfun, if_pos hbranch, div_le_iff₀ (show (0:ℝ) < h0 - 1 by norm_num [h0])]
    have hge1 : (1:ℝ) ≤ ‖v‖ / 2 := by
      rw [le_div_iff₀ (show (0:ℝ) < 2 by norm_num)]
      linarith
    linarith
  have hsum : ∑ v ∈ hfin.toFinset, lmfun (‖v‖ / 2) ≤ (hfin.toFinset.card : ℝ) := by
    have h0' : ∑ v ∈ hfin.toFinset, lmfun (‖v‖ / 2) ≤
        ∑ v ∈ hfin.toFinset, 1 :=
      Finset.sum_le_sum (fun v hv => hterm v (hfin.mem_toFinset.mp hv))
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h0'
    exact h0'
  rw [Set.ncard_eq_toFinset_card _ hfin]
  by_contra hcon
  have h1 : (12:ℝ) < (hfin.toFinset.card : ℝ) := by linarith [hgt, hsum]
  have h2 : 12 < hfin.toFinset.card := Nat.cast_lt.mp h1
  omega

/-- **bij_scriptL**（FNJLBXS 章，2026-10-12 A6 填证 lane 落地）：双射且
逐点保范数 ⟹ scriptL 相等。有限性由 `V.Finite` 显式给出（消费语境
packing + annulus 有界性即得，见上 `packingFiniteOfBallAnnulus`；W 的
有限性经 BijOn 传递）。 -/
theorem bijScriptL {V W : Set V3} (hV : V.Finite) (f : V3 → V3)
    (hbij : Set.BijOn f V W) (hnorm : ∀ u ∈ V, ‖u‖ = ‖f u‖) :
    scriptL V = scriptL W := by
  -- W = f '' V 且有限
  have himg : f '' V = W := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hbij.1 hv
    · exact fun hx => hbij.2.2 hx
  have hfin : (f '' V).Finite := Finite.image f hV
  rw [himg] at hfin
  have hW : W.Finite := hfin
  rw [scriptL, scriptL, dif_pos hV, dif_pos hW]
  -- W 的枚举 = V 的枚举在 f 下的像
  have himgEq : hW.toFinset = hV.toFinset.image f := by
    ext x
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · exact fun hx => hbij.2.2 hx
    · rintro ⟨v, hvT, rfl⟩
      exact hbij.1 hvT
  rw [himgEq, Finset.sum_image (fun x hx y hy hxy =>
    hbij.2.1 (hV.mem_toFinset.mp hx) (hV.mem_toFinset.mp hy) hxy)]
  exact Finset.sum_congr rfl fun v hv => by rw [hnorm v (hV.mem_toFinset.mp hv)]

/-! ## 2. Compactness and Attainment of Maximum `scriptL` in `ballAnnulus` -/

/-- `scriptL` 的配置泛函在 k 元组上的形式：第 i 项为 `lmfun (‖f i‖ / 2)`。 -/
private noncomputable def configScriptL (k : ℕ) (f : Fin k → V3) : ℝ :=
  ∑ i, lmfun (‖f i‖ / 2)

/-- `lmfun` 的连续性（h0 = 1.26 > 1）：`lmfun h = max ((h0 - h) / (h0 - 1)) 0`，
两支在 h0 处同值 0，`max` 型恒等绕开 ite 分段连续性。 -/
private theorem lmfunEqMax (h : ℝ) : lmfun h = max ((h0 - h) / (h0 - 1)) 0 := by
  rw [lmfun]
  by_cases hh : h ≤ h0
  · rw [if_pos hh]
    exact (max_eq_left (show (0:ℝ) ≤ (h0 - h) / (h0 - 1) by
      exact div_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (by norm_num [h0])))).symm
  · rw [if_neg hh]
    exact (max_eq_right (show (h0 - h) / (h0 - 1) ≤ (0:ℝ) by
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_le.mp hh).le)
        (sub_nonneg.mpr (by norm_num [h0])))).symm

private theorem lmfunContinuous : Continuous lmfun := by
  have hfun : lmfun = fun h : ℝ => max ((h0 - h) / (h0 - 1)) 0 := funext lmfunEqMax
  rw [hfun]
  exact ((continuous_const.sub continuous_id).div
    (continuous_const.sub continuous_const)
    (fun _ => sub_ne_zero.mpr (by norm_num [h0] : h0 ≠ 1))).max continuous_const

/-- 配置泛函连续：有限和 + 范数连续 + 求值连续。 -/
private theorem configScriptLContinuous (k : ℕ) :
    Continuous (configScriptL k) := by
  unfold configScriptL
  exact continuous_finsetSum _ (fun i _ =>
    lmfunContinuous.comp ((continuous_norm.comp (continuous_apply i)).div_const 2))

/-- k 元 packing 配置集：全部坐标在 annulus 内 + 两两距离 ≥ 2。 -/
def packingConfig (k : ℕ) : Set (Fin k → V3) :=
  {f | (∀ i, f i ∈ ballAnnulus) ∧ ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)}

/-- 距离-条件闭集的显式 iInter 形。 -/
private theorem packingConfigDistEq (k : ℕ) :
    {f : Fin k → V3 | ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)}
      = ⋂ (p : Fin k × Fin k) (_ : p.1 ≠ p.2),
          (fun f => dist (f p.1) (f p.2)) ⁻¹' {r : ℝ | 2 ≤ r} := by
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  constructor
  · intro h p hp
    exact h p.1 p.2 hp
  · intro h i j hij
    exact h (i, j) hij

/-- annulus 闭（closedBall 减开 ball）。 -/
private theorem ballAnnulusClosed : IsClosed ballAnnulus :=
  Metric.isClosed_closedBall.sdiff Metric.isOpen_ball

/-- annulus 紧（有界闭，V3 有限维）。 -/
private theorem ballAnnulusCompact : IsCompact ballAnnulus :=
  (isCompact_closedBall (0 : V3) (2 * h0)).of_isClosed_subset ballAnnulusClosed
    Set.sdiff_subset

/-- 配置集紧：annulus-柱（Tychonov `isCompact_univ_pi`）的闭子集
（annulus 闭 + 距离条件为 `Ici` 的 preimage）。 -/
theorem packingConfigCompact (k : ℕ) : IsCompact (packingConfig k) := by
  have h1 : IsClosed {f : Fin k → V3 | ∀ i, f i ∈ ballAnnulus} := by
    have heq : {f : Fin k → V3 | ∀ i, f i ∈ ballAnnulus}
        = ⋂ i : Fin k, (fun f => f i) ⁻¹' ballAnnulus := by
      ext f
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    exact isClosed_iInter (fun i => ballAnnulusClosed.preimage (continuous_apply i))
  have hKsub : {f : Fin k → V3 | ∀ i, f i ∈ ballAnnulus} ⊆
      Set.univ.pi (fun _ : Fin k => Metric.closedBall (0 : V3) (2 * h0)) := by
    intro f hf
    rw [Set.mem_univ_pi]
    intro i
    have hi : f i ∈ ballAnnulus := hf i
    simp only [ballAnnulus, Set.mem_sdiff] at hi
    exact hi.1
  have hKcpt : IsCompact {f : Fin k → V3 | ∀ i, f i ∈ ballAnnulus} :=
    (isCompact_univ_pi (fun _ : Fin k => isCompact_closedBall (0 : V3) (2 * h0))).of_isClosed_subset
      h1 hKsub
  have h2 : IsClosed {f : Fin k → V3 | ∀ i j, i ≠ j → 2 ≤ dist (f i) (f j)} := by
    rw [packingConfigDistEq k]
    refine isClosed_iInter (fun p => isClosed_iInter (fun _ => ?_))
    exact (isClosed_Ici : IsClosed {r : ℝ | 2 ≤ r}).preimage
      (Continuous.dist (continuous_apply p.1) (continuous_apply p.2))
  unfold packingConfig
  exact hKcpt.of_isClosed_subset (h1.inter h2) (by intro f hf; exact hf.1)

/-- **枚举**（card k 的 packing 配置可实现为 k 元组）：card k 的 annulus packing
V 可枚举为单射 `f : Fin k → V3`，`range f = V` 且 `f` 是合法配置
（injectivity 由 packing 的距离条件给出）。`Finset.equivFinOfCardEq` 取枚举。 -/
theorem packingConfigEnumerate {V : Set V3} (hV : Packing V) (hsub : V ⊆ ballAnnulus)
    {k : ℕ} (hk : V.ncard = k) :
    ∃ f : Fin k → V3, Set.range f = V ∧ Function.Injective f ∧ f ∈ packingConfig k := by
  classical
  have hfin : V.Finite := packingFiniteOfBallAnnulus hV hsub
  rw [Set.ncard_eq_toFinset_card V hfin] at hk
  have he : ↥hfin.toFinset ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hk)
  refine ⟨fun i => ((he.symm i : V3)), ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact hfin.mem_toFinset.mp (he.symm i).property
    · rintro hx
      exact ⟨he ⟨x, hfin.mem_toFinset.mpr hx⟩, by simp⟩
  · intro i j hij
    exact he.symm.injective (Subtype.ext hij)
  · refine ⟨fun i => hsub (hfin.mem_toFinset.mp (he.symm i).property), fun i j hij => ?_⟩
    have hne : (he.symm i : V3) ≠ (he.symm j : V3) := fun hc => hij (he.symm.injective (Subtype.ext hc))
    exact hV.dist_ge_two (hfin.mem_toFinset.mp (he.symm i).property)
      (hfin.mem_toFinset.mp (he.symm j).property) hne

/-- **card ≤ 64**（card_packing_ball_annulus 的替代路线，FNJLBXS-compiled.hl:674
只用任意显式界即可）：annulus packing 的单位球互斥且含于 ball 0 4
（annulus ⊆ closedBall 0 (2·h0) ⊆ ball 0 3），测度计数
`card · (4π/3) ≤ 64 · (4π/3)` 给 `card ≤ 64`（HOL 界 43 的粗化，收口用）。 -/
private theorem packingCardLe64 {V : Set V3} (hV : Packing V) (hsub : V ⊆ ballAnnulus) :
    V.ncard ≤ 64 := by
  classical
  have hfin : V.Finite := packingFiniteOfBallAnnulus hV hsub
  set T : Finset V3 := hfin.toFinset with hTeq
  have hmem : ∀ v ∈ T, v ∈ V := fun v hv => hfin.mem_toFinset.mp hv
  -- 单位球族互斥（packing ⇒ 距离 ≥ 2）
  have hdisj : ((T : Set V3)).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    simp only [Function.onFun]
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    have hdist := hV.dist_ge_two (hmem u hu) (hmem v hv) hne
    have htri : dist u v ≤ dist u w + dist w v := dist_triangle u w v
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_comm u w ▸ hwu]
  -- 计数 = 测度
  have htopEach : ∀ v ∈ T, MeasureTheory.volume (Metric.ball v 1) ≠ (⊤:ENNReal) := by
    intro v _
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hcount : MeasureTheory.volume.real (⋃ v ∈ T, Metric.ball v 1)
      = (T.card : ℝ) * (Real.pi * 4 / 3) := by
    rw [MeasureTheory.Measure.real_def,
      MeasureTheory.measure_biUnion_finset hdisj
        (fun v _ => measurableSet_ball),
      ENNReal.toReal_sum htopEach]
    have hsumreal : ∀ v ∈ T,
        (MeasureTheory.volume (Metric.ball v 1)).toReal = Real.pi * 4 / 3 := by
      intro v _
      rw [EuclideanSpace.volume_ball_fin_three,
        ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (show (0:ℝ) ≤ 1 by norm_num),
        ENNReal.toReal_ofReal (show (0:ℝ) ≤ Real.pi * 4 / 3 by linarith [Real.pi_pos])]
      norm_num
    rw [Finset.sum_congr rfl hsumreal, Finset.sum_const, nsmul_eq_mul]
  -- 单位球并 ⊆ ball 0 4（annulus ⊆ ball 0 3）
  have hvb : ∀ v ∈ T, dist v 0 < 3 := by
    intro v hv
    have hp := hsub (hmem v hv)
    simp only [ballAnnulus, Set.mem_sdiff] at hp
    have h' := Metric.mem_closedBall.mp hp.1
    rw [dist_zero_right] at h' ⊢
    have hh0 : (2:ℝ) * h0 < 3 := by
      show (2:ℝ) * 1.26 < 3
      norm_num
    linarith
  have hsub4 : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball (0 : V3) 4 := by
    intro w hw
    simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨v, hvT, hwv⟩ := hw
    rw [Metric.mem_ball] at hwv ⊢
    calc dist w 0 ≤ dist w v + dist v 0 := dist_triangle w v 0
      _ < 4 := by linarith [hvb v hvT]
  have hvol4 : MeasureTheory.volume.real (Metric.ball (0 : V3) 4)
      = 64 * (Real.pi * 4 / 3) := by
    rw [MeasureTheory.Measure.real_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ 4 by norm_num),
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ Real.pi * 4 / 3 by linarith [Real.pi_pos])]
    norm_num
  have hbigtop : MeasureTheory.volume (Metric.ball (0 : V3) 4) ≠ (⊤:ENNReal) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hmono : MeasureTheory.volume.real (⋃ v ∈ T, Metric.ball v 1) ≤
      MeasureTheory.volume.real (Metric.ball (0 : V3) 4) := by
    rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def]
    refine (ENNReal.toReal_le_toReal ?_ hbigtop).mpr
      (MeasureTheory.measure_mono hsub4 (μ := MeasureTheory.volume))
    intro h
    have h1 := MeasureTheory.measure_mono hsub4 (μ := MeasureTheory.volume)
    rw [h] at h1
    exact hbigtop (top_le_iff.mp h1)
  have hc : (0:ℝ) < Real.pi * 4 / 3 := by linarith [Real.pi_pos]
  have h4 := hmono
  rw [hcount, hvol4] at h4
  have hcard : (T.card : ℝ) ≤ 64 := le_of_mul_le_mul_right h4 hc
  rw [Set.ncard_eq_toFinset_card V hfin]
  exact_mod_cast hcard

/-- **scriptL 在 range 上 = 配置泛函**（单射枚举下 scriptL 与 k 元组形式重合）。 -/
private theorem scriptLRangeConfig (k : ℕ) (f : Fin k → V3) (hinj : Function.Injective f) :
    scriptL (Set.range f) = configScriptL k f := by
  have hfin : (Set.range f).Finite := Set.finite_range f
  rw [scriptL, dif_pos hfin, configScriptL]
  have he : hfin.toFinset = Finset.univ.image f := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_range]
    exact ⟨fun h => ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩,
      fun h => ⟨h.choose, h.choose_spec.2⟩⟩
  rw [he, Finset.sum_image (fun x _ y _ hxy => hinj hxy)]

/-- **每个 k 的最大者**（FNJLBXS-compiled.hl:1296 的逐 k 版本）：card 恰为 k 的
annulus packing 的 scriptL 被某个 annulus packing 支配。 -/
private theorem scriptLMaxOfCard (k : ℕ) :
    ∃ W : Set V3, Packing W ∧ W ⊆ ballAnnulus ∧
      ∀ V : Set V3, Packing V → V ⊆ ballAnnulus → V.ncard = k → scriptL V ≤ scriptL W := by
  by_cases hne : (packingConfig k).Nonempty
  · obtain ⟨z, hzcfg, hzmax⟩ :=
      (packingConfigCompact k).exists_isMaxOn hne (configScriptLContinuous k).continuousOn
    have hz2 : (∀ i, z i ∈ ballAnnulus) ∧ ∀ i j, i ≠ j → 2 ≤ dist (z i) (z j) := hzcfg
    obtain ⟨hzann, hzdist⟩ := hz2
    have hzinj : Function.Injective z := by
      intro i j hij
      by_contra hne'
      have h2 := hzdist i j hne'
      rw [hij, dist_self] at h2
      norm_num at h2
    refine ⟨Set.range z, ?_, ?_, ?_⟩
    · intro u hu v hv hd
      obtain ⟨i, rfl⟩ := hu
      obtain ⟨j, rfl⟩ := hv
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · exact absurd hd (not_lt.2 (hzdist i j hij))
    · intro x hx
      obtain ⟨i, rfl⟩ := hx
      exact hzann i
    · intro V hpack hsub hk
      obtain ⟨f, hfr, hfinj, hfcfg⟩ := packingConfigEnumerate hpack hsub hk
      have hfinV : V.Finite := packingFiniteOfBallAnnulus hpack hsub
      have hfinW : (Set.range z).Finite := Set.finite_range z
      rw [scriptL, dif_pos hfinV, scriptL, dif_pos hfinW]
      have eV : hfinV.toFinset = Finset.univ.image f := by
        ext x
        rw [Set.Finite.mem_toFinset, ← hfr]
        simp [Set.mem_range, Finset.mem_image]
      have eW : hfinW.toFinset = Finset.univ.image z := by
        ext x
        simp [Set.Finite.mem_toFinset, Set.mem_range, Finset.mem_image]
      rw [eV, eW, Finset.sum_image (fun x _ y _ hxy => hfinj hxy),
        Finset.sum_image (fun x _ y _ hxy => hzinj hxy)]
      exact isMaxOn_iff.mp hzmax f hfcfg
  · refine ⟨∅, ?_, ?_, ?_⟩
    · intro u hu
      exact absurd hu (by simp)
    · intro x hx
      exact absurd hx (by simp)
    · intro V hpack hsub hk
      exfalso
      obtain ⟨f, _, _, hfcfg⟩ := packingConfigEnumerate hpack hsub hk
      exact hne ⟨f, hfcfg⟩

/-- **scriptL_attains_max_in_ball_annulus**（FNJLBXS-compiled.hl:1296-1299，
2026-10-12 A6 续作 lane 落地）：存在 annulus packing 达到 scriptL 全局最大。
Lean 路线无需 ℝ^150 配置空间章：逐 k 紧致性（`packingConfigCompact` 的
`(Fin k → V3)` Tychonov 闭子集）+ `configScriptL` 连续取最大
（`IsCompact.exists_isMaxOn`），再对 k ∈ range 65（`packingCardLe64` 测度计数界）
取有限最大（`Finset.exists_max_image`）。 -/
theorem scriptLAttainsMaxInBallAnnulus :
    ∃ W : Set V3, Packing W ∧ W ⊆ ballAnnulus ∧
      ∀ V : Set V3, Packing V → V ⊆ ballAnnulus → scriptL V ≤ scriptL W := by
  classical
  have key : ∀ k : ℕ, ∃ W : Set V3, Packing W ∧ W ⊆ ballAnnulus ∧
      ∀ V : Set V3, Packing V → V ⊆ ballAnnulus → V.ncard = k → scriptL V ≤ scriptL W :=
    scriptLMaxOfCard
  choose Wf hWp hWs hWd using key
  have hfam : (Finset.range 65).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨k, hkmem, hkmax⟩ := Finset.exists_max_image (Finset.range 65)
    (fun j => scriptL (Wf j)) hfam
  refine ⟨Wf k, hWp k, hWs k, ?_⟩
  intro V hpack hsub
  have hle : V.ncard ≤ 64 := packingCardLe64 hpack hsub
  have hmem : V.ncard ∈ Finset.range 65 := Finset.mem_range.mpr (by omega)
  have h1 := hWd V.ncard V hpack hsub rfl
  have h2 := hkmax V.ncard hmem
  linarith


/-- **perturbation_lemma**（FNJLBXS-compiled.hl:746-748，2026-10-12 A6 续作 lane
落地）：HOL 逐句镜像——存在与 v 等长、离 S 中每点更远、且位移 < d 的 v2。
折算说明：HOL dot 以 `inner ℝ` 镜像（`Kepler.Geom.inner_eq_dot` 桥）；
构造 v2 = a•v + b•n（a = max 0 (1 - d²/(4⟪v,v⟫))，b = √(⟪v,v⟫(1-a²)/⟪n,n⟫)），
等长性经 ⟪v2,v2⟫ = ⟪v,v⟫ 的内积展开 + `sq_eq_sq₀`，远离性经二次差
2(1-a)⟪w,v⟫ - 2b⟪w,n⟫ ≥ 0 分解，位移界经 ‖v-v2‖² = 2(1-a)⟪v,v⟫ ≤ d²/2。
供 FNJLBXS 归一化（柱②）消费。 -/
theorem perturbationLemma (d : ℝ) (hd : 0 < d) {n : Kepler.Geom.V3} (hn : n ≠ 0)
    {v : Kepler.Geom.V3} (hvn : inner ℝ v n = 0) (S : Set Kepler.Geom.V3)
    (hS : ∀ w ∈ S, inner ℝ w n ≤ 0 ∧ 0 < inner ℝ w v) :
    ∃ v2 : Kepler.Geom.V3, ‖v2‖ = ‖v‖ ∧ (∀ w ∈ S, dist v w < dist v2 w) ∧ dist v v2 < d := by
  classical
  by_cases hS0 : S = ∅
  · refine ⟨v, rfl, ?_, by rw [dist_self]; exact hd⟩
    intro w hw
    exact absurd hw (by rw [hS0]; simp)
  have hv0 : v ≠ 0 := by
    rintro rfl
    obtain ⟨w, hwS⟩ := Set.nonempty_iff_ne_empty.mpr hS0
    have h3 := (hS w hwS).2
    rw [inner_zero_right] at h3
    exact absurd h3 (by norm_num)
  have hnpos : (0:ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
  have hvv : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos hnpos 2
  have hnn : 0 < inner ℝ n n := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hn) 2
  have hvn' : inner ℝ n v = 0 := by rw [real_inner_comm]; exact hvn
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = max 0 (1 - d ^ 2 / (4 * inner ℝ v v)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha_def]; exact le_max_left _ _
  have ha1 : a < 1 := by
    rw [ha_def]
    refine max_lt (by norm_num) ?_
    have hquot : 0 < d ^ 2 / (4 * inner ℝ v v) :=
      div_pos (pow_pos hd 2) (by linarith)
    linarith
  have ha2 : a * a ≤ 1 := by nlinarith
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ,
      b = Real.sqrt (inner ℝ v v * (1 - a * a) / inner ℝ n n) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb_def]; exact Real.sqrt_nonneg _
  have hbdef : b * b * inner ℝ n n = (1 - a * a) * inner ℝ v v := by
    rw [hb_def, Real.mul_self_sqrt]
    · field_simp
    · exact div_nonneg (mul_nonneg hvv.le (by linarith)) hnn.le
  refine ⟨a • v + b • n, ?_, ?_, ?_⟩
  · have hvv2 : inner ℝ (a • v + b • n) (a • v + b • n)
        = a * a * inner ℝ v v + b * b * inner ℝ n n := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hvn, hvn']
      ring
    have hn2 : ‖a • v + b • n‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hvv2, hbdef]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn2
  · intro w hw
    obtain ⟨hwn, hwv⟩ := hS w hw
    have hvv2 : inner ℝ (a • v + b • n) (a • v + b • n)
        = a * a * inner ℝ v v + b * b * inner ℝ n n := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hvn, hvn']
      ring
    have hinnerwX : inner ℝ w (a • v + b • n)
        = a * inner ℝ w v + b * inner ℝ w n := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hnormeq : inner ℝ (a • v + b • n) (a • v + b • n) = inner ℝ v v := by
      rw [hvv2, hbdef]
      ring
    have hI : ‖w - (a • v + b • n)‖ ^ 2
        = inner ℝ w w - 2 * inner ℝ w (a • v + b • n)
          + inner ℝ (a • v + b • n) (a • v + b • n) := by
      rw [show ‖w - (a • v + b • n)‖ ^ 2
          = inner ℝ (w - (a • v + b • n)) (w - (a • v + b • n))
          from (real_inner_self_eq_norm_sq _).symm,
        inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (a • v + b • n) w]
      ring
    have hJ : ‖w - v‖ ^ 2 = inner ℝ w w - 2 * inner ℝ w v + inner ℝ v v := by
      rw [show ‖w - v‖ ^ 2 = inner ℝ (w - v) (w - v)
          from (real_inner_self_eq_norm_sq _).symm,
        inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v w]
      ring
    obtain ⟨u', hu'def⟩ : ∃ u' : ℝ, u' = -(b * inner ℝ w n) := ⟨_, rfl⟩
    have hu'0 : 0 ≤ u' := by
      rw [hu'def]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb0 hwn)
    have hfinal : ‖w - (a • v + b • n)‖ ^ 2 - ‖w - v‖ ^ 2
        = 2 * ((1 - a) * inner ℝ w v) + 2 * ((1 - a) * u') + 2 * (a * u') := by
      rw [hI, hJ, hinnerwX, hnormeq, hu'def]
      ring
    have e1 : (0:ℝ) < 2 * ((1 - a) * inner ℝ w v) := by
      have : (0:ℝ) < (1 - a) * inner ℝ w v := mul_pos (by linarith) hwv
      linarith
    have e2 : (0:ℝ) ≤ 2 * ((1 - a) * u') :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hu'0)
    have e3 : (0:ℝ) ≤ 2 * (a * u') :=
      mul_nonneg (by norm_num) (mul_nonneg ha0 hu'0)
    have hdiff : (0:ℝ) < ‖w - (a • v + b • n)‖ ^ 2 - ‖w - v‖ ^ 2 := by
      rw [hfinal]
      linarith
    have hlt : ‖w - v‖ < ‖w - (a • v + b • n)‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (a • v + b • n) w, norm_sub_rev v w]
    exact hlt
  · have hvv2 : inner ℝ (a • v + b • n) (a • v + b • n)
        = a * a * inner ℝ v v + b * b * inner ℝ n n := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hvn, hvn']
      ring
    have hinner_vX : inner ℝ v (a • v + b • n) = a * inner ℝ v v := by
      simp only [inner_add_right, real_inner_smul_right, hvn]
      ring
    have hvv2 : inner ℝ (a • v + b • n) (a • v + b • n)
        = a * a * inner ℝ v v + b * b * inner ℝ n n := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hvn, hvn']
      ring
    rw [hbdef] at hvv2
    have hdd : ‖v - (a • v + b • n)‖ ^ 2 = 2 * ((1 - a) * inner ℝ v v) := by
      rw [show ‖v - (a • v + b • n)‖ ^ 2
          = inner ℝ (v - (a • v + b • n)) (v - (a • v + b • n))
          from (real_inner_self_eq_norm_sq _).symm]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hvn, hvn']
      have hcancel : inner ℝ v v * a ^ 2 + b ^ 2 * inner ℝ n n = inner ℝ v v := by
        have h2 : b ^ 2 * inner ℝ n n = (1 - a * a) * inner ℝ v v := by
          rw [pow_two, hbdef]
        rw [h2]
        ring
      linarith [hcancel]
    have hsub : 1 - a ≤ d ^ 2 / (4 * inner ℝ v v) := by
      have := le_max_right (0:ℝ) (1 - d ^ 2 / (4 * inner ℝ v v))
      linarith
    have hmul : (1 - a) * inner ℝ v v ≤ d ^ 2 / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hsub hvv.le
      have h2 : (d ^ 2 / (4 * inner ℝ v v)) * inner ℝ v v = d ^ 2 / 4 := by
        field_simp
      linarith [h1, h2]
    have hbound : ‖v - (a • v + b • n)‖ ^ 2 < d ^ 2 := by
      rw [hdd]
      have h2 : (0:ℝ) < d ^ 2 := pow_pos hd 2
      have hle : 2 * ((1 - a) * inner ℝ v v) ≤ d ^ 2 / 2 := by linarith
      linarith
    have hlt : ‖v - (a • v + b • n)‖ < d :=
      (sq_lt_sq₀ (norm_nonneg _) hd.le).mp hbound
    rw [dist_eq_norm]
    exact hlt

/-! ## 3. Cross-Product / `sin(azim)` Sign Bridge (`JBDNJJB`) -/


/-! ### Coordinate Coercion Helpers (`V3 → Fin 3 → ℝ`) -/

private theorem fnCoeZero : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl

private theorem fnCoeSub (a b : V3) :
    ((a - b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) - (b : Fin 3 → ℝ) := rfl

private theorem fnCoeAdd (a b : V3) :
    ((a + b : V3) : Fin 3 → ℝ) = (a : Fin 3 → ℝ) + (b : Fin 3 → ℝ) := rfl

private theorem fnCoeSmul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

/-! ### Cross-Product Linearity -/

private theorem fnCrossAdd (p q r : Fin 3 → ℝ) :
    crossProduct (p + q) r = crossProduct p r + crossProduct q r := by
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply]

private theorem fnCrossSmul (t : ℝ) (p r : Fin 3 → ℝ) :
    crossProduct (t • p) r = t • crossProduct p r := by
  funext i
  fin_cases i <;> simp [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.smul_apply]

private theorem fnCrossAdd' (p q r : Fin 3 → ℝ) :
    crossProduct p (q + r) = crossProduct p q + crossProduct p r := by
  rw [← cross_anticomm (q + r) p, ← cross_anticomm q p, ← cross_anticomm r p, fnCrossAdd,
    neg_add]

private theorem fnCrossSmul' (t : ℝ) (p r : Fin 3 → ℝ) :
    crossProduct p (t • r) = t • crossProduct p r := by
  rw [← cross_anticomm (t • r) p, fnCrossSmul, ← cross_anticomm p r, smul_neg, neg_neg]

/-! ### Right-Handed Orthonormal Frame Identities -/

private theorem fnCrossE3E1 {f1 f2 f3 : V3} (h : Orthonormal3 f1 f2 f3) :
    crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ) = (f2 : Fin 3 → ℝ) := by
  have hXf1 : (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) ⬝ᵥ (f1 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self _ _
  have hXf2 : (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) ⬝ᵥ (f2 : Fin 3 → ℝ) = 1 := by
    rw [dotProduct_comm, triple_product_permutation, on3_cross h]
    have h33 : ((f3 : Fin 3 → ℝ)) ⬝ᵥ ((f3 : Fin 3 → ℝ)) = 1 := h.2.2.1
    exact h33
  have hXf3 : (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) ⬝ᵥ (f3 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  have hexp := on3_expand h (WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) : V3)
  rw [hXf1, hXf2, hXf3] at hexp
  simp only [zero_smul, one_smul, zero_add, add_zero] at hexp
  have hcoe : ((WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f1 : Fin 3 → ℝ)) : V3) :
      Fin 3 → ℝ) = (f2 : Fin 3 → ℝ) := by rw [hexp]
  rwa [coe_toLp] at hcoe

private theorem fnCrossE3E2 {f1 f2 f3 : V3} (h : Orthonormal3 f1 f2 f3) :
    crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ) = -(f1 : Fin 3 → ℝ) := by
  have hXf1 : (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) ⬝ᵥ (f1 : Fin 3 → ℝ) = -1 := by
    rw [dotProduct_comm, triple_product_permutation,
      ← cross_anticomm (f1 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ), dotProduct_comm, neg_dotProduct,
      on3_cross h]
    have h33 : ((f3 : Fin 3 → ℝ)) ⬝ᵥ ((f3 : Fin 3 → ℝ)) = 1 := h.2.2.1
    rw [h33]
  have hXf2 : (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) ⬝ᵥ (f2 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self _ _
  have hXf3 : (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) ⬝ᵥ (f3 : Fin 3 → ℝ) = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  have hexp := on3_expand h (WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) : V3)
  rw [hXf1, hXf2, hXf3] at hexp
  simp only [zero_smul, zero_add, add_zero, neg_smul, one_smul] at hexp
  have hcoe : ((WithLp.toLp 2 (crossProduct (f3 : Fin 3 → ℝ) (f2 : Fin 3 → ℝ)) : V3) :
      Fin 3 → ℝ) = -(f1 : Fin 3 → ℝ) := by
    rw [hexp]
    rfl
  rwa [coe_toLp] at hcoe

/-! ### Main Sign Identity: `(v × w) · u = c · sin(azim)` -/

private theorem crossDotEqSmulSin (u v w : V3) (hu : u ≠ 0) (hnc : ¬ Collinear3 0 u v) :
    ∃ c : ℝ, 0 ≤ c ∧
      (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ)
        = c * Real.sin (azim 0 u v w) := by
  classical
  obtain ⟨g1, g2, g3, hf, halign⟩ := exists_on3_eq_smul u hu
  have huc : (u : Fin 3 → ℝ) = ‖u‖ • (g3 : Fin 3 → ℝ) := by
    have h := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) halign
    simpa using h
  have hax : (u - 0 : V3) = dist u 0 • g3 := by
    rw [dist_eq_norm]
    simpa using halign
  have hθ := azim_master 0 u v w
  obtain ⟨-, hθ2, hmain⟩ := hθ
  obtain ⟨k1, k2, hframe⟩ := hmain
  obtain ⟨ψ, r1, r2, hv, hw, hr1, hr2⟩ := hframe g1 g2 g3 hf hax hu
  have hr1pos : 0 < r1 := hr1 hnc
  -- ON 标架正交坐标（Pi 侧）
  have o11 : ((g1 : Fin 3 → ℝ)) ⬝ᵥ ((g1 : Fin 3 → ℝ)) = 1 := hf.1
  have o22 : ((g2 : Fin 3 → ℝ)) ⬝ᵥ ((g2 : Fin 3 → ℝ)) = 1 := hf.2.1
  have o12 : ((g1 : Fin 3 → ℝ)) ⬝ᵥ ((g2 : Fin 3 → ℝ)) = 0 := hf.2.2.2.1
  have o13 : ((g1 : Fin 3 → ℝ)) ⬝ᵥ ((g3 : Fin 3 → ℝ)) = 0 := hf.2.2.2.2.1
  have o23 : ((g2 : Fin 3 → ℝ)) ⬝ᵥ ((g3 : Fin 3 → ℝ)) = 0 := hf.2.2.2.2.2.1
  have o21 : ((g2 : Fin 3 → ℝ)) ⬝ᵥ ((g1 : Fin 3 → ℝ)) = 0 := by
    rw [dotProduct_comm]
    exact o12
  have o1u : ((g1 : Fin 3 → ℝ)) ⬝ᵥ (u : Fin 3 → ℝ) = 0 := by
    rw [huc, dotProduct_smul, o13, smul_zero]
  have o2u : ((g2 : Fin 3 → ℝ)) ⬝ᵥ (u : Fin 3 → ℝ) = 0 := by
    rw [huc, dotProduct_smul, o23, smul_zero]
  -- v/w 的 g-坐标（Pi 侧）
  have hv' : (v : Fin 3 → ℝ) = (r1 * Real.cos ψ) • (g1 : Fin 3 → ℝ)
      + (r1 * Real.sin ψ) • (g2 : Fin 3 → ℝ) + k1 • (u : Fin 3 → ℝ) := by
    have hcc := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hv
    rw [fnCoeAdd, fnCoeSmul, fnCoeAdd, fnCoeSmul, fnCoeSmul, fnCoeSub, fnCoeZero,
      sub_zero, fnCoeSub, fnCoeZero, sub_zero] at hcc
    exact hcc
  have hw' : (w : Fin 3 → ℝ) = (r2 * Real.cos (ψ + azim 0 u v w)) • (g1 : Fin 3 → ℝ)
      + (r2 * Real.sin (ψ + azim 0 u v w)) • (g2 : Fin 3 → ℝ)
      + k2 • (u : Fin 3 → ℝ) := by
    have hcc := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hw
    rw [fnCoeAdd, fnCoeSmul, fnCoeAdd, fnCoeSmul, fnCoeSmul, fnCoeSub, fnCoeZero,
      sub_zero, fnCoeSub, fnCoeZero, sub_zero] at hcc
    exact hcc
  -- W 的 g1/g2 坐标
  have hd1 : (g1 : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)
      = r2 * Real.cos (ψ + azim 0 u v w) := by
    rw [hw', dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul]
    rw [o11, o12, o1u]
    ring
  have hd2 : (g2 : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)
      = r2 * Real.sin (ψ + azim 0 u v w) := by
    rw [hw', dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul]
    rw [o21, o22, o2u]
    ring
  -- cross 积展开
  have hcross : crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)
      = (‖u‖ * (r1 * Real.cos ψ)) • (g2 : Fin 3 → ℝ)
        + (-(‖u‖ * (r1 * Real.sin ψ))) • (g1 : Fin 3 → ℝ) := by
    rw [hv', huc, fnCrossSmul, fnCrossAdd', fnCrossAdd', fnCrossSmul', fnCrossSmul',
      fnCrossSmul', fnCrossSmul', fnCrossE3E1 hf, fnCrossE3E2 hf, cross_self, smul_zero,
      smul_zero, add_zero, smul_add, smul_smul, smul_neg, smul_neg, smul_smul, neg_smul]
  have hkey : (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ)
      = (‖u‖ * r1 * r2) * Real.sin (azim 0 u v w) := by
    rw [hcross, add_dotProduct, neg_smul, neg_dotProduct, smul_dotProduct,
      smul_dotProduct, hd2, hd1]
    have hsub : Real.sin ((ψ + azim 0 u v w) - ψ)
        = Real.sin (ψ + azim 0 u v w) * Real.cos ψ
          - Real.cos (ψ + azim 0 u v w) * Real.sin ψ := Real.sin_sub _ _
    rw [show (ψ + azim 0 u v w) - ψ = azim 0 u v w from by ring] at hsub
    rw [hsub]
    ring
  by_cases hcolw : Collinear3 0 u w
  · -- 退化支：w 在轴上，sin azim = 0 且 cross·w = 0
    have hazim0 : azim 0 u v w = 0 := by
      show (if Collinear3 0 u v ∨ Collinear3 0 u w then (0:ℝ)
        else Classical.epsilon (AzimSpec 0 u v w)) = 0
      rw [if_pos (Or.inr hcolw)]
    obtain ⟨kk, hkw⟩ := (collinear3_iff_smul hu).mp hcolw
    have haxw : (w : Fin 3 → ℝ) = kk • (u : Fin 3 → ℝ) := by
      have hcc := congrArg (fun z : V3 => (z : Fin 3 → ℝ)) hkw
      rw [fnCoeSub, fnCoeZero, sub_zero, fnCoeSmul, fnCoeSub, fnCoeZero, sub_zero] at hcc
      exact hcc
    refine ⟨0, le_refl 0, ?_⟩
    rw [hazim0, Real.sin_zero, haxw, dotProduct_smul, dotProduct_comm,
      dot_self_cross (u : Fin 3 → ℝ) (v : Fin 3 → ℝ), smul_zero]
    ring
  · refine ⟨‖u‖ * r1 * r2,
      mul_nonneg (mul_nonneg (norm_nonneg u) hr1pos.le) (hr2 hcolw).le, hkey⟩

/-- 正弦符号桥（FNJLBXS-compiled.hl:714-745 消费的 JBDNJJB 符号内容 +
SIN_NEG_PI_2PI）：`π ≤ azim 0 u v w` 时 `u cross v · w ≤ 0`。 -/
private theorem sinAzimCrossSign (u v w : V3) (hu : u ≠ 0) (hnc : ¬ Collinear3 0 u v)
    (hge : Real.pi ≤ azim 0 u v w) :
    (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ) ≤ 0 := by
  obtain ⟨c, hc0, hcid⟩ := crossDotEqSmulSin u v w hu hnc
  have hθ2 := azim_lt_two_pi 0 u v w
  have h1 : 0 ≤ azim 0 u v w - Real.pi := by linarith
  have h2 : azim 0 u v w - Real.pi ≤ Real.pi := by linarith
  have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
  have h4 : Real.sin (azim 0 u v w) = -Real.sin (azim 0 u v w - Real.pi) := by
    rw [show azim 0 u v w = (azim 0 u v w - Real.pi) + Real.pi from by ring]
    rw [Real.sin_add]
    simp
  have hs : Real.sin (azim 0 u v w) ≤ 0 := by rw [h4]; linarith
  rw [hcid]
  exact mul_nonpos_of_nonneg_of_nonpos hc0 hs


/-! ## 4. Non-Surrounded Node Separating Plane (`notSurroundedImpOnOneSideOfPlane`) -/

/-! ### `DART1_NOT_COLLINEAR` -/

private theorem dart1NotCollinear {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E) (hd : (v, w) ∈ dart1OfFan V E) : ¬ Collinear3 0 v w :=
  fan_not_collinear hfan hd

/-! ### Non-Collinearity and Nonzero Cross Product -/

private theorem fnNotCollinearSmul {v w : V3}
    (h : ¬ Collinear ℝ ({0, v, w} : Set V3)) :
    v ≠ 0 ∧ w ≠ 0 ∧ ∀ c : ℝ, w ≠ c • v := by
  have hv0 : v ≠ 0 := by
    intro he
    refine h ?_
    have hset : ({0, v, w} : Set V3) = ({0, w} : Set V3) := by
      rw [he]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset]
    exact collinear_pair ℝ (0:V3) w
  have hw0 : w ≠ 0 := by
    intro he
    refine h ?_
    have hset : ({0, v, w} : Set V3) = ({0, v} : Set V3) := by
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

private theorem fnCoeInj {x y : V3} (h : (x : Fin 3 → ℝ) = (y : Fin 3 → ℝ)) : x = y := by
  rw [← WithLp.toLp_ofLp 2 x, ← WithLp.toLp_ofLp 2 y, h]

private theorem fnCrossNeZero {v w : V3} (h : ¬ Collinear3 0 v w) :
    (WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)) : V3) ≠ 0 := by
  obtain ⟨hv0, hw0, hc⟩ := fnNotCollinearSmul h
  have hindep : LinearIndependent ℝ ![(v : Fin 3 → ℝ), (w : Fin 3 → ℝ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hv3 : (s • v + t • w : V3) = 0 := by
      apply fnCoeInj
      rw [WithLp.ofLp_add, fnCoeSmul, fnCoeSmul]
      simpa using hst
    rcases eq_or_ne s 0 with hs0 | hs0
    · rw [hs0, zero_smul, zero_add, smul_eq_zero] at hv3
      rcases hv3 with h1 | h1
      · exact ⟨hs0, h1⟩
      · exact absurd h1 hw0
    · rcases eq_or_ne t 0 with ht0 | ht0
      · rw [ht0, zero_smul, add_zero, smul_eq_zero] at hv3
        rcases hv3 with h1 | h1
        · exact absurd h1 hs0
        · exact absurd h1 hv0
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
  have hcoe : ((WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)) : V3) :
      Fin 3 → ℝ) = crossProduct (v : Fin 3 → ℝ) (w : Fin 3 → ℝ) := coe_toLp _
  rw [← hcoe, hzero] at hcne
  simpa using hcne

/-! ### Right-Hand `dot_toLp` Helper -/

private theorem fnDotToLpRight (p : Fin 3 → ℝ) (y : V3) :
    y ⬝ᵥ (WithLp.toLp 2 p : V3) = (y : Fin 3 → ℝ) ⬝ᵥ p := by
  rw [dotProduct_comm, dot_toLp, dotProduct_comm]

/-! ### `azim_ge_azim_dart` -/

private theorem azimGeAzimDart {V : Set V3} {E : Set (Set V3)} {w u v2 : V3}
    (hfan : FAN 0 V E) (hu : u ∈ setOfEdge w V E) (hv2 : v2 ∈ setOfEdge w V E)
    (hwu : w ≠ u) (hvu : v2 ≠ u) : azim 0 w u v2 ≥ azimDart V E (w, u) := by
  have hVfin : V.Finite := hfan.2.2.1.1
  have huv2 : u ≠ v2 := fun he => hvu he.symm
  have hne : setOfEdge w V E ≠ {u} := by
    intro he
    rw [he] at hv2
    exact hvu (Set.mem_singleton_iff.mp hv2)
  have hdart : azimDart V E (w, u) = Fan.azimFan 0 V E w u := by
    show (if (w, u).1 = (w, u).2 then (2:ℝ) * Real.pi
      else Fan.azimFan 0 V E (w, u).1 (w, u).2) = Fan.azimFan 0 V E w u
    rw [if_neg hwu]
  rw [hdart]
  show (if (setOfEdge w V E).ncard > 1 then azim 0 w u (sigmaFan 0 V E w u)
    else (2:ℝ) * Real.pi) ≤ azim 0 w u v2
  by_cases hcard : (setOfEdge w V E).ncard > 1
  · rw [if_pos hcard]
    exact (SIGMA_FAN hne hfan hu).2.2 v2 hv2 hvu
  · push_neg at hcard
    exfalso
    have hsub2 : ({u, v2} : Set V3) ⊆ setOfEdge w V E := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | hx
      · exact hu
      · rw [hx]
        exact hv2
    have hle : ({u, v2} : Set V3).ncard ≤ (setOfEdge w V E).ncard :=
      Set.ncard_le_ncard hsub2 (remark_finite_fan1 w V E hVfin)
    have h2 : ({u, v2} : Set V3).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp [huv2] : u ∉ ({v2} : Set V3))]
      simp
    omega

/-! ### Separating Plane for Non-Surrounded Nodes -/

theorem notSurroundedImpOnOneSideOfPlane {V : Set V3} {E : Set (Set V3)} {v : V3}
    (hfan : FAN 0 V E) (hv : v ∈ V) (hiso : setOfEdge v V E ≠ ∅)
    (hns : ¬ surroundedNode V E v) :
    ∃ n : V3, n ≠ 0 ∧ inner ℝ v n = 0 ∧ ∀ w ∈ setOfEdge v V E, inner ℝ w n ≤ 0 := by
  classical
  unfold surroundedNode at hns
  push_neg at hns
  obtain ⟨d, hdD, hd1v, hdge⟩ := hns
  have hd : (v, d.2) ∈ dartOfFan V E := by rw [← hd1v]; exact hdD
  have hd1 : (v, d.2) ∈ dart1OfFan V E := by
    have hunion : dartOfFan V E
        = {x | x.1 = x.2 ∧ x.1 ∈ V ∧ setOfEdge x.1 V E = ∅} ∪ dart1OfFan V E := rfl
    rw [hunion] at hd
    rcases (Set.mem_union _ _ _).mp hd with h0 | h1
    · exact absurd (Set.mem_setOf_eq.mp h0).2.2 hiso
    · exact h1
  have he : {v, d.2} ∈ E := hd1
  have hvw : v ≠ d.2 := edge_ne_of_fan hfan he
  have hncol : ¬ Collinear3 0 v d.2 := fan_not_collinear hfan he
  have hv0 : v ≠ 0 := fun hzero => hfan.2.2.2.1 (hzero ▸ hv)
  have hmem2 : d.2 ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v d.2 hfan).mp he
  have h2dart : azimDart V E d = Fan.azimFan 0 V E v d.2 := by
    show (if d.1 = d.2 then (2:ℝ) * Real.pi
      else Fan.azimFan 0 V E d.1 d.2) = Fan.azimFan 0 V E v d.2
    rw [if_neg (show d.1 ≠ d.2 from by rw [hd1v]; exact hvw), hd1v]
  rw [h2dart] at hdge
  refine ⟨(WithLp.toLp 2 (crossProduct (v : Fin 3 → ℝ) (d.2 : Fin 3 → ℝ)) : V3),
    fnCrossNeZero hncol, ?_, ?_⟩
  · rw [inner_eq_dot, fnDotToLpRight]
    exact dot_self_cross (v : Fin 3 → ℝ) (d.2 : Fin 3 → ℝ)
  · intro w2 hw2
    by_cases hw2d2 : w2 = d.2
    · rw [hw2d2]
      rw [inner_eq_dot, fnDotToLpRight]
      exact le_of_eq (dot_cross_self (v : Fin 3 → ℝ) (d.2 : Fin 3 → ℝ))
    · have h1 := azimGeAzimDart hfan hmem2 hw2 hvw hw2d2
      have heq2 : (v, d.2) = d := by
        calc (v, d.2) = (d.1, d.2) := by rw [hd1v]
          _ = d := Prod.mk.eta
      rw [heq2, h2dart] at h1
      have hge : Real.pi ≤ azim 0 v d.2 w2 := by
        calc Real.pi ≤ Fan.azimFan 0 V E v d.2 := hdge
          _ ≤ azim 0 v d.2 w2 := h1.le
      rw [inner_eq_dot, fnDotToLpRight, dotProduct_comm]
      exact sinAzimCrossSign v d.2 w2 hv0 hncol hge


/-! ## 5. Contact-Graph (`ECTC`) Normalization Lemmas -/

/-! ### `ECTC` Edge Membership -/

private theorem ectrPairMem {V : Set V3} {v w : V3} :
    ({v, w} : Set V3) ∈ ECTC V ↔ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w = 2 := by
  constructor
  · rintro ⟨a, b, hab, haV, hbV, hne, hd⟩
    have hv' : v = a ∨ v = b := by
      have hmem : v ∈ ({a, b} : Set V3) := by rw [← hab]; simp
      simpa using hmem
    have hw' : w = a ∨ w = b := by
      have hmem : w ∈ ({a, b} : Set V3) := by rw [← hab]; simp
      simpa using hmem
    rcases hv' with hv1 | hv1
    · have hwb : w = b := by
        rcases hw' with h | h
        · exfalso
          have hmem : b ∈ ({v, w} : Set V3) := by rw [hab]; simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h2 | h2
          · exact hne (hv1.symm.trans h2.symm)
          · exact hne (h.symm.trans h2.symm)
        · exact h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hv1]; exact haV
      · rw [hwb]; exact hbV
      · intro hc
        rw [hv1, hwb] at hc
        exact hne hc
      · rw [hv1, hwb, hd]
    · have hwa : w = a := by
        rcases hw' with h | h
        · exact h
        · exfalso
          have hmem : a ∈ ({v, w} : Set V3) := by rw [hab]; simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h2 | h2
          · exact hne (h2.trans hv1)
          · exact hne (h2.trans h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hv1]; exact hbV
      · rw [hwa]; exact haV
      · intro hc
        rw [hv1, hwa] at hc
        exact hne hc.symm
      · rw [hv1, hwa, dist_comm, hd]
  · rintro ⟨hvV, hwV, hne, hd⟩
    exact ⟨v, w, rfl, hvV, hwV, hne, hd⟩

/-! ### `notSurroundedECTC` (`FNJLBXS-compiled.hl:1547`) -/

private theorem notSurroundedECTC {V : Set V3} (hpack : Packing V) (hsub : V ⊆ ballAnnulus)
    {v : V3} (hv : v ∈ V) (hns : ¬ surroundedNode V (ECTC V) v) :
    ∃ W : Set V3, ∃ f : V3 → V3, Set.BijOn f V W ∧ Packing W ∧ W ⊆ ballAnnulus ∧
      (∀ u ∈ V, ‖u‖ = ‖f u‖) ∧ setOfEdge (f v) W (ECTC W) = ∅ := by
  classical
  have hfin : V.Finite := packingFiniteOfBallAnnulus hpack hsub
  have hVne : V ≠ ∅ := fun hmem => by rw [hmem] at hv; exact hv.elim
  have hvb : v ∈ ballAnnulus := hsub hv
  obtain ⟨hvh2, hvh0⟩ := ContraFan.inBallAnnulus hvb
  -- ECTC-fan（HOL UBHDEUU2：contraveningFanTl + ECTC ⊆ ESTD + CTVTAQA）
  have hECTCsub : ECTC V ⊆ ESTD V := by
    intro e he
    obtain ⟨a, b, rfl, ha, hb, hne, hd⟩ := he
    exact ⟨a, b, rfl, ha, hb, hne, by rw [hd]; norm_num [ContraFan.two_h0]⟩
  have hfan : FAN 0 V (ECTC V) :=
    CTVTAQA (ContraFan.contraveningFanTl V hpack hsub hVne) hECTCsub
  by_cases hX0 : setOfEdge v V (ECTC V) = ∅
  · -- 已孤立：恒等迁移
    refine ⟨V, fun x => x, ⟨fun x hx => hx, fun x y _ _ hxy => hxy, fun x hx => ⟨x, hx, rfl⟩⟩,
      hpack, hsub, fun u _ => rfl, hX0⟩
  obtain ⟨n, hn0, hvn, hwn⟩ := notSurroundedImpOnOneSideOfPlane hfan hv hX0 hns
  have inX : ∀ x : V3, x ∈ setOfEdge v V (ECTC V) ↔ (x ∈ V ∧ x ≠ v ∧ dist x v = 2) := by
    intro x
    simp only [setOfEdge, Set.mem_setOf_eq, ectrPairMem]
    constructor
    · rintro ⟨⟨-, hxV, hvx, hd⟩, -⟩
      exact ⟨hxV, fun hh => hvx hh.symm, by rw [dist_comm]; exact hd⟩
    · rintro ⟨hxV, hxv, hd⟩
      exact ⟨⟨hv, hxV, fun hh => hxv hh.symm, by rw [dist_comm]; exact hd⟩, hxV⟩
  have hXne : (setOfEdge v V (ECTC V)).Nonempty := Set.nonempty_iff_ne_empty.mpr hX0
  obtain ⟨Y, hYdef⟩ : ∃ Y : Set V3, Y = (V \ {v}) \ setOfEdge v V (ECTC V) := ⟨_, rfl⟩
  have finY : Y.Finite := by
    rw [hYdef]
    exact (hfin.subset Set.sdiff_subset).subset (Set.sdiff_subset)
  have inY : ∀ y : V3, y ∈ Y ↔ (y ∈ V ∧ y ≠ v ∧ 2 < dist y v) := by
    intro y
    rw [hYdef, Set.mem_diff, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hyV, hyv⟩, hx⟩
      have h2 : 2 ≤ dist y v := hpack.dist_ge_two hyV hv hyv
      rcases lt_or_eq_of_le h2 with hlt | heq
      · exact ⟨hyV, hyv, hlt⟩
      · exact absurd ((inX y).mpr ⟨hyV, hyv, heq.symm⟩) hx
    · rintro ⟨hyV, hyv, hgt⟩
      refine ⟨⟨hyV, fun hh => hyv (Set.mem_singleton_iff.mp hh)⟩, fun hx => ?_⟩
      obtain ⟨-, -, hd⟩ := (inX y).mp hx
      linarith
  -- e：Y 空取 1，非空取 dist 余量最小；0 < e ≤ 1 且 Y 上 e + 2 ≤ dist y v
  obtain ⟨e, he0, he1, hYbound⟩ :
      ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ y ∈ Y, e + 2 ≤ dist y v := by
    by_cases hY0 : Y = ∅
    · refine ⟨1, by norm_num, by norm_num, ?_⟩
      rw [hY0]
      rintro y hy
      exact absurd hy (Set.notMem_empty y)
    · have hYpos : ∀ y ∈ Y, 0 < dist y v - 2 := by
        intro y hy
        have hy' := (inY y).mp hy
        linarith
      obtain ⟨y0, hy0Y⟩ := Set.nonempty_iff_ne_empty.mpr hY0
      have hTne : ((finY.toFinset.image fun y : V3 => dist y v - 2)).Nonempty :=
        ⟨dist y0 v - 2, Finset.mem_image.mpr ⟨y0, finY.mem_toFinset.mpr hy0Y, rfl⟩⟩
      have hmin' : ∀ z ∈ finY.toFinset.image (fun y : V3 => dist y v - 2),
          (finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne ≤ z := by
        intro z hz
        exact Finset.min'_le (finY.toFinset.image (fun y : V3 => dist y v - 2)) z hz
      have hminMem : (finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne
          ∈ finY.toFinset.image (fun y : V3 => dist y v - 2) := Finset.min'_mem _ hTne
      obtain ⟨y1, hy1, hy1v⟩ := Finset.mem_image.mp hminMem
      have hy1v' : (finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne
          = dist y1 v - 2 := hy1v.symm
      have hmpos : 0 < (finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne := by
        rw [hy1v']
        exact hYpos y1 (finY.mem_toFinset.mp hy1)
      refine ⟨min ((finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne) 1,
        lt_min hmpos (by norm_num), min_le_right _ _, ?_⟩
      intro y hy
      have hz' : (finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne
          ≤ dist y v - 2 :=
        hmin' _ (Finset.mem_image.mpr ⟨y, finY.mem_toFinset.mpr hy, rfl⟩)
      have he' : min ((finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne) 1
          ≤ (finY.toFinset.image (fun y : V3 => dist y v - 2)).min' hTne :=
        min_le_left _ _
      linarith
  -- 扰动前提：X 上 0 < w·v（dot_pos_lemma）+ w·n ≤ 0（分离平面）
  have hXv : ∀ w ∈ setOfEdge v V (ECTC V), 0 < inner ℝ w v := by
    intro w hw
    obtain ⟨hwV, hwv, hd⟩ := (inX w).mp hw
    have hwb : w ∈ ballAnnulus := hsub hwV
    have hdle : dist w v ≤ 2 * h0 := by
      rw [hd]
      have h1 : (1:ℝ) ≤ h0 := by norm_num [h0]
      linarith
    exact ContraFan.dot_pos_lemma hwb hvb hdle
  obtain ⟨u, hunorm, hdlt, hduv⟩ :=
    perturbationLemma e he0 hn0 hvn (setOfEdge v V (ECTC V))
      (fun w hw => ⟨hwn w hw, hXv w hw⟩)
  have hvu : v ≠ u := by
    intro hcon
    obtain ⟨x, hx⟩ := hXne
    have h1 := hdlt x hx
    rw [hcon] at h1
    exact lt_irrefl _ h1
  have huV : u ∉ V := by
    intro hu
    have h2 := hpack.dist_ge_two hu hv (fun hh => hvu hh.symm)
    have h3 : dist v u < e := hduv
    rw [dist_comm] at h3
    linarith
  -- u 离 V \ {v} 中每点 > 2（ packing 与 u-孤立共用）
  have hgt : ∀ z : V3, z ∈ V → z ≠ v → 2 < dist u z := by
    intro z hz hzv
    by_cases hzX : z ∈ setOfEdge v V (ECTC V)
    · have h2 : dist z v = 2 := ((inX z).mp hzX).2.2
      calc (2:ℝ) = dist v z := by rw [dist_comm]; exact h2.symm
        _ < dist u z := hdlt z hzX
    · have hyz : z ∈ Y := by
        rw [hYdef, Set.mem_diff, Set.mem_diff, Set.mem_singleton_iff]
        exact ⟨⟨hz, hzv⟩, hzX⟩
      have hbound := hYbound z hyz
      have htri : dist z v ≤ dist z u + dist u v := dist_triangle z u v
      have hdc : dist u v = dist v u := dist_comm u v
      rw [dist_comm]
      linarith
  refine ⟨insert u (V \ {v}), fun x => if x = v then u else x, ?_, ?_, ?_, ?_, ?_⟩

  · -- BijOn
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      show (if x = v then u else x) ∈ insert u (V \ {v})
      by_cases hxv : x = v
      · rw [if_pos hxv]
        exact Set.mem_insert u (V \ {v})
      · rw [if_neg hxv]
        exact Set.mem_insert_of_mem u ⟨hx, hxv⟩
    · intro x hx y hy hxy
      have hxy' : (if x = v then u else x) = (if y = v then u else y) := hxy
      by_cases hxv : x = v
      · by_cases hyv : y = v
        · exact hxv.trans hyv.symm
        · rw [if_pos hxv, if_neg hyv] at hxy'
          exact absurd (hxy'.symm ▸ hy) huV
      · by_cases hyv : y = v
        · rw [if_neg hxv, if_pos hyv] at hxy'
          exact absurd (hxy' ▸ hx) huV
        · rw [if_neg hxv, if_neg hyv] at hxy'
          exact hxy'
    · intro z hz
      by_cases hzu : z = u
      · refine ⟨v, hv, ?_⟩
        show (if v = v then u else v) = z
        rw [if_pos rfl, hzu]
      · have hz' : z ∈ V ∧ z ≠ v := by
          rcases Set.mem_insert_iff.mp hz with h | h
          · exact absurd h hzu
          · exact ⟨h.1, fun hh => h.2 (by rw [hh]; simp)⟩
        refine ⟨z, hz'.1, ?_⟩
        show (if z = v then u else z) = z
        rw [if_neg hz'.2]
  · -- packing：u 离 V \ {v} 中每点 > 2
    intro a ha b hb hab
    rcases Set.mem_insert_iff.mp ha with ha0 | ha' <;>
      rcases Set.mem_insert_iff.mp hb with hb0 | hb'
    · rw [ha0, hb0]
    · have h2 : (2:ℝ) ≤ dist a b := by
        rw [ha0]
        exact le_of_lt (hgt b hb'.1 hb'.2)
      exact absurd hab (not_lt.mpr h2)
    · have h2 : (2:ℝ) ≤ dist a b := by
        rw [hb0, dist_comm]
        exact le_of_lt (hgt a ha'.1 ha'.2)
      exact absurd hab (not_lt.mpr h2)
    · exact hpack a ha'.1 b hb'.1 hab
  · -- ⊆ ballAnnulus：u 与 v 等长
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx0 | hx'
    · rw [hx0, ballAnnulus, Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right]
      refine ⟨?_, ?_⟩
      · rw [hunorm]; exact hvh0
      · rw [hunorm]; exact not_lt.mpr hvh2
    · exact hsub hx'.1
  · -- 保范
    intro x hx
    show ‖x‖ = ‖(if x = v then u else x)‖
    by_cases hxv : x = v
    · rw [if_pos hxv, hunorm, hxv]
    · rw [if_neg hxv]
  · -- f v = u 孤立
    show setOfEdge (if v = v then u else v) (insert u (V \ {v}))
      (ECTC (insert u (V \ {v}))) = ∅
    rw [if_pos rfl, setOfEdge, Set.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨he, hzW⟩ := hz
    obtain ⟨-, hzW', huz, hduz⟩ := ectrPairMem.mp he
    have hzu : z ≠ u := fun hh => huz hh.symm
    have hz' : z ∈ V \ {v} := by
      rcases Set.mem_insert_iff.mp hzW with h | h
      · exact absurd h hzu
      · exact h
    have h2 := hgt z hz'.1 hz'.2
    rw [hduz] at h2
    linarith

/-! ### `isolatedNodeNormECTC` (`FNJLBXS-compiled.hl:1631`) -/

theorem isolatedNodeNormECTC {V : Set V3} (hpack : Packing V) (hsub : V ⊆ ballAnnulus)
    (hmax : ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V)
    {v : V3} (hv : v ∈ V) (hedges : setOfEdge v V (ECTC V) = ∅) : ‖v‖ = 2 := by
  classical
  have hvb : v ∈ ballAnnulus := hsub hv
  obtain ⟨hvh2, hvh0⟩ := ContraFan.inBallAnnulus hvb
  by_cases hgt2 : 2 < ‖v‖
  · exfalso
    have hfin : V.Finite := packingFiniteOfBallAnnulus hpack hsub
    have hnormpos : (0:ℝ) < ‖v‖ := by linarith
    by_cases hV0 : V = {v}
    · -- 情形 A：单点集，{w, -w} 的 scriptL = 2 > 1 ≥ scriptL V
      set w : V3 := (2 / ‖v‖) • v with hwdef
      have hvne : ‖v‖ ≠ 0 := ne_of_gt hnormpos
      have hwnorm : ‖w‖ = 2 := by
        rw [hwdef, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by norm_num : (0:ℝ) < 2) hnormpos)]
        field_simp
      have hwne : w ≠ -w := by
        intro hcon
        have hsum : w + w = 0 := eq_neg_iff_add_eq_zero.mp hcon
        have hprod : (2:ℝ) • w = (0:V3) := by rw [two_smul ℝ]; exact hsum
        have hnorm0 : ‖w‖ = 0 := by
          have h2 : ‖(2:ℝ) • w‖ = ‖(0:V3)‖ := by rw [hprod]
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (show (0:ℝ) < 2 by norm_num), norm_zero] at h2
          linarith
        rw [hwnorm] at hnorm0
        norm_num at hnorm0
      have h4 : dist w (-w) = 4 := by
        have he : w - (-w) = (2:ℝ) • w := by rw [sub_eq_add_neg, neg_neg, ← two_smul ℝ]
        rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
          abs_of_pos (show (0:ℝ) < 2 by norm_num), hwnorm]
        norm_num
      have hWpack : Packing ({w, -w} : Set V3) := by
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with ha0 | ha1
        · rcases Set.mem_insert_iff.mp hb with hb0 | hb1
          · rw [ha0, hb0]
          · rw [ha0] at hab
            have hb2 : b = -w := Set.mem_singleton_iff.mp hb1
            rw [hb2, h4] at hab
            norm_num at hab
        · rcases Set.mem_insert_iff.mp hb with hb0 | hb1
          · have ha2 : a = -w := Set.mem_singleton_iff.mp ha1
            rw [ha2] at hab
            rw [hb0, dist_comm, h4] at hab
            norm_num at hab
          · have ha2 : a = -w := Set.mem_singleton_iff.mp ha1
            have hb2 : b = -w := Set.mem_singleton_iff.mp hb1
            rw [ha2, hb2]
      have hWsub : ({w, -w} : Set V3) ⊆ ballAnnulus := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hx0 | hx1
        · rw [hx0, ballAnnulus, Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball,
            dist_zero_right, hwnorm]
          exact ⟨by norm_num [ContraFan.two_h0], not_lt.mpr le_rfl⟩
        · have hx2 : x = -w := Set.mem_singleton_iff.mp hx1
          rw [hx2, ballAnnulus, Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball,
            dist_zero_right, norm_neg, hwnorm]
          exact ⟨by norm_num [ContraFan.two_h0], not_lt.mpr le_rfl⟩
      have hWfin : ({w, -w} : Set V3).Finite := Set.Finite.insert w (Set.finite_singleton (-w))
      have hWtofin : hWfin.toFinset = insert w ({-w} : Finset V3) := by
        ext x
        simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
      have hWscript : scriptL ({w, -w} : Set V3) = 2 := by
        rw [scriptL, dif_pos hWfin, hWtofin,
          Finset.sum_insert (fun hc => hwne (Finset.mem_singleton.mp hc)),
          Finset.sum_singleton, norm_neg]
        have h1 : lmfun 1 = 1 := by
          rw [lmfun, if_pos (show (1:ℝ) ≤ h0 by norm_num [h0])]
          exact div_self (show (h0:ℝ) - 1 ≠ 0 by norm_num [h0])
        rw [show ‖w‖ / 2 = (1:ℝ) from by rw [hwnorm]; norm_num, h1]
        norm_num
      have hV1 : ({v} : Set V3).Finite := Set.finite_singleton v
      have hVscript : scriptL ({v} : Set V3) = lmfun (‖v‖ / 2) := by
        rw [scriptL, dif_pos hV1]
        have hto : hV1.toFinset = {v} := by ext x; simp
        rw [hto, Finset.sum_singleton]
      have hVsc : scriptL V = lmfun (‖v‖ / 2) := by rw [hV0]; exact hVscript
      have hcon := hmax ({w, -w} : Set V3) hWpack hWsub
      rw [hWscript, hVsc] at hcon
      have hlt1 : lmfun (‖v‖ / 2) < 1 := by
        rw [lmfun, if_pos (by linarith : ‖v‖ / 2 ≤ h0),
          div_lt_one (show (0:ℝ) < h0 - 1 by norm_num [h0])]
        linarith
      linarith
    · -- 情形 B：V ≠ {v}，径向内移
      obtain ⟨u0, hu0V, hu0v⟩ : ∃ u : V3, u ∈ V ∧ u ≠ v := by
        by_contra hcon
        push_neg at hcon
        exact hV0 (Set.eq_singleton_iff_unique_mem.mpr ⟨hv, fun x hx => hcon x hx⟩)
      have hmin : ∀ y ∈ V, y ≠ v → dist y v - 2
          ∈ (hfin.toFinset.erase v).image (fun z : V3 => dist z v - 2) := by
        intro y hy hyv
        exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyv, hfin.mem_toFinset.mpr hy⟩,
          rfl⟩
      have hEne : ((hfin.toFinset.erase v).image fun z : V3 => dist z v - 2).Nonempty :=
        ⟨dist u0 v - 2, hmin u0 hu0V hu0v⟩
      obtain ⟨m, hmpos, hminle⟩ : ∃ m : ℝ, 0 < m ∧ ∀ y ∈ V, y ≠ v → m ≤ dist y v - 2 := by
        obtain ⟨y1, hy1, hy1v⟩ :=
          Finset.mem_image.mp (((hfin.toFinset.erase v).image
            fun z : V3 => dist z v - 2).min'_mem hEne)
        obtain ⟨hy1v', hy1D⟩ := Finset.mem_erase.mp hy1
        have hy1V : y1 ∈ V := hfin.mem_toFinset.mp hy1D
        have hy1eq : ((hfin.toFinset.erase v).image
            fun z : V3 => dist z v - 2).min' hEne = dist y1 v - 2 := hy1v.symm
        refine ⟨((hfin.toFinset.erase v).image fun z : V3 => dist z v - 2).min' hEne, ?_, ?_⟩
        · rw [hy1eq]
          by_contra hcon
          push_neg at hcon
          have h2le : dist y1 v ≤ 2 := by linarith
          have h2ge : 2 ≤ dist y1 v := hpack.dist_ge_two hy1V hv hy1v'
          have hy1edge : y1 ∈ setOfEdge v V (ECTC V) := by
            refine ⟨?_, hy1V⟩
            exact ectrPairMem.mpr ⟨hv, hy1V, fun hh => hy1v' hh.symm,
              by rw [dist_comm]; linarith⟩
          rw [hedges] at hy1edge
          exact hy1edge
        · intro y hy hyv
          exact Finset.min'_le ((hfin.toFinset.erase v).image fun z : V3 => dist z v - 2)
            (dist y v - 2) (hmin y hy hyv)
      obtain ⟨e, he0, he1, hedvw⟩ :
          ∃ e : ℝ, 0 < e ∧ e < 1 ∧ dist v ((1 - e) • v) = min m (‖v‖ - 2) := by
        refine ⟨min m (‖v‖ - 2) / ‖v‖, ?_, ?_, ?_⟩
        · apply div_pos _ hnormpos
          exact lt_min hmpos (by linarith)
        · have h1 : min m (‖v‖ - 2) / ‖v‖ ≤ (‖v‖ - 2) / ‖v‖ :=
            (div_le_div_iff_of_pos_right hnormpos).mpr (min_le_right m (‖v‖ - 2))
          have h2 : (‖v‖ - 2) / ‖v‖ < 1 := by
            rw [div_lt_one hnormpos]
            linarith
          linarith
        · have hsub : v - (1 - min m (‖v‖ - 2) / ‖v‖) • v
              = (min m (‖v‖ - 2) / ‖v‖) • v := by
            have hexpand : (1 - min m (‖v‖ - 2) / ‖v‖) • v
                = v - (min m (‖v‖ - 2) / ‖v‖) • v := by rw [sub_smul, one_smul]
            rw [hexpand, sub_sub_cancel]
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos (lt_min hmpos (by linarith)) hnormpos), mul_comm]
          exact mul_div_cancel₀ (min m (‖v‖ - 2)) (ne_of_gt hnormpos)
      obtain ⟨w, hwdef⟩ : ∃ w : V3, w = (1 - e) • v := ⟨_, rfl⟩
      have hdvw' : dist v w = min m (‖v‖ - 2) := by rw [hwdef]; exact hedvw
      have hdisteq : dist v w = e * ‖v‖ := by
        rw [hwdef, dist_eq_norm]
        have hsub : v - (1 - e) • v = e • v := by
          have hexpand : (1 - e) • v = v - e • v := by rw [sub_smul, one_smul]
          rw [hexpand, sub_sub_cancel]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < e)]
      have hnormeq : ‖w‖ + dist v w = ‖v‖ := by
        have h1 : ‖w‖ = (1 - e) * ‖v‖ := by
          rw [hwdef, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (show (0:ℝ) ≤ 1 - e by linarith)]
        rw [h1, hdisteq]
        have h2 : (1 - e) * ‖v‖ + e * ‖v‖ = (1 - e + e) * ‖v‖ := by ring
        rw [h2]
        have h3 : (1 - e + e : ℝ) = 1 := by ring
        rw [h3, one_mul]
      have hwnormge : (2:ℝ) ≤ ‖w‖ := by
        have hle : min m (‖v‖ - 2) ≤ ‖v‖ - 2 := min_le_right m (‖v‖ - 2)
        linarith [hnormeq, hdvw', hle]
      have hwnormlt : ‖w‖ < ‖v‖ := by
        have hposd : 0 < dist v w := by
          rw [hdisteq]
          exact mul_pos he0 hnormpos
        linarith [hnormeq, hposd]
      have hwne : w ≠ v := fun hcon => lt_irrefl _ (hcon ▸ hwnormlt)
      have hwVd : w ∉ V \ {v} := by
        rintro ⟨hwV, hwv⟩
        have hminle' := hminle w hwV hwv
        have hle : min m (‖v‖ - 2) ≤ dist w v - 2 :=
          le_trans (min_le_left m (‖v‖ - 2)) hminle'
        rw [dist_comm, hdvw'] at hle
        linarith
      have hdgw : ∀ z : V3, z ∈ V → z ≠ v → 2 ≤ dist z w := by
        intro z hz hzv
        have hminle' := hminle z hz hzv
        have htri : dist z v ≤ dist z w + dist w v := dist_triangle z w v
        have hdwv : dist w v = dist v w := dist_comm w v
        rw [hdwv] at htri
        have hle : min m (‖v‖ - 2) ≤ m := min_le_left m (‖v‖ - 2)
        linarith [htri, hminle', hle, hdvw']
      have hWpack : Packing (insert w (V \ {v})) := by
        intro a ha b hb hab
        rcases Set.mem_insert_iff.mp ha with ha0 | ha' <;>
          rcases Set.mem_insert_iff.mp hb with hb0 | hb'
        · rw [ha0, hb0]
        · have h2 : (2:ℝ) ≤ dist a b := by
            rw [ha0, dist_comm]
            exact hdgw b hb'.1 hb'.2
          exact absurd hab (not_lt.mpr h2)
        · have h2 : (2:ℝ) ≤ dist a b := by
            rw [hb0]
            exact hdgw a ha'.1 ha'.2
          exact absurd hab (not_lt.mpr h2)
        · exact hpack a ha'.1 b hb'.1 hab
      have hWsub : insert w (V \ {v}) ⊆ ballAnnulus := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with hx0 | hx'
        · rw [hx0, ballAnnulus, Set.mem_diff, Metric.mem_closedBall, Metric.mem_ball,
            dist_zero_right]
          refine ⟨?_, ?_⟩
          · linarith [hwnormge, hwnormlt, hvh0]
          · exact not_lt.mpr hwnormge
        · exact hsub hx'.1
      have hcon := hmax (insert w (V \ {v})) hWpack hWsub
      have hVsum : scriptL V
          = lmfun (‖v‖ / 2) + ∑ x ∈ hfin.toFinset.erase v, lmfun (‖x‖ / 2) := by
        rw [scriptL, dif_pos hfin]
        have hsplit : insert v (hfin.toFinset.erase v) = hfin.toFinset :=
          Finset.insert_erase (hfin.mem_toFinset.mpr hv)
        nth_rewrite 1 [← hsplit]
        rw [Finset.sum_insert (fun hc => (Finset.mem_erase.mp hc).1 rfl)]
      have hWsum : scriptL (insert w (V \ {v}))
          = lmfun (‖w‖ / 2) + ∑ x ∈ hfin.toFinset.erase v, lmfun (‖x‖ / 2) := by
        have hWfin : (insert w (V \ {v})).Finite :=
          Set.Finite.insert w (hfin.subset Set.sdiff_subset)
        have htofin : hWfin.toFinset = insert w (hfin.toFinset.erase v) := by
          ext x
          simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Set.mem_insert_iff,
            Finset.mem_erase, Set.mem_diff, Set.mem_singleton_iff]
          tauto
        rw [scriptL, dif_pos hWfin, htofin,
          Finset.sum_insert (fun hc => hwVd ⟨hfin.mem_toFinset.mp (Finset.mem_erase.mp hc).2,
            (Finset.mem_erase.mp hc).1⟩)]
      have hlmgood : lmfun (‖v‖ / 2) < lmfun (‖w‖ / 2) := by
        have hb1 : ‖v‖ / 2 ≤ h0 := by linarith
        have hb2 : ‖w‖ / 2 ≤ h0 := by linarith
        have e1 : lmfun (‖v‖ / 2) = (h0 - ‖v‖ / 2) / (h0 - 1) := by
          rw [lmfun, if_pos hb1]
        have e2 : lmfun (‖w‖ / 2) = (h0 - ‖w‖ / 2) / (h0 - 1) := by
          rw [lmfun, if_pos hb2]
        rw [e1, e2]
        have hd : (0:ℝ) < h0 - 1 := by norm_num [h0]
        have k1 : (0:ℝ) ≤ h0 - ‖w‖ / 2 := by linarith
        have k2 : h0 - ‖v‖ / 2 < h0 - ‖w‖ / 2 := by linarith
        exact (div_lt_div_iff_of_pos_right hd).mpr k2
      rw [hWsum, hVsum] at hcon
      linarith
  · -- ‖v‖ ≤ 2：与 annulus 下界 2 ≤ ‖v‖ 夹出等式
    linarith

/-! ### `notSurroundedNodeNormECTC` (`FNJLBXS-compiled.hl:1727`) -/

theorem notSurroundedNodeNormECTC {V : Set V3} (hpack : Packing V)
    (hsub : V ⊆ ballAnnulus)
    (hmax : ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V)
    {v : V3} (hv : v ∈ V) (hns : ¬ surroundedNode V (ECTC V) v) : ‖v‖ = 2 := by
  classical
  have hfin : V.Finite := packingFiniteOfBallAnnulus hpack hsub
  obtain ⟨W, f, hbij, hWp, hWs, hnorm, hiso⟩ := notSurroundedECTC hpack hsub hv hns
  have hmaxW : ∀ U : Set V3, Packing U → U ⊆ ballAnnulus → scriptL U ≤ scriptL W := by
    intro U hUp hUs
    have h1 := hmax U hUp hUs
    rw [bijScriptL hfin f hbij hnorm] at h1
    exact h1
  have hfvW : f v ∈ W := hbij.1 hv
  have hfvnorm := isolatedNodeNormECTC hWp hWs hmaxW hfvW hiso
  rw [hnorm v hv]
  exact hfvnorm

end Kepler.Assembly
