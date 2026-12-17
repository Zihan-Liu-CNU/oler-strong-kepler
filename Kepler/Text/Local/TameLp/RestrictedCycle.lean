module

public import Kepler.Text.Local.TameLp.LpFanYKit

@[expose] public section

/-!
# Restricted Packing, `σ`-Cycle Coverage, and Simple Face Cycles

Local-fan restriction properties and single-cycle face geometry ported from
Flyspeck `lp_main_estimate-compiled.hl` and `LVDUCXU.hl`:
* Restricted packing, standard-edge transfer, and `tauFun`–`tauVEF` bridge (`yk6_*`).
* `σ`-orbit single-cycle coverage theory and simple face-cycle vertex
  distinctness (`yk8_face_fst_inj`, `yk8_ncard_vPrime_eq`).
* Restricted neighborhood cardinality 2, `σ'` involution, and `darts'`
  cardinality `2k`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

variable {V : Set V3} {E : Set (Set V3)} {x : V3}

/-! ## 1. Restricted Packing, Local Standard Edges, and `tauFun`–`tauVEF` Bridge -/

variable {V : Set V3} {E : Set (Set V3)}

/-- ① `v_prime` ⊆ V（localization.hl:97 定义自带；lp_main_estimate:126
`v_prime_subset` 的内容）。 -/
private theorem yk6_vPrime_subset (f : Set (V3 × V3)) : vPrime_p2 V f ⊆ V := by
  intro v hv
  exact (Set.mem_setOf_eq.mp hv).1

/-- ① `packing_v_prime`（lp_main_estimate:119）：packing 对子集遗传
（Rdwkarc.PACKING_SUBSET 的内容；`Packing` 是逐点距离条件，子集平凡继承）。 -/
theorem yk6_packing_vPrime (f : Set (V3 × V3)) (hpack : Packing V) :
    Packing (vPrime_p2 V f) := fun u hu v2 hv2 hlt =>
  hpack u (yk6_vPrime_subset f hu) v2 (yk6_vPrime_subset f hv2) hlt

/-- 装配前提 3 的 vPrime 侧：`v_prime` ⊆ ballAnnulus（v_prime_subset +
LpFan.4 的内容；`v_prime V f ⊆ V ⊆ ballAnnulus`）。 -/
theorem yk6_vPrime_sub_ballAnnulus (f : Set (V3 × V3)) (hsub : V ⊆ ballAnnulus) :
    vPrime_p2 V f ⊆ ballAnnulus := fun v hv => hsub (yk6_vPrime_subset f hv)

/-- `in_e_prime`（lp_main_estimate:133）：e_prime 的无向刻画（纯集合簿记，
PER_SET2 路线）。 -/
theorem yk6_in_ePrime (f : Set (V3 × V3)) (v w : V3) :
    {v, w} ∈ ePrime_p2 E f ↔ {v, w} ∈ E ∧ ((v, w) ∈ f ∨ (w, v) ∈ f) := by
  constructor
  · rintro ⟨a, c, heq, hEe, hac⟩
    rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by rw [h1, h2]; exact hEe, Or.inl ?_⟩
      rw [h1, h2]
      exact hac
    · refine ⟨by rw [h1, h2, Set.pair_comm c a]; exact hEe, Or.inr ?_⟩
      rw [h1, h2]
      exact hac
  · rintro ⟨hEe, hd | hd⟩
    · exact ⟨v, w, rfl, hEe, hd⟩
    · refine ⟨w, v, (Set.pair_comm w v).symm, ?_, hd⟩
      rw [Set.pair_comm w v]
      exact hEe

/-- e_prime ⊆ E（定义自带；local_diag/std 绕行的公共引道）。 -/
theorem yk6_ePrime_subset (f : Set (V3 × V3)) : ePrime_p2 E f ⊆ E := by
  intro e he
  obtain ⟨a, c, heq, hEe, -⟩ := Set.mem_setOf_eq.mp he
  rw [heq]
  exact hEe

/-- ③ `local_std` 绕行（lp_main_estimate:598 的 Std 节内容）：e_prime 的边
两端 `2 ≤ dist ≤ 2h0`（≥2 由 Packing + 两端 ∈ V，≤2h0 由 E = ESTD V 定义性）。
HOL 一般形是轨道迭代 IFF（f_surr_in_e_prime + 逐 k 枚举），Std 节只需本形。
~40 行内闭合，零阻塞。 -/
theorem yk6_local_std (hfan : FAN 0 V (ESTD V)) (hpack : Packing V)
    (f : Set (V3 × V3)) {v w : V3} (he : {v, w} ∈ ePrime_p2 (ESTD V) f) :
    2 ≤ dist v w ∧ dist v w ≤ 2 * h0 := by
  obtain ⟨a, c, heq, hEe, hac⟩ := Set.mem_setOf_eq.mp he
  have hd1 : (a, c) ∈ dart1OfFan V (ESTD V) := hEe
  have hmemV := yk_in_dart_inV hfan hd1
  have hne : a ≠ c := edge_ne_of_fan hfan hd1
  have hge : 2 ≤ dist a c := Packing.dist_ge_two hpack hmemV.1 hmemV.2 hne
  have hle := (wk_estd_dist_le hEe).2
  rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by rw [h1, h2]; exact hge, by rw [h1, h2]; exact hle⟩
  · exact ⟨by rw [h1, h2, dist_comm]; exact hge,
      by rw [h1, h2, dist_comm]; exact hle⟩

/-- ③ 非边前提的 ¬E 情形（LpFan.3 路线）。{a,b} ∈ E 的 chord 情形 = 真
blocked（HOL diag_not_in_dart:415 → fan_hypermaps_iso 链未移植），见块尾
NEEDS 注记；本件是 local_diag 绕行可闭合的一半。 -/
theorem yk6_local_diag_notE (hlpfan : LpFan V E) (f : Set (V3 × V3))
    {a b : V3} (ha : a ∈ vPrime_p2 V f) (hb2 : b ∈ vPrime_p2 V f) (hab : a ≠ b)
    (hE : {a, b} ∉ E) : 2 * h0 ≤ dist a b := by
  have h2 : (2:ℝ) * h0 = 2.52 := by norm_num [h0]
  rw [h2]
  exact hlpfan.2.2.1 a b (yk6_vPrime_subset f ha) (yk6_vPrime_subset f hb2) hab hE

/-- FullySurrounded ⟹ dart 首∈点 ≥ 2 邻居（HOL
fully_surrounded_card_set_of_edge1 的折算；azimDart < π 排除 1 价 2π 分支）。 -/
theorem yk6_fs_ncard_gt1 (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) : 1 < (setOfEdge d.1 V E).ncard := by
  have hπ : azimDart V E d < Real.pi := hfs d (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge d.1 V E).ncard > 1
  · exact hnc
  · have h2pi : azimDart V E d = (2 : ℝ) * Real.pi := by
      show (if d.1 = d.2 then (2 : ℝ) * Real.pi
        else if (setOfEdge d.1 V E).ncard > 1
          then azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) else 2 * Real.pi)
        = (2 : ℝ) * Real.pi
      rw [if_neg (edge_ne_of_fan hfan hd), if_neg hnc]
    rw [h2pi] at hπ
    linarith [Real.pi_pos]

/-- σ 的 ε-witness 三条件（ee-邻域版，无 FAN 假设；有限性外给）。
镜像 Fan.exists_sigmaFan + Fan.SIGMA_FAN（有限性来源不同：受限邻域 ⊆
全扇邻域，不经 fan1）。 -/
private theorem yk6_sigmaFan_min_ee {E' : Set (Set V3)} {v u : V3}
    (hfin : (ee v E').Finite) (hu : u ∈ ee v E') (hne : ee v E' ≠ {u}) :
    sigmaFan 0 Set.univ E' v u ∈ ee v E' ∧ sigmaFan 0 Set.univ E' v u ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u (sigmaFan 0 Set.univ E' v u) ≤ azim 0 v u w1 := by
  have hsoe : setOfEdge v Set.univ E' = ee v E' := by
    ext z
    simp only [setOfEdge, ee, Set.mem_setOf_eq, Set.mem_univ, and_true]
  have hne2 : (ee v E' \ {u}).Nonempty := by
    by_contra hempty
    apply hne
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨hu, fun z hz => ?_⟩
    by_contra hzu
    exact hempty ⟨z, ⟨hz, by simp [hzu]⟩⟩
  have hfin2 : (ee v E' \ {u}).Finite := hfin.subset fun w hw => hw.1
  obtain ⟨p, hpmem, hpmin⟩ :=
    Set.exists_min_image (ee v E' \ {u}) (fun z => azim 0 v u z) hfin2 hne2
  rw [Set.mem_sdiff, Set.mem_singleton_iff] at hpmem
  have hwit : ∃ w : V3, w ∈ ee v E' ∧ w ≠ u ∧
      ∀ w1 ∈ ee v E', w1 ≠ u → azim 0 v u w ≤ azim 0 v u w1 :=
    ⟨p, hpmem.1, hpmem.2, fun w1 hw1 hw1u => hpmin w1 ⟨hw1, by simp [hw1u]⟩⟩
  unfold sigmaFan
  rw [hsoe, if_neg hne]
  exact Classical.epsilon_spec hwit

/-- ② 上半：`ncard vPrime ≤ ncard f`（fst-像包含 + ncard 单调；零单圈性
假设）。下半 `4 ≤ ncard vPrime` 依赖面圈顶点两两相异（单圈性，checkpoint
2/3 族），不落——见块尾 NEEDS。 -/
theorem yk6_ncard_vPrime_le (hfan : FAN 0 V E) (b : V3 × V3)
    (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) : (vPrime_p2 V f).ncard ≤ f.ncard := by
  have hfin : f.Finite := by
    rw [hf]
    exact orbitMap_finite
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan)) b
  have hsub : vPrime_p2 V f ⊆ (fun d : V3 × V3 => d.1) '' f := by
    intro v hv
    obtain ⟨-, w, hw⟩ := Set.mem_setOf_eq.mp hv
    exact ⟨(v, w), hw, rfl⟩
  have h1 : (vPrime_p2 V f).ncard ≤ ((fun d : V3 × V3 => d.1) '' f).ncard :=
    Set.ncard_le_ncard hsub (Set.Finite.image (fun d : V3 × V3 => d.1) hfin)
  have h2 : ((fun d : V3 × V3 => d.1) '' f).ncard ≤ f.ncard :=
    Set.ncard_image_le hfin
  exact h1.trans h2

/-- ④ azim 桥（点态核心）：面轨道上 `azimInFan` 在 e' = ePrime E f 限制下
不变。V 线替代 HOL `AZIM_IN_FAN_EQ_IZIM_E_PRIME`（Lvducxu，LocalAuto10:579
sorried 巨件）——本波主件；零单圈性假设，唯一几何输入 = FullySurrounded
排 1 价分支。 -/
theorem yk6_azimInFan_ePrime_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) {e : V3 × V3} (he : e ∈ f) :
    azimInFan e (ePrime_p2 E f) = azimInFan e E := by
  have he' : e ∈ yk2_faceOrbit 0 V E hfan b := by rw [← hf]; exact he
  have hd1 : e ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb he'
  -- σ 往返：faceMap⁻¹ e = (σ_v w, v)（yk_invFunFFanPairExt_apply 的显式形）
  have hco : (⇑(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan))) = fFanPairExt 0 V E :=
    funext fun z => yk2_apply_faceMap hfan z
  have hsymm_mem' : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e ∈ yk2_faceOrbit 0 V E hfan b :=
    yk2_faceOrbit_symm_closure hfan he'
  have hsymm_mem : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e ∈ f := by rw [hf]; exact hsymm_mem'
  have hinv : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 V E hfan)).symm e = Function.invFun (fFanPairExt 0 V E) e := by
    have h0 : (⇑(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan)))
        (Function.invFun (⇑(@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan))) e) = e :=
      Function.invFun_eq ⟨(@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b') (hypermapOfFan 0 V E hfan)).symm e,
        Equiv.apply_symm_apply _ _⟩
    have h1 := (Equiv.apply_eq_iff_eq_symm_apply
      (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 V E hfan))).mp h0
    rw [hco] at h1
    exact h1.symm
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, if_pos hd1] at hsymm_mem
  rw [hinv, yk_invFunFFanPairExt_apply hfan e, if_pos hd1] at hsymm_mem'
  -- hsymm_mem : (sigmaFan 0 V E e.1 e.2, e.1) ∈ f
  have hsig_dart : (sigmaFan 0 V E e.1 e.2, e.1) ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb hsymm_mem'
  have hsigE : ({sigmaFan 0 V E e.1 e.2, e.1} : Set V3) ∈ E := hsig_dart
  -- 受限邻域的两个相异元
  have hN'e : e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 e.2).mpr ⟨hd1, Or.inl he⟩
  have hN'σ : sigmaFan 0 V E e.1 e.2 ∈ ee e.1 (ePrime_p2 E f) :=
    (yk6_in_ePrime f e.1 (sigmaFan 0 V E e.1 e.2)).mpr
      ⟨by rw [Set.pair_comm e.1 (sigmaFan 0 V E e.1 e.2)]; exact hsigE,
        Or.inr hsymm_mem⟩
  -- σ ≠ e.2：全扇邻域 ≥ 2 排唯一邻居分支（FullySurrounded 的内容）
  have hsoe_ne : setOfEdge e.1 V E ≠ {e.2} := by
    intro hc
    exact absurd (yk6_fs_ncard_gt1 hfan hfs hd1) (by rw [hc]; simp)
  have hsigne : sigmaFan 0 V E e.1 e.2 ≠ e.2 := by
    by_cases hsoe1 : setOfEdge e.1 V E = {e.2}
    · exact absurd hsoe1 hsoe_ne
    · exact (SIGMA_FAN hsoe1 hfan
        (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.1
  -- 分支条件
  have hfinN' : (ee e.1 (ePrime_p2 E f)).Finite := by
    have hfin0 : (setOfEdge e.1 V E).Finite := remark_finite_fan1 e.1 V E hfan.2.2.1.1
    have hsub : ee e.1 (ePrime_p2 E f) ⊆ setOfEdge e.1 V E := by
      intro z hz
      have hz2 : {e.1, z} ∈ E := yk6_ePrime_subset f hz
      exact ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
    exact hfin0.subset hsub
  have hpair2 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3) ⊆ ee e.1 (ePrime_p2 E f) := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hN'e
    · rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hN'σ
  have hn'E : 1 < (ee e.1 (ePrime_p2 E f)).ncard := by
    have hc1 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3).ncard
        ≤ (ee e.1 (ePrime_p2 E f)).ncard := Set.ncard_le_ncard hpair2 hfinN'
    have hc2 : ({e.2, sigmaFan 0 V E e.1 e.2} : Set V3).ncard = 2 :=
      Set.ncard_pair hsigne.symm
    omega
  have hfullE : 1 < (ee e.1 E).ncard := by
    rw [wk_ee_eq_setOfEdge hfan e.1]
    exact yk6_fs_ncard_gt1 hfan hfs hd1
  -- 值的计算：两侧分支进 azim 形，min 性质互夹
  unfold azimInFan
  rw [if_pos hn'E, if_pos hfullE, wk_sigmaFan_congr hfan]
  have hsoe' : setOfEdge e.1 Set.univ (ePrime_p2 E f) = ee e.1 (ePrime_p2 E f) := by
    ext z
    simp only [setOfEdge, ee, Set.mem_setOf_eq, Set.mem_univ, and_true]
  obtain ⟨hσ'1, hσ'2, hσ'3⟩ :=
    yk6_sigmaFan_min_ee (E' := ePrime_p2 E f) (v := e.1) (u := e.2) hfinN' hN'e
      (fun hc => by rw [hc] at hn'E; simp at hn'E)
  have hle1 : azim 0 e.1 e.2 (sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2)
      ≤ azim 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2) := hσ'3 _ hN'σ hsigne
  have hσ'insoe : sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2 ∈ setOfEdge e.1 V E := by
    have hz2 : {e.1, sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2} ∈ E :=
      yk6_ePrime_subset f hσ'1
    exact ⟨hz2, FAN_EDGE_EL_V hfan hz2⟩
  have hle2 : azim 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2)
      ≤ azim 0 e.1 e.2 (sigmaFan 0 Set.univ (ePrime_p2 E f) e.1 e.2) :=
    (SIGMA_FAN hsoe_ne hfan (FAN_in_setOfEdge 0 V E e.1 e.2 hfan hd1).2.2.1).2.2 _
      hσ'insoe hσ'2
  exact le_antisymm hle1 hle2

/-- ④ 装配形：`tauFun (vPrime, ePrime) f = tauFun V E f`（点态桥 + setSum
congr；tauFun 的 V 槽不进 body，差只在逐 dart 的 azimInFan）。 -/
private theorem yk6_tauFun_ePrime_eq (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) :
    tauFun (vPrime_p2 V f) (ePrime_p2 E f) f = tauFun V E f := by
  unfold tauFun
  congr 1
  exact wk_setSum_congr (fun d hd => by
    rw [yk6_azimInFan_ePrime_eq hfan hfs b hb f hf hd])

/-- ⑤ 帽石：`tauVEF V (ESTD V) f = tauFun (vPrime, ePrime) f`（④ + W2 ⑤ 桥
`wk_f_surr_tauFun_eq_tauVEF`（对任意 E 成立）成套；FaceK Std 装配的回写形）。 -/
theorem yk6_tauVEF_eq_tauFun_ePrime (hlpfan : LpFan V (ESTD V))
    (b : V3 × V3) (hb : b ∈ dart1OfFan V (ESTD V)) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V (ESTD V) hlpfan.1 b) :
    tauVEF_p2 V (ESTD V) f = tauFun (vPrime_p2 V f) (ePrime_p2 (ESTD V) f) f := by
  have hfsin : f ∈ (hypermapOfFanTl V (ESTD V) hlpfan.1).faceSet := by
    rw [hf, Hypermap.faceSet, setOfOrbits]
    refine ⟨b, Finset.mem_coe.mpr (?_ : b ∈
      (↑(hypermapOfFanTl V (ESTD V) hlpfan.1).darts : Set (V3 × V3))), rfl⟩
    rw [dartsTl_coe]
    exact hb
  rw [yk6_tauFun_ePrime_eq hlpfan.1 hlpfan.2.1 b hb f hf]
  exact (wk_f_surr_tauFun_eq_tauVEF hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfsin).symm

/-! Remaining local-fan hypotheses (simple cycle cardinality and chord-free property) are closed below. -/

/-! ## 2. Simple Face Cycle, `ncard vPrime` Lower Bound, and Restricted Neighborhood Size -/

/-! ### 2a. `σ`-Orbit Single-Cycle Coverage Theory -/

set_option maxHeartbeats 1000000 in
/-- A1 孪生：HOL MONO_AZIM_SIGMA_FAN（topology.hl:29）；LpSemantics.lpMonoAzimSigma
同陈述。 -/
private theorem yk8_monoAzimSigma {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hu : {v, u} ∈ E) (hw : {v, w} ∈ E)
    (hne : sigmaFan x V E v w ≠ u) :
    azim x v u w ≤ azim x v u (sigmaFan x V E v w) := by
  have huS : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hwS : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  rcases eq_or_ne u w with huw | huw
  · rw [huw, azim_self]
    exact azim_nonneg x v w (sigmaFan x V E v w)
  by_cases hsw : setOfEdge v V E = {w}
  · exfalso
    have huw2 : u = w := by
      have hmem : u ∈ ({w} : Set V3) := hsw ▸ huS
      simpa using hmem
    exact huw huw2
  obtain ⟨hσS, hσne, hmin⟩ := SIGMA_FAN hsw hfan hwS
  have hσE : {v, sigmaFan x V E v w} ∈ E :=
    (properties_of_setOfEdge_fan x V E v _ hfan).mpr hσS
  by_contra hcon
  have hgt : azim x v u (sigmaFan x V E v w) < azim x v u w := not_le.mp hcon
  have hsum : azim x v u w =
      azim x v u (sigmaFan x V E v w) + azim x v (sigmaFan x V E v w) w :=
    sum2_azim_fan hfan hu hσE hw hgt.le
  have hne0 : azim x v w (sigmaFan x V E v w) ≠ 0 := by
    intro h0
    exact hσne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := w)
      (w := sigmaFan x V E v w) hfan hw hσE h0).symm
  have hC1 : azim x v (sigmaFan x V E v w) w
      = if azim x v w (sigmaFan x V E v w) = 0 then 0
        else 2 * Real.pi - azim x v w (sigmaFan x V E v w) :=
    azim_compl (z := x) (w := v) (w1 := w) (w2 := sigmaFan x V E v w)
      (fan_not_collinear hfan hw) (fan_not_collinear hfan hσE)
  rw [if_neg hne0] at hC1
  have hwu0 : azim x v u w ≠ 0 := by
    intro h0
    exact huw (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := u)
      (w := w) hfan hu hw h0)
  have hC2 : azim x v w u
      = if azim x v u w = 0 then 0 else 2 * Real.pi - azim x v u w :=
    azim_compl (z := x) (w := v) (w1 := u) (w2 := w)
      (fan_not_collinear hfan hu) (fan_not_collinear hfan hw)
  rw [if_neg hwu0] at hC2
  have hminw : azim x v w (sigmaFan x V E v w) ≤ azim x v w u := hmin u huS huw
  have hnn : 0 ≤ azim x v u (sigmaFan x V E v w) :=
    azim_nonneg x v u (sigmaFan x V E v w)
  have hkey : azim x v u w = azim x v u (sigmaFan x V E v w) + azim x v u w := by
    rw [hsum, hC1]
    linarith [hminw, hC2]
  have hzero : azim x v u (sigmaFan x V E v w) = 0 := by linarith
  exact hne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v) (u := u)
    (w := sigmaFan x V E v w) hfan hu hσE hzero).symm

/-- A2 孪生：σ 的迭代在邻集上单射；LpSemantics.lpSigmaIterInject 同陈述。 -/
private theorem yk8_sigmaIterInject {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v : V3} {a b : V3}
    (ha : a ∈ setOfEdge v V E) (hb : b ∈ setOfEdge v V E) :
    ∀ i : ℕ, (sigmaFan x V E v)^[i] a = (sigmaFan x V E v)^[i] b → a = b := by
  intro i
  induction i with
  | zero => exact fun heq => heq
  | succ i ih =>
    intro heq
    refine ih ?_
    have haE : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha
    have hbE : {v, b} ∈ E := (properties_of_setOfEdge_fan x V E v b hfan).mpr hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    exact mono_sigma_fan hfan (image_power_map_points hfan haE i)
      (image_power_map_points hfan hbE i) heq

/-- A3 孪生：σ-轨道首回存在且可取极小（鸽笼 + 迭代单射 + Nat.find）；
LpSemantics.lpSigmaFirstReturn 同陈述。 -/
private theorem yk8_sigmaFirstReturn {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hV : V.Finite) {v u : V3} (hu : {v, u} ∈ E) :
    ∃ k : ℕ, 1 ≤ k ∧ (sigmaFan x V E v)^[k] u = u ∧
      ∀ t : ℕ, 0 < t → t < k → (sigmaFan x V E v)^[t] u ≠ u := by
  have hfin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hV
  have hnotinj : ¬ Function.Injective (fun n : ℕ => (sigmaFan x V E v)^[n] u) := by
    intro hinj
    have h1 : (Set.range fun n : ℕ => (sigmaFan x V E v)^[n] u).Infinite :=
      Set.infinite_range_of_injective hinj
    have h2 : (Set.range fun n : ℕ => (sigmaFan x V E v)^[n] u).Finite :=
      hfin.subset (fun y hy => by
        obtain ⟨n, hn2⟩ := hy
        exact hn2 ▸ image_power_map_points hfan hu n)
    exact h2.not_infinite h1
  obtain ⟨i, j, heq, hij⟩ := Function.not_injective_iff.mp hnotinj
  have hshift : ∃ k : ℕ, 1 ≤ k ∧ (sigmaFan x V E v)^[k] u = u := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨j - i, by omega, ?_⟩
      have hidx : i + (j - i) = j := by omega
      have hstep : (sigmaFan x V E v)^[i] ((sigmaFan x V E v)^[j - i] u)
          = (sigmaFan x V E v)^[i] u := by
        rw [← Function.iterate_add_apply, hidx, heq]
      have huS : u ∈ setOfEdge v V E :=
        (properties_of_setOfEdge_fan x V E v u hfan).mp hu
      have hm1 : (sigmaFan x V E v)^[j - i] u ∈ setOfEdge v V E :=
        image_power_map_points hfan hu (j - i)
      exact yk8_sigmaIterInject hfan hm1 huS i hstep
    · refine ⟨i - j, by omega, ?_⟩
      have hjd : j + (i - j) = i := by omega
      have hstep : (sigmaFan x V E v)^[j] ((sigmaFan x V E v)^[i - j] u)
          = (sigmaFan x V E v)^[j] u := by
        rw [← Function.iterate_add_apply, hjd, ← heq]
      have huS : u ∈ setOfEdge v V E :=
        (properties_of_setOfEdge_fan x V E v u hfan).mp hu
      have hm1 : (sigmaFan x V E v)^[i - j] u ∈ setOfEdge v V E :=
        image_power_map_points hfan hu (i - j)
      exact yk8_sigmaIterInject hfan hm1 huS j hstep
  obtain ⟨k0, hk01, hk0⟩ := hshift
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (sigmaFan x V E v)^[n] u = u := ⟨k0, hk01, hk0⟩
  refine ⟨Nat.find hex, Nat.find_spec hex |>.1, Nat.find_spec hex |>.2, ?_⟩
  intro t ht0 htk hcon
  exact Nat.find_min hex htk ⟨ht0, hcon⟩

/-- A5 前置孪生：轨道点互异（首回极小性直接推论）；
LpSemantics.lpSigmaCycleDistinct 同陈述。 -/
private theorem yk8_sigmaCycleDistinct {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : {v, u} ∈ E) {k : ℕ}
    (hmin : ∀ t : ℕ, 0 < t → t < k → (sigmaFan x V E v)^[t] u ≠ u)
    (t1 t2 : ℕ) (h12 : t1 < t2) (h2k : t2 < k) :
    (sigmaFan x V E v)^[t1] u ≠ (sigmaFan x V E v)^[t2] u := by
  intro heq
  have huS : u ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v u hfan).mp hu
  have hshift : (sigmaFan x V E v)^[t1] ((sigmaFan x V E v)^[t2 - t1] u)
      = (sigmaFan x V E v)^[t1] u := by
    rw [← Function.iterate_add_apply]
    have : t1 + (t2 - t1) = t2 := by omega
    rw [this, heq]
  have huS2 : (sigmaFan x V E v)^[t2 - t1] u ∈ setOfEdge v V E :=
    image_power_map_points hfan hu (t2 - t1)
  exact hmin (t2 - t1) (by omega) (by omega)
    (yk8_sigmaIterInject hfan huS2 huS t1 hshift)

set_option maxHeartbeats 1000000 in
/-- A5 孪生：σ-轨道覆盖整个邻集（单循环性核心；HOL key_lemma_cyclic_fan +
ORBITS_EQ_SET_EDGE_FAN 合并重构，两案例矛盾）；
LpSemantics.lpSigmaOrbitCovers 同陈述。 -/
private theorem yk8_sigmaOrbitCovers {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hV : V.Finite) {v w : V3} (hw : {v, w} ∈ E) :
    ∀ a ∈ setOfEdge v V E, ∃ n : ℕ, (sigmaFan x V E v)^[n] w = a := by
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  by_cases hSing : setOfEdge v V E = {w}
  · intro a ha
    have : a = w := by
      have : a ∈ ({w} : Set V3) := hSing ▸ ha
      simpa using this
    exact ⟨0, this.symm⟩
  intro a ha
  by_contra haO
  have haE : {v, a} ∈ E := (properties_of_setOfEdge_fan x V E v a hfan).mpr ha
  have haw : a ≠ w := fun he => haO ⟨0, he.symm⟩
  obtain ⟨k, hk1, hkw, hmin⟩ := yk8_sigmaFirstReturn hfan hV hw
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hk1' : k = 1 := by omega
    have hσw : (sigmaFan x V E v)^[1] w = w := by
      rw [← hk1']; exact hkw
    exact (SIGMA_FAN hSing hfan hwS).2.1 (by simpa using hσw)
  have hdist : ∀ (t1 t2 : ℕ), t1 < t2 → t2 < k →
      (sigmaFan x V E v)^[t1] w ≠ (sigmaFan x V E v)^[t2] w :=
    yk8_sigmaCycleDistinct (x := x) (V := V) (E := E) hfan hw hmin
  have hEof : ∀ p : V3, p ∈ setOfEdge v V E → {v, p} ∈ E :=
    fun p hp => (properties_of_setOfEdge_fan x V E v p hfan).mpr hp
  have hinjθ : ∀ p q : V3, p ∈ setOfEdge v V E → q ∈ setOfEdge v V E → p ≠ q →
      azim x v w p ≠ azim x v w q := by
    intro p q hpS hqS hpq heq
    exact hpq (unique_azim_point_fan (x := x) (V := V) (E := E) (v := v)
      (u := w) (w := p) (w1 := q) hfan hw (hEof p hpS) (hEof q hqS) heq)
  have hacyc : ∀ j : ℕ, j < k → (sigmaFan x V E v)^[j] w ≠ a := by
    intro j hj heqj
    exact haO ⟨j, heqj⟩
  have hpowS : ∀ j : ℕ, (sigmaFan x V E v)^[j] w ∈ setOfEdge v V E :=
    image_power_map_points hfan hw
  have h1lt : azim x v w ((sigmaFan x V E v)^[1] w) < azim x v w a := by
    have hmin1 : azim x v w (sigmaFan x V E v w)
        ≤ azim x v w a := (SIGMA_FAN hSing hfan hwS).2.2 a ha haw
    have hpq : sigmaFan x V E v w ≠ a := by
      intro he
      exact hacyc 1 (by omega) he
    have hσwS : sigmaFan x V E v w ∈ setOfEdge v V E :=
      sigma_fan_in_setOfEdge hfan hwS
    have hneq : azim x v w (sigmaFan x V E v w) ≠ azim x v w a :=
      fun he => hinjθ (sigmaFan x V E v w) a hσwS ha hpq he
    have hσ1 : (sigmaFan x V E v)^[1] w = sigmaFan x V E v w := rfl
    rw [hσ1]
    exact lt_of_le_of_ne hmin1 hneq
  by_cases hA : azim x v w ((sigmaFan x V E v)^[k - 1] w) < azim x v w a
  · exfalso
    set uk1 := (sigmaFan x V E v)^[k - 1] w with huk1
    have huk1S : uk1 ∈ setOfEdge v V E := hpowS (k - 1)
    have hwuk1 : w ≠ uk1 := hdist 0 (k - 1) (by omega) (by omega)
    have hauk1 : a ≠ uk1 := by
      intro he
      exact hacyc (k - 1) (by omega) he.symm
    have hσk : (sigmaFan x V E v)^[k] w = sigmaFan x V E v uk1 := by
      have hkeq : k = k - 1 + 1 := by omega
      rw [hkeq, Function.iterate_succ_apply', huk1]
    have hσkw : sigmaFan x V E v uk1 = w := by
      have h1 := hkw
      rw [hσk] at h1
      exact h1
    have hSne : setOfEdge v V E ≠ {uk1} := by
      intro he
      have hac : a ∈ ({uk1} : Set V3) := by rw [← he]; exact ha
      exact hauk1 (by simpa using hac)
    have hminU := (SIGMA_FAN hSne hfan huk1S).2.2 a ha hauk1
    rw [hσkw] at hminU
    have hθk1 : azim x v w uk1 ≠ 0 := by
      intro h0
      exact hwuk1 (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v)
        (u := w) (w := uk1) hfan hw (hEof uk1 huk1S) h0)
    have hC1 : azim x v uk1 w
        = if azim x v w uk1 = 0 then 0
          else 2 * Real.pi - azim x v w uk1 :=
      azim_compl (z := x) (w := v) (w1 := w) (w2 := uk1)
        (fan_not_collinear hfan hw) (fan_not_collinear hfan (hEof uk1 huk1S))
    rw [if_neg hθk1] at hC1
    have hsumA : azim x v w a = azim x v w uk1 + azim x v uk1 a :=
      sum2_azim_fan hfan hw (hEof uk1 huk1S) (hEof a ha) hA.le
    have hlt2 : azim x v w a < 2 * Real.pi := azim_lt_two_pi x v w a
    linarith
  · exfalso
    have hBle : azim x v w a ≤ azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      le_of_not_gt hA
    have hauk1 : a ≠ (sigmaFan x V E v)^[k - 1] w := by
      intro he
      exact hacyc (k - 1) (by omega) he.symm
    have hBne : azim x v w a ≠ azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      fun he => hinjθ a ((sigmaFan x V E v)^[k - 1] w) ha
        (hpowS (k - 1)) hauk1 he
    have hB : azim x v w a < azim x v w ((sigmaFan x V E v)^[k - 1] w) :=
      lt_of_le_of_ne hBle hBne
    set T : Finset ℕ :=
      (Finset.Icc 1 (k - 1)).filter
        (fun j => decide (azim x v w ((sigmaFan x V E v)^[j] w) < azim x v w a))
      with hT
    have h1T : 1 ∈ T := by
      rw [hT]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
      have hσ1 : (sigmaFan x V E v)^[1] w = sigmaFan x V E v w := rfl
      exact decide_eq_true (by rw [hσ1]; exact h1lt)
    have hTne : T.Nonempty := ⟨1, h1T⟩
    set jmax := T.max' hTne with hj
    have hjmem := T.max'_mem hTne
    obtain ⟨hjI, hjlt⟩ := Finset.mem_filter.mp hjmem
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hjI
    have hjltP : azim x v w ((sigmaFan x V E v)^[jmax] w) < azim x v w a :=
      decide_eq_true_iff.mp hjlt
    have hjk1 : jmax < k - 1 := by
      by_contra hcon
      have hjE : jmax = k - 1 := by omega
      rw [hjE] at hjltP
      exact absurd hjltP (not_lt.mpr hB.le)
    have hjmax : jmax + 1 ∉ T := by
      intro hcon
      have h2 := Finset.le_max' T (jmax + 1) hcon
      omega
    have hj1I : jmax + 1 ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr (by omega)
    have hnotlt : ¬ (azim x v w ((sigmaFan x V E v)^[jmax + 1] w) < azim x v w a) := by
      intro hcon
      exact hjmax (Finset.mem_filter.mpr ⟨hj1I, decide_eq_true hcon⟩)
    have hauj1 : a ≠ (sigmaFan x V E v)^[jmax + 1] w := by
      intro he
      exact hacyc (jmax + 1) (by omega) he.symm
    have hge : azim x v w a ≤ azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      le_of_not_gt hnotlt
    have hgt : azim x v w a ≠ azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      fun he => hinjθ a ((sigmaFan x V E v)^[jmax + 1] w) ha
        (hpowS (jmax + 1)) hauj1 he
    have hlt2 : azim x v w a < azim x v w ((sigmaFan x V E v)^[jmax + 1] w) :=
      lt_of_le_of_ne hge hgt
    have hujS : (sigmaFan x V E v)^[jmax] w ∈ setOfEdge v V E := hpowS jmax
    have hauj : a ≠ (sigmaFan x V E v)^[jmax] w := by
      intro he
      exact hacyc jmax (by omega) he.symm
    have hSnej : setOfEdge v V E ≠ {(sigmaFan x V E v)^[jmax] w} := by
      intro he
      have hac : a ∈ ({(sigmaFan x V E v)^[jmax] w} : Set V3) := by rw [← he]; exact ha
      exact hauj (by simpa using hac)
    have hminJ := (SIGMA_FAN hSnej hfan hujS).2.2 a ha hauj
    have hσJ : sigmaFan x V E v ((sigmaFan x V E v)^[jmax] w)
        = (sigmaFan x V E v)^[jmax + 1] w := by
      rw [Function.iterate_succ_apply']
    rw [hσJ] at hminJ
    have huju0 : (sigmaFan x V E v)^[jmax + 1] w ≠ w := by
      intro he
      exact hdist 0 (jmax + 1) (by omega) (by omega) he.symm
    have hmono := yk8_monoAzimSigma (x := x) (V := V) (E := E) hfan hw
      (hEof _ hujS)
      (show sigmaFan x V E v ((sigmaFan x V E v)^[jmax] w) ≠ w by
        rw [hσJ]; exact huju0)
    rw [hσJ] at hmono
    have hsumJ1 : azim x v w ((sigmaFan x V E v)^[jmax + 1] w)
        = azim x v w ((sigmaFan x V E v)^[jmax] w)
          + azim x v ((sigmaFan x V E v)^[jmax] w)
            ((sigmaFan x V E v)^[jmax + 1] w) :=
      sum2_azim_fan hfan hw (hEof _ hujS) (hEof _ (hpowS (jmax + 1))) hmono
    have hsumJa : azim x v w a = azim x v w ((sigmaFan x V E v)^[jmax] w)
        + azim x v ((sigmaFan x V E v)^[jmax] w) a :=
      sum2_azim_fan hfan hw (hEof _ hujS) (hEof a ha) hjltP.le
    linarith

/-! ### 2b. Simple Face-Cycle Vertex Distinctness and `ncard vPrime` Lower Bound -/

/-- nodeMap 迭代显式形：dart1 上保持首分量、沿 σ 递推
（ConformingAuto1 `hypermapOfFan_nodeMap_iterate_ca1` 的 private 墙外副本）。 -/
private theorem yk8_node_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (n : ℕ) :
    ((@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan) : V3 × V3 → V3 × V3))^[n] d
      = (d.1, (sigmaFan x V E d.1)^[n] d.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hE : ({d.1, (sigmaFan x V E d.1)^[n] d.2} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr
        (image_power_map_points hfan hd n)
    have hmem : ((d.1, (sigmaFan x V E d.1)^[n] d.2) ∈ dart1OfFan V E) := hE
    have hstep : ((@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan x V E hfan) : V3 × V3 → V3 × V3))^[n + 1] d
        = (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
          (hypermapOfFan x V E hfan)
          (((@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
            (hypermapOfFan x V E hfan) : V3 × V3 → V3 × V3))^[n] d)) :=
      Function.iterate_succ_apply'
        (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
          (hypermapOfFan x V E hfan)) n d
    rw [hstep, ih, yk2_apply_nodeMap hfan _, if_pos hmem, Function.iterate_succ_apply']
    rfl

/-- 单循环覆盖的 node-轨道形态：同首分量的 dart1 dart 必在 node-轨道里。 -/
private theorem yk8_mem_node_of_fst {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hV : V.Finite) {d p : V3 × V3}
    (hd : d ∈ dart1OfFan V E) (hp : p ∈ dart1OfFan V E) (h1 : p.1 = d.1) :
    ∃ n : ℕ, (@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan x V E hfan))^[n] d = p := by
  have hdE : ({d.1, d.2} : Set V3) ∈ E := hd
  have hpE : ({p.1, p.2} : Set V3) ∈ E := hp
  have hw2 : p.2 ∈ setOfEdge d.1 V E := by
    refine (properties_of_setOfEdge_fan x V E d.1 p.2 hfan).mp ?_
    rw [h1] at hpE
    exact hpE
  have hns : ∃ n : ℕ, (sigmaFan x V E d.1)^[n] d.2 = p.2 :=
    yk8_sigmaOrbitCovers hfan hV hdE p.2 hw2
  obtain ⟨n, hn⟩ := hns
  refine ⟨n, ?_⟩
  rw [yk8_node_iterate hfan hd n, hn]
  exact Prod.ext (by rw [h1]) rfl

/-- **单圈性（fst 侧）**：面轨道上首分量单射——同一顶点至多一条面 dart。
= SRPRNPL 的 Simple（f ∩ node-轨道(d) = {d}）+ 覆盖件。 -/
theorem yk8_face_fst_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.1 = d₂.1 → d₁ = d₂ := by
  intro d₁ hd₁ d₂ hd₂ heq
  have hd₁' : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hdarts : d₁ ∈ @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) := (yk2_mem_darts_iff hfan d₁).mpr hd₁'
  have hP : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  have hface : @Hypermap.face (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d₁ = f := by
    have h1 : d₁ ∈ yk2_faceOrbit x V E hfan b := hf ▸ hd₁
    show orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₁ = f
    rw [hf]
    exact orbitMap_eq_of_mem hP h1
  obtain ⟨n, hn⟩ := yk8_mem_node_of_fst hfan hV hd₁'
    (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)) heq.symm
  have hmem : d₂ ∈ @Hypermap.node (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d₁ := ⟨n, hn⟩
  have hsimp := SRPRNPL (x := x) (V := V) (E := E) hfan hconf d₁ hdarts
  rw [hface] at hsimp
  have h2 : d₂ ∈ (@Hypermap.node (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) d₁ ∩ f) := ⟨hmem, hd₂⟩
  rw [hsimp, Set.mem_singleton_iff] at h2
  exact h2.symm

/-- **单圈性（snd 侧）**：面轨道上第二分量单射（fst 侧 + faceMap 保持 snd +
σ_w⁻¹ 在邻集上的右逆）。 -/
private theorem yk8_face_snd_inj {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) :
    ∀ d₁ ∈ f, ∀ d₂ ∈ f, d₁.2 = d₂.2 → d₁ = d₂ := by
  intro d₁ hd₁ d₂ hd₂ hsnd
  have hd₁1 : d₁ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₁)
  have hd₂1 : d₂ ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd₂)
  -- faceMap 像：同 snd = w，同入 f
  have hfd : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₁
      = (d₁.2, inverseSigmaFan x V E d₁.2 d₁.1) := by
    rw [yk2_apply_faceMap hfan d₁, if_pos hd₁1]
    rfl
  have hfd2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₂
      = (d₂.2, inverseSigmaFan x V E d₂.2 d₂.1) := by
    rw [yk2_apply_faceMap hfan d₂, if_pos hd₂1]
    rfl
  have hcl1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₁ ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd₁)
  have hcl2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d₂ ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd₂)
  have hfeq := yk8_face_fst_inj hfan hconf hV b hb f hf _ hcl1 _ hcl2
    (by rw [hfd, hfd2]; simpa using hsnd)
  -- σ_w⁻¹ 相等 ⟹ 原 fst 相等（邻集上 ext σ 的右逆性）
  have hw : d₁.2 = d₂.2 := hsnd
  have hfeq' : (d₁.2, inverseSigmaFan x V E d₁.2 d₁.1)
      = (d₂.2, inverseSigmaFan x V E d₂.2 d₂.1) := by
    rw [← hfd, ← hfd2]
    exact hfeq
  have hinv : inverseSigmaFan x V E d₁.2 d₁.1 = inverseSigmaFan x V E d₁.2 d₂.1 := by
    have h0 := congrArg Prod.snd hfeq'
    rw [← hw] at h0
    exact h0
  -- v_i ∈ setOfEdge w（w := d₁.2）
  have hwE1 : ({d₁.2, d₁.1} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    exact hd₁1
  have hwE2 : ({d₁.2, d₂.1} : Set V3) ∈ E := by
    rw [Set.pair_comm]
    have h2' : ({d₂.1, d₂.2} : Set V3) ∈ E := hd₂1
    rw [← hw] at h2'
    exact h2'
  have hv1S : d₁.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₁.1 hfan).mp hwE1
  have hv2S : d₂.1 ∈ setOfEdge d₁.2 V E :=
    (properties_of_setOfEdge_fan x V E d₁.2 d₂.1 hfan).mp hwE2
  have hperm := permutes_sigma_fan hfan hv1S
  obtain ⟨s, _, hsf⟩ := yk7_finite_surjOf_inj
    (remark_finite_fan1 d₁.2 V E hfan.2.2.1.1) hperm.1 hperm.2.1 d₁.1 hv1S
  have hF1 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₁.1) = d₁.1 :=
    Function.invFun_eq ⟨s, hsf⟩
  obtain ⟨s2, _, hsf2⟩ := yk7_finite_surjOf_inj
    (remark_finite_fan1 d₁.2 V E hfan.2.2.1.1) hperm.1 hperm.2.1 d₂.1 hv2S
  have hF2 : extensionSigmaFan x V E d₁.2 (inverseSigmaFan x V E d₁.2 d₂.1) = d₂.1 :=
    Function.invFun_eq ⟨s2, hsf2⟩
  have hkey : d₁.1 = d₂.1 := by
    have h0 := congrArg (extensionSigmaFan x V E d₁.2) hinv
    exact hF1.symm.trans (h0.trans hF2)
  exact Prod.ext hkey hsnd

/-- 面 dart 非对角（fst 单射 + 2 < ncard f 下轨道无 (v,v) dart）。 -/
theorem yk8_fst_ne_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    ∀ d ∈ f, d.1 ≠ d.2 := by
  intro d hd hcon
  have hd1 : d ∈ dart1OfFan V E := yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd)
  have hfd : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d = (d.1, inverseSigmaFan x V E d.1 d.1) := by
    rw [yk2_apply_faceMap hfan d, if_pos hd1]
    show (d.2, inverseSigmaFan x V E d.2 d.1) = (d.1, inverseSigmaFan x V E d.1 d.1)
    rw [← hcon]
  have hcl : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hd)
  have hfix : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d = d :=
    yk8_face_fst_inj hfan hconf hV b hb f hf
      (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan) d) hcl d hd (by rw [hfd])
  have hP : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  have hfaceD : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) d = f := by
    have h1 : d ∈ yk2_faceOrbit x V E hfan b := hf ▸ hd
    rw [hf]
    exact orbitMap_eq_of_mem hP h1
  rw [orbitMap_eq_singleton hfix] at hfaceD
  have h1c : f.ncard = 1 := by rw [← hfaceD, Set.ncard_singleton]
  omega

/-- faceMap 值形状（dart1 上）：`faceMap e = (e.2, σ⁻¹_{e.2} e.1)`，
故第二分量 = e.1、第一分量 = e.2。 -/
private theorem yk8_faceMap_val {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {e : V3 × V3} (he : e ∈ dart1OfFan V E) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) e
      = (e.2, inverseSigmaFan x V E e.2 e.1) := by
  rw [yk2_apply_faceMap hfan e, if_pos he]
  rfl

/-- 面轨道内 dart 的 faceMap-逆：仍在面轨道，且第二分量 = 原 dart 的第一分量。 -/
theorem yk8_symm_snd {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) {d : V3 × V3} (hd : d ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d ∈ f
      ∧ ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm d).2 = d.1 := by
  have hs1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_symm_closure hfan (hf ▸ hd)
  have he1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm d ∈ dart1OfFan V E :=
    yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hs1)
  refine ⟨hs1, ?_⟩
  have happ : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) ((@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)).symm d) = d :=
    Equiv.apply_symm_apply _ _
  rw [yk8_faceMap_val hfan he1] at happ
  exact (congrArg Prod.fst happ.symm).symm

/-- **f 与 reverse f 不交**（checkpoint 3 前置①；单圈性两侧 + 2 < ncard f）。 -/
private theorem yk8_face_inter_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    f ∩ (fun d : V3 × V3 => (d.2, d.1)) '' f = ∅ := by
  by_contra hcon
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hcon
  have hz2 : z ∈ (fun d : V3 × V3 => (d.2, d.1)) '' f := hz.2
  simp only [Set.mem_image] at hz2
  obtain ⟨y, hy, hd⟩ := hz2
  have hdF : (y.2, y.1) ∈ f := by
    rw [hd]
    exact hz.1
  by_cases hdiag : y.1 = y.2
  · exact yk8_fst_ne_snd hfan hconf hV b hb f hf hk y hy hdiag
  -- 前驱 dart 的第二分量 = (y.2,y.1).1 = y.2 = y 的第二分量 ⟹ 前驱 = y
  have hsy := yk8_symm_snd hfan b hb f hf hdF
  have hinv : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (y.2, y.1) = y := by
    refine yk8_face_snd_inj hfan hconf hV b hb f hf _ hsy.1 y hy ?_
    rw [hsy.2]
  have hstep : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) y = (y.2, y.1) := by
    have h0 := congrArg (@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) hinv
    rw [Equiv.apply_symm_apply] at h0
    exact h0.symm
  -- faceMap (y.2,y.1) 与 y 同首分量 y.1 ⟹ faceMap² y = y
  have hP : PermutesOn (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (@Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) :=
    @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)
  have hcl2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (y.2, y.1) ∈ f := by
    rw [hf]
    exact yk2_faceOrbit_closure hfan (hf ▸ hdF)
  have hfix2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (y.2, y.1) = y :=
    yk8_face_fst_inj hfan hconf hV b hb f hf _ hcl2 y hy (by
      have hdF1 : (y.2, y.1) ∈ dart1OfFan V E :=
        yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hdF)
      rw [yk8_faceMap_val hfan hdF1])
  have hfix : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) ((@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b') (hypermapOfFan x V E hfan)) y) = y := by
    rw [hstep]
    exact hfix2
  have hpow2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan) ^ 2) y = y := by
    rw [pow_two, Equiv.Perm.mul_apply]
    exact hfix
  have hyc : y ∈ f := hy
  have horb : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) y = f := by
    have h1 : y ∈ yk2_faceOrbit x V E hfan b := hf ▸ hyc
    rw [hf]
    exact orbitMap_eq_of_mem hP h1
  have h2orb : orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) y = {y, (y.2, y.1)} := by
    rw [orbit_cyclic (f := @Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)) (x := y) (m := 2) (by decide) hpow2]
    ext w
    simp only [Set.mem_image, Set.mem_singleton_iff, Set.mem_insert_iff,
      Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hke⟩
      rcases Nat.lt_or_ge k 2 with h2k | h2k
      · rcases Nat.lt_or_ge k 1 with h1k | h1k
        · have hk0 : k = 0 := by omega
          rw [hk0] at hke
          simp only [pow_zero, Equiv.Perm.one_apply] at hke
          left
          exact hke.symm
        · have hk1 : k = 1 := by omega
          rw [hk1, pow_one] at hke
          right
          exact hke.symm.trans hstep
      · exact absurd hk (by omega)
    · rintro (rfl | rfl)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨1, by simp, by rw [pow_one]; exact hstep⟩
  have hyd : y ≠ (y.2, y.1) := by
    intro he
    exact hdiag (congrArg Prod.snd he).symm
  have hcard2 : f.ncard = 2 := by
    rw [← horb, h2orb, Set.ncard_insert_of_notMem
      (by intro hme; exact hyd (Set.mem_singleton_iff.mp hme)),
      Set.ncard_singleton]
  omega

/-- **ncard vPrime 下半**：`ncard f ≤ ncard vPrime`（fst 单射下 f = fst″f ⊆
vPrime）。与 AE 上半 `yk6_ncard_vPrime_le` 拼接成等式。 -/
private theorem yk8_ncard_f_le_vPrime {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) : f.ncard ≤ (vPrime_p2 V f).ncard := by
  have hfin : f.Finite := by
    rw [hf]
    exact orbitMap_finite
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)) b
  have hsub1 : Set.InjOn (fun d : V3 × V3 => d.1) f :=
    fun c hc e he heq => yk8_face_fst_inj hfan hconf hV b hb f hf c hc e he heq
  have hcard : ((fun d : V3 × V3 => d.1) '' f).ncard = f.ncard :=
    Set.InjOn.ncard_image hsub1
  have hsub2 : (fun d : V3 × V3 => d.1) '' f ⊆ vPrime_p2 V f := by
    rintro v ⟨w, hw, hwv⟩
    rw [← hwv]
    exact ⟨(yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hw))).1, ⟨w.2, hf ▸ hw⟩⟩
  have h2 : ((fun d : V3 × V3 => d.1) '' f).ncard ≤ (vPrime_p2 V f).ncard :=
    Set.ncard_le_ncard hsub2
      (Set.Finite.subset hV (yk6_vPrime_subset (V := V) f))
  rw [hcard] at h2
  exact h2

/-- ncard vPrime = ncard f（单圈性下的 LOFA_IMP_CARD_FF_V_EQ 内容：
AE 上半 + 本波下半）。 -/
theorem yk8_ncard_vPrime_eq {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) :
    (vPrime_p2 V f).ncard = f.ncard :=
  le_antisymm (yk6_ncard_vPrime_le hfan b hb f hf)
    (yk8_ncard_f_le_vPrime hfan hconf hV b hb f hf)

/-- **ncard vPrime 下半（装配形）**：`4 ≤ ncard f`（tau4/5/6 章 dartsK 供给）
时 `4 ≤ ncard vPrime`。 -/
theorem yk8_four_le_ncard_vPrime {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 4 ≤ f.ncard) :
    4 ≤ (vPrime_p2 V f).ncard := by
  rw [yk8_ncard_vPrime_eq hfan hconf hV b hb f hf]
  exact hk

/-! ### 2c. Restricted Neighborhood Cardinality 2, `σ'` Involution, and `darts'` Cardinality `2k` -/

/-- 受限邻域恰两元素：每个面顶点 v 的 N′(v) = {succ_v, pred_v}，succ ≠ pred
（单圈性两侧 + 2 < ncard f）。 -/
private theorem yk8_setOfEdge_ePrime_two {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (v : V3) (hv : v ∈ vPrime_p2 V f) :
    ∃ p s : V3, p ≠ s ∧ p ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ s ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ ∀ u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f), u = p ∨ u = s := by
  obtain ⟨-, w, hw⟩ := Set.mem_setOf_eq.mp hv
  have hd : (v, w) ∈ f := hw
  have hsy := yk8_symm_snd hfan b hb f hf hd
  have hwV : w ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd))).2
  have hsV : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (v, w)).1 ∈ V :=
    (yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb
        (by exact yk2_faceOrbit_symm_closure hfan (hf ▸ hd)))).1
  -- 前驱 dart 的显式形：(s, v) ∈ f，其中 s := (faceMap⁻¹ (v,w)).1
  have hsdart : (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (v, w)).1, v) ∈ f := by
    have hpair : (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm (v, w)).1, v)
        = (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan)).symm (v, w) := by
      apply Prod.ext
      · rfl
      · exact hsy.2.symm
    rw [hpair]
    exact hsy.1
  -- succ ≠ pred：相等时 (v,w) 与 (w,v) 同在 f，落入 f ∩ swap″f
  have hpne : w ≠ ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x V E hfan)).symm (v, w)).1 := by
    intro heq
    have hsw' : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)).symm (v, w)).1 = w := heq.symm
    have hwv : (w, v) ∈ f := by
      rw [← hsw']
      exact hsdart
    have hdis := yk8_face_inter_swap hfan hconf hV b hb f hf hk
    have hmem : (v, w) ∈ f ∩ ((fun d : V3 × V3 => (d.2, d.1)) '' f) :=
      Set.mem_inter hd (show (v, w) ∈ (fun d : V3 × V3 => (d.2, d.1)) '' f from
        ⟨(w, v), hwv, rfl⟩)
    rw [hdis] at hmem
    exact (Set.mem_empty_iff_false _).mp hmem
  have hch := yk2_setOfEdge_ePrime_eq hfan b hb f hf v
  refine ⟨w, ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan x V E hfan)).symm (v, w)).1, hpne, ?_, ?_, ?_⟩
  · rw [hch]
    exact ⟨hwV, Or.inl hd⟩
  · rw [hch]
    exact ⟨hsV, Or.inr hsdart⟩
  · intro u hu
    obtain ⟨-, hd'⟩ := Set.mem_setOf_eq.mp (hch ▸ hu)
    rcases hd' with hd' | hd'
    · have h2 := yk8_face_fst_inj hfan hconf hV b hb f hf (v, u) hd' (v, w) hd rfl
      exact Or.inl (congrArg Prod.snd h2)
    · have h2 := yk8_face_snd_inj hfan hconf hV b hb f hf (u, v) hd'
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan x V E hfan)).symm (v, w)) hsy.1 (by rw [hsy.2])
      exact Or.inr (congrArg Prod.fst h2)

/-- σ′ 在面顶点的受限邻域上为二元交换：σ′ u ≠ u 且 σ′(σ′ u) = u
（SIGMA_FAN + 二元素集）。 -/
theorem yk8_sigmaPrime_swap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u ≠ u
      ∧ sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v
          (sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
  obtain ⟨p, s, hps, hpS, hsS, htwo⟩ :=
    yk8_setOfEdge_ePrime_two hfan hconf hV b hb f hf hk v hv
  have hneP : setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {p} := by
    intro hcon
    have h1 : s ∈ ({p} : Set V3) := hcon ▸ hsS
    exact hps (Set.mem_singleton_iff.mp h1).symm
  have hneS : setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) ≠ {s} := by
    intro hcon
    have h1 : p ∈ ({s} : Set V3) := hcon ▸ hpS
    exact hps.symm (Set.mem_singleton_iff.mp h1).symm
  -- σ′ p = s、σ′ s = p
  have hσp : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v p = s := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN hneP hfan' hpS
    rcases htwo _ hσS with h | h
    · exact absurd h hσne
    · exact h
  have hσs : sigmaFan x (vPrime_p2 V f) (ePrime_p2 E f) v s = p := by
    obtain ⟨hσS, hσne, -⟩ := SIGMA_FAN hneS hfan' hsS
    rcases htwo _ hσS with h | h
    · exact h
    · exact absurd h hσne
  rcases htwo u hu with hu' | hu'
  · refine ⟨by rw [hu', hσp]; exact Ne.symm hps, ?_⟩
    rw [hu', hσp, hσs]
  · refine ⟨by rw [hu', hσs]; exact hps, ?_⟩
    rw [hu', hσs, hσp]

/-- swap 像的基数 = f 的基数。 -/
theorem yk8_swap_image_ncard {f : Set (V3 × V3)} :
    ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard = f.ncard :=
  Set.InjOn.ncard_image
    (fun a _ b _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))

/-- **受限 dartset 基数**：dart1(vPrime, ePrime) 的 ncard = 2 · ncard f
（f ⊔ swap″f 不交分解，checkpoint 3 的 card = 2k 合取）。 -/
private theorem yk8_dart1_ePrime_ncard {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard) :
    (dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)).ncard = 2 * f.ncard := by
  have hU : dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      = f ∪ (fun d : V3 × V3 => (d.2, d.1)) '' f :=
    yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  have hdisj : f ∩ (fun d : V3 × V3 => (d.2, d.1)) '' f = ∅ :=
    yk8_face_inter_swap hfan hconf hV b hb f hf hk
  have hfin : f.Finite := by
    rw [hf]
    exact orbitMap_finite
      (@Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan x V E hfan)) b
  have hfin2 : ((fun d : V3 × V3 => (d.2, d.1)) '' f).Finite :=
    Set.Finite.image (fun d : V3 × V3 => (d.2, d.1)) hfin
  have hdisj' : Disjoint f ((fun d : V3 × V3 => (d.2, d.1)) '' f) := by
    rw [Set.disjoint_left]
    intro a ha hab
    have h2 : a ∈ f ∩ ((fun d : V3 × V3 => (d.2, d.1)) '' f) := Set.mem_inter ha hab
    rw [hdisj] at h2
    exact (Set.mem_empty_iff_false a).mp h2
  have hkey : ((f ∪ (fun d : V3 × V3 => (d.2, d.1)) '' f)).encard
      = f.encard + ((fun d : V3 × V3 => (d.2, d.1)) '' f).encard := by
    rw [Set.encard_union_eq hdisj']
  calc (dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)).ncard
      = ENat.toNat (f ∪ (fun d : V3 × V3 => (d.2, d.1)) '' f).encard := by
        rw [hU, Set.ncard_def]
    _ = ENat.toNat (f.encard + ((fun d : V3 × V3 => (d.2, d.1)) '' f).encard) := by
        rw [hkey]
    _ = ENat.toNat f.encard + ENat.toNat ((fun d : V3 × V3 => (d.2, d.1)) '' f).encard := by
        refine ENat.toNat_add ?_ ?_
        · exact ne_of_eq_of_ne (Set.Finite.cast_ncard_eq hfin).symm
            (ENat.coe_ne_top f.ncard)
        · exact ne_of_eq_of_ne (Set.Finite.cast_ncard_eq hfin2).symm
            (ENat.coe_ne_top ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard)
    _ = f.ncard + ((fun d : V3 × V3 => (d.2, d.1)) '' f).ncard := by
        rw [Set.ncard_def, Set.ncard_def]
    _ = f.ncard + f.ncard := by rw [yk8_swap_image_ncard]
    _ = 2 * f.ncard := by ring

/-- 受限超图的 dart 集基数（Finset 层）。 -/
theorem yk8_Hdarts_card {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (hconf : conformingFan x V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit x V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN x (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')).card
      = 2 * f.ncard := by
  have hcoe : (↑(@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan x (vPrime_p2 V f) (ePrime_p2 E f) hfan')) : Set (V3 × V3))
      = dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := yk2_darts_coe hfan'
  rw [← Set.ncard_coe_finset, hcoe, yk8_dart1_ePrime_ncard hfan hconf hV b hb f hf hk]


end Kepler.Text.TameLp
