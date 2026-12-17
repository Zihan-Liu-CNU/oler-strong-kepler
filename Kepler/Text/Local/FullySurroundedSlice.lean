/-
Kepler/Text/Local/FullySurroundedSlice.lean — Consolidated `FullySurrounded → ConvexLocalFan`
face-slice localization module (Tier-1 Boundary Redesign B4a).

Consolidates 19 worker-fragmented localization files (`JcajyduAqLeafW22c3a`,
`LocalAuto7W22a..dM`, `LocalAuto7W22dwedge`) into one clean module providing:
* `p21_hL_of_fullySurrounded`: every face of a fully-surrounded fan is a `ConvexLocalFan`
* `p20_face_representation`: face-set orbit witness (`u ∈ H.faceSet → ∃ x ∈ H.darts, u = H.face x`)
* `p22a_*`, `p22b_*`, `p22c_*`, `p22c2_*`, `p22dK_*` helpers consumed by `LpGeoSplitFan` and `LpSplitTauPent`.
-/
module

public import Kepler.Text.Fan.AzimBridge
public import Kepler.Text.Fan.GaussBonnet.ConformingBridge
public import Kepler.Text.Local.LocalFan.InverseFaceLocalization
public import Kepler.Text.Local.LocalFan.LunarAngleMono
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Local.TameLp.Root

/-!
# Kepler.Text.Local.FullySurroundedSlice

Consolidated `FullySurrounded → ConvexLocalFan` face-slice localization module,
providing `p21_hL_of_fullySurrounded`, `p20_face_representation`, and
face-orbit / angle helpers for LP split-fan estimates.
-/

@[expose] public section

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

namespace Kepler.Text

theorem p20_face_representation {α : Type*} [DecidableEq α] (H : Hypermap α)
    {u : Set α} (hu : u ∈ H.faceSet) :
    ∃ x, x ∈ H.darts ∧ u = H.face x := by
  have hu' : ∃ x, x ∈ H.darts ∧ orbitMap H.faceMap x = u := hu
  obtain ⟨x, hx, hxu⟩ := hu'
  exact ⟨x, hx, hxu.symm⟩

section Slice_JcajyduAqLeafW22c3a
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-- **度 > 1 ⇒ face 轨道 ≥ 3**（`CARD_FACE_GE_3_TL` 的度前提改弱版）。
证明 = 逐行复制 TameLp:2607 的 digon 反证；**唯一**吃 `3 ≤ ncard` 处 = 末段
`setOfEdge d.2 V E ≠ {d.1}`（`ncard = 1` 与 `1 < ncard` 矛盾，`omega` 收）。 -/
theorem p22c3_cardFaceGe3_of_degGt1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    3 ≤ ((hypermapOfFanTl V E hfan).face d).ncard := by
  set H := hypermapOfFanTl V E hfan with hHdef
  have hdarts : d ∈ H.darts := mem_dartsTl hd
  have hself : d ∈ H.face d := H.mem_face_self d
  have hfd : H.faceMap d ∈ H.face d := apply_mem_orbitMap H.faceMap d
  have hf_d_eq : H.faceMap d = (d.2, inverseSigmaFan 0 V E d.2 d.1) := by
    rw [faceMapTl_apply hd]; rfl
  have hvw : d.1 ≠ d.2 := edge_ne_of_fan hfan hd
  have hne : H.faceMap d ≠ d := by
    intro he
    rw [hf_d_eq, Prod.mk.injEq] at he
    exact hvw he.1.symm
  have hperm := H.faceMap_permutes
  have hfd1 : H.faceMap d ∈ dart1OfFan V E := by
    rw [← dartsTl_coe]
    exact hperm.apply_mem hdarts
  have hfin : (H.face d).Finite := orbitMap_finite hperm d
  have hpair : ({d, H.faceMap d} : Set (V3 × V3)) ⊆ H.face d := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hself
    · rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hfd
  have h2 : 2 ≤ (H.face d).ncard := by
    have hcard2 : ({d, H.faceMap d} : Set (V3 × V3)).ncard = 2 :=
      Set.ncard_pair (Ne.symm hne)
    calc 2 = ({d, H.faceMap d} : Set (V3 × V3)).ncard := hcard2.symm
      _ ≤ (H.face d).ncard := Set.ncard_le_ncard hpair hfin
  by_contra hcon
  have h2eq : (H.face d).ncard = 2 := by omega
  have hsub_eq : ({d, H.faceMap d} : Set (V3 × V3)) = H.face d := by
    refine Set.eq_of_subset_of_ncard_le hpair ?_ hfin
    rw [h2eq, Set.ncard_pair (Ne.symm hne)]
  have hf2 : H.faceMap (H.faceMap d) ∈ H.face d := by
    have h := pow_apply_mem_orbitMap H.faceMap 2 d
    rwa [show H.faceMap ^ 2 = H.faceMap * H.faceMap from pow_two _,
      Equiv.Perm.mul_apply] at h
  have hne2 : H.faceMap (H.faceMap d) ≠ H.faceMap d := fun h =>
    hne (Equiv.injective H.faceMap h)
  rw [← hsub_eq] at hf2
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hf2
  rcases hf2 with h22 | h22
  · -- f²d = d ⟹ 首分量 inverseSigmaFan d.2 d.1 = d.1
    have hι : inverseSigmaFan 0 V E d.2 d.1 = d.1 := by
      have h : H.faceMap (H.faceMap d) = ((d.1 : V3), (d.2 : V3)) := by
        rw [h22]
      rw [faceMapTl_apply hfd1, hf_d_eq] at h
      simp only [fFanPair, Prod.mk.injEq] at h
      exact h.1
    have he21 : {d.2, d.1} ∈ E := by rw [Set.pair_comm]; exact hd
    have hfan21 := FAN_in_setOfEdge 0 V E d.2 d.1 hfan he21
    obtain ⟨hmem, hsig⟩ := inverseSigmaFan_eq hfan hfan21.2.2.1 hι
    have h1d2 : 1 < (setOfEdge d.2 V E).ncard := hcard d.2 hfan21.1
    have hne1 : setOfEdge d.2 V E ≠ {d.1} := by
      intro he
      rw [he, Set.ncard_singleton] at h1d2
      omega
    exact (SIGMA_FAN hne1 hfan hmem).2.1 hsig
  · exact hne2 h22

/-- **HOL `CARD_SET_OF_EDGE_GT_1_IMP_CARD_FACE_GE_3`**（hypermap_and_fan.hl:2275）：
`FAN` + 一切顶点度 > 1 ⇒ `dartOfFan` 上 face 轨道 ≥ 3。
环支（`dartOfFan` 的 `{d | d.1 = d.2 ∧ … ∧ setOfEdge = ∅}` 部分）由度 > 1 排除
（`1 < 0` 矛盾），余下即 ①。 -/
theorem p22c3_cardSetOfEdgeGt1ImpCardFaceGe3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard)
    {x : V3 × V3} (hx : x ∈ dartOfFan V E) :
    3 ≤ ((hypermapOfFanTl V E hfan).face x).ncard := by
  have hx1 : x ∈ dart1OfFan V E := by
    unfold dartOfFan at hx
    rcases hx with h | h
    · obtain ⟨-, h1V, hiso⟩ := h
      have h1 := hcard x.1 h1V
      rw [hiso] at h1
      simp at h1
    · exact h
  exact p22c3_cardFaceGe3_of_degGt1 (d := x) hfan hx1 hcard
end Slice_JcajyduAqLeafW22c3a

section Slice_LocalAuto7W22a
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-- **`FullySurrounded` ⇒ 每点有邻居**（HOL `fully_surrounded_card_set_of_edge1` 的
孤立点排除步）：若 `v ∈ V` 无邻边，则自环 `(v,v) ∈ dartOfFan`，而 `azimDart (v,v) = 2π`，
撞 `FullySurrounded` 的 `< π`。 -/
theorem p22a_fs_has_edge {V : Set V3} {E : Set (Set V3)} (hfs : FullySurrounded V E) :
    ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  intro v hv
  by_contra hcon
  have hiso : setOfEdge v V E = ∅ := by
    rw [show setOfEdge v V E = {w : V3 | {v, w} ∈ E ∧ w ∈ V} from rfl]
    ext w
    constructor
    · intro hw
      exact absurd ⟨w, hw.1⟩ hcon
    · intro hw
      exact hw.elim
  have hd : (v, v) ∈ dartOfFan V E :=
    Set.mem_union_left _ ⟨rfl, hv, hiso⟩
  have hπ := hfs (v, v) hd
  have h2pi : azimDart V E (v, v) = 2 * Real.pi := by
    unfold azimDart
    rw [if_pos rfl]
  rw [h2pi] at hπ
  linarith [Real.pi_pos]

/-- **HOL `fully_surrounded_card_set_of_edge1`（逐点形）**：
`FullySurrounded V E → ∀ v ∈ V, 1 < (setOfEdge v V E).ncard`
（`yk6_fs_ncard_gt1` 的逐 dart 形 + `p22a_fs_has_edge` 提升到每点）。 -/
theorem p22a_fs_ncard_gt1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := by
  intro v hv
  obtain ⟨w, hw⟩ := p22a_fs_has_edge hfs v hv
  exact yk6_fs_ncard_gt1 hfan hfs (show (v, w) ∈ dart1OfFan V E from hw)

/-- **HOL `fully_surrounded_imp_conforming`（条件形）**：`FAN` + `FullySurrounded` +
**`fan80`（唯一槽）** ⇒ `conformingFan`。证明 = `PIIJBJK`（三前提齐）。 -/
theorem p22a_fully_surrounded_imp_conforming {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (h80 : fan80 0 V E) :
    conformingFan 0 V E hfan :=
  PIIJBJK 0 V E hfan ⟨hfan, p22a_fs_ncard_gt1 hfan hfs, h80⟩

end Slice_LocalAuto7W22a

section Slice_LocalAuto7W22b
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-! ## 1. `{v,u} ∈ E ⇒ (v,u) ∈ dartOfFan` -/

/-- `dart1OfFan V E = {d | {d.1,d.2} ∈ E}`（Fan.lean:86）⇒ 边即 dart。 -/
theorem p22b_inE_imp_in_dart {V : Set V3} {E : Set (Set V3)} {v u : V3}
    (h : {v, u} ∈ E) : (v, u) ∈ dartOfFan V E :=
  Set.mem_union_right _ h

/-! ## 2. `azimDart` Equals `azim 0 v u (sigmaFan …)` on `dart1` -/

/-- `d ∈ dart1OfFan` 且 `1 < ncard` ⇒ `azimDart` 展开为 `azim 0 d.1 d.2 (sigmaFan …)`
（HOL `azim_dart1_eq_azim`）。 -/
theorem p22b_azimDart_dart1 {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hfan : FAN 0 V E) (hd : d ∈ dart1OfFan V E)
    (hcard : 1 < (setOfEdge d.1 V E).ncard) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  have hne : d.1 ≠ d.2 := edge_ne_of_fan hfan hd
  unfold Fan.azimDart Fan.azimFan
  rw [if_neg hne, if_pos hcard]

/-! ## 3. `FullySurrounded` Implies `dartOfFan = dart1OfFan` (No Isolated Nodes) -/

/-- HOL `fully_surrounded_dart_of_fan_eq`：`FullySurrounded` 排除孤立点，
故 `dartOfFan` 的自环部分为空。 -/
theorem p22b_fs_dartOfFan_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) :
    dartOfFan V E = dart1OfFan V E := by
  have hempty : {d : V3 × V3 | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} = ∅ := by
    ext d
    constructor
    · rintro ⟨-, h1V, hiso⟩
      obtain ⟨w, hw⟩ := p22a_fs_has_edge hfs d.1 h1V
      have hmem : w ∈ setOfEdge d.1 V E :=
        (properties_of_setOfEdge_fan 0 V E d.1 w hfan).mp hw
      rw [hiso] at hmem
      exact absurd hmem (Set.notMem_empty w)
    · intro h
      exact absurd h (Set.notMem_empty d)
  unfold dartOfFan
  rw [hempty, Set.empty_union]

/-! ## 4. `azim` Form of `azimDart` Under `FullySurrounded` -/

/-- HOL `fully_surrounded_azim_dart_eq_azim`：`d ∈ dartOfFan` 时
`azimDart = azim 0 d.1 d.2 (sigmaFan …)`。 -/
theorem p22b_fs_azimDart_eq {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) (hd : d ∈ dartOfFan V E) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  have hd1 : d ∈ dart1OfFan V E := by
    rw [← p22b_fs_dartOfFan_eq hfan hfs]
    exact hd
  have hd1V : d.1 ∈ V :=
    hfan.1 (Set.mem_sUnion_of_mem (Set.mem_insert d.1 {d.2}) hd1)
  exact p22b_azimDart_dart1 hfan hd1 (p22a_fs_ncard_gt1 hfan hfs d.1 hd1V)

/-! ## `AZIM_DART_POS`: Positivity `0 < azimDart` -/

/-- **HOL `AZIM_DART_POS`**（hypermap_and_fan.hl:2627）：`FAN` + `d ∈ dartOfFan`
⇒ `0 < azimDart`。**不需要度前提**（1 价/孤立走 `2π` 分支，见文件头探针）；
`1 < ncard` 支用 `azim_nonneg` + `unique_azim0_point_fan` 反证 `azim ≠ 0`。 -/
theorem p22b_azimDart_pos {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E) :
    ∀ d ∈ dartOfFan V E, 0 < azimDart V E d := by
  intro d hd
  unfold Fan.azimDart Fan.azimFan
  by_cases heq : d.1 = d.2
  · rw [if_pos heq]
    linarith [Real.pi_pos]
  · rw [if_neg heq]
    by_cases hcard : 1 < (setOfEdge d.1 V E).ncard
    · rw [if_pos hcard]
      have hd1 : d ∈ dart1OfFan V E := by
        have hu := hd
        unfold dartOfFan at hu
        rcases hu with hiso | h1
        · exact absurd hiso.1 heq
        · exact h1
      have hmem : d.2 ∈ setOfEdge d.1 V E :=
        (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd1
      have hne : setOfEdge d.1 V E ≠ {d.2} := by
        intro h
        rw [h, Set.ncard_singleton] at hcard
        omega
      obtain ⟨hσmem, hσne, -⟩ := SIGMA_FAN hne hfan hmem
      have hw : {d.1, d.2} ∈ E :=
        (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mpr hmem
      have hwσ : {d.1, sigmaFan 0 V E d.1 d.2} ∈ E :=
        (properties_of_setOfEdge_fan 0 V E d.1 (sigmaFan 0 V E d.1 d.2) hfan).mpr hσmem
      refine lt_of_le_of_ne (azim_nonneg _ _ _ _) ?_
      intro h0
      exact (Ne.symm hσne) (unique_azim0_point_fan hfan hw hwσ h0.symm)
    · rw [if_neg hcard]
      linarith [Real.pi_pos]

/-! ## 6. Assembly: `fully_surrounded_imp_fan80` -/

/-- **HOL `fully_surrounded_imp_fan80`**：`FAN` + `FullySurrounded` ⇒ `fan80 0 V E`
（`0 <` 半 = 件 5，`< π` 半 = `FullySurrounded` 本身，桥 = 件 4）。 -/
theorem p22b_fully_surrounded_imp_fan80 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) : fan80 0 V E := by
  intro v u hvu
  have hd : (v, u) ∈ dartOfFan V E := p22b_inE_imp_in_dart hvu
  have heq := p22b_fs_azimDart_eq hfan hfs hd
  rw [← heq]
  exact ⟨p22b_azimDart_pos hfan (v, u) hd, hfs (v, u) hd⟩

end Slice_LocalAuto7W22b

section Slice_LocalAuto7W22c
open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## 1. Downstream Reproof of `azimDart = azimInFan_p3` -/

/-- **HOL `azim_dart_azim_in_fan`**（树内 LA2:1616 是未证桩）：`{x.1,x.2} ∈ E` 时
`azimDart V E x = azimInFan_p3 x E`。

桥：`EE_p3 x.1 E = setOfEdge x.1 V E`（FAN 的 `⋃₀E ⊆ V`）+ `AZIM_CYCLE_EQ_SIGMA_FAN_ALT`
（LA2:1212，std3）+ `edge_ne_of_fan`。 -/
theorem p22c_azimDart_eq_azimInFan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {x : V3 × V3} (hx : {x.1, x.2} ∈ E) :
    azimDart V E x = azimInFan_p3 x E := by
  have hne : x.1 ≠ x.2 := edge_ne_of_fan hfan hx
  -- `EE_p3 = setOfEdge`（FAN 下：边端点必在 V）
  have hEE : EE_p3 x.1 E = setOfEdge x.1 V E := by
    ext w
    simp only [EE_p3, setOfEdge, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h, hfan.1 (Set.mem_sUnion_of_mem
        (Set.mem_insert_of_mem x.1 (Set.mem_singleton w)) h)⟩, fun h => h.1⟩
  have hmem : x.2 ∈ setOfEdge x.1 V E :=
    ⟨hx, hfan.1 (Set.mem_sUnion_of_mem
      (Set.mem_insert_of_mem x.1 (Set.mem_singleton x.2)) hx)⟩
  unfold Fan.azimDart Fan.azimFan azimInFan_p3
  rw [if_neg hne, hEE]
  by_cases hc : 1 < (setOfEdge x.1 V E).ncard
  · rw [if_pos hc, if_pos hc]
    rw [show azimCycle_p3 (setOfEdge x.1 V E) 0 x.1 x.2 = sigmaFan 0 V E x.1 x.2 from
      AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hmem]
  · rw [if_neg hc, if_neg hc]

end Slice_LocalAuto7W22c

section Slice_LocalAuto7W22cii
open Kepler.Geom Kepler.Text.Fan Set Classical

/-- **`H.face x ⊆ ↑H.darts`**（HOL `in_face_imp_in_dart` 的 Lean 形）：
面是 `faceMap` 的轨道，而 `faceMap` 在 `darts` 上 `PermutesOn` ⇒ 轨道 ⊆ darts。 -/
theorem p22c2_face_subset_darts {α : Type*} [DecidableEq α] (H : Hypermap α)
    {x : α} (hx : x ∈ H.darts) :
    H.face x ⊆ ↑H.darts :=
  orbitMap_subset_of_permutesOn H.faceMap_permutes hx

end Slice_LocalAuto7W22cii

section Slice_LocalAuto7W22ciib
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-! ## 1. Edge Membership in `dartsOfHyp_p3` (No Self-Loops Under `FullySurrounded`) -/

/-- **`FullySurrounded V E → dartsOfHyp_p3 E V ⊆ {d | {d.1,d.2} ∈ E}`**：
`dartsOfHyp_p3 = ordPairs_p3 ∪ selfPairs_p3`，前者定义即边，后者在 `FullySurrounded`
（无孤立点，`p22a_fs_has_edge`）下为空。 -/
theorem p22c2_dartsOfHyp_subset {V : Set V3} {E : Set (Set V3)} (hfs : FullySurrounded V E) :
    dartsOfHyp_p3 E V ⊆ {d : V3 × V3 | {d.1, d.2} ∈ E} := by
  intro d hd
  unfold dartsOfHyp_p3 at hd
  rcases hd with hord | hself
  · exact hord
  · -- 自环支：`EE_p3 d.1 E = ∅`，而 `FullySurrounded` 给 `d.1` 有邻居
    obtain ⟨w, hw⟩ := p22a_fs_has_edge hfs d.1 hself.2.1
    have hmem : w ∈ EE_p3 d.1 E := hw
    rw [hself.2.2] at hmem
    exact absurd hmem (Set.notMem_empty w)

/-- **`f_surr_localization` 条件形**（HOL RNSYJXM.vhl:245）：
`LVDUCXU` 的 5 合取 + azim 的 `azimDart` 双向折算 + `LocalFan.of_localFan_p3` 桥。
槽：`hfs`（边成员性）、`hcard`/`hsimple`（W22c-iii a/b 消）、`hno`（切片扇 darts 等式）。 -/
theorem p22c2_f_surr_localization_cond {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hcard : 2 < FF.ncard) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) := by
  obtain ⟨hface2, hazimWedge, hlocal⟩ := LVDUCXU hfan h1 hx hFF h2
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := by
    rw [hFF]; exact p22c2_face_subset_darts H1 hxH1
  have hxFF : x ∈ FF := by rw [hFF]; exact H1.mem_face_self x
  have hxDarts2 : x ∈ dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) :=
    IN_DARTS_FF_IMP_DARTS_E_PRIME_V_PRIME hx hxFF
  have hxD2 : x ∈ (↑H2.darts : Set (V3 × V3)) := h2.1.symm ▸ hxDarts2
  have hFFH2 : FF ⊆ (↑H2.darts : Set (V3 × V3)) := by
    rw [hface2]; exact p22c2_face_subset_darts H2 hxD2
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan
      ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩
  refine ⟨?_, hface2, ?_, ?_, ?_⟩
  · exact LocalFan.of_localFan_p3 (hlocal ⟨hcard, hsimple⟩) hno
  · intro y hy
    have hyDarts : y ∈ dartsOfHyp_p3 E V := h1.1 ▸ hFFH1 hy
    have hyE : {y.1, y.2} ∈ E := p22c2_dartsOfHyp_subset hfs hyDarts
    have hyE2 : {y.1, y.2} ∈ ePrime_p3 E FF := ⟨y.1, y.2, rfl, hyE, hy⟩
    calc azimDart V E y = azimInFan_p3 y E := p22c_azimDart_eq_azimInFan hfan hyE
      _ = azimInFan_p3 y (ePrime_p3 E FF) := (hazimWedge y hy).1
      _ = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y :=
          (p22c_azimDart_eq_azimInFan hfan' hyE2).symm
  · intro y hy
    exact (hazimWedge y hy).2.2
  · intro y hy
    exact (hazimWedge y hy).2.1

end Slice_LocalAuto7W22ciib

section Slice_LocalAuto7W22c3b
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-- **③ `FullySurrounded ⇒ face ≥ 3`**：`FullySurrounded` + FAN 给度 > 1
（`p22a_fs_ncard_gt1`），再走 ② 的环排除。 -/
theorem p22c3_fullySurrounded_cardFaceGe3 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {x : V3 × V3} (hx : x ∈ dartOfFan V E) :
    3 ≤ ((hypermapOfFanTl V E hfan).face x).ncard :=
  p22c3_cardSetOfEdgeGt1ImpCardFaceGe3 hfan (p22a_fs_ncard_gt1 hfan hfs) hx

/-- **④ `hcard` 槽桥**：`IsHypOn_p10 0 V E H1` 的 `H1.face x` 与
`hypermapOfFanTl V E hfan` 的 `face x` 相同（面映射 `rfl` 级一致），
故 `3 ≤` 给出条件形所需的 `2 < FF.ncard`。 -/
theorem p22c3_hcard_bridge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V)
    {FF : Set (V3 × V3)} (hFF : FF = H1.face x) (hfs : FullySurrounded V E) :
    2 < FF.ncard := by
  have hxE : {x.1, x.2} ∈ E := p22c2_dartsOfHyp_subset hfs hx
  have hxDF : x ∈ dartOfFan V E := Or.inr hxE
  have h3 := p22c3_fullySurrounded_cardFaceGe3 hfan hfs hxDF
  have hface : H1.face x = (hypermapOfFanTl V E hfan).face x := by
    have hperm : H1.faceMap = (hypermapOfFanTl V E hfan).faceMap := by
      apply Equiv.ext
      intro d
      have h1f : H1.faceMap d = ffOfHyp_p3 0 V E d := congrFun h1.2.2.2 d
      rw [h1f, ffOfHyp_p3_eq_faceMap hfan d]
      rfl
    show orbitMap H1.faceMap x = orbitMap (hypermapOfFanTl V E hfan).faceMap x
    rw [hperm]
  rw [hFF, hface]
  omega

/-- **条件形的 `hcard` 消槽形**：`p22c3_hcard_bridge` 填掉 `hcard`，只剩 `hfs`/`hsimple`/`hno`。 -/
theorem p22c2_f_surr_localization_cond_noHcard {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF)) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) :=
  p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs
    (p22c3_hcard_bridge hfan h1 hx hFF hfs) hsimple hno

end Slice_LocalAuto7W22c3b

section Slice_LocalAuto7W22ciino
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-- 切片扇无孤立点：`vPrime_p3 V FF ⊆ ⋃₀ ePrime_p3 E FF`。 -/
theorem p22c2_vPrime_subset_sUnion {V : Set V3} {E : Set (Set V3)}
    {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    (hfs : FullySurrounded V E) :
    vPrime_p3 V FF ⊆ ⋃₀ ePrime_p3 E FF := by
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := by
    rw [hFF]; exact p22c2_face_subset_darts H1 hxH1
  intro y hy
  have hy' : y ∈ V ∧ ∃ w, (y, w) ∈ FF := hy
  obtain ⟨-, w, hyw⟩ := hy'
  have hywDarts : (y, w) ∈ dartsOfHyp_p3 E V := h1.1 ▸ hFFH1 hyw
  have hyE : {y, w} ∈ E := p22c2_dartsOfHyp_subset hfs hywDarts
  exact Set.mem_sUnion.mpr
    ⟨{y, w}, ⟨y, w, rfl, hyE, hyw⟩, Set.mem_insert_iff.mpr (Or.inl rfl)⟩

/-- Standalone no-isolated helper (inlined from retired `LocalAuto36.noIsolated_of_hsub_p36`). -/
private theorem noIsolated_of_hsub_slice {V : Set V3} {E : Set (Set V3)}
    (hfan : Fan.FAN 0 V E) (hsub : V ⊆ ⋃₀ E) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  intro v hv
  obtain ⟨e, heE, hev⟩ := Set.mem_sUnion.mp (hsub hv)
  obtain ⟨hfin, h2⟩ := hfan.2.1 e heE
  have hw : ∃ w ∈ hfin.toFinset, w ≠ v := by
    by_contra hcon
    push_neg at hcon
    have hle : hfin.toFinset.card ≤ 1 :=
      (Finset.card_le_card (fun x hx => Finset.mem_singleton.mpr (hcon x hx))).trans
        (Finset.card_singleton v).le
    omega
  obtain ⟨w, hws, hwv⟩ := hw
  have hwe : w ∈ e := hfin.mem_toFinset.mp hws
  have hsubVW : ({v, w} : Set V3) ⊆ e := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact hev
    · rw [Set.mem_singleton_iff.mp hx]; exact hwe
  have hncVW : ({v, w} : Set V3).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (a := v) (s := {w})
      (fun hm => hwv (Set.mem_singleton_iff.mp hm).symm), Set.ncard_singleton]
  have hncE : e.ncard = 2 := by
    rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
    omega
  have hEq : ({v, w} : Set V3) = e :=
    Set.eq_of_subset_of_ncard_le hsubVW (by omega) hfin
  refine ⟨w, ?_⟩
  rw [hEq]
  exact heE

/-- **消 `hno` 槽**：切片扇的 `dartsOfHyp_p3 (ePrime) (vPrime) = dart1OfFan`。 -/
theorem p22c2_noSlot_slice {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    (hfs : FullySurrounded V E) :
    dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF) := by
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan
      ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩
  exact hno_of_no_isolated
    (noIsolated_of_hsub_slice hfan' (p22c2_vPrime_subset_sUnion h1 hx hFF hfs))

end Slice_LocalAuto7W22ciino

section Slice_LocalAuto7W22dA
open Kepler.Geom Kepler.Text.Fan Set Classical

/-- **HOL `DART1_NOT_COLLINEAR_2`**：`(v,w) ∈ dart1OfFan` 时 `{0,v,w}` 与
`{0,v,sigmaFan 0 V E v w}` 都非共线。 -/
theorem p22d_dart1NotCollinear2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hvw : (v, w) ∈ dart1OfFan V E) :
    ¬ Collinear3 (0 : V3) v w ∧ ¬ Collinear3 (0 : V3) v (sigmaFan 0 V E v w) := by
  have hE : {v, w} ∈ E := hvw
  refine ⟨hfan.2.2.2.2.1 {v, w} hE, ?_⟩
  have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hE
  have hσ : sigmaFan 0 V E v w ∈ setOfEdge v V E := by
    by_cases hne : setOfEdge v V E = {w}
    · unfold sigmaFan
      rw [if_pos hne]
      exact hne ▸ Set.mem_singleton w
    · exact (SIGMA_FAN hne hfan hw).1
  have hEσ : {v, sigmaFan 0 V E v w} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr hσ
  exact hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} hEσ

end Slice_LocalAuto7W22dA

section Slice_LocalAuto7W22dC
open Kepler.Geom Kepler.Text.Fan Set Classical

/-- **`fan_hypermaps_iso` 的 Lean 坍缩形**：同一 `(V,E)` 上两个 `IsHypOn_p10` 超映射的
四条映射相等（HOL 的「两扇超映射同构」在 Lean 侧无对象，退化为映射相等）。 -/
theorem p22d_isHypOn_maps_eq {V : Set V3} {E : Set (Set V3)}
    {H1 H2 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) (h2 : IsHypOn_p10 0 V E H2) :
    H1.darts = H2.darts ∧ (H1.edgeMap : V3 × V3 → V3 × V3) = H2.edgeMap ∧
      (H1.nodeMap : V3 × V3 → V3 × V3) = H2.nodeMap ∧
      (H1.faceMap : V3 × V3 → V3 × V3) = H2.faceMap :=
  ⟨Finset.coe_injective (h1.1.trans h2.1.symm), h1.2.1.trans h2.2.1.symm,
    h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩

end Slice_LocalAuto7W22dC

section Slice_LocalAuto7W22dD
open Kepler.Geom Kepler.Text.Fan Set Classical

/-- **`Simple` 沿映射相等传输**（`iso_simple_imp` 的 Lean 坍缩形）：
`nodeMap`/`faceMap` 相等 + `darts` 相等 ⇒ `Simple` 传输。 -/
theorem p22d_simple_congr {α : Type*} [DecidableEq α] {H1 H2 : Hypermap α}
    (hn : H1.nodeMap = H2.nodeMap) (hf : H1.faceMap = H2.faceMap)
    (hd : H1.darts = H2.darts) (hs : H1.Simple) : H2.Simple := by
  intro x hx
  rw [← hd] at hx
  have h := hs x hx
  rw [Hypermap.node, Hypermap.face] at h ⊢
  rw [hn] at h
  rw [hf] at h
  exact h

/-- **同 `(V,E)` 上 `IsHypOn_p10` 超映射的 `Simple` 传输**：`p22d_isHypOn_maps_eq` + 坍缩。 -/
theorem p22d_simple_of_isHypOn {V : Set V3} {E : Set (Set V3)}
    {H1 H2 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) (h2 : IsHypOn_p10 0 V E H2)
    (hs : H1.Simple) : H2.Simple := by
  obtain ⟨hd, -, hn, hf⟩ := p22d_isHypOn_maps_eq h1 h2
  have hn' : H1.nodeMap = H2.nodeMap := Equiv.ext (fun x => congrFun hn x)
  have hf' : H1.faceMap = H2.faceMap := Equiv.ext (fun x => congrFun hf x)
  exact p22d_simple_congr hn' hf' hd hs

end Slice_LocalAuto7W22dD

section Slice_LocalAuto7W22dE
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-- **W22d azim 半**：`y ∈ FF` ⇒ 切片扇上的 `azimDart` 严格小于 `π`。 -/
theorem p22d_slice_azimDart_lt_pi {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hcard : 2 < FF.ncard) (hsimple : H2.Simple)
    (hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF))
    {y : V3 × V3} (hy : y ∈ FF) :
    azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y < Real.pi := by
  have haz := (p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs hcard hsimple
    hno).2.2.1 y hy
  rw [← haz]
  have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := by
    rw [hFF]; exact p22c2_face_subset_darts H1 hxH1
  have hyDarts : y ∈ dartsOfHyp_p3 E V := h1.1 ▸ hFFH1 hy
  have hyE : {y.1, y.2} ∈ E := p22c2_dartsOfHyp_subset hfs hyDarts
  exact hfs y (Or.inr hyE)

end Slice_LocalAuto7W22dE

section Slice_LocalAuto7W22dF
open Kepler.Geom Kepler.Text.Fan Set Classical

/-- **`Simple` 的轨道形**：`H.Simple ↔ ∀ x ∈ H.darts, orbitMap H.nodeMap x ∩ orbitMap H.faceMap x = {x}`
（`Hypermap.node`/`Hypermap.face` 的定义展开）。 -/
theorem p22d_simple_expand {α : Type*} [DecidableEq α] (H : Hypermap α) :
    H.Simple ↔ ∀ x ∈ H.darts,
      orbitMap H.nodeMap x ∩ orbitMap H.faceMap x = ({x} : Set α) := by
  simp only [Hypermap.Simple, Hypermap.node, Hypermap.face]

end Slice_LocalAuto7W22dF

section Slice_LocalAuto7W22dG
open Kepler.Geom Kepler.Text.Fan Set Classical

/-- `IsHypOn_p10` 的 dart 集成员（Set ↔ Finset 桥）。 -/
private theorem p22dG_mem_darts {x : V3} {V : Set V3} {E : Set (Set V3)}
    {HS : Hypermap (V3 × V3)} (hHS : IsHypOn_p10 x V E HS) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p3 E V) : d ∈ HS.darts :=
  Finset.mem_coe.mp (by rw [hHS.1]; exact hd)

/-- `nnOfHyp_p3` 保第一分量（HOL `fst_node_hypermap_of_fan` 的定义展开形）。 -/
private theorem p22dG_nn_fst (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    (nnOfHyp_p3 x V E d).1 = d.1 := by
  by_cases hd : d ∈ dartsOfHyp_p3 E V
  · rw [show nnOfHyp_p3 x V E d = if d ∈ dartsOfHyp_p3 E V then
        (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d from rfl, if_pos hd]
  · rw [show nnOfHyp_p3 x V E d = if d ∈ dartsOfHyp_p3 E V then
        (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d from rfl, if_neg hd]

/-- `nnOfHyp_p3` 的迭代保第一分量。 -/
private theorem p22dG_nn_fst_iter (x : V3) (V : Set V3) (E : Set (Set V3)) :
    ∀ (n : ℕ) (d : V3 × V3), ((nnOfHyp_p3 x V E)^[n] d).1 = d.1 := by
  intro n
  induction n with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    rw [Function.iterate_succ_apply']
    exact (p22dG_nn_fst x V E ((nnOfHyp_p3 x V E)^[k] d)).trans (ih d)

/-- 超映射的 `node` 成员 = 底层函数迭代（`orbitMap` 的迭代形）。 -/
private theorem p22dG_node_iter {α : Type*} [DecidableEq α] {H : Hypermap α}
    {f : α → α} (hn : (H.nodeMap : α → α) = f) (d y : α) :
    y ∈ H.node d ↔ ∃ n : ℕ, f^[n] d = y := by
  rw [Hypermap.mem_node_iff]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    rw [← hn]
    exact (congrFun (Equiv.Perm.coe_pow H.nodeMap n) d).symm.trans h.symm
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    rw [← h, ← hn]
    exact (congrFun (Equiv.Perm.coe_pow H.nodeMap n) d).symm

/-- **面上起点唯一**：`z ∈ FF` 且 `y ∈ FF` 同在第一分量 ⇒ `y = z`
（`H1.Simple` + `σ`-轨道 = 邻集）。 -/
private theorem p22dG_face_start_unique {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x z : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    (hz : z ∈ FF) {y : V3 × V3} (hy : y ∈ FF) (hy1 : y.1 = z.1) : y = z := by
  have hxmem : x ∈ H1.darts := p22dG_mem_darts h1 hx
  have hdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := by
    intro d hd
    have h : d ∈ (↑H1.darts : Set (V3 × V3)) :=
      H1.face_subset_darts hxmem (by rw [← hFF]; exact hd)
    rwa [h1.1] at h
  have hzface : H1.face z = FF := by
    rw [hFF]
    exact (H1.face_eq_of_mem (hFF ▸ hz)).symm
  have hedge : ∀ d ∈ FF, ({d.1, d.2} : Set V3) ∈ E :=
    CARD_FF_GT1_FF_SUBSET hfan h1 hFF hcard
  have hzEE : z.2 ∈ EE_p3 z.1 E := (IN_EE_IFF_IN_E z.1 z.2).mpr (hedge z hz)
  have hyEE : y.2 ∈ EE_p3 z.1 E := by
    rw [← hy1]
    exact (IN_EE_IFF_IN_E y.1 y.2).mpr (hedge y hy)
  have hstable := CYCLIC_SET_IMP_STABLE_SET2 hfan (hedge z hz) z.2 hzEE
  obtain ⟨n, hn⟩ : ∃ n : ℕ, y.2 = (azimCycle_p3 (EE_p3 z.1 E) 0 z.1)^[n] z.2 := by
    rw [hstable] at hyEE
    exact hyEE
  have hnn : (nnOfHyp_p3 0 V E)^[n] z = (z.1, y.2) := by
    have hN := N_HYP_TO_AZIM_CYCLE_LEM hfan (u := z.1) (v := z.2) (hdarts z hz) n
    simpa [hn] using hN
  have hy_eq : y = (z.1, y.2) := by rw [← hy1]
  have hnode : y ∈ H1.node z := by
    rw [p22dG_node_iter (H := H1) (f := nnOfHyp_p3 0 V E) h1.2.2.1 z y]
    exact ⟨n, hnn.trans hy_eq.symm⟩
  have hsingle := hsimp z (p22dG_mem_darts h1 (hdarts z hz))
  have hmem : y ∈ H1.node z ∩ H1.face z := ⟨hnode, by rw [hzface]; exact hy⟩
  rw [hsingle] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- **面上终点唯一**：`(u,w) ∈ FF` 且 `y ∈ FF` 同一第二分量 ⇒ `y = (u,w)`。
（`H1.faceMap` 把两条同终点 dart 送到同一始点，再用起点唯一 + 单射。） -/
private theorem p22dG_face_end_unique {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {u w : V3} (huw : (u, w) ∈ FF) {y : V3 × V3} (hy : y ∈ FF) (hy2 : y.2 = w) :
    y = (u, w) := by
  have hxmem : x ∈ H1.darts := p22dG_mem_darts h1 hx
  have hdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := by
    intro d hd
    have h : d ∈ (↑H1.darts : Set (V3 × V3)) :=
      H1.face_subset_darts hxmem (by rw [← hFF]; exact hd)
    rwa [h1.1] at h
  have hface_ref : H1.face (u, w) = FF := by
    rw [hFF]
    exact (H1.face_eq_of_mem (hFF ▸ huw)).symm
  have hface_y : H1.face y = FF := by
    rw [hFF]
    exact (H1.face_eq_of_mem (hFF ▸ hy)).symm
  have himg_ref : (H1.faceMap : V3 × V3 → V3 × V3) (u, w) ∈ FF := by
    have hm : (H1.faceMap : V3 × V3 → V3 × V3) (u, w) ∈ H1.face (u, w) := by
      simpa using H1.pow_faceMap_mem_face (u, w) 1
    rwa [hface_ref] at hm
  have himg_y : (H1.faceMap : V3 × V3 → V3 × V3) y ∈ FF := by
    have hm : (H1.faceMap : V3 × V3 → V3 × V3) y ∈ H1.face y := by
      simpa using H1.pow_faceMap_mem_face y 1
    rwa [hface_y] at hm
  have hfst_ref : ((H1.faceMap : V3 × V3 → V3 × V3) (u, w)).1 = w := by
    rw [h1.2.2.2]
    rw [show ffOfHyp_p3 0 V E (u, w) =
      if (u, w) ∈ dartsOfHyp_p3 E V then
        ((u, w).2, ivsAzimCycle_p3 (EE_p3 (u, w).2 E) 0 (u, w).2 (u, w).1)
      else (u, w) from rfl, if_pos (hdarts (u, w) huw)]
  have hfst_y : ((H1.faceMap : V3 × V3 → V3 × V3) y).1 = y.2 := by
    rw [h1.2.2.2]
    rw [show ffOfHyp_p3 0 V E y =
      if y ∈ dartsOfHyp_p3 E V then
        (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) 0 y.2 y.1) else y
      from rfl, if_pos (hdarts y hy)]
  have heq := p22dG_face_start_unique hfan h1 hFF hx hcard hsimp himg_ref himg_y
    (by rw [hfst_y, hfst_ref, hy2])
  exact H1.faceMap.injective heq

/-- **逆面一步**：`(u,w) ∈ FF` ⇒ `(ivs (EE' u) 0 u w, u) ∈ FF`
（HOL `RNSYJXM:228-247` 的核心：逆面在 `FFᵀ` 内封闭的一步）。 -/
private theorem p22dG_rev_step {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {u w : V3} (huw : (u, w) ∈ FF) :
    (ivsAzimCycle_p3 (EE_p3 u (ePrime_p3 E FF)) 0 u w, u) ∈ FF := by
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan
      ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, p22dG_mem_darts h1 hx, hFF⟩
  have hedge : ∀ d ∈ FF, ({d.1, d.2} : Set V3) ∈ E :=
    CARD_FF_GT1_FF_SUBSET hfan h1 hFF hcard
  have hξFF : (azimCycle_p3 (EE_p3 u E) 0 u w, u) ∈ FF :=
    (AZIM_CY_FST_Y_IN_FF hfan h1 hx hFF huw).1
  have hwE' : w ∈ EE_p3 u (ePrime_p3 E FF) :=
    (IN_EE_IFF_IN_E u w).mpr ⟨u, w, rfl, hedge (u, w) huw, huw⟩
  have hξE' : azimCycle_p3 (EE_p3 u E) 0 u w ∈ EE_p3 u (ePrime_p3 E FF) := by
    refine (IN_EE_IFF_IN_E u _).mpr
      ⟨azimCycle_p3 (EE_p3 u E) 0 u w, u, ?_, hedge _ hξFF, hξFF⟩
    exact Set.pair_comm u (azimCycle_p3 (EE_p3 u E) 0 u w)
  have hEEsub : EE_p3 u (ePrime_p3 E FF) ⊆
      ({w, azimCycle_p3 (EE_p3 u E) 0 u w} : Set V3) := by
    intro a ha
    obtain ⟨p, q, hpq, hEpq, hpqFF⟩ := (IN_EE_IFF_IN_E u a).mp ha
    rcases Set.pair_eq_pair_iff.mp hpq with h | h
    · -- `(u,a) ∈ FF`：起点与 `(u,w)` 相同
      have hFF' : (u, a) ∈ FF := by
        rw [← h.1, ← h.2] at hpqFF
        exact hpqFF
      have haw : a = w := by
        have hwa := p22dG_face_start_unique hfan h1 hFF hx hcard hsimp huw hFF' rfl
        exact congrArg Prod.snd hwa
      rw [Set.mem_insert_iff]
      exact Or.inl haw
    · -- `(a,u) ∈ FF`：终点与 `(ξ0,u)` 相同
      have hFF' : (a, u) ∈ FF := by
        rw [← h.2, ← h.1] at hpqFF
        exact hpqFF
      have hξa : azimCycle_p3 (EE_p3 u E) 0 u w = a := by
        have hpa := p22dG_face_end_unique hfan h1 hFF hx hcard hsimp hξFF hFF' rfl
        exact (congrArg Prod.fst hpa).symm
      rw [Set.mem_insert_iff]
      exact Or.inr (Set.mem_singleton_iff.mpr hξa.symm)
  have hEEeq : EE_p3 u (ePrime_p3 E FF) =
      ({w, azimCycle_p3 (EE_p3 u E) 0 u w} : Set V3) := by
    refine Set.Subset.antisymm hEEsub ?_
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hwE'
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact hξE'
  have hξcycle : azimCycle_p3 (EE_p3 u (ePrime_p3 E FF)) 0 u
      (azimCycle_p3 (EE_p3 u E) 0 u w) = w := by
    by_cases hsub : EE_p3 u (ePrime_p3 E FF) ⊆ {azimCycle_p3 (EE_p3 u E) 0 u w}
    · rw [W_SUBSET_SINGLETON_IMP_IDE hsub]
      exact (Set.mem_singleton_iff.mp (hsub hwE')).symm
    · have hfin : (EE_p3 u (ePrime_p3 E FF)).Finite := by
        rw [hEEeq]
        exact (Set.finite_singleton _).insert _
      have hp := AZIM_CYCLE_PROPERTIES hsub hfin 0 u
      rw [hEEeq] at hp ⊢
      rcases Set.mem_insert_iff.mp hp.2.1 with h | h
      · exact h
      · exact absurd (Set.mem_singleton_iff.mp h) hp.1
  have hivs : ivsAzimCycle_p3 (EE_p3 u (ePrime_p3 E FF)) 0 u w =
      azimCycle_p3 (EE_p3 u E) 0 u w := by
    have hprop := PROPERTIES_OF_IVS_AZIM_CYCLE2 hfan' hwE'
    exact (BIJ_AZIM_CYCLE_EE hfan' u).1 hprop.1 hξE' (hprop.2.trans hξcycle.symm)
  rw [hivs]
  exact hξFF

/-- **逆面封闭**：`(z.2,z.1) ∈ FF` ⇒ 局部化面轨道的每一步都保持同一逆关系。 -/
private theorem p22dG_rev_face_iter {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} {FF : Set (V3 × V3)} (hFF : FF = H1.face x)
    (hx : x ∈ dartsOfHyp_p3 E V) (hcard : 1 < FF.ncard) (hsimp : H1.Simple)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    {z : V3 × V3} (hzrev : (z.2, z.1) ∈ FF) :
    ∀ n : ℕ, (((H2.faceMap ^ n) z).2, ((H2.faceMap ^ n) z).1) ∈ FF := by
  intro n
  induction n with
  | zero => simpa using hzrev
  | succ k ih =>
    have hdval : (H2.faceMap : V3 × V3 → V3 × V3) ((H2.faceMap ^ k) z) =
        ffOfHyp_p3 0 (vPrime_p3 V FF) (ePrime_p3 E FF) ((H2.faceMap ^ k) z) := by
      rw [h2.2.2.2]
    rw [pow_succ', Equiv.Perm.mul_apply, hdval]
    by_cases hd : ((H2.faceMap ^ k) z) ∈
        dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
    · rw [show ffOfHyp_p3 0 (vPrime_p3 V FF) (ePrime_p3 E FF) ((H2.faceMap ^ k) z) =
        if ((H2.faceMap ^ k) z) ∈
            dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) then
          (((H2.faceMap ^ k) z).2, ivsAzimCycle_p3
            (EE_p3 ((H2.faceMap ^ k) z).2 (ePrime_p3 E FF)) 0
            ((H2.faceMap ^ k) z).2 ((H2.faceMap ^ k) z).1)
        else ((H2.faceMap ^ k) z) from rfl, if_pos hd]
      exact p22dG_rev_step hfan h1 hFF hx hcard hsimp ih
    · rw [show ffOfHyp_p3 0 (vPrime_p3 V FF) (ePrime_p3 E FF) ((H2.faceMap ^ k) z) =
        if ((H2.faceMap ^ k) z) ∈
            dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) then
          (((H2.faceMap ^ k) z).2, ivsAzimCycle_p3
            (EE_p3 ((H2.faceMap ^ k) z).2 (ePrime_p3 E FF)) 0
            ((H2.faceMap ^ k) z).2 ((H2.faceMap ^ k) z).1)
        else ((H2.faceMap ^ k) z) from rfl, if_neg hd]
      exact ih

/-- **`localization_simple_hypermap` 主体**（HOL `local/RNSYJXM-compiled.hl:182-258`）：
局部化超映射保持 `Simple`。 -/
theorem p22d_locSimple_hypermap {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) {FF : Set (V3 × V3)}
    (hFF : FF = H1.face x) {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hcard : 2 ≤ FF.ncard) (hsimp : H1.Simple) : H2.Simple := by
  have hgt1 : 1 < FF.ncard := by omega
  have hffx : FF = H2.face x := (LVDUCXU hfan h1 hx hFF h2).1
  have hdarts' : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF) =
      FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} :=
    DARTS_E_PRIME_GT1_SWITCH hfan h1 hFF hgt1
  intro z hz
  have hzS : z ∈ (↑H2.darts : Set (V3 × V3)) := hz
  rw [h2.1, hdarts'] at hzS
  ext y
  constructor
  · intro hy
    rw [Set.mem_inter_iff] at hy
    obtain ⟨hyn, hyf⟩ := hy
    have hy1 : y.1 = z.1 := by
      rw [p22dG_node_iter (H := H2)
        (f := nnOfHyp_p3 0 (vPrime_p3 V FF) (ePrime_p3 E FF)) h2.2.2.1 z y] at hyn
      obtain ⟨n, hn⟩ := hyn
      rw [← hn]
      exact p22dG_nn_fst_iter 0 (vPrime_p3 V FF) (ePrime_p3 E FF) n z
    rcases (Set.mem_union _ _ _).mp hzS with hzFF | hzT
    · -- `z ∈ FF`：局部化面 = `FF`，起点唯一
      have hzfx : z ∈ H2.face x := by rw [← hffx]; exact hzFF
      have hfacez : H2.face z = FF := by
        rw [hffx]
        exact (H2.face_eq_of_mem hzfx).symm
      have hyFF : y ∈ FF := by rw [← hfacez]; exact hyf
      exact Set.mem_singleton_iff.mpr
        (p22dG_face_start_unique hfan h1 hFF hx hgt1 hsimp hzFF hyFF hy1)
    · -- `z ∉ FF`（故 `(z.2,z.1) ∈ FF`）：逆面封闭 + 终点唯一
      rw [Hypermap.face] at hyf
      obtain ⟨n, hn⟩ := hyf
      have hyrev : (y.2, y.1) ∈ FF := by
        rw [← hn]
        exact p22dG_rev_face_iter hfan h1 hFF hx hgt1 hsimp h2 hzT n
      have hyz : y = z := by
        have hp := p22dG_face_end_unique hfan h1 hFF hx hgt1 hsimp hzT hyrev hy1
        exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
      exact Set.mem_singleton_iff.mpr hyz
  · intro hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]
    exact ⟨H2.mem_node_self z, H2.mem_face_self z⟩

end Slice_LocalAuto7W22dG

section Slice_LocalAuto7W22dI
open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## §0 Local Helpers: `AZIM_BASE_SHIFT_LE` and `WEDGE_GE_SPLIT` -/

/-- HOL `AZIM_BASE_SHIFT_LE`（leaf_cell.hl:3529-3547；PA18:7649 std3）：
两次 `sum4_azim_fan` + 线性算术。 -/
private theorem azimBaseShiftLe (x y b1 b2 w1 w2 : V3)
    (h1 : ¬Collinear3 x y b1) (h2 : ¬Collinear3 x y b2)
    (h3 : ¬Collinear3 x y w1) (h4 : ¬Collinear3 x y w2)
    (h5 : azim x y b1 b2 ≤ azim x y b1 w1)
    (h6 : azim x y b1 b2 ≤ azim x y b1 w2) :
    azim x y b1 w2 - azim x y b1 w1 = azim x y b2 w2 - azim x y b2 w1 := by
  have hyx : y ≠ x := fun he => h1 (collinear3_of_eq he)
  have e1 := sum4_azim_fan hyx h1 h2 h4 h6
  have e2 := sum4_azim_fan hyx h1 h2 h3 h5
  linarith

/-- HOL `WEDGE_GE_SPLIT`（leaf_cell.hl:3548-3611；PA18:7661 std3）：
插入内射线把闭楔形拆成两个闭楔形之并。 -/
private theorem wedgeGeSplit (u0 u1 u2 u3 w : V3)
    (h2 : ¬Collinear3 u0 u1 u2) (h3 : ¬Collinear3 u0 u1 u3)
    (hw : w ∈ Kepler.Geom.wedge u0 u1 u2 u3) :
    ¬Collinear3 u0 u1 w ∧
      wedgeGe u0 u1 u2 u3 = wedgeGe u0 u1 u2 w ∪ wedgeGe u0 u1 w u3 := by
  rw [Kepler.Geom.wedge, Set.mem_setOf_eq] at hw
  refine ⟨hw.1, ?_⟩
  refine Set.ext (fun x => ?_)
  by_cases hcol : Collinear3 u0 u1 x
  · have hx0 : azim u0 u1 u2 x = 0 := by
      rw [azim, if_pos (Or.inr hcol)]
    constructor
    · intro hx
      refine Set.mem_union_left _ ?_
      rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
      refine ⟨azim_nonneg u0 u1 u2 x, ?_⟩
      rw [hx0]
      exact le_of_lt hw.2.1
    · intro hx
      rw [Set.mem_union] at hx
      rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
      rcases hx with hx | hx
      · rw [hx0]
        exact ⟨le_refl 0, azim_nonneg u0 u1 u2 u3⟩
      · rw [hx0]
        exact ⟨le_refl 0, azim_nonneg u0 u1 u2 u3⟩
  · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle | hgt
    · constructor
      · intro hx
        refine Set.mem_union_left _ ?_
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        exact ⟨azim_nonneg u0 u1 u2 x, hle⟩
      · intro hx
        rw [Set.mem_union] at hx
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        rcases hx with hx | hx
        · exact ⟨hx.1, le_trans hx.2 (le_of_lt hw.right.right)⟩
        · exact ⟨azim_nonneg u0 u1 u2 x, le_trans hle (le_of_lt hw.right.right)⟩
    · have hshift := azimBaseShiftLe u0 u1 u2 w x u3 h2 hw.1 hcol h3
        (le_of_lt hgt) (le_of_lt hw.2.2)
      constructor
      · intro hx
        refine Set.mem_union_right _ ?_
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        refine ⟨azim_nonneg u0 u1 w x, ?_⟩
        linarith
      · intro hx
        rw [Set.mem_union] at hx
        rw [wedgeGe, Set.mem_setOf_eq] at hx ⊢
        rcases hx with hx | hx
        · exact ⟨hx.1, le_trans hx.2 (le_of_lt hw.right.right)⟩
        · rcases le_or_gt (azim u0 u1 u2 x) (azim u0 u1 u2 w) with hle'' | hgt''
          · exact ⟨azim_nonneg u0 u1 u2 x, le_trans hle'' (le_of_lt hw.2.2)⟩
          · have hshift' := azimBaseShiftLe u0 u1 u2 w x u3 h2 hw.1 hcol h3
              (le_of_lt hgt'') (le_of_lt hw.2.2)
            rw [wedgeGe, Set.mem_setOf_eq] at hx
            refine ⟨azim_nonneg u0 u1 u2 x, ?_⟩
            linarith

/-! ## §1 Three-Way Wedge Case Split -/

/-- `azim < π` 支（HOL `CLOSED_WEDGE_LT_PI`）：`wedgeGe = affGe 2+2`，`affGe 2+2` 闭。 -/
private theorem closedWedgeLtPi {u0 u1 u2 u3 : V3}
    (h2 : ¬Collinear3 u0 u1 u2) (h3 : ¬Collinear3 u0 u1 u3)
    (hlt : azim u0 u1 u2 u3 < Real.pi) :
    IsClosed (wedgeGe u0 u1 u2 u3) := by
  have h01 : u0 ≠ u1 := fun he => h2 (collinear3_of_eq he.symm)
  have h02 : u2 ≠ u0 := fun he => h2 (collinear3_pair_left he)
  have h03 : u3 ≠ u0 := fun he => h3 (collinear3_pair_left he)
  have h12 : u2 ≠ u1 := fun he => h2 (collinear3_pair_right he)
  have h13 : u3 ≠ u1 := fun he => h3 (collinear3_pair_right he)
  rw [show wedgeGe u0 u1 u2 u3 = Kepler.Text.wedgeGe_p2 u0 u1 u2 u3 from rfl,
    WEDGE_GE_EQ_AFF_GE hlt h2 h3]
  -- HOL `CLOSED_AFF_GE` 无互异前件：`u2 = u3` 时 `{u2,u3}` 塌缩为单点，走 2+1 形。
  by_cases h23 : u2 = u3
  · have hset : affGe ({u0, u1} : Set V3) ({u2, u3} : Set V3)
        = affGe ({u0, u1} : Set V3) ({u2} : Set V3) := by
      rw [← h23]
      simp
    rw [hset]
    exact closed_aff_ge_2_1 h2
  · exact Kepler.Text.TameLp.yk10_isClosed_affGe22 h01 h02 h03 h12 h13 h23

/-- `azim = π` 支（HOL `CLOSED_WEDGE_EQ_PI`）：闭楔形 = 闭半空间。 -/
private theorem closedWedgeEqPi {u0 u1 u2 u3 : V3}
    (h : azim u0 u1 u2 u3 = Real.pi) :
    IsClosed (wedgeGe u0 u1 u2 u3) := by
  rw [show wedgeGe u0 u1 u2 u3 = Kepler.Text.wedgeGe_p2 u0 u1 u2 u3 from rfl,
    AZIM_PI_WEDGE_GE_CROSS_DOT h]
  -- 法向点积对 `x` 连续（TopologyFan `isClosed_dot_ge_zero` 同款显式链）。
  have hcont : Continuous fun x : V3 =>
      (WithLp.toLp 2 (crossProduct ((u1 - u0 : V3) : Fin 3 → ℝ)
        ((u2 - u0 : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (x - u0) := by
    have hc : Continuous fun x : V3 => inner ℝ
        (WithLp.toLp 2 (crossProduct ((u1 - u0 : V3) : Fin 3 → ℝ)
          ((u2 - u0 : V3) : Fin 3 → ℝ)) : V3) (x - u0) :=
      continuous_const.inner (continuous_id.sub continuous_const)
    simpa only [inner_eq_dot, WithLp.ofLp_sub] using hc
  exact isClosed_Ici.preimage hcont

/-- `azim > π` 支的内射线（HOL `AZIM_SPLIT_POINT`，leaf_cell.hl:3612-3658）：
取 `w = 2•u0 − u2`（`u0` 是中点 ⇒ `azim u0 u1 u2 w = π`）。 -/
private theorem azimSplitPoint (u0 u1 u2 u3 : V3)
    (h2 : ¬Collinear3 u0 u1 u2) (h3 : ¬Collinear3 u0 u1 u3)
    (hgt : Real.pi < azim u0 u1 u2 u3) :
    ∃ w : V3, w ∈ Kepler.Geom.wedge u0 u1 u2 u3 ∧
      azim u0 u1 u2 w = Real.pi ∧ azim u0 u1 w u3 < Real.pi := by
  -- 中点：u0 ∈ conv0_p2 {u2, w}（w = 2•u0 − u2）
  have hmid0 : (1 / (1 + 1 : ℝ)) •
      ((1 : ℝ) • u2 + (1 : ℝ) • ((2 : ℝ) • u0 - u2))
      ∈ conv0_p2 ({u2, (2 : ℝ) • u0 - u2} : Set V3) :=
    IN_CONV0 (x := u2) (y := (2 : ℝ) • u0 - u2) (a := 1) (b := 1)
      (by norm_num) (by norm_num)
  have hmidEq : (1 / (1 + 1 : ℝ)) •
      ((1 : ℝ) • u2 + (1 : ℝ) • ((2 : ℝ) • u0 - u2)) = u0 := by
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 from by norm_num, one_smul, one_smul]
    module
  rw [hmidEq] at hmid0
  -- hcol：{u0,u2,u1} 非共线（h2 重排）
  have hcol : ¬ Collinear ℝ ({u0, u2, u1} : Set V3) := by
    intro hc
    have hset : ({u0, u2, u1} : Set V3) = ({u0, u1, u2} : Set V3) := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hc' : Collinear ℝ ({u0, u1, u2} : Set V3) := hset ▸ hc
    exact h2 hc'
  have hazim : azim u0 u1 u2 ((2 : ℝ) • u0 - u2) = Real.pi :=
    IN_CONV0_IMP_AZIM_PI (x := u0) (a := u2) (b := (2 : ℝ) • u0 - u2) (e := u1)
      hcol hmid0
  -- w 不在轴上（否则 azim = 0 ≠ π）
  have hwcol : ¬ Collinear3 u0 u1 ((2 : ℝ) • u0 - u2) := by
    intro hc
    have h0 : azim u0 u1 u2 ((2 : ℝ) • u0 - u2) = 0 := by
      unfold azim
      rw [if_pos (Or.inr hc)]
    rw [hazim] at h0
    exact Real.pi_ne_zero h0
  refine ⟨(2 : ℝ) • u0 - u2, ⟨hwcol, ?_, ?_⟩, hazim, ?_⟩
  · rw [hazim]
    exact Real.pi_pos
  · rw [hazim]
    exact hgt
  · -- sum4_azim_fan：azim u0 u1 w u3 = azim u0 u1 u2 u3 − π < π（AZIM_RANGE）
    have hyx : u1 ≠ u0 := fun he => h2 (by rw [he]; exact collinear3_of_eq rfl)
    have hle : azim u0 u1 u2 ((2 : ℝ) • u0 - u2) ≤ azim u0 u1 u2 u3 := by
      rw [hazim]
      exact le_of_lt hgt
    have hsum := sum4_azim_fan hyx h2 hwcol h3 hle
    rw [hazim] at hsum
    have hr := (AZIM_RANGE u0 u1 u2 u3).2
    linarith

/-! ## §2 HOL `CLOSED_WEDGE` -/

/-- **HOL `CLOSED_WEDGE`**（leaf_cell.hl:3686-3709；PA18:7871 陈述逐字）：
闭楔形在两条非共线前提下闭。 -/
theorem p22d_closedWedge (u0 u1 u2 u3 : V3) (h2 : ¬Collinear3 u0 u1 u2)
    (h3 : ¬Collinear3 u0 u1 u3) : IsClosed (wedgeGe u0 u1 u2 u3) := by
  rcases lt_trichotomy (azim u0 u1 u2 u3) Real.pi with hlt | heq | hgt
  · exact closedWedgeLtPi h2 h3 hlt
  · exact closedWedgeEqPi heq
  · obtain ⟨w, hwmem, hazim, hlt2⟩ := azimSplitPoint u0 u1 u2 u3 h2 h3 hgt
    obtain ⟨hwcol, hsplit⟩ := wedgeGeSplit u0 u1 u2 u3 w h2 h3 hwmem
    rw [hsplit]
    exact (closedWedgeEqPi hazim).union (closedWedgeLtPi hwcol h3 hlt2)

end Slice_LocalAuto7W22dI

section Slice_LocalAuto7W22dwedge
open Kepler.Geom Kepler.Text.Fan Set Classical

/-- **HOL `wedge_in_fan_gt_eq_w_dart_fan`**（RNSYJXM.vhl:74）：
`d ∈ dart1_of_fan` ⇒ `wedge_in_fan_gt d E = w_dart_fan 0 V E (ext_dart (V,E) d)`。 -/
theorem p22d_wedgeInFanGt_eq_wDartFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    wedgeInFanGt_p2 d E
      = wDartFan 0 V E (0, d.1, d.2, extensionSigmaFan 0 V E d.1 d.2) := by
  have hdm : d.2 ∈ setOfEdge d.1 V E :=
    (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.2.1
  have hfin : (setOfEdge d.1 V E).Finite :=
    remark_finite_fan1 d.1 V E hfan.2.2.1.1
  simp only [wedgeInFanGt_p2, wDartFan, gt_iff_lt]
  rw [EE_elim hfan d.1]
  by_cases hgt : 1 < (setOfEdge d.1 V E).ncard
  · simp only [hgt, if_true]
    rw [AZIM_CYCLE_EQ_SIGMA_FAN_ALT hfan hdm]
    rfl
  · have hpos : 0 < (setOfEdge d.1 V E).ncard :=
      (Set.ncard_pos (hs := hfin)).mpr ⟨d.2, hdm⟩
    have hcard1 : (setOfEdge d.1 V E).ncard = 1 := by omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard1
    have hxu : x = d.2 := by
      have h2 : d.2 ∈ setOfEdge d.1 V E := hdm
      rw [hx] at h2
      exact (Set.mem_singleton_iff.mp h2).symm
    have hsoe : setOfEdge d.1 V E = {d.2} := by rw [hx, hxu]
    simp only [hsoe, if_true]
    ext y
    simp [Set.mem_sdiff]

end Slice_LocalAuto7W22dwedge

section Slice_LocalAuto7W22dJ
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-! ## 1. Local Inlining of `WEDGE_SUBSET_WEDGE_GE` -/

/-- HOL `Leaf_cell.WEDGE_SUBSET_WEDGE_GE`（PackingAuto18:8172 的证明体，逐字）。 -/
private theorem p22dJ_wedgeSubsetWedgeGe (u0 u1 u2 u3 : V3) :
    Kepler.Geom.wedge u0 u1 u2 u3 ⊆ wedgeGe u0 u1 u2 u3 := by
  intro y hy
  exact ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩

/-! ## 2. Steps 4–6: `v_prime ⊆ wedge_in_fan_ge` on Slice Fans -/

/-- **HOL `f_surr_localization_convex_local` 的 wedge 半**（`RNSYJXM.vhl:303-336`）：
`z ∈ v_prime` 取面内出边 `(z,w)`；`z ∈ closure(affGt {0} {z,w})`（`POINT_IN_CLOSURE_AFF_GT_1_2`）
⇒ `affGt ⊆ closure(dartsetLeadsIntoFan FF)`（锚 3）⇒ `⊆ wDartFan (σ_E)`（锚 2）⇒
`wDartFan = 开 wedge`（邻数 > 1）⇒ `closure ⊆ wedgeGe`（本地内联件 + `hclosed`）⇒ 换 `σ_{ePrime}`。 -/
theorem p22dJ_vPrime_subset_wedgeInFanGe {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x0 : V3 × V3} (hx : x0 ∈ dartsOfHyp_p3 E V)
    (hFF : FF = H1.face x0) (hfs : FullySurrounded V E)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3))
    (hazimDart : ∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y)
    {x : V3 × V3} (hxF : x ∈ FF) :
    vPrime_p3 V FF ⊆ wedgeInFanGe x (ePrime_p3 E FF) := by
  have hxH1 : x0 ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := by
    rw [hFF]; exact p22c2_face_subset_darts H1 hxH1
  have hxFF : x0 ∈ FF := by rw [hFF]; exact H1.mem_face_self x0
  -- 面 ⊆ dart1OfFan（FullySurrounded 排自环）
  have hFFdart1 : ∀ d ∈ FF, d ∈ dart1OfFan V E :=
    fun d hd => p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hd)
  have hx1 : x ∈ dart1OfFan V E := hFFdart1 x hxF
  have hxE : ({x.1, x.2} : Set V3) ∈ E := hx1
  have hxE2 : ({x.1, x.2} : Set V3) ∈ ePrime_p3 E FF := ⟨x.1, x.2, rfl, hxE, hxF⟩
  have hncard1 : 1 < (setOfEdge x.1 V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs x.1 (FAN_in_setOfEdge 0 V E x.1 x.2 hfan hxE).1
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x0, hxH1, hFF⟩
  have hfan80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hconf : conformingFan 0 V E hfan :=
    p22a_fully_surrounded_imp_conforming hfan hfs hfan80
  -- `FF ∈ faceSet`（两实例标签：hypermapOfFan / hypermapOfFanTl）
  have hfaceOrb : H1.face x0 = orbitF_p3 (ffOfHyp_p3 0 V E) x0 := by
    show orbitMap H1.faceMap x0 = orbitF_p3 (ffOfHyp_p3 0 V E) x0
    unfold orbitMap orbitF_p3
    ext z
    simp only [Equiv.Perm.coe_pow, h1.2.2.2]
  have hFFface : FF = @Hypermap.face (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) x0 := by
    show FF = orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) x0
    rw [hFF, hfaceOrb, orbitMap_LA1faceMap_eq_orbitF hfan x0]
  have hx1' : x0 ∈ (@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) := by
    rw [← Finset.mem_coe, dartsLA1 0 V E hfan]
    exact hFFdart1 x0 hxFF
  have hFFmem : FF ∈ (@Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) := by
    rw [hFFface]
    exact (@Hypermap.mem_darts_iff_face_mem (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) x0).mp hx1'
  have hFFmemTl : FF ∈ (hypermapOfFanTl V E hfan).faceSet := hFFmem
  have hnc2 : ¬ Collinear3 (0 : V3) x.1 x.2 := (p22d_dart1NotCollinear2 hfan hx1).1
  have hncσ : ¬ Collinear3 (0 : V3) x.1 (sigmaFan 0 V E x.1 x.2) :=
    (p22d_dart1NotCollinear2 hfan hx1).2
  have hwd : wDartFan 0 V E (0, x.1, x.2, sigmaFan 0 V E x.1 x.2) = Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) := by
    simp only [wDartFan, if_pos hncard1]
  have hcl : closure (Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2)) ⊆
      wedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) :=
    closure_minimal (p22dJ_wedgeSubsetWedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2))
      (hclosed 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) hnc2 hncσ)
  -- σ 换名：`azimInFan x E = azimInFan x (ePrime)` 的两侧展开形态
  have hbrE : 1 < (ee x.1 E).ncard := by
    rw [show ee x.1 E = EE_p2 x.1 E from rfl, EE_elim hfan x.1]; exact hncard1
  have hazimIn : azimInFan x E = azimInFan x (ePrime_p3 E FF) := by
    have h3 : azimInFan_p3 x E = azimInFan_p3 x (ePrime_p3 E FF) := by
      rw [← p22c_azimDart_eq_azimInFan hfan hxE, ← p22c_azimDart_eq_azimInFan hfan' hxE2]
      exact hazimDart x hxF
    rwa [azimInFan_eq_azimInFan_p3 hfan hx1, azimInFan_eq_azimInFan_p3 hfan' hxE2]
  have hσazim (hbr : 1 < (ee x.1 (ePrime_p3 E FF)).ncard) :
      azim 0 x.1 x.2 (sigmaFan 0 Set.univ (ePrime_p3 E FF) x.1 x.2)
        = azim 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) := by
    have h := hazimIn
    unfold azimInFan at h
    rw [if_pos hbrE, if_pos hbr] at h
    rw [← h, sigmaFan_univ_eq hfan.1]
  intro z hz
  obtain ⟨hzV, w, hzw⟩ := hz
  have hzwE : ({z, w} : Set V3) ∈ E := hFFdart1 (z, w) hzw
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V E z w hfan hzwE).2.1
  have hz0 : (0 : V3) ≠ z := fun he => hfan.2.2.2.1 (he ▸ hzV)
  have hw0 : (0 : V3) ≠ w := fun he => hfan.2.2.2.1 (he ▸ hwV)
  have hne : z ≠ w := edge_ne_of_fan hfan hzwE
  have hpc : z ∈ closure (affGt ({0} : Set V3) ({z, w} : Set V3)) := POINT_IN_CLOSURE_AFF_GT_1_2 0 z w hz0 hw0 hne
  have hA3 : affGt ({0} : Set V3) ({z, w} : Set V3) ⊆
      closure (dartsetLeadsIntoFan 0 V E FF) :=
    AFF_GT_SUBSET_CLOSURE_DARTSET_LEADS_INTO_FAN_tl V E FF (z, w) hfan hconf.1 hfan80
      hFFmemTl hzw
  have hA2 : dartsetLeadsIntoFan 0 V E FF ⊆
      wDartFan 0 V E (0, x.1, x.2, sigmaFan 0 V E x.1 x.2) :=
    DARTSET_LEADS_INTO_SUBSET_WDART_FAN hfan hFFmem hxF hconf
  have hzwedge : z ∈ wedgeGe 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2) := by
    have hwedgeSub : affGt ({0} : Set V3) ({z, w} : Set V3) ⊆
        closure (Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2)) :=
      fun u hu => closure_mono (fun y hy => by rw [← hwd]; exact hA2 hy) (hA3 hu)
    have h1 : z ∈ closure (closure (Kepler.Geom.wedge 0 x.1 x.2 (sigmaFan 0 V E x.1 x.2))) :=
      closure_mono hwedgeSub hpc
    exact hcl (by rwa [closure_closure] at h1)
  unfold wedgeInFanGe
  by_cases hbr : 1 < (ee x.1 (ePrime_p3 E FF)).ncard
  · rw [if_pos hbr]
    exact ⟨hzwedge.1, by rw [hσazim hbr]; exact hzwedge.2⟩
  · rw [if_neg hbr]
    exact Set.mem_univ z

/-! ## 3. Assembly: `ConvexLocalFan` -/

/-- **HOL `f_surr_localization_convex_local`**（`RNSYJXM.vhl:279-337`）：
切片扇 `(v_prime V f, e_prime E f, f)` 凸（LA1 `ConvexLocalFan` 形）。
合取 1 = noHcard 第一合取；2a = `hfs` + noHcard 第 3 合取；2b = 件 2。 -/
theorem p22dJ_convexLocalFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3)) :
    ConvexLocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF := by
  have hno : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF) := p22c2_noSlot_slice hfan h1 hx hFF hfs
  obtain ⟨hnc1, -, hazimDartEq, -, -⟩ :=
    p22c2_f_surr_localization_cond_noHcard hfan h1 hx hFF h2 hfs hsimple hno
  refine ⟨hnc1, ?_⟩
  intro y hy
  refine ⟨?_, ?_⟩
  · -- 合取 2a：`azimInFan y (ePrime) ≤ π`
    have hxH1 : x ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
    have hFFH1 : FF ⊆ (↑H1.darts : Set (V3 × V3)) := by
      rw [hFF]; exact p22c2_face_subset_darts H1 hxH1
    have hyE : ({y.1, y.2} : Set V3) ∈ E :=
      p22c2_dartsOfHyp_subset hfs (h1.1 ▸ hFFH1 hy)
    have hyE2 : ({y.1, y.2} : Set V3) ∈ ePrime_p3 E FF := ⟨y.1, y.2, rfl, hyE, hy⟩
    have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
      IMP_FAN_V_PRIME_E_PRIME hfan
        ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, x, hxH1, hFF⟩
    calc azimInFan y (ePrime_p3 E FF)
        = azimInFan_p3 y (ePrime_p3 E FF) := azimInFan_eq_azimInFan_p3 hfan' hyE2
      _ = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y :=
          (p22c_azimDart_eq_azimInFan hfan' hyE2).symm
      _ = azimDart V E y := (hazimDartEq y hy).symm
      _ ≤ Real.pi := le_of_lt (hfs y (Or.inr hyE))
  · -- 合取 2b：`vPrime ⊆ wedgeInFanGe y (ePrime)`
    exact p22dJ_vPrime_subset_wedgeInFanGe hfan h1 hx hFF hfs hclosed hazimDartEq hy

/-- `p22dJ_convexLocalFan` 的 p2 词面别名（`vPrime_p2`/`ePrime_p2` 与 `_p3` 定义体逐字同）。 -/
theorem p22dJ_convexLocalFan_p2 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p2 V FF) (ePrime_p2 E FF) H2)
    (hfs : FullySurrounded V E) (hsimple : H2.Simple)
    (hclosed : ∀ u0 u1 u2 u3 : V3, ¬ Collinear3 u0 u1 u2 → ¬ Collinear3 u0 u1 u3 →
      IsClosed (wedgeGe u0 u1 u2 u3)) :
    ConvexLocalFan (vPrime_p2 V FF) (ePrime_p2 E FF) FF :=
  p22dJ_convexLocalFan (V := V) (E := E) hfan h1 hx hFF h2 hfs hsimple hclosed

end Slice_LocalAuto7W22dJ

section Slice_LocalAuto7W22dK
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-- **原扇超映射的 `Simple`**：`FullySurrounded` + `FAN` 给 conforming（`p22a`+`p22b`），
`SRPRNPL` 给 `hypermapOfFan` 的 `Simple`，再经四条 `@`-显式映射 + darts 等式
（`Simple_congr_inst`）传到同 `(V,E)` 的 `H1`。 -/
theorem p22dK_H1_simple {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {H1 : Hypermap (V3 × V3)}
    (h1 : IsHypOn_p10 0 V E H1) : H1.Simple := by
  have hconf : conformingFan 0 V E hfan :=
    p22a_fully_surrounded_imp_conforming hfan hfs
      (p22b_fully_surrounded_imp_fan80 hfan hfs)
  have hs : @Hypermap.Simple (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) := SRPRNPL hfan hconf
  have hno0 : dartsOfHyp_p3 E V = dart1OfFan V E :=
    hno_of_no_isolated (fun v hv => p22a_fs_has_edge hfs v hv)
  have hdartsSet :
      ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
        (hypermapOfFan 0 V E hfan)) : Set (V3 × V3)) =
      (↑H1.darts : Set (V3 × V3)) := by
    rw [dartsLA1 0 V E hfan, ← hno0, ← h1.1]
  have hd : @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) = H1.darts :=
    Finset.coe_injective hdartsSet
  have hnFun : (⇑(@Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan))) = ⇑H1.nodeMap := by
    rw [← nnOfHyp_p3_eq_nodeMapLA1_fun hfan]
    exact h1.2.2.1.symm
  have hn : @Hypermap.nodeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) = H1.nodeMap :=
    Equiv.ext fun d => congrFun hnFun d
  have hfFun : (⇑(@Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan))) = ⇑H1.faceMap := by
    rw [← ffOfHyp_p3_eq_faceMapLA1_fun hfan]
    exact h1.2.2.2.symm
  have hf : @Hypermap.faceMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) = H1.faceMap :=
    Equiv.ext fun d => congrFun hfFun d
  have heFun : (⇑(@Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan))) = ⇑H1.edgeMap := by
    rw [← eeOfHyp_p3_eq_edgeMapLA1_fun hfan]
    exact h1.2.1.symm
  have he : @Hypermap.edgeMap (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) = H1.edgeMap :=
    Equiv.ext fun d => congrFun heFun d
  exact (Simple_congr_inst hd he hn hf).mp hs

/-- **`f_surr_localization` 全消槽形**：只剩 `hfs`（HOL 该节前提）。 -/
theorem p22c2_f_surr_localization_cond_full {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {H1 : Hypermap (V3 × V3)} (h1 : IsHypOn_p10 0 V E H1)
    {FF : Set (V3 × V3)} {x : V3 × V3} (hx : x ∈ dartsOfHyp_p3 E V) (hFF : FF = H1.face x)
    {H2 : Hypermap (V3 × V3)}
    (h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF) H2)
    (hfs : FullySurrounded V E) :
    LocalFan (vPrime_p3 V FF) (ePrime_p3 E FF) FF ∧
    FF = H2.face x ∧
    (∀ y ∈ FF, azimDart V E y = azimDart (vPrime_p3 V FF) (ePrime_p3 E FF) y) ∧
    (∀ y ∈ FF, wedgeInFanGt_p2 y E = wedgeInFanGt_p2 y (ePrime_p3 E FF)) ∧
    (∀ y ∈ FF, wedgeInFanGe_p2 y E = wedgeInFanGe_p2 y (ePrime_p3 E FF)) := by
  have hcard : 2 < FF.ncard := p22c3_hcard_bridge hfan h1 hx hFF hfs
  have hsimple : H2.Simple :=
    p22d_locSimple_hypermap hfan h1 hx hFF h2 (le_of_lt hcard)
      (p22dK_H1_simple hfan hfs h1)
  exact p22c2_f_surr_localization_cond hfan h1 hx hFF h2 hfs hcard hsimple
    (p22c2_noSlot_slice hfan h1 hx hFF hfs)

end Slice_LocalAuto7W22dK

section Slice_LocalAuto7W22dM
open Kepler.Geom Kepler.Text.Fan Set Classical
open Kepler.Text.TameLp

/-- `hypermapOfFan` satisfies `IsHypOn_p10` when `dartsOfHyp_p3 E V = dart1OfFan V E`. -/
theorem p22dK_isHypOn_dart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hno : dartsOfHyp_p3 E V = dart1OfFan V E) :
    IsHypOn_p10 0 V E (hypermap_toDart (hypermapOfFan 0 V E hfan)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ((hypermap_toDart (hypermapOfFan 0 V E hfan)).darts : Set (V3 × V3)) = dartsOfHyp_p3 E V
    rw [toDart_darts]
    exact (dartsLA1 0 V E hfan).trans hno.symm
  · show ((hypermap_toDart (hypermapOfFan 0 V E hfan)).edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E
    exact (eeOfHyp_p3_eq_edgeMap_fun hfan).symm
  · show ((hypermap_toDart (hypermapOfFan 0 V E hfan)).nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E
    exact (nnOfHyp_p3_eq_nodeMap_fun hfan).symm
  · show ((hypermap_toDart (hypermapOfFan 0 V E hfan)).faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E
    exact (ffOfHyp_p3_eq_faceMap_fun hfan).symm

/-- **W21 `hL` 槽**（`LocalAuto7W21.lean:66-70` 逐字）：`FullySurrounded` + `FAN`
直接给每个面切片的 `ConvexLocalFan`（p2 词面）。 -/
theorem p21_hL_of_fullySurrounded {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) :
    ∀ d, d ∈ (hypermapOfFanTl V E hfan).darts →
      ConvexLocalFan (vPrime_p2 V ((hypermapOfFanTl V E hfan).face d))
        (ePrime_p2 E ((hypermapOfFanTl V E hfan).face d))
        ((hypermapOfFanTl V E hfan).face d) := by
  intro d hd
  let FF := (hypermapOfFanTl V E hfan).face d
  let H1 := hypermap_toDart (hypermapOfFan 0 V E hfan)
  have hno0 : dartsOfHyp_p3 E V = dart1OfFan V E :=
    hno_of_no_isolated (fun v hv => p22a_fs_has_edge hfs v hv)
  have h1 : IsHypOn_p10 0 V E H1 := p22dK_isHypOn_dart hfan hno0
  -- `d` 从 Tl 的 darts 进入 `dartsOfHyp_p3`
  have hd1 : d ∈ @Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan) := by
    rw [← dartsTl_eq]
    exact hd
  have hd1set : d ∈ ((@Hypermap.darts (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 V E hfan)) : Set (V3 × V3)) := Finset.mem_coe.mpr hd1
  have hx : d ∈ dartsOfHyp_p3 E V := by
    rw [hno0]
    rw [dartsLA1 0 V E hfan] at hd1set
    exact hd1set
  -- `hypermapOfFanTl` and `H1` are definitionally equal to `hypermapOfFan`.
  have hFF : FF = H1.face d := rfl
  have hxH1 : d ∈ (↑H1.darts : Set (V3 × V3)) := h1.1.symm ▸ hx
  -- 切片扇与切片 `IsHypOn`（`hno` 由 `p22c2_noSlot_slice` 供给）
  have hfan' : FAN 0 (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    IMP_FAN_V_PRIME_E_PRIME hfan
      ⟨H1, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, d, hxH1, hFF⟩
  have hno2 : dartsOfHyp_p3 (ePrime_p3 E FF) (vPrime_p3 V FF)
      = dart1OfFan (vPrime_p3 V FF) (ePrime_p3 E FF) :=
    p22c2_noSlot_slice hfan h1 hx hFF hfs
  have h2 : IsHypOn_p10 0 (vPrime_p3 V FF) (ePrime_p3 E FF)
      (hypermap_toDart (hypermapOfFan 0 (vPrime_p3 V FF) (ePrime_p3 E FF) hfan')) :=
    p22dK_isHypOn_dart hfan' hno2
  have hcard : 2 < FF.ncard := p22c3_hcard_bridge hfan h1 hx hFF hfs
  have hsimple :
      (hypermap_toDart (hypermapOfFan 0 (vPrime_p3 V FF) (ePrime_p3 E FF) hfan')).Simple :=
    p22d_locSimple_hypermap hfan h1 hx hFF h2 (le_of_lt hcard)
      (p22dK_H1_simple hfan hfs h1)
  exact p22dJ_convexLocalFan_p2 hfan h1 hx hFF h2 hfs hsimple p22d_closedWedge

end Slice_LocalAuto7W22dM

end Kepler.Text
