/-
  Kepler/Graphs/GoodList/GoodListAll — 全 archive good_list 组合定理（Zero-Mathlib 分片聚合）。

  把 19 个零-Mathlib 分片（`Tri` + `Quad` + `Hex` + 16 个 `PentChunks.Chunk00..15`）
  经 `goodListFastB → goodListB` 桥接成逐类总定理，最终输出
  `goodListArchiveAll : AllGoodList tameArchiveLists`（保留全部对外签名，100% 标准三）。
-/
module

public import Kepler.Graphs.GoodList.GoodListDefs
public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.GoodList.GoodListShardTri
public import Kepler.Graphs.GoodList.GoodListShardQuad
public import Kepler.Graphs.GoodList.GoodListShardPentC00
public import Kepler.Graphs.GoodList.GoodListShardPentC01
public import Kepler.Graphs.GoodList.GoodListShardPentC02
public import Kepler.Graphs.GoodList.GoodListShardPentC03
public import Kepler.Graphs.GoodList.GoodListShardPentC04
public import Kepler.Graphs.GoodList.GoodListShardPentC05
public import Kepler.Graphs.GoodList.GoodListShardPentC06
public import Kepler.Graphs.GoodList.GoodListShardPentC07
public import Kepler.Graphs.GoodList.GoodListShardPentC08
public import Kepler.Graphs.GoodList.GoodListShardPentC09
public import Kepler.Graphs.GoodList.GoodListShardPentC10
public import Kepler.Graphs.GoodList.GoodListShardPentC11
public import Kepler.Graphs.GoodList.GoodListShardPentC12
public import Kepler.Graphs.GoodList.GoodListShardPentC13
public import Kepler.Graphs.GoodList.GoodListShardPentC14
public import Kepler.Graphs.GoodList.GoodListShardPentC15
public import Kepler.Graphs.GoodList.GoodListShardHex

@[expose] public section

open Kepler.Graphs

namespace Kepler.Assembly

private theorem goodListB_of_goodListFastB {L : fgraph ℕ} (h : goodListFastB L = true) :
    goodListB L = true := by
  have hG : GoodList L := good_of_goodListFastB h
  obtain ⟨h1, h2, h3⟩ := hG
  unfold goodListB
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨decide_eq_true h1, decide_eq_true h2⟩, decide_eq_true h3⟩

private theorem all_goodListB_of_all_goodListFastB {l : List (fgraph ℕ)}
    (h : l.all goodListFastB = true) : l.all goodListB = true := by
  rw [List.all_eq_true] at h ⊢
  intro L hL
  exact goodListB_of_goodListFastB (h L hL)

/-- Tri 类闭合：9 图，1 零-Mathlib 分片。 -/
theorem allGoodTri : TriData.all goodListB = true :=
  all_goodListB_of_all_goodListFastB goodListTriFast

/-- Quad 类闭合：1253 图，1 零-Mathlib 分片。 -/
theorem allGoodQuad : QuadData.all goodListB = true :=
  all_goodListB_of_all_goodListFastB goodListQuadFast

private theorem allGoodPentFast : PentData.all goodListFastB = true := by
  unfold PentData
  simp only [List.all_append,
    goodListPentC00Fast,
    goodListPentC01Fast,
    goodListPentC02Fast,
    goodListPentC03Fast,
    goodListPentC04Fast,
    goodListPentC05Fast,
    goodListPentC06Fast,
    goodListPentC07Fast,
    goodListPentC08Fast,
    goodListPentC09Fast,
    goodListPentC10Fast,
    goodListPentC11Fast,
    goodListPentC12Fast,
    goodListPentC13Fast,
    goodListPentC14Fast,
    goodListPentC15Fast, Bool.and_self]

/-- Pent 类闭合：16080 图，16 零-Mathlib `PentChunks` 分片。 -/
theorem allGoodPent : PentData.all goodListB = true :=
  all_goodListB_of_all_goodListFastB allGoodPentFast

/-- Hex 类闭合：2373 图，1 零-Mathlib 分片。 -/
theorem allGoodHex : HexData.all goodListB = true :=
  all_goodListB_of_all_goodListFastB goodListHexFast

/-- HOL `ALL good_list tame_archive_lists`：全 archive 逐图 `good_list`。 -/
theorem goodListArchiveAll : AllGoodList tameArchiveLists := by
  intro L hL
  rw [tameArchiveLists, List.mem_append, List.mem_append, List.mem_append] at hL
  cases hL with
  | inl hL => cases hL with
    | inl hL => cases hL with
      | inl hT => exact good_of_all allGoodTri L hT
      | inr hQ => exact good_of_all allGoodQuad L hQ
    | inr hP => exact good_of_all allGoodPent L hP
  | inr hH => exact good_of_all allGoodHex L hH

end Kepler.Assembly
