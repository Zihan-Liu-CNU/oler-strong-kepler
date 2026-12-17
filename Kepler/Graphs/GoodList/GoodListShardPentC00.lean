/-
  Kepler/Graphs/GoodList/GoodListShardPentC00 — Zero-Mathlib `GoodList` kernel shard for `PentChunks.chunk00` (50-graph micro-batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk00

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_00 : (PentChunks.chunk00.take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_01 : ((PentChunks.chunk00.drop 50).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_02 : ((PentChunks.chunk00.drop 100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_03 : ((PentChunks.chunk00.drop 150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_04 : ((PentChunks.chunk00.drop 200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_05 : ((PentChunks.chunk00.drop 250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_06 : ((PentChunks.chunk00.drop 300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_07 : ((PentChunks.chunk00.drop 350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_08 : ((PentChunks.chunk00.drop 400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_09 : ((PentChunks.chunk00.drop 450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_10 : ((PentChunks.chunk00.drop 500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_11 : ((PentChunks.chunk00.drop 550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_12 : ((PentChunks.chunk00.drop 600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_13 : ((PentChunks.chunk00.drop 650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_14 : ((PentChunks.chunk00.drop 700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_15 : ((PentChunks.chunk00.drop 750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_16 : ((PentChunks.chunk00.drop 800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_17 : ((PentChunks.chunk00.drop 850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_18 : ((PentChunks.chunk00.drop 900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_19 : ((PentChunks.chunk00.drop 950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC00Fast_20 : (PentChunks.chunk00.drop 1000).all goodListFastB = true := by
  decide +kernel

theorem goodListPentC00Fast : PentChunks.chunk00.all goodListFastB = true :=
  all_of_take_drop_fn goodListPentC00Fast_00 (all_drop_of_split goodListPentC00Fast_01 (all_drop_of_split goodListPentC00Fast_02 (all_drop_of_split goodListPentC00Fast_03 (all_drop_of_split goodListPentC00Fast_04 (all_drop_of_split goodListPentC00Fast_05 (all_drop_of_split goodListPentC00Fast_06 (all_drop_of_split goodListPentC00Fast_07 (all_drop_of_split goodListPentC00Fast_08 (all_drop_of_split goodListPentC00Fast_09 (all_drop_of_split goodListPentC00Fast_10 (all_drop_of_split goodListPentC00Fast_11 (all_drop_of_split goodListPentC00Fast_12 (all_drop_of_split goodListPentC00Fast_13 (all_drop_of_split goodListPentC00Fast_14 (all_drop_of_split goodListPentC00Fast_15 (all_drop_of_split goodListPentC00Fast_16 (all_drop_of_split goodListPentC00Fast_17 (all_drop_of_split goodListPentC00Fast_18 (all_drop_of_split goodListPentC00Fast_19 (goodListPentC00Fast_20))))))))))))))))))))

end Kepler.Assembly
