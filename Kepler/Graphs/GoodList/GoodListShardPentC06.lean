/-
  Kepler/Graphs/GoodList/GoodListShardPentC06 — Zero-Mathlib `GoodList` kernel shard for `PentChunks.chunk06` (50-graph micro-batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk06

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_00 : (PentChunks.chunk06.take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_01 : ((PentChunks.chunk06.drop 50).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_02 : ((PentChunks.chunk06.drop 100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_03 : ((PentChunks.chunk06.drop 150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_04 : ((PentChunks.chunk06.drop 200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_05 : ((PentChunks.chunk06.drop 250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_06 : ((PentChunks.chunk06.drop 300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_07 : ((PentChunks.chunk06.drop 350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_08 : ((PentChunks.chunk06.drop 400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_09 : ((PentChunks.chunk06.drop 450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_10 : ((PentChunks.chunk06.drop 500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_11 : ((PentChunks.chunk06.drop 550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_12 : ((PentChunks.chunk06.drop 600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_13 : ((PentChunks.chunk06.drop 650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_14 : ((PentChunks.chunk06.drop 700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_15 : ((PentChunks.chunk06.drop 750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_16 : ((PentChunks.chunk06.drop 800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_17 : ((PentChunks.chunk06.drop 850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_18 : ((PentChunks.chunk06.drop 900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_19 : ((PentChunks.chunk06.drop 950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC06Fast_20 : (PentChunks.chunk06.drop 1000).all goodListFastB = true := by
  decide +kernel

theorem goodListPentC06Fast : PentChunks.chunk06.all goodListFastB = true :=
  all_of_take_drop_fn goodListPentC06Fast_00 (all_drop_of_split goodListPentC06Fast_01 (all_drop_of_split goodListPentC06Fast_02 (all_drop_of_split goodListPentC06Fast_03 (all_drop_of_split goodListPentC06Fast_04 (all_drop_of_split goodListPentC06Fast_05 (all_drop_of_split goodListPentC06Fast_06 (all_drop_of_split goodListPentC06Fast_07 (all_drop_of_split goodListPentC06Fast_08 (all_drop_of_split goodListPentC06Fast_09 (all_drop_of_split goodListPentC06Fast_10 (all_drop_of_split goodListPentC06Fast_11 (all_drop_of_split goodListPentC06Fast_12 (all_drop_of_split goodListPentC06Fast_13 (all_drop_of_split goodListPentC06Fast_14 (all_drop_of_split goodListPentC06Fast_15 (all_drop_of_split goodListPentC06Fast_16 (all_drop_of_split goodListPentC06Fast_17 (all_drop_of_split goodListPentC06Fast_18 (all_drop_of_split goodListPentC06Fast_19 (goodListPentC06Fast_20))))))))))))))))))))

end Kepler.Assembly
