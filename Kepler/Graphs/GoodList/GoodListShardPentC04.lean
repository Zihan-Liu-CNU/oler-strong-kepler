/-
  Kepler/Graphs/GoodList/GoodListShardPentC04 — Zero-Mathlib `GoodList` kernel shard for `PentChunks.chunk04` (50-graph micro-batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk04

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_00 : (PentChunks.chunk04.take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_01 : ((PentChunks.chunk04.drop 50).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_02 : ((PentChunks.chunk04.drop 100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_03 : ((PentChunks.chunk04.drop 150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_04 : ((PentChunks.chunk04.drop 200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_05 : ((PentChunks.chunk04.drop 250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_06 : ((PentChunks.chunk04.drop 300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_07 : ((PentChunks.chunk04.drop 350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_08 : ((PentChunks.chunk04.drop 400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_09 : ((PentChunks.chunk04.drop 450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_10 : ((PentChunks.chunk04.drop 500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_11 : ((PentChunks.chunk04.drop 550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_12 : ((PentChunks.chunk04.drop 600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_13 : ((PentChunks.chunk04.drop 650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_14 : ((PentChunks.chunk04.drop 700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_15 : ((PentChunks.chunk04.drop 750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_16 : ((PentChunks.chunk04.drop 800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_17 : ((PentChunks.chunk04.drop 850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_18 : ((PentChunks.chunk04.drop 900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_19 : ((PentChunks.chunk04.drop 950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC04Fast_20 : (PentChunks.chunk04.drop 1000).all goodListFastB = true := by
  decide +kernel

theorem goodListPentC04Fast : PentChunks.chunk04.all goodListFastB = true :=
  all_of_take_drop_fn goodListPentC04Fast_00 (all_drop_of_split goodListPentC04Fast_01 (all_drop_of_split goodListPentC04Fast_02 (all_drop_of_split goodListPentC04Fast_03 (all_drop_of_split goodListPentC04Fast_04 (all_drop_of_split goodListPentC04Fast_05 (all_drop_of_split goodListPentC04Fast_06 (all_drop_of_split goodListPentC04Fast_07 (all_drop_of_split goodListPentC04Fast_08 (all_drop_of_split goodListPentC04Fast_09 (all_drop_of_split goodListPentC04Fast_10 (all_drop_of_split goodListPentC04Fast_11 (all_drop_of_split goodListPentC04Fast_12 (all_drop_of_split goodListPentC04Fast_13 (all_drop_of_split goodListPentC04Fast_14 (all_drop_of_split goodListPentC04Fast_15 (all_drop_of_split goodListPentC04Fast_16 (all_drop_of_split goodListPentC04Fast_17 (all_drop_of_split goodListPentC04Fast_18 (all_drop_of_split goodListPentC04Fast_19 (goodListPentC04Fast_20))))))))))))))))))))

end Kepler.Assembly
