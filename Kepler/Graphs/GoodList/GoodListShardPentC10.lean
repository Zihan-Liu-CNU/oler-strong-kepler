/-
  Kepler/Graphs/GoodList/GoodListShardPentC10 — Zero-Mathlib `GoodList` kernel shard for `PentChunks.chunk10` (50-graph micro-batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk10

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_00 : (PentChunks.chunk10.take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_01 : ((PentChunks.chunk10.drop 50).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_02 : ((PentChunks.chunk10.drop 100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_03 : ((PentChunks.chunk10.drop 150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_04 : ((PentChunks.chunk10.drop 200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_05 : ((PentChunks.chunk10.drop 250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_06 : ((PentChunks.chunk10.drop 300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_07 : ((PentChunks.chunk10.drop 350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_08 : ((PentChunks.chunk10.drop 400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_09 : ((PentChunks.chunk10.drop 450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_10 : ((PentChunks.chunk10.drop 500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_11 : ((PentChunks.chunk10.drop 550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_12 : ((PentChunks.chunk10.drop 600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_13 : ((PentChunks.chunk10.drop 650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_14 : ((PentChunks.chunk10.drop 700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_15 : ((PentChunks.chunk10.drop 750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_16 : ((PentChunks.chunk10.drop 800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_17 : ((PentChunks.chunk10.drop 850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_18 : ((PentChunks.chunk10.drop 900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_19 : ((PentChunks.chunk10.drop 950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC10Fast_20 : (PentChunks.chunk10.drop 1000).all goodListFastB = true := by
  decide +kernel

theorem goodListPentC10Fast : PentChunks.chunk10.all goodListFastB = true :=
  all_of_take_drop_fn goodListPentC10Fast_00 (all_drop_of_split goodListPentC10Fast_01 (all_drop_of_split goodListPentC10Fast_02 (all_drop_of_split goodListPentC10Fast_03 (all_drop_of_split goodListPentC10Fast_04 (all_drop_of_split goodListPentC10Fast_05 (all_drop_of_split goodListPentC10Fast_06 (all_drop_of_split goodListPentC10Fast_07 (all_drop_of_split goodListPentC10Fast_08 (all_drop_of_split goodListPentC10Fast_09 (all_drop_of_split goodListPentC10Fast_10 (all_drop_of_split goodListPentC10Fast_11 (all_drop_of_split goodListPentC10Fast_12 (all_drop_of_split goodListPentC10Fast_13 (all_drop_of_split goodListPentC10Fast_14 (all_drop_of_split goodListPentC10Fast_15 (all_drop_of_split goodListPentC10Fast_16 (all_drop_of_split goodListPentC10Fast_17 (all_drop_of_split goodListPentC10Fast_18 (all_drop_of_split goodListPentC10Fast_19 (goodListPentC10Fast_20))))))))))))))))))))

end Kepler.Assembly
