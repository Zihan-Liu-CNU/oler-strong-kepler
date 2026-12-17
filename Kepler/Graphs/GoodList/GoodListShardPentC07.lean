/-
  Kepler/Graphs/GoodList/GoodListShardPentC07 — Zero-Mathlib `GoodList` kernel shard for `PentChunks.chunk07` (50-graph micro-batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.PentChunks.Chunk07

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_00 : (PentChunks.chunk07.take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_01 : ((PentChunks.chunk07.drop 50).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_02 : ((PentChunks.chunk07.drop 100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_03 : ((PentChunks.chunk07.drop 150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_04 : ((PentChunks.chunk07.drop 200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_05 : ((PentChunks.chunk07.drop 250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_06 : ((PentChunks.chunk07.drop 300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_07 : ((PentChunks.chunk07.drop 350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_08 : ((PentChunks.chunk07.drop 400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_09 : ((PentChunks.chunk07.drop 450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_10 : ((PentChunks.chunk07.drop 500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_11 : ((PentChunks.chunk07.drop 550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_12 : ((PentChunks.chunk07.drop 600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_13 : ((PentChunks.chunk07.drop 650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_14 : ((PentChunks.chunk07.drop 700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_15 : ((PentChunks.chunk07.drop 750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_16 : ((PentChunks.chunk07.drop 800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_17 : ((PentChunks.chunk07.drop 850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_18 : ((PentChunks.chunk07.drop 900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_19 : ((PentChunks.chunk07.drop 950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListPentC07Fast_20 : (PentChunks.chunk07.drop 1000).all goodListFastB = true := by
  decide +kernel

theorem goodListPentC07Fast : PentChunks.chunk07.all goodListFastB = true :=
  all_of_take_drop_fn goodListPentC07Fast_00 (all_drop_of_split goodListPentC07Fast_01 (all_drop_of_split goodListPentC07Fast_02 (all_drop_of_split goodListPentC07Fast_03 (all_drop_of_split goodListPentC07Fast_04 (all_drop_of_split goodListPentC07Fast_05 (all_drop_of_split goodListPentC07Fast_06 (all_drop_of_split goodListPentC07Fast_07 (all_drop_of_split goodListPentC07Fast_08 (all_drop_of_split goodListPentC07Fast_09 (all_drop_of_split goodListPentC07Fast_10 (all_drop_of_split goodListPentC07Fast_11 (all_drop_of_split goodListPentC07Fast_12 (all_drop_of_split goodListPentC07Fast_13 (all_drop_of_split goodListPentC07Fast_14 (all_drop_of_split goodListPentC07Fast_15 (all_drop_of_split goodListPentC07Fast_16 (all_drop_of_split goodListPentC07Fast_17 (all_drop_of_split goodListPentC07Fast_18 (all_drop_of_split goodListPentC07Fast_19 (goodListPentC07Fast_20))))))))))))))))))))

end Kepler.Assembly
