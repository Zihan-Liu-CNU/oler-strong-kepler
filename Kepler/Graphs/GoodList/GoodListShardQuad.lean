/-
  Kepler/Graphs/GoodList/GoodListShardQuad — Zero-Mathlib `GoodList` kernel shard for `QuadData` (1,253 graphs, 50-graph micro-batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.Quad

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_00 : (QuadData.take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_01 : ((QuadData.drop 50).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_02 : ((QuadData.drop 100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_03 : ((QuadData.drop 150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_04 : ((QuadData.drop 200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_05 : ((QuadData.drop 250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_06 : ((QuadData.drop 300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_07 : ((QuadData.drop 350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_08 : ((QuadData.drop 400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_09 : ((QuadData.drop 450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_10 : ((QuadData.drop 500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_11 : ((QuadData.drop 550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_12 : ((QuadData.drop 600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_13 : ((QuadData.drop 650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_14 : ((QuadData.drop 700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_15 : ((QuadData.drop 750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_16 : ((QuadData.drop 800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_17 : ((QuadData.drop 850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_18 : ((QuadData.drop 900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_19 : ((QuadData.drop 950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_20 : ((QuadData.drop 1000).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_21 : ((QuadData.drop 1050).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_22 : ((QuadData.drop 1100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_23 : ((QuadData.drop 1150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_24 : ((QuadData.drop 1200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListQuadFast_25 : (QuadData.drop 1250).all goodListFastB = true := by
  decide +kernel

theorem goodListQuadFast : QuadData.all goodListFastB = true :=
  all_of_take_drop_fn goodListQuadFast_00 (all_drop_of_split goodListQuadFast_01 (all_drop_of_split goodListQuadFast_02 (all_drop_of_split goodListQuadFast_03 (all_drop_of_split goodListQuadFast_04 (all_drop_of_split goodListQuadFast_05 (all_drop_of_split goodListQuadFast_06 (all_drop_of_split goodListQuadFast_07 (all_drop_of_split goodListQuadFast_08 (all_drop_of_split goodListQuadFast_09 (all_drop_of_split goodListQuadFast_10 (all_drop_of_split goodListQuadFast_11 (all_drop_of_split goodListQuadFast_12 (all_drop_of_split goodListQuadFast_13 (all_drop_of_split goodListQuadFast_14 (all_drop_of_split goodListQuadFast_15 (all_drop_of_split goodListQuadFast_16 (all_drop_of_split goodListQuadFast_17 (all_drop_of_split goodListQuadFast_18 (all_drop_of_split goodListQuadFast_19 (all_drop_of_split goodListQuadFast_20 (all_drop_of_split goodListQuadFast_21 (all_drop_of_split goodListQuadFast_22 (all_drop_of_split goodListQuadFast_23 (all_drop_of_split goodListQuadFast_24 (goodListQuadFast_25)))))))))))))))))))))))))

end Kepler.Assembly
