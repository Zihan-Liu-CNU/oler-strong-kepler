/-
  Kepler/Graphs/GoodList/GoodListShardHex — Zero-Mathlib `GoodList` kernel shard for `HexData` (2,373 graphs, 50-graph micro-batches).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.GoodList.GoodListChain
public import Kepler.Graphs.ArchiveData.Hex

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_00 : (HexData.take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_01 : ((HexData.drop 50).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_02 : ((HexData.drop 100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_03 : ((HexData.drop 150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_04 : ((HexData.drop 200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_05 : ((HexData.drop 250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_06 : ((HexData.drop 300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_07 : ((HexData.drop 350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_08 : ((HexData.drop 400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_09 : ((HexData.drop 450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_10 : ((HexData.drop 500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_11 : ((HexData.drop 550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_12 : ((HexData.drop 600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_13 : ((HexData.drop 650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_14 : ((HexData.drop 700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_15 : ((HexData.drop 750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_16 : ((HexData.drop 800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_17 : ((HexData.drop 850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_18 : ((HexData.drop 900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_19 : ((HexData.drop 950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_20 : ((HexData.drop 1000).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_21 : ((HexData.drop 1050).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_22 : ((HexData.drop 1100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_23 : ((HexData.drop 1150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_24 : ((HexData.drop 1200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_25 : ((HexData.drop 1250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_26 : ((HexData.drop 1300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_27 : ((HexData.drop 1350).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_28 : ((HexData.drop 1400).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_29 : ((HexData.drop 1450).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_30 : ((HexData.drop 1500).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_31 : ((HexData.drop 1550).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_32 : ((HexData.drop 1600).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_33 : ((HexData.drop 1650).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_34 : ((HexData.drop 1700).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_35 : ((HexData.drop 1750).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_36 : ((HexData.drop 1800).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_37 : ((HexData.drop 1850).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_38 : ((HexData.drop 1900).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_39 : ((HexData.drop 1950).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_40 : ((HexData.drop 2000).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_41 : ((HexData.drop 2050).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_42 : ((HexData.drop 2100).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_43 : ((HexData.drop 2150).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_44 : ((HexData.drop 2200).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_45 : ((HexData.drop 2250).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_46 : ((HexData.drop 2300).take 50).all goodListFastB = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem goodListHexFast_47 : (HexData.drop 2350).all goodListFastB = true := by
  decide +kernel

theorem goodListHexFast : HexData.all goodListFastB = true :=
  all_of_take_drop_fn goodListHexFast_00 (all_drop_of_split goodListHexFast_01 (all_drop_of_split goodListHexFast_02 (all_drop_of_split goodListHexFast_03 (all_drop_of_split goodListHexFast_04 (all_drop_of_split goodListHexFast_05 (all_drop_of_split goodListHexFast_06 (all_drop_of_split goodListHexFast_07 (all_drop_of_split goodListHexFast_08 (all_drop_of_split goodListHexFast_09 (all_drop_of_split goodListHexFast_10 (all_drop_of_split goodListHexFast_11 (all_drop_of_split goodListHexFast_12 (all_drop_of_split goodListHexFast_13 (all_drop_of_split goodListHexFast_14 (all_drop_of_split goodListHexFast_15 (all_drop_of_split goodListHexFast_16 (all_drop_of_split goodListHexFast_17 (all_drop_of_split goodListHexFast_18 (all_drop_of_split goodListHexFast_19 (all_drop_of_split goodListHexFast_20 (all_drop_of_split goodListHexFast_21 (all_drop_of_split goodListHexFast_22 (all_drop_of_split goodListHexFast_23 (all_drop_of_split goodListHexFast_24 (all_drop_of_split goodListHexFast_25 (all_drop_of_split goodListHexFast_26 (all_drop_of_split goodListHexFast_27 (all_drop_of_split goodListHexFast_28 (all_drop_of_split goodListHexFast_29 (all_drop_of_split goodListHexFast_30 (all_drop_of_split goodListHexFast_31 (all_drop_of_split goodListHexFast_32 (all_drop_of_split goodListHexFast_33 (all_drop_of_split goodListHexFast_34 (all_drop_of_split goodListHexFast_35 (all_drop_of_split goodListHexFast_36 (all_drop_of_split goodListHexFast_37 (all_drop_of_split goodListHexFast_38 (all_drop_of_split goodListHexFast_39 (all_drop_of_split goodListHexFast_40 (all_drop_of_split goodListHexFast_41 (all_drop_of_split goodListHexFast_42 (all_drop_of_split goodListHexFast_43 (all_drop_of_split goodListHexFast_44 (all_drop_of_split goodListHexFast_45 (all_drop_of_split goodListHexFast_46 (goodListHexFast_47)))))))))))))))))))))))))))))))))))))))))))))))

end Kepler.Assembly
