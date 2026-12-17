/-
  Kepler/Graphs/GoodList/GoodListShardTri — Zero-Mathlib `GoodList` kernel shard for `TriData` (9 graphs).
-/
module

public import Kepler.Graphs.GoodList.GoodListCore
public import Kepler.Graphs.ArchiveData.Tri

public section

open Kepler.Graphs

namespace Kepler.Assembly

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem goodListTriFast : TriData.all goodListFastB = true := by
  decide +kernel

end Kepler.Assembly
