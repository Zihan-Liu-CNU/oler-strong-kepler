module

public import Kepler.LP.StaticBridge.NodesS7.Base
public import Kepler.LP.DenseCore.Fleet.S7ListsB

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Kepler.LP.StaticBridge.NodesS7.M25Mx

open Kepler.Text.LP.DenseCore.Fleet.S7ListsB (wM25_00 wM25_01 wM25_02 wM25_03 wMx_00 m25All mxAll)

theorem ok_m25_00 : wM25_00.all nodesWheelB = true := by decide +kernel
theorem ok_m25_01 : wM25_01.all nodesWheelB = true := by decide +kernel

private theorem c25_02_0 : ((wM25_02.drop 0).take 70).all nodesWheelB = true := by decide +kernel
private theorem c25_02_1 : ((wM25_02.drop 70).take 65).all nodesWheelB = true := by decide +kernel
private theorem c25_02_nil : wM25_02.drop 135 = [] := by decide +kernel

theorem ok_m25_02 : wM25_02.all nodesWheelB = true :=
  all_of_drop_step (off := 0) (n := 70) c25_02_0
  (all_of_drop_step (off := 70) (n := 65) c25_02_1
    (all_of_drop_nil c25_02_nil))

private theorem c25_03_0 : ((wM25_03.drop 0).take 64).all nodesWheelB = true := by decide +kernel
private theorem c25_03_1 : ((wM25_03.drop 64).take 64).all nodesWheelB = true := by decide +kernel
private theorem c25_03_nil : wM25_03.drop 128 = [] := by decide +kernel

theorem ok_m25_03 : wM25_03.all nodesWheelB = true :=
  all_of_drop_step (off := 0) (n := 64) c25_03_0
  (all_of_drop_step (off := 64) (n := 64) c25_03_1
    (all_of_drop_nil c25_03_nil))

theorem ok_m25All : m25All.all nodesWheelB = true := by
  unfold m25All
  simp only [List.all_append, ok_m25_00, ok_m25_01, ok_m25_02, ok_m25_03]
  rfl

theorem ok_mxAll : mxAll.all nodesWheelB = true := by decide +kernel

end Kepler.LP.StaticBridge.NodesS7.M25Mx
