module

public import Kepler.LP.StaticBridge.NodesS7.Base
public import Kepler.LP.DenseCore.Fleet.S7ListsA

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Kepler.LP.StaticBridge.NodesS7.M3_00

open Kepler.Text.LP.DenseCore.Fleet.S7ListsA (wM3_00)

private theorem c0 : ((wM3_00.drop 0).take 100).all nodesWheelB = true := by decide +kernel
private theorem c1 : ((wM3_00.drop 100).take 100).all nodesWheelB = true := by decide +kernel
private theorem c2 : ((wM3_00.drop 200).take 100).all nodesWheelB = true := by decide +kernel
private theorem c3 : ((wM3_00.drop 300).take 100).all nodesWheelB = true := by decide +kernel
private theorem c4 : ((wM3_00.drop 400).take 100).all nodesWheelB = true := by decide +kernel
private theorem c5 : ((wM3_00.drop 500).take 100).all nodesWheelB = true := by decide +kernel
private theorem c6 : ((wM3_00.drop 600).take 100).all nodesWheelB = true := by decide +kernel
private theorem c7 : ((wM3_00.drop 700).take 100).all nodesWheelB = true := by decide +kernel
private theorem c8 : ((wM3_00.drop 800).take 100).all nodesWheelB = true := by decide +kernel
private theorem cnil : wM3_00.drop 900 = [] := by decide +kernel

theorem ok : wM3_00.all nodesWheelB = true :=
  all_of_drop_step (off := 0) (n := 100) c0
  (all_of_drop_step (off := 100) (n := 100) c1
  (all_of_drop_step (off := 200) (n := 100) c2
  (all_of_drop_step (off := 300) (n := 100) c3
  (all_of_drop_step (off := 400) (n := 100) c4
  (all_of_drop_step (off := 500) (n := 100) c5
  (all_of_drop_step (off := 600) (n := 100) c6
  (all_of_drop_step (off := 700) (n := 100) c7
  (all_of_drop_step (off := 800) (n := 100) c8
    (all_of_drop_nil cnil)))))))))

end Kepler.LP.StaticBridge.NodesS7.M3_00
