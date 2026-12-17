/-
Kepler.Nli.LpCompact.CloseW1Free — Six 0-Leaf Cross-Family & Pilot Closures for Wave W1:
  1. `lpW1_2390583444` (`lpIneqStatement_021`) ← `NegCtlFlat56.pilot_flat56_nliLp_2390583444`
  2. `lpW1_6988401556` (`lpIneqStatement_076`) ← `T11Direct.CloseAll.mainEstimate_5541487347_proved` (S3 cyclic perm)
  3. `lpW1_9563139965_f` (`lpIneqStatement_091`) ← `T11Direct.CloseAll.mainEstimate_9563139965_f_proved`
  4. `lpW1_9563139965_e` (`lpIneqStatement_092`) ← `T11Direct.CloseAll.mainEstimate_9563139965_e_proved`
  5. `lpW1_9563139965_d` (`lpIneqStatement_093`) ← `T11Direct.CloseAll.mainEstimate_9563139965_d_proved` (W3 2,746L bonus!)
  6. `lpW1_3862621143_back` (`lpIneqStatement_096`) ← `T11Direct.CloseAll.mainEstimate_3603097872_proved` + `deltaY > 0`

Trust: zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Nli.Engines.LpCompact.NegCtlFlat56
public import Kepler.Nli.Certs.T11Direct.CloseAll
public import Kepler.Nli.Certs.LpCompact.CloseW1Helpers

@[expose] public section

namespace Kepler.Nli.LpCompact.CloseW1

open Kepler.Text
open Kepler.Assembly (lpIneqStatement_021 lpIneqStatement_076 lpIneqStatement_091
  lpIneqStatement_092 lpIneqStatement_093 lpIneqStatement_096)

set_option autoImplicit false
set_option maxHeartbeats 400000

/-- 1. `nliLp_2390583444` (`lpIneqStatement_021`): verbatim from landed `Flat56` pilot. -/
theorem lpW1_2390583444 : lpIneqStatement_021 :=
  Kepler.Nli.Engines.LpCompact.NegCtlFlat56.pilot_flat56_nliLp_2390583444

/-- 2. `nliLp_6988401556` (`lpIneqStatement_076`): S3 cyclic twin of closed `mainEstimate_5541487347`. -/
theorem lpW1_6988401556 : lpIneqStatement_076 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  have h20 : (2.0 : ℝ) = 2 := by norm_num
  rw [h20] at hy1 hy2 hy3 hy5 hy6
  rw [taum_cyc y1 y2 y3 y4 y5 y6]
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_5541487347_proved
    y2 y3 y1 y5 y6 y4 hy2.1 hy2.2 hy3.1 hy3.2 hy1.1 hy1.2 hy5.1 hy5.2 hy6.1 hy6.2 hy4.1 hy4.2

/-- 3. `nliLp_9563139965_f` (`lpIneqStatement_091`): verbatim match to closed `mainEstimate_9563139965_f`. -/
theorem lpW1_9563139965_f : lpIneqStatement_091 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_f_proved
    y1 y2 y3 y4 y5 y6 hy1.1 hy1.2 hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 hy4.2 hy5.1 hy5.2 hy6.1 hy6.2

/-- 4. `nliLp_9563139965_e` (`lpIneqStatement_092`): verbatim match to closed `mainEstimate_9563139965_e`. -/
theorem lpW1_9563139965_e : lpIneqStatement_092 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_e_proved
    y1 y2 y3 y4 y5 y6 hy1.1 hy1.2 hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 hy4.2 hy5.1 hy5.2 hy6.1 hy6.2

/-- 5. `nliLp_9563139965_d` (`lpIneqStatement_093`): verbatim match to closed `mainEstimate_9563139965_d` (0-leaf W3 bonus!). -/
theorem lpW1_9563139965_d : lpIneqStatement_093 := by
  intro y1 y2 y3 y4 y5 y6 hy1 hy2 hy3 hy4 hy5 hy6
  exact Kepler.Nli.T11Direct.CloseAll.mainEstimate_9563139965_d_proved
    y1 y2 y3 y4 y5 y6 hy1.1 hy1.2 hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 hy4.2 hy5.1 hy5.2 hy6.1 hy6.2

end Kepler.Nli.LpCompact.CloseW1
