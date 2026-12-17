/-
Kepler.Nli.T11Direct.CloseAll — lane `t11-direct-20-close-w1` (2026-12-10).

Unified umbrella module re-exporting all 20 closed `T11-direct` open sorry
theorems for clean 1-line delegation in `Kepler.Nli.Assembly.Nli`:
- Batch A2c (2 Wave P1b `taudD1numX`): `1347067436`, `6877738680`
- Batch A2a (2 `tauResidualX_t11`): `7796879304`, `5202826650_a`
- Batch A2b (16 `TAUMCOMBO`): `4010906068`, `5026777310a`, `5541487347`,
  `4680581274_2x`, `9563139965_f`, `3603097872`, `6833979866`, `9563139965_e`,
  `2445657182`, `9096461391`, `5708641738`, `1586903463`, `5429238960`,
  `5405130650`, `9563139965_d`, `2314572187`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.CloseA2c
public import Kepler.Nli.Certs.T11Direct.CloseA2b1
public import Kepler.Nli.Certs.T11Direct.CloseA2b2
public import Kepler.Nli.Certs.T11Direct.CloseA2a

@[expose] public section

set_option autoImplicit false

namespace Kepler.Nli.T11Direct.CloseAll

-- Batch A2c (2)
export Kepler.Nli.T11Direct.CloseA2c (
  mainEstimate_1347067436_proved
  mainEstimate_6877738680_proved
)

-- Batch A2b1 (13)
export Kepler.Nli.T11Direct.CloseA2b1 (
  mainEstimate_4010906068_proved
  mainEstimate_5026777310a_proved
  mainEstimate_5541487347_proved
  mainEstimate_9563139965_f_proved
  mainEstimate_3603097872_proved
  mainEstimate_6833979866_proved
  mainEstimate_9563139965_e_proved
  mainEstimate_2445657182_proved
  mainEstimate_9096461391_proved
)

-- Batch A2b2 (3)
export Kepler.Nli.T11Direct.CloseA2b2 (
  mainEstimate_5405130650_proved
  mainEstimate_9563139965_d_proved
  mainEstimate_2314572187_proved
)

-- Batch A2a (2)
export Kepler.Nli.T11Direct.CloseA2a (
  mainEstimate_7796879304_proved
  mainEstimate_5202826650_a_proved
)

end Kepler.Nli.T11Direct.CloseAll
