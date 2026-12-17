/-
Kepler.Text.Local.LpMainEstimate — Standalone definition of `lp_main_estimate`.

Extracted verbatim from legacy `LocalAuto16.lean:503` so `TameLp`, `LPCoverBridge`,
and `JejtvgbDirect` share the exact `Kepler.Text.lp_main_estimate` definition
without importing legacy `LocalAuto{6..38}` or loading `QuadDirect`/`PentHexDirect`
shards into `TameLp`.
-/
module

public import Kepler.Text.Local.Scs.MainEstimate

/-!
# Kepler.Text.Local.LpMainEstimate

Standalone definition of `lp_main_estimate` (`JEJTVGB_concl`) and its
definitional equivalence with `JEJTVGB_assume_v39`.
-/

@[expose] public section

namespace Kepler.Text

/-- HOL `lp_main_estimate` (`JEJTVGB.hl:232`, `new_definition` of the
`JEJTVGB_concl` conjunction). -/
def lp_main_estimate : Prop := JEJTVGB_concl

/-- Definitional equivalence between `JEJTVGB_assume_v39` and `lp_main_estimate`. -/
theorem JEJTVGB_assume_v39_iff_lp_main_estimate :
    JEJTVGB_assume_v39 ↔ lp_main_estimate := Iff.rfl

end Kepler.Text
