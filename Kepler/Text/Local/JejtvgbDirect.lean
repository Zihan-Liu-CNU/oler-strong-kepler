/-
Kepler.Text.Local.JejtvgbDirect — Unified Zero-Variational `JEJTVGB_concl` /
`lp_main_estimate` Production Closure.

Combines `QuadDirect` (3-gon & 4-gon contracts) and `PentHexDirect` (5-gon & 6-gon
contracts) into a direct True Standard Three proof of all 6 conjuncts of
`JEJTVGB_concl` (`lp_main_estimate`), retiring the legacy `LocalConcl` /
`LocalAuto{6..38}` / `LA35/*` / `Vasyyau/*` variational stack.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`),
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/
module

public import Kepler.Text.Local.LpMainEstimate
public import Kepler.Text.Local.QuadDirect.Root
public import Kepler.Text.Local.PentHexDirect.Root

@[expose] public section

namespace Kepler.Text.Local.JejtvgbDirect

open Kepler.Text

/-- Direct proof of `JEJTVGB_std_concl` (`4 ≤ V.ncard ≤ 6`) combining
`QuadDirect.JEJTVGB_std4_concl_proved` and `PentHexDirect.JEJTVGB_std{5,6}_concl_proved`. -/
theorem JEJTVGB_std_concl_proved : JEJTVGB_std_concl := by
  intro V E FF hclf hpack hV hlo hhi hnonedge hedge
  have hcard : V.ncard = 4 ∨ V.ncard = 5 ∨ V.ncard = 6 := by omega
  rcases hcard with h4 | h5 | h6
  · exact QuadDirect.JEJTVGB_std4_concl_proved V E FF hclf hpack hV h4 hnonedge hedge
  · exact PentHexDirect.JEJTVGB_std5_concl_proved V E FF hclf hpack hV h5 hnonedge hedge
  · exact PentHexDirect.JEJTVGB_std6_concl_proved V E FF hclf hpack hV h6 hnonedge hedge

/-- Direct True Standard Three proof of all 6 conjuncts of `JEJTVGB_concl`. -/
theorem JEJTVGB_concl_proved : JEJTVGB_concl :=
  ⟨JEJTVGB_std_concl_proved,
   QuadDirect.JEJTVGB_std3_concl_proved,
   PentHexDirect.JEJTVGB_pent_diag_concl_proved,
   PentHexDirect.JEJTVGB_pent_pro_concl_proved,
   QuadDirect.JEJTVGB_quad_pro_concl_proved,
   QuadDirect.JEJTVGB_quad_diag_concl_proved⟩

/-- Direct proof of `Kepler.Text.lp_main_estimate` (`JEJTVGB_concl` by `rfl`). -/
theorem lp_main_estimate_proved : lp_main_estimate := JEJTVGB_concl_proved

end Kepler.Text.Local.JejtvgbDirect
