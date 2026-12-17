/-
  Kepler/Nli/Assembly/NliLp — Stage 1 Split (Component 4/6: all 127 `LpIneqs`).
  Wires Tier1Diet D2/D4/W5b + Backport3 (`Backport3PolyClose`, `W0Flat56Close`)
  + LpCompact W1/W2/W3 + BernP1.GroupALP + C549G5 (True Standard Three).
-/
module

public import Kepler.LP.StaticBridge.IdLists
public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Text.Capstone
public import Kepler.Text.Local.TameLp.Root
public import Kepler.Nli.Banks.Rest.Nli5691615370
public import Kepler.Nli.Banks.Rest.Nli8673686234
public import Kepler.Nli.Certs.Slim.C549Close
public import Kepler.Nli.Engines.BernPoly.GroupALP
public import Kepler.Nli.Certs.Tier1Diet.IntervalClose
public import Kepler.Nli.Certs.Tier1Diet.T11PolyClose
public import Kepler.Nli.Certs.Tier1Diet.T11TaumClose
public import Kepler.Nli.Certs.Tier1Diet.LpWhalesClose
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.W5bClose
public import Kepler.Nli.Certs.Backport3.Backport3PolyClose
public import Kepler.Nli.Certs.Backport3.W0Flat56Close
public import Kepler.Nli.Certs.LpCompact.CloseW1
public import Kepler.Nli.Certs.LpCompact.W2.CloseW2
public import Kepler.Nli.Certs.LpCompact.W3.CloseW3

@[expose] public section

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan

namespace Kepler.Assembly

/-! #### Component 4/6 `LpIneqs` (127 entries; `the_main_statement.hl:29-45`) -/

/-! Per-ID decomposition of Component 4/6 `nliLpIneqs` (127 inequalities).
Each entry proves `CertifiedIneqHolds "<id>"` (= `lpIneqProp`, matching the 127-key
`lpIneqTable` in `LpIneqProps.lean`; `lpIneqs_domain_covered` guarantees the fallback
branch is unreachable on the LP domain). Entries follow the order of `lpIneqsIds`
(`IdLists.lean`), including the 28 IDs shared with `kcblrqc`. -/
/-- lpIneqTable 键 "<id>"（lpIneqsIds[0]）。 -/
theorem nliLp_6184614449 : CertifiedIneqHolds "6184614449" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6184614449" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_6184614449_proved y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[1]）。T11 同 id 共享证明（`nliT11_4821120729`，
盒/结论逐字同；2026-12-01 义务图 `existing_proof_candidate` 落地）。 -/
theorem nliLp_4821120729 : CertifiedIneqHolds "4821120729" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4821120729" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact Kepler.Nli.Tier1Diet.T11PolyClose.mainEstimate_4821120729_proved y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[2]）。T11 同 id 共享证明（`nliT11_8631418063`）。 -/
theorem nliLp_8631418063 : CertifiedIneqHolds "8631418063" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8631418063" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_8631418063_proved y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[3]）。T11 同 id 共享证明（`nliT11_8346775862`）。 -/
theorem nliLp_8346775862 : CertifiedIneqHolds "8346775862" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8346775862" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact Kepler.Nli.Tier1Diet.IntervalClose.mainEstimate_8346775862_proved y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[4]）。T11 同 id 共享证明（`nliT11_6762190381`，lp-t11-shared 模板）。 -/
theorem nliLp_6762190381 : CertifiedIneqHolds "6762190381" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6762190381" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  exact Kepler.Nli.Tier1Diet.T11TaumClose.mainEstimate_6762190381_proved y1 y2 y3 y4 y5 y6 h1.1 h1.2 h2.1 h2.2 h3.1 h3.2
    h4.1 h4.2 h5.1 h5.2 h6.1 h6.2

/-- lpIneqTable 键 "<id>"（lpIneqsIds[5]）。 -/
theorem nliLp_3137600529 : CertifiedIneqHolds "3137600529" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3137600529

/-- lpIneqTable 键 "<id>"（lpIneqsIds[6]）。 -/
theorem nliLp_6284721194 : CertifiedIneqHolds "6284721194" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6284721194

/-- lpIneqTable 键 "<id>"（lpIneqsIds[7]）。 -/
theorem nliLp_9185711902 : CertifiedIneqHolds "9185711902" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9185711902

/-- lpIneqTable 键 "<id>"（lpIneqsIds[8]）。 -/
theorem nliLp_6725783616 : CertifiedIneqHolds "6725783616" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6725783616

/-- lpIneqTable 键 "<id>"（lpIneqsIds[9]）。 -/
theorem nliLp_1248932983 : CertifiedIneqHolds "1248932983" := Kepler.Nli.LpCompact.CloseW1.nliLp_1248932983

/-- lpIneqTable 键 "<id>"（lpIneqsIds[10]）。 -/
theorem nliLp_1836408787 : CertifiedIneqHolds "1836408787" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_1836408787

/-- lpIneqTable 键 "<id>"（lpIneqsIds[11]）。 -/
theorem nliLp_5943578801 : CertifiedIneqHolds "5943578801" := Kepler.Nli.LpCompact.CloseW1.nliLp_5943578801

/-- lpIneqTable 键 "<id>"（lpIneqsIds[12]）。 -/
theorem nliLp_2763799127 : CertifiedIneqHolds "2763799127" := Kepler.Nli.LpCompact.CloseW1.nliLp_2763799127

/-- lpIneqTable 键 "<id>"（lpIneqsIds[13]）。 -/
theorem nliLp_4306175952 : CertifiedIneqHolds "4306175952" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_4306175952

/-- lpIneqTable 键 "<id>"（lpIneqsIds[14]）。 -/
theorem nliLp_2923748598 : CertifiedIneqHolds "2923748598" := Kepler.Nli.LpCompact.CloseW1.nliLp_2923748598

/-- lpIneqTable 键 "<id>"（lpIneqsIds[15]）。 -/
theorem nliLp_6410081357 : CertifiedIneqHolds "6410081357" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_6410081357

/-- lpIneqTable 键 "<id>"（lpIneqsIds[16]）。 -/
theorem nliLp_7316455966 : CertifiedIneqHolds "7316455966" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7316455966

/-- lpIneqTable 键 "<id>"（lpIneqsIds[17]）。 -/
theorem nliLp_3425739813 : CertifiedIneqHolds "3425739813" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3425739813

/-- lpIneqTable 键 "<id>"（lpIneqsIds[18]）。 -/
theorem nliLp_5756588587 : CertifiedIneqHolds "5756588587" := Kepler.Nli.LpCompact.CloseW1.nliLp_5756588587

/-- lpIneqTable 键 "<id>"（lpIneqsIds[19]）。 -/
theorem nliLp_4222324842 : CertifiedIneqHolds "4222324842" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_4222324842

/-- lpIneqTable 键 "<id>"（lpIneqsIds[20]）。 -/
theorem nliLp_9641946727 : CertifiedIneqHolds "9641946727" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9641946727

/-- lpIneqTable 键 "<id>"（lpIneqsIds[21]）。 -/
theorem nliLp_2390583444 : CertifiedIneqHolds "2390583444" := Kepler.Nli.LpCompact.CloseW1.nliLp_2390583444

/-- lpIneqTable 键 "<id>"（lpIneqsIds[22]）。 -/
theorem nliLp_7291663656 : CertifiedIneqHolds "7291663656" := Kepler.Nli.LpCompact.CloseW1.nliLp_7291663656

/-- lpIneqTable 键 "<id>"（lpIneqsIds[23]）。 -/
theorem nliLp_6987934000 : CertifiedIneqHolds "6987934000" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_6987934000

/-- lpIneqTable 键 "<id>"（lpIneqsIds[25]）。 -/
theorem nliLp_8384511215 : CertifiedIneqHolds "8384511215" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_8384511215

/-- lpIneqTable 键 "<id>"（lpIneqsIds[26]）。 -/
theorem nliLp_4750199435 : CertifiedIneqHolds "4750199435" := Kepler.Nli.LpCompact.CloseW1.nliLp_4750199435

/-- lpIneqTable 键 "<id>"（lpIneqsIds[27]）。 -/
theorem nliLp_1894886027 : CertifiedIneqHolds "1894886027" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_1894886027

/-- lpIneqTable 键 "<id>"（lpIneqsIds[28]）。 -/
theorem nliLp_5835568093 : CertifiedIneqHolds "5835568093" := Kepler.Nli.LpCompact.CloseW1.nliLp_5835568093

/-- lpIneqTable 键 "<id>"（lpIneqsIds[29]）。 -/
theorem nliLp_4002562507 : CertifiedIneqHolds "4002562507" := Kepler.Nli.LpCompact.CloseW1.nliLp_4002562507

/-- lpIneqTable 键 "<id>"（lpIneqsIds[30]）。 -/
theorem nliLp_7409690040 : CertifiedIneqHolds "7409690040" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7409690040

/-- lpIneqTable 键 "<id>"（lpIneqsIds[33]）。 -/
theorem nliLp_3139693500 : CertifiedIneqHolds "3139693500" := Kepler.Nli.LpCompact.CloseW1.nliLp_3139693500

/-- lpIneqTable 键 "<id>"（lpIneqsIds[34]）。 -/
theorem nliLp_3872614111 : CertifiedIneqHolds "3872614111" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3872614111

/-- lpIneqTable 键 "<id>"（lpIneqsIds[35]）。 -/
theorem nliLp_4041673283 : CertifiedIneqHolds "4041673283" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_4041673283

/-- lpIneqTable 键 "<id>"（lpIneqsIds[36]）。 -/
theorem nliLp_1284543870 : CertifiedIneqHolds "1284543870" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_1284543870

/-- lpIneqTable 键 "<id>"（lpIneqsIds[37]）。 -/
theorem nliLp_6619134733 : CertifiedIneqHolds "6619134733" := Kepler.Nli.LpCompact.CloseW1.nliLp_6619134733

/-- lpIneqTable 键 "<id>"（lpIneqsIds[39]）。 -/
theorem nliLp_7743522046 : CertifiedIneqHolds "7743522046" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7743522046

/-- lpIneqTable 键 "<id>"（lpIneqsIds[40]）。 -/
theorem nliLp_5298513205 : CertifiedIneqHolds "5298513205" := Kepler.Nli.LpCompact.CloseW1.nliLp_5298513205

/-- lpIneqTable 键 "<id>"（lpIneqsIds[41]）。 -/
theorem nliLp_3636849632 : CertifiedIneqHolds "3636849632" := Kepler.Nli.LpCompact.CloseW1.nliLp_3636849632

/-- lpIneqTable 键 "<id>"（lpIneqsIds[42]）。 -/
theorem nliLp_6836427086 : CertifiedIneqHolds "6836427086" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_6836427086

/-- lpIneqTable 键 "<id>"（lpIneqsIds[46]）。 -/
theorem nliLp_181212899_3 : CertifiedIneqHolds "181212899 3" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 3" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_181212899_3

/-- lpIneqTable 键 "<id>"（lpIneqsIds[47]）。 -/
theorem nliLp_181212899_2 : CertifiedIneqHolds "181212899 2" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 2" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h := nliLp_181212899_3 y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5
  simpa [Kepler.Text.dihY_sym23P25] using h

/-- lpIneqTable 键 "<id>"（lpIneqsIds[48]）。 -/
theorem nliLp_181212899_1 : CertifiedIneqHolds "181212899 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 1" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_181212899_1

/-- lpIneqTable 键 "<id>"（lpIneqsIds[49]）。 -/
theorem nliLp_181212899_0 : CertifiedIneqHolds "181212899 0" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "181212899 0" ∈ lpIneqIds)]
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h := nliLp_181212899_1 y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5
  simpa [Kepler.Text.dihY_sym23P25] using h

/-- lpIneqTable 键 "<id>"（lpIneqsIds[52]）。 -/
theorem nliLp_4491491732 : CertifiedIneqHolds "4491491732" := Kepler.Nli.LpCompact.CloseW1.nliLp_4491491732

/-- lpIneqTable 键 "<id>"（lpIneqsIds[53]）。 -/
theorem nliLp_1550635295 : CertifiedIneqHolds "1550635295" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_1550635295

/-- lpIneqTable 键 "<id>"（lpIneqsIds[54]）。 -/
theorem nliLp_9229542852 : CertifiedIneqHolds "9229542852" := Kepler.Nli.LpCompact.CloseW1.nliLp_9229542852

/-- lpIneqTable 键 "<id>"（lpIneqsIds[55]）。 -/
theorem nliLp_1085358243 : CertifiedIneqHolds "1085358243" := Kepler.Nli.LpCompact.CloseW1.nliLp_1085358243

/-- lpIneqTable 键 "<id>"（lpIneqsIds[56]）。 -/
theorem nliLp_3566713650 : CertifiedIneqHolds "3566713650" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3566713650

/-- lpIneqTable 键 "<id>"（lpIneqsIds[57]）。 -/
theorem nliLp_7718591733 : CertifiedIneqHolds "7718591733" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7718591733

/-- lpIneqTable 键 "<id>"（lpIneqsIds[58]）。 -/
theorem nliLp_7863247282 : CertifiedIneqHolds "7863247282" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_7863247282

/-- lpIneqTable 键 "<id>"（lpIneqsIds[59]）。 -/
theorem nliLp_1642527039 : CertifiedIneqHolds "1642527039" := Kepler.Nli.LpCompact.CloseW1.nliLp_1642527039

/-- lpIneqTable 键 "<id>"（lpIneqsIds[66]）。 -/
theorem nliLp_7931207804 : CertifiedIneqHolds "7931207804" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7931207804

/-- lpIneqTable 键 "<id>"（lpIneqsIds[68]）。 -/
theorem nliLp_5760733457 : CertifiedIneqHolds "5760733457" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_5760733457

/-- lpIneqTable 键 "<id>"（lpIneqsIds[69]）。 -/
theorem nliLp_8082208587 : CertifiedIneqHolds "8082208587" := Kepler.Nli.LpCompact.CloseW1.nliLp_8082208587

/-- lpIneqTable 键 "<id>"（lpIneqsIds[70]）。 -/
theorem nliLp_9756015945 : CertifiedIneqHolds "9756015945" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_9756015945

/-- lpIneqTable 键 "<id>"（lpIneqsIds[71]）。 -/
theorem nliLp_9251360200 : CertifiedIneqHolds "9251360200" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_9251360200

/-- lpIneqTable 键 "<id>"（lpIneqsIds[72]）。 -/
theorem nliLp_5000076558 : CertifiedIneqHolds "5000076558" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_5000076558

/-- lpIneqTable 键 "<id>"（lpIneqsIds[73]）。 -/
theorem nliLp_9922699028 : CertifiedIneqHolds "9922699028" := Kepler.Nli.LpCompact.CloseW1.nliLp_9922699028

/-- lpIneqTable 键 "<id>"（lpIneqsIds[74]）。 -/
theorem nliLp_3318775219 : CertifiedIneqHolds "3318775219" := Kepler.Nli.LpCompact.CloseW1.nliLp_3318775219

/-- lpIneqTable 键 "<id>"（lpIneqsIds[75]）。 -/
theorem nliLp_8248508703 : CertifiedIneqHolds "8248508703" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_8248508703

/-- lpIneqTable 键 "<id>"（lpIneqsIds[76]）。 -/
theorem nliLp_6988401556 : CertifiedIneqHolds "6988401556" := Kepler.Nli.LpCompact.CloseW1.nliLp_6988401556

/-- lpIneqTable 键 "<id>"（lpIneqsIds[77]）。 -/
theorem nliLp_9995621667 : CertifiedIneqHolds "9995621667" := Kepler.Nli.LpCompact.CloseW1.nliLp_9995621667

/-- lpIneqTable 键 "<id>"（lpIneqsIds[78]）。 -/
theorem nliLp_9414951439 : CertifiedIneqHolds "9414951439" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_9414951439

/-- lpIneqTable 键 "<id>"（lpIneqsIds[79]）。 -/
theorem nliLp_3020140039 : CertifiedIneqHolds "3020140039" := Kepler.Nli.LpCompact.CloseW1.nliLp_3020140039

/-- lpIneqTable 键 "<id>"（lpIneqsIds[80]）。 -/
theorem nliLp_5957966880 : CertifiedIneqHolds "5957966880" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_5957966880

/-- lpIneqTable 键 "<id>"（lpIneqsIds[81]）。 -/
theorem nliLp_3526497018 : CertifiedIneqHolds "3526497018" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_3526497018

/-- lpIneqTable 键 "<id>"（lpIneqsIds[82]）。 -/
theorem nliLp_4047599236 : CertifiedIneqHolds "4047599236" := Kepler.Nli.LpCompact.W3.CloseW3.nliLp_4047599236

/-- lpIneqTable 键 "<id>"（lpIneqsIds[83]）。 -/
theorem nliLp_7726998381 : CertifiedIneqHolds "7726998381" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7726998381

/-- lpIneqTable 键 "<id>"（lpIneqsIds[84]）。 -/
theorem nliLp_7394240696 : CertifiedIneqHolds "7394240696" := Kepler.Nli.LpCompact.W2.CloseW2.nliLp_7394240696

/-- lpIneqTable 键 "<id>"（lpIneqsIds[85]）。 -/
theorem nliLp_1395142356 : CertifiedIneqHolds "1395142356" := Kepler.Nli.LpCompact.CloseW1.nliLp_1395142356

/-- lpIneqTable 键 "<id>"（lpIneqsIds[86]）。 -/
theorem nliLp_4667071578 : CertifiedIneqHolds "4667071578" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4667071578" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_4667071578

/-- lpIneqTable 键 "<id>"（lpIneqsIds[87]）。 -/
theorem nliLp_8519146937 : CertifiedIneqHolds "8519146937" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8519146937" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP8519146937_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[88]）。 -/
theorem nliLp_3296257235 : CertifiedIneqHolds "3296257235" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3296257235" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP3296257235_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[89]）。 -/
theorem nliLp_5490182221 : CertifiedIneqHolds "5490182221" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5490182221" ∈ lpIneqIds)]
  exact Kepler.Nli.Slim.C549Bridge.c549_bank_bridge_089
    Kepler.Nli.Slim.C549Close.hleaf549

/-- lpIneqTable 键 "<id>"（lpIneqsIds[90]）。 -/
theorem nliLp_5735387903 : CertifiedIneqHolds "5735387903" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5735387903" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.Backport3PolyClose.lpStmt_5735387903

/-- lpIneqTable 键 "<id>"（lpIneqsIds[91]）。 -/
theorem nliLp_9563139965_f : CertifiedIneqHolds "9563139965 f" := Kepler.Nli.LpCompact.CloseW1.nliLp_9563139965_f

/-- lpIneqTable 键 "<id>"（lpIneqsIds[92]）。 -/
theorem nliLp_9563139965_e : CertifiedIneqHolds "9563139965 e" := Kepler.Nli.LpCompact.CloseW1.nliLp_9563139965_e

/-- lpIneqTable 键 "<id>"（lpIneqsIds[93]）。 -/
theorem nliLp_9563139965_d : CertifiedIneqHolds "9563139965 d" := Kepler.Nli.LpCompact.CloseW1.nliLp_9563139965_d

/-- lpIneqTable 键 "<id>"（lpIneqsIds[95]）。 -/
theorem nliLp_5691615370 : CertifiedIneqHolds "5691615370" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5691615370" ∈ lpIneqIds)]
  exact Kepler.Nli5691615370.lpIneqStatement_095_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[98]）。 -/
theorem nliLp_3862621143_side : CertifiedIneqHolds "3862621143 side" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3862621143 side" ∈ lpIneqIds)]
  exact Kepler.Nli.Backport3.lpW0Flat56_3862621143_side

/-- lpIneqTable 键 "<id>"（lpIneqsIds[99]）。 -/
theorem nliLp_8293089898 : CertifiedIneqHolds "8293089898" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_8293089898

/-- lpIneqTable 键 "<id>"（lpIneqsIds[100]）。 -/
theorem nliLp_2513405547 : CertifiedIneqHolds "2513405547" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_2513405547

/-- lpIneqTable 键 "<id>"（lpIneqsIds[101]）。 -/
theorem nliLp_6404645741 : CertifiedIneqHolds "6404645741" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_6404645741

/-- lpIneqTable 键 "<id>"（lpIneqsIds[102]）。 -/
theorem nliLp_1968758929 : CertifiedIneqHolds "1968758929" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_1968758929

/-- lpIneqTable 键 "<id>"（lpIneqsIds[103]）。 -/
theorem nliLp_6723997360 : CertifiedIneqHolds "6723997360" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_6723997360

/-- lpIneqTable 键 "<id>"（lpIneqsIds[104]）。 -/
theorem nliLp_3253650737 : CertifiedIneqHolds "3253650737" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3253650737" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP3253650737_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[105]）。 -/
theorem nliLp_8425800388 : CertifiedIneqHolds "8425800388" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8425800388" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP8425800388_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[108]）。 -/
theorem nliLp_2608321088x : CertifiedIneqHolds "2608321088x" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_2608321088x

/-- lpIneqTable 键 "<id>"（lpIneqsIds[109]）。 -/
theorem nliLp_1611600345x : CertifiedIneqHolds "1611600345x" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "1611600345x" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP1611600345x_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[110]）。 -/
theorem nliLp_2327525027 : CertifiedIneqHolds "2327525027" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "2327525027" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP2327525027_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[111]）。 -/
theorem nliLp_3508342905 : CertifiedIneqHolds "3508342905" :=
  Kepler.Nli.Tier1Diet.W64b5b.nliLp_3508342905

/-- lpIneqTable 键 "<id>"（lpIneqsIds[112]）。 -/
theorem nliLp_5429228381 : CertifiedIneqHolds "5429228381" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "5429228381" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP5429228381_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[113]）。 -/
theorem nliLp_9893763499 : CertifiedIneqHolds "9893763499" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "9893763499" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP9893763499_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[114]）。 -/
theorem nliLp_8384429938 : CertifiedIneqHolds "8384429938" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8384429938" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP8384429938_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[115]）。 -/
theorem nliLp_6078657299 : CertifiedIneqHolds "6078657299" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6078657299" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP6078657299_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[118]）。 -/
theorem nliLp_6170936724 : CertifiedIneqHolds "6170936724" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "6170936724" ∈ lpIneqIds)]
  exact Kepler.Nli.Engines.BernPoly.GroupALP.lpIneqStatement_118_proved

set_option maxRecDepth 8000 in
/-- lpIneqTable 键 "<id>"（lpIneqsIds[119]）。纯代数 5 项恒等式 + 全有理常数链（g23sweep-close-w1）。 -/
theorem nliLp_8673686234_c : CertifiedIneqHolds "8673686234 c" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8673686234 c" ∈ lpIneqIds)]
  exact Kepler.Nli8673686234.lpIneqStatement_119_proved

set_option maxRecDepth 8000 in
/-- lpIneqTable 键 "<id>"（lpIneqsIds[120]）。由 _c 的广义恒等式定理覆盖（y4 = 3 钉死、阈值经 `y4 >= y1` 下放；g23sweep-close-w1）。 -/
theorem nliLp_8673686234_b : CertifiedIneqHolds "8673686234 b" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8673686234 b" ∈ lpIneqIds)]
  exact Kepler.Nli8673686234.lpIneqStatement_120_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[121]）。 -/
theorem nliLp_8673686234_a : CertifiedIneqHolds "8673686234 a" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "8673686234 a" ∈ lpIneqIds)]
  exact Kepler.Nli.Engines.BernPoly.GroupALP.lpIneqStatement_121_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[122]）。 -/
theorem nliLp_3287695934 : CertifiedIneqHolds "3287695934" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "3287695934" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP3287695934_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[123]）。 -/
theorem nliLp_2570626711 : CertifiedIneqHolds "2570626711" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "2570626711" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP2570626711_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[124]）。 -/
theorem nliLp_4652969746_2 : CertifiedIneqHolds "4652969746 2" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4652969746 2" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP4652969746_2_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[125]）。 -/
theorem nliLp_4652969746_1 : CertifiedIneqHolds "4652969746 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "4652969746 1" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.LpWhalesClose.LP4652969746_1_proved

/-- lpIneqTable 键 "<id>"（lpIneqsIds[126]）。 -/
theorem nliLp_JNTEFVP_1 : CertifiedIneqHolds "JNTEFVP 1" := by
  unfold CertifiedIneqHolds lpIneqProp
  rw [if_pos (by decide : "JNTEFVP 1" ∈ lpIneqIds)]
  exact Kepler.Nli.Tier1Diet.IntervalClose.nliLp_JNTEFVP_1_proved

/-- 中层骨架 4：HOL `lp_ineqs` 接口分量的注册表形态 `AllCertified idsLpIneqs`
（`idsLpIneqs = lpIneqsIds`，127 条；`LpIneqProps.lpIneqTable` 把每条 id
展开为 ineq.hl 字面命题）。资产状态：**真实但未证**——127 条全部是 G4
证书级债务（既不是空量化，也不是 `else True` 回落）。
退化防线：**不得**经任何回落分支平凡闭合；本占位只能由 127 条逐条证书
消解。`False` 回落对 LP 域不可达由 `lpIneqs_domain_covered` 真证钉死。
-- NEEDS: 127 条逐条 G4 证书（`nliLpIneqsIds` 仍是同一债务的清单侧形态）。 -/
theorem nliLpIneqs : LpIneqs := by
  intro id hid
  unfold idsLpIneqs lpIneqsIds at hid
  simp only [List.mem_cons] at hid
  rcases hid with rfl | hid
  · exact nliLp_6184614449
  rcases hid with rfl | hid
  · exact nliLp_4821120729
  rcases hid with rfl | hid
  · exact nliLp_8631418063
  rcases hid with rfl | hid
  · exact nliLp_8346775862
  rcases hid with rfl | hid
  · exact nliLp_6762190381
  rcases hid with rfl | hid
  · exact nliLp_3137600529
  rcases hid with rfl | hid
  · exact nliLp_6284721194
  rcases hid with rfl | hid
  · exact nliLp_9185711902
  rcases hid with rfl | hid
  · exact nliLp_6725783616
  rcases hid with rfl | hid
  · exact nliLp_1248932983
  rcases hid with rfl | hid
  · exact nliLp_1836408787
  rcases hid with rfl | hid
  · exact nliLp_5943578801
  rcases hid with rfl | hid
  · exact nliLp_2763799127
  rcases hid with rfl | hid
  · exact nliLp_4306175952
  rcases hid with rfl | hid
  · exact nliLp_2923748598
  rcases hid with rfl | hid
  · exact nliLp_6410081357
  rcases hid with rfl | hid
  · exact nliLp_7316455966
  rcases hid with rfl | hid
  · exact nliLp_3425739813
  rcases hid with rfl | hid
  · exact nliLp_5756588587
  rcases hid with rfl | hid
  · exact nliLp_4222324842
  rcases hid with rfl | hid
  · exact nliLp_9641946727
  rcases hid with rfl | hid
  · exact nliLp_2390583444
  rcases hid with rfl | hid
  · exact nliLp_7291663656
  rcases hid with rfl | hid
  · exact nliLp_6987934000
  rcases hid with rfl | hid
  · exact nliLp_8384511215
  rcases hid with rfl | hid
  · exact nliLp_4750199435
  rcases hid with rfl | hid
  · exact nliLp_1894886027
  rcases hid with rfl | hid
  · exact nliLp_5835568093
  rcases hid with rfl | hid
  · exact nliLp_4002562507
  rcases hid with rfl | hid
  · exact nliLp_7409690040
  rcases hid with rfl | hid
  · exact nliLp_3139693500
  rcases hid with rfl | hid
  · exact nliLp_3872614111
  rcases hid with rfl | hid
  · exact nliLp_4041673283
  rcases hid with rfl | hid
  · exact nliLp_1284543870
  rcases hid with rfl | hid
  · exact nliLp_6619134733
  rcases hid with rfl | hid
  · exact nliLp_7743522046
  rcases hid with rfl | hid
  · exact nliLp_5298513205
  rcases hid with rfl | hid
  · exact nliLp_3636849632
  rcases hid with rfl | hid
  · exact nliLp_6836427086
  rcases hid with rfl | hid
  · exact nliLp_181212899_3
  rcases hid with rfl | hid
  · exact nliLp_181212899_2
  rcases hid with rfl | hid
  · exact nliLp_181212899_1
  rcases hid with rfl | hid
  · exact nliLp_181212899_0
  rcases hid with rfl | hid
  · exact nliLp_4491491732
  rcases hid with rfl | hid
  · exact nliLp_1550635295
  rcases hid with rfl | hid
  · exact nliLp_9229542852
  rcases hid with rfl | hid
  · exact nliLp_1085358243
  rcases hid with rfl | hid
  · exact nliLp_3566713650
  rcases hid with rfl | hid
  · exact nliLp_7718591733
  rcases hid with rfl | hid
  · exact nliLp_7863247282
  rcases hid with rfl | hid
  · exact nliLp_1642527039
  rcases hid with rfl | hid
  · exact nliLp_7931207804
  rcases hid with rfl | hid
  · exact nliLp_5760733457
  rcases hid with rfl | hid
  · exact nliLp_8082208587
  rcases hid with rfl | hid
  · exact nliLp_9756015945
  rcases hid with rfl | hid
  · exact nliLp_9251360200
  rcases hid with rfl | hid
  · exact nliLp_5000076558
  rcases hid with rfl | hid
  · exact nliLp_9922699028
  rcases hid with rfl | hid
  · exact nliLp_3318775219
  rcases hid with rfl | hid
  · exact nliLp_8248508703
  rcases hid with rfl | hid
  · exact nliLp_6988401556
  rcases hid with rfl | hid
  · exact nliLp_9995621667
  rcases hid with rfl | hid
  · exact nliLp_9414951439
  rcases hid with rfl | hid
  · exact nliLp_3020140039
  rcases hid with rfl | hid
  · exact nliLp_5957966880
  rcases hid with rfl | hid
  · exact nliLp_3526497018
  rcases hid with rfl | hid
  · exact nliLp_4047599236
  rcases hid with rfl | hid
  · exact nliLp_7726998381
  rcases hid with rfl | hid
  · exact nliLp_7394240696
  rcases hid with rfl | hid
  · exact nliLp_1395142356
  rcases hid with rfl | hid
  · exact nliLp_4667071578
  rcases hid with rfl | hid
  · exact nliLp_8519146937
  rcases hid with rfl | hid
  · exact nliLp_3296257235
  rcases hid with rfl | hid
  · exact nliLp_5490182221
  rcases hid with rfl | hid
  · exact nliLp_5735387903
  rcases hid with rfl | hid
  · exact nliLp_9563139965_f
  rcases hid with rfl | hid
  · exact nliLp_9563139965_e
  rcases hid with rfl | hid
  · exact nliLp_9563139965_d
  rcases hid with rfl | hid
  · exact nliLp_5691615370
  rcases hid with rfl | hid
  · exact nliLp_3862621143_side
  rcases hid with rfl | hid
  · exact nliLp_8293089898
  rcases hid with rfl | hid
  · exact nliLp_2513405547
  rcases hid with rfl | hid
  · exact nliLp_6404645741
  rcases hid with rfl | hid
  · exact nliLp_1968758929
  rcases hid with rfl | hid
  · exact nliLp_6723997360
  rcases hid with rfl | hid
  · exact nliLp_3253650737
  rcases hid with rfl | hid
  · exact nliLp_8425800388
  rcases hid with rfl | hid
  · exact nliLp_2608321088x
  rcases hid with rfl | hid
  · exact nliLp_1611600345x
  rcases hid with rfl | hid
  · exact nliLp_2327525027
  rcases hid with rfl | hid
  · exact nliLp_3508342905
  rcases hid with rfl | hid
  · exact nliLp_5429228381
  rcases hid with rfl | hid
  · exact nliLp_9893763499
  rcases hid with rfl | hid
  · exact nliLp_8384429938
  rcases hid with rfl | hid
  · exact nliLp_6078657299
  rcases hid with rfl | hid
  · exact nliLp_6170936724
  rcases hid with rfl | hid
  · exact nliLp_8673686234_c
  rcases hid with rfl | hid
  · exact nliLp_8673686234_b
  rcases hid with rfl | hid
  · exact nliLp_8673686234_a
  rcases hid with rfl | hid
  · exact nliLp_3287695934
  rcases hid with rfl | hid
  · exact nliLp_2570626711
  rcases hid with rfl | hid
  · exact nliLp_4652969746_2
  rcases hid with rfl | hid
  · exact nliLp_4652969746_1
  rcases hid with rfl | hid
  · exact nliLp_JNTEFVP_1
  cases hid

/-- **LP 定义域覆盖（`certLookupDomain` 的 LP 片段）**：`idsLpIneqs` 的每个 id
都命中查表 ⇒ `CertifiedIneqHolds` 的 `False` 回落对本分量不可达。
真证（依赖 `LpIneqProps.lpIneqLookup_isSome_of_mem_lpIneqsIds`，
`#print axioms` = 标准三公理）。 -/
theorem lpIneqs_domain_covered {id : String} (h : id ∈ idsLpIneqs) :
    (lpIneqLookup id).isSome :=
  lpIneqLookup_isSome_of_mem_lpIneqsIds h

/-- 覆盖的语义形态：LP 清单上的 `CertifiedIneqHolds` 就是注册表里那条字面命题。 -/
theorem certifiedIneqHolds_eq_table_of_mem {id : String} (h : id ∈ idsLpIneqs) :
    ∃ q ∈ lpIneqTable, q.1 = id ∧ CertifiedIneqHolds id = q.2 :=
  lpIneqProp_eq_of_mem h

/-- 中层骨架 4'：lp_ineqs 注册表侧（Lp/Tablelp/Lp_aux 标签 + `"6170936724"`
特例、剔除 deprecated_quads，127 条，IdLists.lean:484-611）。
资产状态：混合——在库 G4 证书 `3253650737` / `2570626711` / `5490182221`；
试点案 `3397113841` 的**分量归属已对账（2026-11-06 lp-registry 车道）**：
该记录在 `ineq.hl:2055` 是 `skip { … }`（不是 `add`），故不进
`!Ineq.ineqs`、也就不进 `lp_ineqs`——其 Lp_aux/Tablelp 标签因此不生效；
`lpIneqProp` 只把它保留为 LP 清单外的历史试点键（`certifiedIneqHoldsPilotCase`）。
-- NEEDS: 127 条逐条接线 + 证书；3397113841 归属对账；清单内多数条目归
92 prep 家族重做口径。 -/
theorem nliLpIneqsIds : AllCertified lpIneqsIds := nliLpIneqs

end Kepler.Assembly
