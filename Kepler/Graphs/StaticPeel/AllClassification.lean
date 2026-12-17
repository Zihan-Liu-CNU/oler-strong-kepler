/-
  COMPLETE ALL-4-FAMILIES (`Tri ∪ Quad ∪ Pent ∪ Hex S7`) End-to-End Pure-Kernel
  `StaticTamePlanarHypermap` Classification (`Kepler.Text.Tame.Static.AllClassification`).

  Closes ALL 4 tame planar hypermap families (`Tri`, `Quad`, `Pent`, `Hex` — `3,016` S7 graphs)
  directly from `StaticTamePlanarHypermap H` + `AdmissibleS7Hypermap H` to
  `∃ L hL, H.Iso (HL L hL) ∧ inIso L {a | a ∈ TriData ++ QuadData ++ PentData ++ HexData}`
  (= `Kepler.Assembly.tameArchiveLists`) in True Standard Three (`[propext, Classical.choice, Quot.sound]`),
  with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`, `Jcajydu`,
  `TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.QuadClassification
public import Kepler.Graphs.StaticPeel.PentClassification
public import Kepler.Graphs.StaticPeel.HexClassification

@[expose] public section

namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

/-- Pure `fgraph`-level COMPLETE ALL-4-FAMILIES (`Tri ∪ Quad ∪ Pent ∪ Hex S7`) classification
via `StaticPeel` + pure-kernel `{Tri,Quad,Pent,Hex}CertChain`. -/
theorem static_tame_classification_all_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L) :
    inIso L {a | a ∈ Kepler.Graphs.TriData ++ Kepler.Graphs.QuadData ++
                     Kepler.Graphs.PentData ++ Kepler.Graphs.HexData} := by
  have hmax6 : ∀ F ∈ L, F.length ≤ 6 := fun F hF => (htame.1 F hF).2
  by_cases hex6 : ∃ F ∈ L, F.length = 6
  · obtain ⟨a, ha, hLa⟩ := static_tame_classification_hex_fgraph hUniq hGN hRest htame hmax6 hex6
    exact ⟨a, List.mem_append_right _ ha, hLa⟩
  · have hmax5 : ∀ F ∈ L, F.length ≤ 5 := by
      intro F hF
      have h6 := hmax6 F hF
      have hne6 : F.length ≠ 6 := fun h => hex6 ⟨F, hF, h⟩
      omega
    by_cases hex5 : ∃ F ∈ L, F.length = 5
    · obtain ⟨a, ha, hLa⟩ := static_tame_classification_pent_fgraph hUniq hGN hRest htame hmax5 hex5
      exact ⟨a, List.mem_append_left _ (List.mem_append_right _ ha), hLa⟩
    · have hmax4 : ∀ F ∈ L, F.length ≤ 4 := by
        intro F hF
        have h5 := hmax5 F hF
        have hne5 : F.length ≠ 5 := fun h => hex5 ⟨F, hF, h⟩
        omega
      by_cases hex4 : ∃ F ∈ L, F.length = 4
      · obtain ⟨a, ha, hLa⟩ := static_tame_classification_quad_fgraph hUniq hGN hRest htame hmax4 hex4
        exact ⟨a, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha)), hLa⟩
      · have hmax3 : ∀ F ∈ L, F.length ≤ 3 := by
          intro F hF
          have h4 := hmax4 F hF
          have hne4 : F.length ≠ 4 := fun h => hex4 ⟨F, hF, h⟩
          omega
        obtain ⟨a, ha, hLa⟩ := static_tame_classification_tri_fgraph hUniq hGN hRest htame hmax3
        exact ⟨a, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha)), hLa⟩

/-- **COMPLETE ALL-4-FAMILIES (`Tri ∪ Quad ∪ Pent ∪ Hex S7`) Classification (`static_tame_classification_all`)**:
Every `S7`-admissible `StaticTamePlanarHypermap H` (covering ALL face lengths `3 ≤ |face x| ≤ 6`)
is hypermap-isomorphic to a static `fgraph ℕ` `L` that is graph-isomorphic to an entry of
`TriData ++ QuadData ++ PentData ++ HexData` (= `Kepler.Assembly.tameArchiveLists`) — proved in
True Standard Three with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`,
`Jcajydu`, `TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`! -/
theorem static_tame_classification_all {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧
      inIso L {a | a ∈ Kepler.Graphs.TriData ++ Kepler.Graphs.QuadData ++
                       Kepler.Graphs.PentData ++ Kepler.Graphs.HexData} := by
  have hmax6 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 6 := fun x hx => (htp.2.2.2.2.2.2.1 x hx).2
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, _⟩ :=
    tamePlanarS7_to_staticFgraph htp hS7 (maxFace := 6) hmax6
  exact ⟨L, hL, hiso, static_tame_classification_all_fgraph hUniq hGN hRest htame⟩

/-- Archive-named alias matching `Kepler.Assembly.tameArchiveLists` verbatim. -/
theorem static_tame_classification_all_archive {α : Type*} [DecidableEq α]
    (H : Hypermap α) (h : StaticTamePlanarS7Hypermap H) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Assembly.tameArchiveLists} :=
  static_tame_classification_all H h.1 h.2

end Kepler.Text.Tame.Static
