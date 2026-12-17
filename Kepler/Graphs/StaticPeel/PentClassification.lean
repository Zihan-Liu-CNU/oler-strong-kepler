/-
  End-to-End Pure-Kernel `Pent S7` (`maxFace = 5`, 1,687 S7 graphs) Classification
  (`Kepler.Text.Tame.Static.PentClassification`).
  Proves `static_tame_classification_pent_fgraph` and `static_tame_classification_pent` in
  True Standard Three with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`,
  `Jcajydu`, `TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.TameFgraphBridgeAll
public import Kepler.Graphs.StaticCert.PentCertChain

@[expose] public section

namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.PentCert

/-- Pure `fgraph`-level `Pent S7` classification via `StaticPeel` + pure-kernel `PentCertChain`. -/
theorem static_tame_classification_pent_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax5 : ∀ F ∈ L, F.length ≤ 5)
    (hex5 : ∃ F ∈ L, F.length = 5) :
    inIso L {a | a ∈ Kepler.Graphs.PentData} := by
  obtain ⟨F₀, hF₀, hF₀_len⟩ := hex5
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_pent_seed L hL hUniq hGN hRest htame hmax5 φ hemb

/-- **End-to-End `Pent S7` Tame Planar Hypermap Classification (`static_tame_classification_pent`)**:
Every `S7`-admissible `StaticTamePlanarHypermap H` with `maxFace = 5` (`∀ x, |face x| ≤ 5` and
`∃ x, |face x| = 5`) is hypermap-isomorphic to a static `fgraph ℕ` `L` graph-isomorphic to an entry
of `PentData`. -/
theorem static_tame_classification_pent {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH)
    (hmax5 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 5)
    (hex5 : ∃ x ∈ H.darts, (H.face x).ncard = 5) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.PentData} := by
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanarS7_to_staticFgraph htp hS7 (maxFace := 5) hmax5
  have hex5L : ∃ F ∈ L, F.length = 5 := exists_face_length_of_iso hUniq hiso hex5
  exact ⟨L, hL, hiso, static_tame_classification_pent_fgraph hUniq hGN hRest htame hmaxL hex5L⟩

end Kepler.Text.Tame.Static
