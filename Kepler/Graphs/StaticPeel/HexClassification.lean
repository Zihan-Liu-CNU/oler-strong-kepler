/-
  End-to-End Pure-Kernel `Hex S7` (`maxFace = 6`, 179 S7 graphs) Classification
  (`Kepler.Text.Tame.Static.HexClassification`).
  Proves `static_tame_classification_hex_fgraph` and `static_tame_classification_hex` in
  True Standard Three with ZERO transitive imports of `PlaneGraphs`, `TameSpine`, `Reduction`,
  `Jcajydu`, `TameList10..65`, `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.TameFgraphBridgeAll
public import Kepler.Graphs.StaticCert.HexCertChain

@[expose] public section

namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.HexCert

/-- Pure `fgraph`-level `Hex S7` classification via `StaticPeel` + pure-kernel `HexCertChain`. -/
theorem static_tame_classification_hex_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax6 : ∀ F ∈ L, F.length ≤ 6)
    (hex6 : ∃ F ∈ L, F.length = 6) :
    inIso L {a | a ∈ Kepler.Graphs.HexData} := by
  obtain ⟨F₀, hF₀, hF₀_len⟩ := hex6
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_hex_seed L hL hUniq hGN hRest htame hmax6 φ hemb

/-- **End-to-End `Hex S7` Tame Planar Hypermap Classification (`static_tame_classification_hex`)**:
Every `S7`-admissible `StaticTamePlanarHypermap H` containing a hexagon (`∃ x ∈ H.darts, |face x| = 6`)
is hypermap-isomorphic to a static `fgraph ℕ` `L` graph-isomorphic to an entry of `HexData`. -/
theorem static_tame_classification_hex {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH)
    (hex6 : ∃ x ∈ H.darts, (H.face x).ncard = 6) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.HexData} := by
  have hmax6 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 6 := fun x hx => (htp.2.2.2.2.2.2.1 x hx).2
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanarS7_to_staticFgraph htp hS7 (maxFace := 6) hmax6
  have hex6L : ∃ F ∈ L, F.length = 6 := exists_face_length_of_iso hUniq hiso hex6
  exact ⟨L, hL, hiso, static_tame_classification_hex_fgraph hUniq hGN hRest htame hmaxL hex6L⟩

end Kepler.Text.Tame.Static
