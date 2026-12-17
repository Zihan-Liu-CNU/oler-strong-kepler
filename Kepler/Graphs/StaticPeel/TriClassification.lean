/-
  Stage M3.4 (Gate 2 — Part A): End-to-End Pure-Kernel `Tri S7` Classification
  (`Kepler.Text.Tame.Static.TriClassification`).
  Proves `static_tame_classification_tri` in True Standard Three with ZERO transitive imports
  of `PlaneGraphs`, `TameSpine`, `Reduction`, `Jcajydu`, `TameList10..65`, `Hypermap.Part02`,
  `FaceDivision`, `InvariantsA/B/C`, or `GoodGraphV4`.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.TameFgraphBridge
public import Kepler.Graphs.StaticCert.TriCertChain

@[expose] public section

namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert
open Kepler.Graphs.StaticCert.TriCert

/-- Pure `fgraph`-level `Tri S7` classification via `StaticPeel` + pure-kernel `TriCertChain`. -/
theorem static_tame_classification_tri_fgraph
    {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL))
    (htame : tameTightS7_fgraph L)
    (hmax3 : ∀ F ∈ L, F.length ≤ 3) :
    inIso L {a | a ∈ Kepler.Graphs.TriData} := by
  have hL_ne : L ≠ [] := by
    intro hnil
    have h10 := htame.2.1.1
    simp [vertsF, hnil] at h10
  obtain ⟨F₀, hF₀⟩ := List.exists_mem_of_ne_nil L hL_ne
  have hF₀_len : F₀.length = 3 := by
    have h9 := htame.1 F₀ hF₀
    have hm := hmax3 F₀ hF₀
    omega
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  rw [hF₀_len] at hemb
  exact certified_tri_seed (by omega) L hL hUniq hGN hRest htame hmax3 φ hemb

/-- **End-to-End `Tri S7` Tame Planar Hypermap Classification (`static_tame_classification_tri`)**:
Every `StaticTamePlanarHypermap H` with all faces of size `≤ 3` is hypermap-isomorphic to a
static `fgraph ℕ` `L` that is graph-isomorphic to an entry of `Kepler.Graphs.TriData` — proved in
True Standard Three with ZERO `PlaneGraphs` / `Jcajydu` / `TameList10..65` / `Hypermap.Part02`! -/
theorem static_tame_classification_tri {α : Type*} [DecidableEq α]
    (H : Hypermap α) (htp : StaticTamePlanarHypermap H)
    (hmax3 : ∀ x ∈ H.darts, (H.face x).ncard ≤ 3) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      H.Iso (HL L hL) ∧ inIso L {a | a ∈ Kepler.Graphs.TriData} := by
  obtain ⟨L, hL, hUniq, hGN, hiso, hRest, htame, hmaxL⟩ :=
    tamePlanar_le4_to_staticFgraph htp (maxFace := 3) (by omega) hmax3
  exact ⟨L, hL, hiso, static_tame_classification_tri_fgraph hUniq hGN hRest htame hmaxL⟩

end Kepler.Text.Tame.Static
