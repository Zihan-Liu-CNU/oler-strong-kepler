/-
  Kepler 2.0 `StaticPeel` Unified DenseCore hLP S7 Endpoint
  (`Kepler.LP.StaticBridge.AllHlpS7Static`).

  Closes ALL `3,129 / 3,129` graphs of `tameArchiveListsS7` via the unified
  zero-Mathlib `DenseCore` fleet (`Fleet/Waves/W*Sound`) with ZERO `PlaneGraphs`
  / `Tame` / `RelativeCompleteness` / `JCAJYDU` / `Hypermap.Part02` imports.

  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.LP.StaticBridge.S7FilterFgraph
public import Kepler.LP.StaticBridge.LpNodesS7
public import Kepler.LP.DenseCore.SoundGeo
public import Kepler.LP.DenseCore.Fleet.S7CoverCheck
public import Kepler.LP.DenseCore.Fleet.Waves.WM3_00Sound
public import Kepler.LP.DenseCore.Fleet.Waves.WM3_01Sound
public import Kepler.LP.DenseCore.Fleet.Waves.WM3_02Sound
public import Kepler.LP.DenseCore.Fleet.Waves.WM25_00Sound
public import Kepler.LP.DenseCore.Fleet.Waves.WM25_01Sound
public import Kepler.LP.DenseCore.Fleet.Waves.WM25_02Sound
public import Kepler.LP.DenseCore.Fleet.Waves.WM25_03Sound
public import Kepler.LP.DenseCore.Fleet.Waves.WMx_00Sound

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.LP.StaticBridge

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs Contravening FanHypermapIsoList)
open Kepler.Graphs (fgraph)
open Kepler.Text.LP.DenseCore (tameArchiveListsS7)
open Kepler.Text.LP.DenseCore.Fleet.S7CoverCheck

/-- **Master Unified DenseCore hLP S7 Theorem (StaticPeel Bridge)**:
Closes ALL `3,129 / 3,129` graphs of `tameArchiveListsS7` (`2,664` M3 + `449` M2.5 +
`16` Mixed16; `8,603` leaves) in True Standard Three with ZERO legacy graph/tame imports. -/
theorem lpArchiveCertificatesTightS7Static (hlpineq : LpIneqs) (hmain : lp_main_estimate) :
    ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ),
      L ∈ tameArchiveListsS7 → FanHypermapIsoList V hfan L → ¬Kepler.Assembly.Contravening V := by
  intro V hfan L hL hiso
  obtain ⟨hL', hnodes⟩ := goodListNodesArchiveS7 L hL
  rcases tameArchiveListsS7_mem_fleets L hL with h | h | h
  · exact by
      simp only [Kepler.Text.LP.DenseCore.Fleet.S7ListsA.m3All, List.mem_append, or_assoc] at h
      rcases h with hw0 | hw1 | hw2
      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM3_00Sound.sound hlpineq hmain L hw0 hL' hnodes V hfan hiso
      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM3_01Sound.sound hlpineq hmain L hw1 hL' hnodes V hfan hiso
      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM3_02Sound.sound hlpineq hmain L hw2 hL' hnodes V hfan hiso
  · exact by
      simp only [Kepler.Text.LP.DenseCore.Fleet.S7ListsB.m25All, List.mem_append, or_assoc] at h
      rcases h with hw0 | hw1 | hw2 | hw3
      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM25_00Sound.sound hlpineq hmain L hw0 hL' hnodes V hfan hiso
      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM25_01Sound.sound hlpineq hmain L hw1 hL' hnodes V hfan hiso
      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM25_02Sound.sound hlpineq hmain L hw2 hL' hnodes V hfan hiso
      · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WM25_03Sound.sound hlpineq hmain L hw3 hL' hnodes V hfan hiso
  · exact Kepler.Text.LP.DenseCore.Fleet.Waves.WMx_00Sound.sound hlpineq hmain L h hL' hnodes V hfan hiso

end Kepler.LP.StaticBridge
