module

public import Kepler.Text.Packing.CountSpheres.Assembly
public import Kepler.Text.Packing.PackConcl
public import Kepler.Text.Local.TameLp.Root
public import Kepler.LP.StaticBridge.LpIneqProps

@[expose] public section

/-!
# Core Definitions and Top-Level Pillar Interfaces

This module defines the shared mathematical objects and pillar interfaces for
the Flyspeck proof of the Kepler conjecture (`namespace Kepler.Assembly`):

* **Local cluster geometry**: `ESTD`, `ECTC`, `scriptL`, and `Contravening`
  (Flyspeck `tame/tame_defs.hl`).
* **Hypermap isomorphisms and list hypermaps**: `HypermapIso`, `IsHypermapOfList`,
  `FanHypermapIsoList`, `oppositeHypermap`, `GoodListNodes`, `hypermapIsoTrans`.
* **Five-pillar interfaces**: `TheNonlinearInequalities` (NLI),
  `LinearProgrammingResultsOn` / `GoodLinearProgrammingResults` (LP),
  `StaticTameClassification` (Graphs), `TextCapstone` (Text), and the target
  proposition `TheKeplerConjecture`.
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-! ## 1. Local Packing Definitions (`ESTD`, `ECTC`, `scriptL`, `Contravening`) -/

/-- Standard edge set `ESTD V` (`tame/tame_defs.hl:191-192`):
pairs `{v, w}` of distinct points in `V` at distance `≤ 2 * h0`. -/
def ESTD (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0}

/-- Contact edge set `ECTC V` (`tame/tame_defs.hl:194-195`):
pairs `{v, w}` of distinct points in `V` at distance `= 2`. -/
def ECTC (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w = 2}

/-- Cluster score `scriptL V = ∑ v ∈ V, lmfun (‖v‖ / 2)` (`tame/tame_defs.hl:245-246`),
taking value `0` on infinite sets (matching HOL `sum`). -/
noncomputable def scriptL (V : Set V3) : ℝ :=
  if h : V.Finite then Finset.sum h.toFinset (fun v => lmfun (‖v‖ / 2)) else 0

/-- A contravening packing `V ⊆ ballAnnulus` (`tame/tame_defs.hl:248-253`):
a global maximizer of `scriptL` in the ball annulus with `scriptL V > 12`,
cardinality `13`, `14`, or `15`, every node surrounded in `ESTD V`, and every
node either surrounded in `ECTC V` or on the inner sphere `‖v‖ = 2`. -/
def Contravening (V : Set V3) : Prop :=
  Packing V ∧ V ⊆ ballAnnulus ∧ scriptL V > 12 ∧
    (∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V) ∧
    (V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15) ∧
    (∀ v ∈ V, surroundedNode V (ESTD V) v) ∧
    (∀ v ∈ V, surroundedNode V (ECTC V) v ∨ ‖v‖ = 2)

/-! ## 2. Hypermap Isomorphism and List-Hypermap Specification -/

/-- Hypermap isomorphism (`hypermap/hypermap.hl:9614`): a bijection between
dart sets commuting with `edgeMap`, `nodeMap`, and `faceMap`. -/
def HypermapIso {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Hypermap α) (H' : Hypermap β) : Prop :=
  ∃ f : α → β, Set.BijOn f (↑H.darts) (↑H'.darts) ∧
    ∀ x ∈ H.darts,
      H'.edgeMap (f x) = f (H.edgeMap x) ∧
      H'.nodeMap (f x) = f (H.nodeMap x) ∧
      H'.faceMap (f x) = f (H.faceMap x)

/-- Transitivity of hypermap isomorphism (HOL `ISO_TRANS`). -/
theorem hypermapIsoTrans {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {H : Hypermap α} {G : Hypermap β} {K : Hypermap γ}
    (h1 : HypermapIso H G) (h2 : HypermapIso G K) : HypermapIso H K := by
  obtain ⟨f, hf, hfc⟩ := h1
  obtain ⟨g, hg, hgc⟩ := h2
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  intro x hx
  have hfx : f x ∈ (G.darts : Set β) := hf.1 hx
  obtain ⟨he1, hn1, hfa1⟩ := hfc x hx
  obtain ⟨he2, hn2, hfa2⟩ := hgc (f x) hfx
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Function.comp_apply, he2, he1, hn2, hn1, hfa2, hfa1]

/-- Specification of the hypermap associated to a face-list graph `L`
(`list_hypermap-compiled.hl:60`). -/
structure IsHypermapOfList (L : fgraph ℕ) (H : Hypermap (ℕ × ℕ)) : Prop where
  /-- `dart (hypermap_of_list L) = darts_of_list L`. -/
  darts_eq : (↑H.darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L}
  /-- `edge_map` agrees with `e_list` on darts. -/
  edgeMap_eq : ∀ d ∈ H.darts, H.edgeMap d = eList d
  /-- `node_map` agrees with `n_list` on darts. -/
  nodeMap_eq : ∀ d ∈ H.darts, H.nodeMap d = nList L d
  /-- `face_map` agrees with `f_list` on darts. -/
  faceMap_eq : ∀ d ∈ H.darts, H.faceMap d = fList L d

/-- Existence of a list hypermap for `L` isomorphic to `hypermapOfFan 0 V (ESTD V) hfan`
(`the_kepler_conjecture.hl:25`). -/
def FanHypermapIsoList (V : Set V3) (hfan : FAN 0 V (ESTD V)) (L : fgraph ℕ) : Prop :=
  ∃ H : Hypermap (ℕ × ℕ), IsHypermapOfList L H ∧
    HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H

/-! ## 3. Pillar Interfaces (Nonlinear Inequalities, LP, Graphs, Text) -/

/-- Truth of a single certified LP inequality by Flyspeck ID (`LpIneqProps`). -/
def CertifiedIneqHolds (id : String) : Prop := lpIneqProp id

/-- Conjunction over a list of certified inequality IDs. -/
def AllCertified (ids : List String) : Prop := ∀ id ∈ ids, CertifiedIneqHolds id

/-- The 127 Flyspeck `lp_ineqs` IDs (`the_main_statement.hl:29-45`). -/
def idsLpIneqs : List String := lpIneqsIds

/-- HOL `lp_ineqs` (`the_main_statement.hl:29-45`). -/
def LpIneqs : Prop := AllCertified idsLpIneqs

/-- HOL `pack_ineq_def_a` (`YSSKQOY.hl:30-31`). -/
def PackIneqDefA : Prop := Kepler.Text.packIneqDefAP22

/-- **Interface 1 (NLI)**: five-component conjunction of nonlinear inequalities
(`the_main_statement.hl:55-59`, with the legacy `kcblrqc` component absorbed
into `LpIneqs`). -/
def TheNonlinearInequalities : Prop :=
  pack_nonlinear_non_ox3q1h ∧ ox3q1hP25 ∧ main_nonlinear_terminal_v11 ∧ LpIneqs ∧
    PackIneqDefA

/-- **Interface 2 (LP)**: linear programming infeasibility over an archive `a`. -/
def LinearProgrammingResultsOn (a : List (fgraph ℕ)) : Prop :=
  ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    LpIneqs ∧ lp_main_estimate ∧ (∃ L, L ∈ a ∧ FanHypermapIsoList V hfan L) →
      ¬Contravening V

/-- HOL `linear_programming_results` instantiated at `tameArchiveLists`. -/
def LinearProgrammingResults : Prop := LinearProgrammingResultsOn tameArchiveLists

/-- HOL `good_linear_programming_results` (`the_main_statement.hl:47-53`). -/
def GoodLinearProgrammingResults (a : List (fgraph ℕ)) : Prop :=
  AllGoodList a ∧ LinearProgrammingResultsOn a

/-- HOL `the_kepler_conjecture` (`the_main_statement.hl:19-24`): asymptotic
sphere-packing bound in `ℝ³`. -/
def TheKeplerConjecture : Prop :=
  ∀ V : Set Space3, Packing V →
    ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
      ((V ∩ Metric.ball 0 r).ncard : ℝ) ≤
        Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2

section TameSpine

variable {α : Type*} [DecidableEq α]

/-- HOL `opposite_hypermap` (`tame_defs.hl:185`): reverses node and face
permutations and replaces `edgeMap` by `faceMap * nodeMap`. -/
def oppositeHypermap (H : Hypermap α) : Hypermap α where
  darts := H.darts
  edgeMap := H.faceMap * H.nodeMap
  nodeMap := H.nodeMap.symm
  faceMap := H.faceMap.symm
  edgeMap_permutes := H.faceMap_permutes.mul H.nodeMap_permutes
  nodeMap_permutes := H.nodeMap_permutes.symm
  faceMap_permutes := H.faceMap_permutes.symm
  comp_eq_one := by
    have hnn : H.nodeMap * H.nodeMap.symm = 1 := mul_inv_cancel H.nodeMap
    have hff : H.faceMap * H.faceMap.symm = 1 := mul_inv_cancel H.faceMap
    rw [mul_assoc H.faceMap H.nodeMap H.nodeMap.symm, hnn, mul_one, hff]

/-- HOL `good_list_nodes` (`tame_defs2.hl:33-36`). -/
def GoodListNodes (L : fgraph ℕ) : Prop :=
  ∀ hL : GoodList L,
    (Kepler.Text.TameLp.hypermapOfList L hL).nodeSet =
      Kepler.Text.TameLp.nodesOfListSet L

end TameSpine

/-- **Interface 3 (Graphs)**: every contravening fan hypermap is isomorphic to
the list hypermap of a `GoodList` graph `L` that is isomorphic (up to mirror)
to an archive entry in `a`. -/
def StaticTameClassification (a : List (fgraph ℕ)) : Prop :=
  ∀ (V : Set V3) (hfan : FAN 0 V (ESTD V)),
    Contravening V →
    LpIneqs → lp_main_estimate →
    ∃ (L : fgraph ℕ) (_ : GoodList L) (H' : Hypermap (ℕ × ℕ)),
      IsHypermapOfList L H' ∧
      HypermapIso (hypermapOfFan 0 V (ESTD V) hfan) H' ∧
      inIso L {y | y ∈ a}

/-- **Interface 4 (Text Capstone)**: reduces `TheKeplerConjecture` to
`StaticTameClassification`, `GoodLinearProgrammingResults`, and
`TheNonlinearInequalities`. -/
def TextCapstone : Prop :=
  ∀ a : List (fgraph ℕ),
    StaticTameClassification a ∧ GoodLinearProgrammingResults a ∧ TheNonlinearInequalities →
      TheKeplerConjecture

/-- HOL `CONTRAVENING_FAN` (`tame_general.hl:247-259`): every contravening
packing forms a fan `(0, V, ESTD V)`. -/
theorem contraveningFan (V : Set V3) (hc : Contravening V) : FAN 0 V (ESTD V) := by
  have hne : V ≠ ∅ := by
    have hcard : V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := hc.2.2.2.2.1
    rintro rfl
    simp at hcard
  exact ContraFan.contraveningFanTl V hc.1 hc.2.1 hne

end Kepler.Assembly
