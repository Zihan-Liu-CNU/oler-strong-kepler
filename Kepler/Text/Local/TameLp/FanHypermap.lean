module

public import Kepler.Graphs.StaticPeel.HypermapExt
public import Kepler.Text.Fan.Fan
public import Kepler.Graphs.GoodList.GoodListDefs
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Local.LocalFan.Localization
public import Kepler.Text.Fan.AzimBridge
public import Kepler.Text.Local.LpMainEstimate
public import Kepler.Geom.AzimLemmas
public import Kepler.Text.Fan.GaussBonnet.ConformingBridge
public import Kepler.Text.Fan.ContraFan
public import Kepler.Geom.LuneVolume
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Tame Fan Hypermap Primitives, Dart Layer, and `sum_tauVEF_upper_bound`

Foundational bridge between geometric fans and tame hypermap predicates ported
from Flyspeck `tame_defs.hl`, `fan/hypermap_and_fan.hl`, and `formal_lp/hypermap`:
* `hypermapOfFanTl` (with canonical `@Hypermap (V3 × V3) dartDecEq2` return type),
  field projections, and `DecidableEq`-instance congruence lemmas.
* Tame node/face combinatorial primitives, dart-layer expansions on `dart1OfFan`,
  and surrounded-vertex counting.
* `lp_fan` support, `PerimeterBound` assembly kit, and `sum_tauVEF_upper_bound`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

/-! ### 0a. Fan hypermap shorthand (`hypermapOfFanTl`)

`hypermapOfFanTl` is a definitional shorthand for `hypermapOfFan 0 V E hfan`
over the canonical `instDecidableEqProd` instance. -/

/-- HOL `hypermap_of_fan (vec 0, V, E)` (`fan_defs.hl`/`fan.hl`), specialized
at origin `0`. Definitionally equal to `hypermapOfFan 0 V E hfan`. -/
noncomputable def hypermapOfFanTl (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    @Hypermap (V3 × V3) dartDecEq2 :=
  hypermapOfFan 0 V E hfan

/-! ### 0b. Field projection equalities for `hypermapOfFanTl` -/
section RelabelCongr
variable {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}

/-- Definitional field equality for `darts`. -/
theorem dartsTl_eq : (hypermapOfFanTl V E hfan).darts =
    (hypermapOfFan 0 V E hfan).darts := rfl

theorem edgeMapTl_eq : (hypermapOfFanTl V E hfan).edgeMap =
    (hypermapOfFan 0 V E hfan).edgeMap := rfl

theorem nodeMapTl_eq : (hypermapOfFanTl V E hfan).nodeMap =
    (hypermapOfFan 0 V E hfan).nodeMap := rfl

theorem faceMapTl_eq : (hypermapOfFanTl V E hfan).faceMap =
    (hypermapOfFan 0 V E hfan).faceMap := rfl

end RelabelCongr

/-! ### 0c. Instance Congruence for `Hypermap` Predicates -/
section InstCongr
variable {α : Type*} {i1 i2 : DecidableEq α} {A : @Hypermap α i1} {B : @Hypermap α i2}

theorem isPath_congr_inst (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B)
    (p : ℕ → α) (n : ℕ) :
    @Hypermap.isPath α i1 A p n ↔ @Hypermap.isPath α i2 B p n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show @Hypermap.isPath α i1 A p k ∧ _ ↔ @Hypermap.isPath α i2 B p k ∧ _
    refine and_congr ih ?_
    show @Hypermap.goOneStep α i1 A (p k) (p (k + 1)) ↔
      @Hypermap.goOneStep α i2 B (p k) (p (k + 1))
    unfold Hypermap.goOneStep
    rw [he, hn, hf]

theorem combComponent_congr_inst
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) (x : α) :
    @Hypermap.combComponent α i1 A x = @Hypermap.combComponent α i2 B x := by
  unfold Hypermap.combComponent Hypermap.isInComponent
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, n, h1, h2, h3⟩
    exact ⟨p, n, h1, h2, (isPath_congr_inst he hn hf p n).mp h3⟩
  · rintro ⟨p, n, h1, h2, h3⟩
    exact ⟨p, n, h1, h2, (isPath_congr_inst he hn hf p n).mpr h3⟩

theorem setOfComponents_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.setOfComponents α i1 A = @Hypermap.setOfComponents α i2 B := by
  unfold Hypermap.setOfComponents Hypermap.setPartComponents
  ext S
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, (combComponent_congr_inst he hn hf x).symm⟩
    show x ∈ @Hypermap.darts α i2 B
    rw [← hd]
    exact hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, combComponent_congr_inst he hn hf x⟩
    show x ∈ @Hypermap.darts α i1 A
    rw [hd]
    exact hx

theorem numberOfNodes_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B) :
    @Hypermap.numberOfNodes α i1 A = @Hypermap.numberOfNodes α i2 B := by
  show (@Hypermap.nodeSet α i1 A).ncard = (@Hypermap.nodeSet α i2 B).ncard
  have h1 : @Hypermap.nodeSet α i1 A = @Hypermap.nodeSet α i2 B := by
    unfold Hypermap.nodeSet
    rw [hd, hn]
  rw [h1]

theorem numberOfEdges_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B) :
    @Hypermap.numberOfEdges α i1 A = @Hypermap.numberOfEdges α i2 B := by
  show (@Hypermap.edgeSet α i1 A).ncard = (@Hypermap.edgeSet α i2 B).ncard
  have h1 : @Hypermap.edgeSet α i1 A = @Hypermap.edgeSet α i2 B := by
    unfold Hypermap.edgeSet
    rw [hd, he]
  rw [h1]

theorem numberOfFaces_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.numberOfFaces α i1 A = @Hypermap.numberOfFaces α i2 B := by
  show (@Hypermap.faceSet α i1 A).ncard = (@Hypermap.faceSet α i2 B).ncard
  have h1 : @Hypermap.faceSet α i1 A = @Hypermap.faceSet α i2 B := by
    unfold Hypermap.faceSet
    rw [hd, hf]
  rw [h1]

theorem numberOfComponents_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.numberOfComponents α i1 A = @Hypermap.numberOfComponents α i2 B := by
  show (@Hypermap.setOfComponents α i1 A).ncard =
      (@Hypermap.setOfComponents α i2 B).ncard
  rw [setOfComponents_congr_inst hd he hn hf]

theorem Planar_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.Planar α i1 A ↔ @Hypermap.Planar α i2 B := by
  show (@Hypermap.numberOfNodes α i1 A + @Hypermap.numberOfEdges α i1 A +
      @Hypermap.numberOfFaces α i1 A = (@Hypermap.darts α i1 A).card +
        2 * @Hypermap.numberOfComponents α i1 A) ↔
    (@Hypermap.numberOfNodes α i2 B + @Hypermap.numberOfEdges α i2 B +
      @Hypermap.numberOfFaces α i2 B = (@Hypermap.darts α i2 B).card +
        2 * @Hypermap.numberOfComponents α i2 B)
  rw [numberOfNodes_congr_inst hd hn, numberOfEdges_congr_inst hd he,
    numberOfFaces_congr_inst hd hf, hd,
    numberOfComponents_congr_inst hd he hn hf]

theorem Connected_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.Connected α i1 A ↔ @Hypermap.Connected α i2 B := by
  show (@Hypermap.numberOfComponents α i1 A = 1) ↔
    (@Hypermap.numberOfComponents α i2 B = 1)
  rw [numberOfComponents_congr_inst hd he hn hf]

theorem Simple_congr_inst
    (hd : @Hypermap.darts α i1 A = @Hypermap.darts α i2 B)
    (he : @Hypermap.edgeMap α i1 A = @Hypermap.edgeMap α i2 B)
    (hn : @Hypermap.nodeMap α i1 A = @Hypermap.nodeMap α i2 B)
    (hf : @Hypermap.faceMap α i1 A = @Hypermap.faceMap α i2 B) :
    @Hypermap.Simple α i1 A ↔ @Hypermap.Simple α i2 B := by
  unfold Hypermap.Simple
  constructor
  · intro h x hx
    have hmem : x ∈ @Hypermap.darts α i1 A := by rw [hd]; exact hx
    have hn' : @Hypermap.node α i2 B x = @Hypermap.node α i1 A x := by
      show orbitMap (@Hypermap.nodeMap α i2 B) x =
        orbitMap (@Hypermap.nodeMap α i1 A) x
      rw [hn]
    have hf' : @Hypermap.face α i2 B x = @Hypermap.face α i1 A x := by
      show orbitMap (@Hypermap.faceMap α i2 B) x =
        orbitMap (@Hypermap.faceMap α i1 A) x
      rw [hf]
    show @Hypermap.node α i2 B x ∩ @Hypermap.face α i2 B x = {x}
    rw [hn', hf']
    exact h x hmem
  · intro h x hx
    have hmem : x ∈ @Hypermap.darts α i2 B := by rw [← hd]; exact hx
    have hn' : @Hypermap.node α i1 A x = @Hypermap.node α i2 B x := by
      show orbitMap (@Hypermap.nodeMap α i1 A) x =
        orbitMap (@Hypermap.nodeMap α i2 B) x
      rw [hn]
    have hf' : @Hypermap.face α i1 A x = @Hypermap.face α i2 B x := by
      show orbitMap (@Hypermap.faceMap α i1 A) x =
        orbitMap (@Hypermap.faceMap α i2 B) x
      rw [hf]
    show @Hypermap.node α i1 A x ∩ @Hypermap.face α i1 A x = {x}
    rw [hn', hf']
    exact h x hmem

end InstCongr

/-- Transfer `Simple` from `hypermapOfFan` to `hypermapOfFanTl`. -/
theorem SimpleTl {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (h : (hypermapOfFan 0 V E hfan).Simple) :
    (hypermapOfFanTl V E hfan).Simple := h

/-- Transfer `Planar` from `hypermapOfFan` to `hypermapOfFanTl`. -/
theorem PlanarTl {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (h : (hypermapOfFan 0 V E hfan).Planar) :
    (hypermapOfFanTl V E hfan).Planar := h

/-- Transfer `Connected` from `hypermapOfFan` to `hypermapOfFanTl`. -/
theorem ConnectedTl {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (h : (hypermapOfFan 0 V E hfan).Connected) :
    (hypermapOfFanTl V E hfan).Connected := h

/-- HOL `SIMPLE_HYPERMAP_IMP_FACE_INJ`（hypermap_and_fan.hl:1823）：
Simple 超映射中同一 node 轨道上 face 单射。HOL 证明展开 simple_hypermap
后由 `a ∈ face b ∩ node b = {b}` 收口；此处经 `orbitMap_eq_of_mem`
（node 轨道等价）同构落地。 -/
theorem faceInjOn_of_node {α : Type*} [DecidableEq α] {H : Hypermap α}
    (hsimple : H.Simple) (x : α) (hx : x ∈ H.darts) :
    Set.InjOn (fun y => H.face y) (H.node x) := by
  intro a ha b hb hface
  have h1 : H.node a = H.node x := orbitMap_eq_of_mem H.nodeMap_permutes ha
  have h2 : H.node b = H.node x := orbitMap_eq_of_mem H.nodeMap_permutes hb
  have hab : a ∈ H.node b := by rw [h2, ← h1]; exact H.mem_node_self a
  have hfaceb : a ∈ H.face b := by
    have hface' : H.face a = H.face b := hface
    rw [← hface']
    exact H.mem_face_self a
  have hbb : b ∈ H.darts := H.node_subset_darts hx hb
  have hsimp := hsimple b hbb
  have hmem : a ∈ H.node b ∩ H.face b := ⟨hab, hfaceb⟩
  rw [hsimp] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-! ## 1. Primitive Tame Definitions (`tame_defs.hl`) -/

/-- HOL `ESTD`（`tame/tame_defs.hl:191-192`）。Assembly §2b 同形
（Assembly.lean §1 `ESTD`）。 -/
def ESTD (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w ≤ 2 * h0}

/-- HOL `ECTC`（`tame/tame_defs.hl:194-195`）。Assembly §2b 同形。 -/
def ECTC (V : Set V3) : Set (Set V3) :=
  {e | ∃ v w : V3, e = {v, w} ∧ v ∈ V ∧ w ∈ V ∧ v ≠ w ∧ dist v w = 2}

/-- HOL `scriptL`（`tame/tame_defs.hl:245-246`）；`sum` 的无限支撑折算同
Assembly §1 `scriptL`（`lmfun` 复用 PackingAuto2.lean:464）。 -/
noncomputable def scriptL (V : Set V3) : ℝ :=
  if h : V.Finite then Finset.sum h.toFinset (fun v => lmfun (‖v‖ / 2)) else 0

/-- HOL `contravening`（`tame/tame_defs.hl:248-253`）逐句镜像；折算注记同
Assembly §1 `Contravening`（`packing` ↦ `Kepler.Packing`、`ball_annulus` ↦
`Kepler.Text.ballAnnulus`、`CARD` ↦ `Set.ncard`、`surrounded_node` ↦
`Kepler.Text.Fan.surroundedNode`）。 -/
def Contravening (V : Set V3) : Prop :=
  Packing V ∧ V ⊆ ballAnnulus ∧ scriptL V > 12 ∧
    (∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V) ∧
    (V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15) ∧
    (∀ v ∈ V, surroundedNode V (ESTD V) v) ∧
    (∀ v ∈ V, surroundedNode V (ECTC V) v ∨ ‖v‖ = 2)

/-- HOL `fully_surrounded`（`fan/fan_defs.hl:260-261`）。 -/
def FullySurrounded (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ x ∈ dartOfFan V E, azimDart V E x < Real.pi

/-- HOL `lp_fan`（`formal_lp/hypermap/ineqs/lp_ineqs_proofs-compiled.hl:9-12`）
逐合取项镜像。 -/
def LpFan (V : Set V3) (E : Set (Set V3)) : Prop :=
  FAN 0 V E ∧ FullySurrounded V E ∧
    (∀ v w : V3, v ∈ V → w ∈ V → v ≠ w → {v, w} ∉ E → 2.52 ≤ dist v w) ∧
    V ⊆ ballAnnulus ∧ Packing V

/-- HOL `face_set_of_fan`（`tame/tame_defs.hl:235-236`）。
偏差注记：HOL `hypermap_of_fan` 全函数；Lean `hypermapOfFan`
proof-parameterized（Assembly §1b `FanHypermapIsoList` 同一折算）。 -/
noncomputable def faceSetOfFan (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) :
    Set (Set (V3 × V3)) := (hypermapOfFanTl V E hfan).faceSet

/-- HOL `perimeterbound`（`tame/tame_defs.hl:295-297`）；`arcV` 复用
`Kepler.Geom.LuneVolume.arcV`（sphere.hl:375 镜像）。`hfan` 参数偏差同上。 -/
def PerimeterBound (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E) : Prop :=
  ∀ f ∈ faceSetOfFan V E hfan, setSum f (fun d => arcV 0 d.1 d.2) ≤ 2 * Real.pi

/-- HOL `darts_k`（`formal_lp/hypermap/ssreflect/list_hypermap-compiled.hl:19`）。 -/
def dartsK {α : Type*} [DecidableEq α] (k : ℕ) (H : Hypermap α) : Set α :=
  {d | d ∈ H.darts ∧ (H.face d).ncard = k}

/-! ### 1a. Node and Face Combinatorial Primitives (`tame_defs.hl`:39–130) -/

/-- HOL `no_loops`（`tame_defs.hl:39-40`，tame_4）。 -/
def NoLoops {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ x y, x ∈ H.edge y → x ∈ H.node y → x = y

/-- HOL `exceptional_face`（`tame_defs.hl:44`）。 -/
def ExceptionalFace {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) : Prop :=
  5 ≤ (H.face x).ncard

/-- HOL `set_of_triangles_meeting_node`（`tame_defs.hl:46-48`）。 -/
def setOfTrianglesMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ (H.face y).ncard = 3 ∧ y ∈ H.node x}

/-- HOL `set_of_quadrilaterals_meeting_node`（`tame_defs.hl:50-52`）。 -/
def setOfQuadrilateralsMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ (H.face y).ncard = 4 ∧ y ∈ H.node x}

/-- HOL `set_of_exceptional_meeting_node`（`tame_defs.hl:54-56`）。 -/
def setOfExceptionalMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ 5 ≤ (H.face y).ncard ∧ y ∈ H.node x}

/-- HOL `set_of_face_meeting_node`（`tame_defs.hl:58-60`）。 -/
def setOfFaceMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    Set (Set α) :=
  {F | ∃ y ∈ H.darts, F = H.face y ∧ y ∈ H.node x}

/-- HOL `type_of_node`（`tame_defs.hl:62-66`）；`CARD` ↦ `Set.ncard`。 -/
noncomputable def typeOfNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    ℕ × ℕ × ℕ :=
  ((setOfTrianglesMeetingNode H x).ncard,
    (setOfQuadrilateralsMeetingNode H x).ncard,
    (setOfExceptionalMeetingNode H x).ncard)

/-- HOL `adm_1`（`tame_defs.hl:115-116`）。 -/
def Adm1 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ) : Prop :=
  ∀ x ∈ H.darts, dTame (H.face x).ncard ≤ w (H.face x)

/-! ### 1b. Tame Predicates (`tame_defs.hl`:146–166) -/

/-- HOL `tame_4`（`tame_defs.hl:146`）。 -/
def Tame4 {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop := NoLoops H
/-- HOL `tame_5a`（`tame_defs.hl:148`）。 -/
def Tame5a {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop := H.IsNoDoubleJoins
/-- HOL `tame_8`（`tame_defs.hl:153-154`）。 -/
def Tame8 {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop := 3 ≤ H.numberOfFaces
/-- HOL `tame_9a`（`tame_defs.hl:156-158`）。 -/
def Tame9a {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ x ∈ H.darts, 3 ≤ (H.face x).ncard ∧ (H.face x).ncard ≤ 6
/-- HOL `tame_10`（`tame_defs.hl:160-162`）。 -/
def Tame10 {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  H.numberOfNodes = 13 ∨ H.numberOfNodes = 14 ∨ H.numberOfNodes = 15
/-- HOL `tame_11a`（`tame_defs.hl:164-166`）。 -/
def Tame11a {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  ∀ x ∈ H.darts, 3 ≤ (H.node x).ncard
/-! ## 2. Dart-Layer Expansion of `hypermap_of_fan` (`hypermap_and_fan.hl`) -/

/-- HOL `COMPONENTS_HYPERMAP_OF_FAN`（`fan/hypermap_and_fan.hl:495-499`）的
Lean 折算形：dart 集等式 + e/n/f 三映射在 dart 上逐点等于
`e/n/f_fan_pair`。偏差注记：HOL 结论第一项 `dart (hypermap_of_fan (V,E)) =
dart_of_fan (V,E)`；Lean `hypermapOfFan` 的 dart 集按构造为
`dart1_of_fan`（不含孤立 dart `(v,v)`，Assembly §1b 注记），孤立点情形
`dart_of_fan = dart1_of_fan ∪ {(v,v)}` 在 contravening 语境（无孤立点）下
重合。 -/
theorem COMPONENTS_HYPERMAP_OF_FAN (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) :
    (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E ∧
      ∀ d ∈ dart1OfFan V E,
        (hypermapOfFanTl V E hfan).edgeMap d = eFanPair V E d ∧
        (hypermapOfFanTl V E hfan).nodeMap d = nFanPair 0 V E d ∧
        (hypermapOfFanTl V E hfan).faceMap d = fFanPair 0 V E d := by
  refine ⟨(finite_dart1_fan hfan).coe_toFinset, fun d hd => ?_⟩
  have hmem : d ∈ (finite_dart1_fan hfan).toFinset :=
    (Set.Finite.mem_toFinset (finite_dart1_fan hfan)).mpr hd
  simp only [hypermapOfFanTl, hypermapOfFan, extendPerm, Equiv.ofBijective_apply]
  exact ⟨if_pos hmem, if_pos hmem, if_pos hmem⟩

/-! ### 2b. Pointwise Dart-Layer Formulas on `dart1OfFan` -/
section DartLayer
variable {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}

/-- dart 集（Set 折算）。 -/
theorem dartsTl_coe :
    (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E :=
  (COMPONENTS_HYPERMAP_OF_FAN V E hfan).1

/-- dart 集成员（Finset 形）。 -/
theorem mem_dartsTl {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    d ∈ (hypermapOfFanTl V E hfan).darts :=
  (finite_dart1_fan hfan).mem_toFinset.mpr hd

/-- dart 集成员 → dart1。 -/
theorem dartsTl_mem {d : V3 × V3} (hd : d ∈ (hypermapOfFanTl V E hfan).darts) :
    d ∈ dart1OfFan V E := by
  have : d ∈ (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) := hd
  rwa [dartsTl_coe] at this

/-- `edgeMap` 在 dart1 上 = `eFanPair`。 -/
theorem edgeMapTl_apply {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).edgeMap d = eFanPair V E d :=
  ((COMPONENTS_HYPERMAP_OF_FAN V E hfan).2 d hd).1

/-- `nodeMap` 在 dart1 上 = `nFanPair`。 -/
theorem nodeMapTl_apply {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).nodeMap d = nFanPair 0 V E d :=
  ((COMPONENTS_HYPERMAP_OF_FAN V E hfan).2 d hd).2.1

/-- `faceMap` 在 dart1 上 = `fFanPair`。 -/
theorem faceMapTl_apply {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).faceMap d = fFanPair 0 V E d :=
  ((COMPONENTS_HYPERMAP_OF_FAN V E hfan).2 d hd).2.2

/-- 轨道外恒等（e/n/f 三映射；`extendPerm` 的 `res` 构造）。 -/
theorem edgeMapTl_of_notMem {d : V3 × V3} (hd : d ∉ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).edgeMap d = d := by
  simp only [hypermapOfFanTl, hypermapOfFan, extendPerm, Equiv.ofBijective_apply]
  exact if_neg (fun hmem => hd (by simpa using hmem))

/-- edge-轨道的显式形态：iterates 只在 `{d, eFanPair d}` 中取值。 -/
theorem edgeMapTl_iterate (d : V3 × V3) (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (hypermapOfFanTl V E hfan).edgeMap^[k] d = d ∨
      (hypermapOfFanTl V E hfan).edgeMap^[k] d = eFanPair V E d := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · rw [Function.iterate_succ_apply', h, edgeMapTl_apply hd]
      exact Or.inr rfl
    · have hmem : eFanPair V E d ∈ dart1OfFan V E := eFanPair_mem_dart1 hd
      rw [Function.iterate_succ_apply', h, edgeMapTl_apply hmem, eFanPair_sq d hd]
      exact Or.inl rfl

/-- node-轨道的显式形态：`(nodeMap^[k]) (v,w) = (v, σ_v^[k] w)`
（HOL `NODE_HYPERMAP_OF_FAN` 的 iterate 形）。 -/
theorem nodeMapTl_iterate {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (hypermapOfFanTl V E hfan).nodeMap^[k] d =
      (d.1, (sigmaFan 0 V E d.1)^[k] d.2) := by
  have hmem : ∀ j : ℕ, (d.1, (sigmaFan 0 V E d.1)^[j] d.2) ∈ dart1OfFan V E := by
    intro j
    simp only [dart1OfFan, Set.mem_setOf_eq]
    have he : {d.1, d.2} ∈ E := hd
    exact (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr
      (image_power_map_points (x := 0) hfan he j)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nodeMapTl_apply (hmem k), nFanPair,
      Function.iterate_succ_apply']

/-- node-轨道各点仍在 dart1（`nodeMapTl_iterate` 的成员性部分）。 -/
theorem nodeIterateTl_mem {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) (k : ℕ) :
    (d.1, (sigmaFan 0 V E d.1)^[k] d.2) ∈ dart1OfFan V E := by
  simp only [dart1OfFan, Set.mem_setOf_eq]
  have he : {d.1, d.2} ∈ E := hd
  exact (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr
    (image_power_map_points (x := 0) hfan he k)

/-- 轨道外 iterates 恒等（任一映射）。 -/
theorem iterate_of_notMemTl {d : V3 × V3} (hd : d ∉ dart1OfFan V E) (k : ℕ)
    (f : (V3 × V3) → (V3 × V3)) (hf : ∀ z, z ∉ dart1OfFan V E → f z = z) :
    (f^[k]) d = d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hf d hd]

end DartLayer

/-! ### 2c. Surrounded Vertex Counting (`hypermap_and_fan.hl` & `tame_general.hl`) -/
section SurroundedCount
variable {V : Set V3} {E : Set (Set V3)}

/-- HOL `DART_EXISTS`（hypermap_and_fan.hl:542）。 -/
theorem DART_EXISTS_TL (hfan : FAN 0 V E) (v : V3) (hv : v ∈ V) :
    ∃ w : V3, (v, w) ∈ dartOfFan V E := by
  by_cases hsoe : setOfEdge v V E = ∅
  · refine ⟨v, Set.mem_union_left _ ?_⟩
    show (v, v).1 = (v, v).2 ∧ (v, v).1 ∈ V ∧ setOfEdge (v, v).1 V E = ∅
    exact ⟨rfl, hv, hsoe⟩
  · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hsoe
    exact ⟨w, Set.mem_union_right _ ((properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw)⟩

/-- dart 的第一分量在 V 中（`dartOfFan` 两分支逐条）。 -/
theorem dartOfFan_fst_mem (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dartOfFan V E) :
    d.1 ∈ V := by
  rcases (Set.mem_union d _ _).mp hd with h | h
  · exact h.2.1
  · exact (FAN_in_setOfEdge 0 V E d.1 d.2 hfan h).1

/-- HOL `SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3`（hypermap_and_fan.hl:2155）：
surrounded 顶点的边集至少三元。HOL 证明经 SUM_AZIM_DART +
SUM_BOUND_LT_ALT；此处用 `sum_azims_eq_2pi`（TopologyFan，绕圈角和 = 2π）
+ surrounded 的逐 dart 严格上界 `< π`，对 `ncard ≤ 2` 归谬。 -/
theorem SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL (hfan : FAN 0 V E) {v : V3}
    (hv : v ∈ V) (hsurr : surroundedNode V E v) :
    3 ≤ (setOfEdge v V E).ncard := by
  by_contra hcon
  push_neg at hcon
  -- 取 dart (v,w)
  obtain ⟨w, hw⟩ := DART_EXISTS_TL hfan v hv
  have hs : azimDart V E (v, w) < Real.pi := hsurr (v, w) hw rfl
  have hvw : v ≠ w := by
    intro heq
    subst heq
    have h2pi : azimDart V E (v, v) = 2 * Real.pi := by simp [azimDart]
    rw [h2pi] at hs
    linarith [Real.pi_pos]
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rcases (Set.mem_union _ _ _).mp hw with h | h
    · exact absurd h.out.1 hvw
    · exact h
  have hwE : {v, w} ∈ E := hd1
  have hw_soe : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hwE
  by_cases hsingle : setOfEdge v V E = {w}
  · -- 唯一邻居：azim_dart = 2π ≮ π
    have hnc : (setOfEdge v V E).ncard = 1 := by rw [hsingle, Set.ncard_singleton]
    have h2pi : azimDart V E (v, w) = 2 * Real.pi := by
      simp only [azimDart, if_neg hvw]
      show (if (setOfEdge v V E).ncard > 1 then
          azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi) = 2 * Real.pi
      exact if_neg (show ¬((setOfEdge v V E).ncard > 1) from by rw [hnc]; omega)
    linarith [Real.pi_pos]
  · -- ncard = 2：绕圈角和 2π = 两项各 < π 之和，矛盾
    have h2 : (setOfEdge v V E).ncard = 2 := by
      have hle := two_le_ncard_of_ne hfan hwE hsingle
      omega
    have hsum := sum_azims_eq_2pi (x := 0) hfan hwE hsingle
    rw [h2, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    -- 两项角增量各等于 azimDart 且 < π
    have hu1 : (sigmaFan 0 V E v)^[1] w ∈ setOfEdge v V E :=
      iterates_mem_setOfEdge hfan v w hw_soe 1
    have hvne1 : v ≠ (sigmaFan 0 V E v)^[1] w :=
      edge_ne_of_fan hfan ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hu1)
    have hmem1 : (v, (sigmaFan 0 V E v)^[1] w) ∈ dart1OfFan V E :=
      (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hu1
    have hlt1 : azimDart V E (v, (sigmaFan 0 V E v)^[1] w) < Real.pi :=
      hsurr _ (Set.mem_union_right _ hmem1) rfl
    have hgt : (setOfEdge v V E).ncard > 1 := by rw [h2]; decide
    have hdrt : ∀ u : V3, v ≠ u → azimDart V E (v, u) = azimFan 0 V E v u := by
      intro u hne
      show (if (v, u).1 = (v, u).2 then 2 * Real.pi else azimFan 0 V E (v, u).1 (v, u).2) =
        azimFan 0 V E v u
      rw [if_neg hne]
    have e0 : azimIfan 0 V E v w 0 = azimDart V E (v, w) := by
      show azim 0 v w (sigmaFan 0 V E v w) = azimDart V E (v, w)
      rw [hdrt w hvw]
      show azim 0 v w (sigmaFan 0 V E v w) =
        if (setOfEdge v V E).ncard > 1 then
          azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi
      rw [if_pos hgt]
    have e1 : azimIfan 0 V E v w 1 = azimDart V E (v, (sigmaFan 0 V E v)^[1] w) := by
      show azim 0 v ((sigmaFan 0 V E v)^[1] w)
          (sigmaFan 0 V E v ((sigmaFan 0 V E v)^[1] w)) =
        azimDart V E (v, (sigmaFan 0 V E v)^[1] w)
      rw [hdrt _ hvne1]
      show azim 0 v ((sigmaFan 0 V E v)^[1] w)
          (sigmaFan 0 V E v ((sigmaFan 0 V E v)^[1] w)) =
        if (setOfEdge v V E).ncard > 1 then
          azim 0 v ((sigmaFan 0 V E v)^[1] w)
            (sigmaFan 0 V E v ((sigmaFan 0 V E v)^[1] w)) else 2 * Real.pi
      rw [if_pos hgt]
    rw [e0, e1] at hsum
    linarith

/-- node-轨道的集合形态：`node H d = (d.1, ·) '' setOfEdge d.1 V E`
（HOL `NODE_HYPERMAP_OF_FAN` + `FAN_NODE_EQ_lemma` 的核心）。 -/
theorem nodeTl_eq_image (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFanTl V E hfan).node d = (fun y => (d.1, y)) '' setOfEdge d.1 V E := by
  ext y
  constructor
  · intro hy
    have hy' : ∃ k : ℕ, ((hypermapOfFanTl V E hfan).nodeMap ^ k) d = y := by
      simpa [Hypermap.node, orbitMap] using hy
    obtain ⟨k, hk⟩ := hy'
    rw [Equiv.Perm.coe_pow, nodeMapTl_iterate hd] at hk
    show y ∈ (fun y => (d.1, y)) '' setOfEdge d.1 V E
    exact (Set.mem_image (fun y => (d.1, y)) (setOfEdge d.1 V E) y).mpr
      ⟨(sigmaFan 0 V E d.1)^[k] d.2, image_power_map_points (x := 0) hfan hd k, hk⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (Set.mem_image (fun y => (d.1, y)) (setOfEdge d.1 V E) y).mp hy
    have hzo : z ∈ setOfOrbitsPointsFan 0 V E d.1 d.2 := by
      rw [orbit_eq_setOfEdge hfan hd]
      exact hz
    obtain ⟨k, hk⟩ := hzo
    rw [Hypermap.node, orbitMap, Set.mem_setOf_eq]
    refine ⟨k, ?_⟩
    rw [Equiv.Perm.coe_pow, nodeMapTl_iterate hd, ← hk]

/-- HOL `SURROUNDED_IMP_CARD_NODE_GE_3`（hypermap_and_fan.hl:2255）：
surrounded 顶点的节点轨道至少三元。 -/
theorem SURROUNDED_IMP_CARD_NODE_GE_3_TL (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) (hsurr : surroundedNode V E d.1) :
    3 ≤ ((hypermapOfFanTl V E hfan).node d).ncard := by
  rw [nodeTl_eq_image hfan hd,
    Set.InjOn.ncard_image (fun a _ b _ h => congrArg Prod.snd h)]
  exact SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan
    (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).1 hsurr

end SurroundedCount


/-! ## 3. `lp_fan` Support Lemmas (`formal_lp/hypermap/ineqs`) -/

/-- HOL `contravening_lp_fan` 的 FAN-前提形（lp_ineqs_proofs-compiled.hl
section Contravening 的 `fanV` 显式化）：除 `CONTRAVENING_FAN` 一步外逐合取
落地——fully_surrounded（`CONTRAVENING_IMP_FULLY_SURROUNDED`，经
`contravening` 的 surrounded 合取 + dart 第一分量归属）+ 2.52 算术
（`IN_ESTD`：dist ≤ 2*h0 = 2.52 + 归谬）。 -/
theorem contravening_lp_fan_of_fan (V : Set V3) (hfan : FAN 0 V (ESTD V))
    (hc : Contravening V) : LpFan V (ESTD V) := by
  have hfs : FullySurrounded V (ESTD V) := fun d hd =>
    hc.2.2.2.2.2.1 d.1 (dartOfFan_fst_mem hfan hd) d hd rfl
  refine ⟨hfan, hfs, ?_, hc.2.1, hc.1⟩
  intro v w hv hw hvw hne
  by_contra hcon
  push_neg at hcon
  have h20 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  exact hne ⟨v, w, rfl, hv, hw, hvw, by linarith⟩

/-! ### 3a. Perimeter Bound Assembly Kit (`lp_main_estimate` `PerimeterBound`) -/

/-- setSum 沿单射像的换元（HOL `SUM_IMAGE` 内容）。前向阻塞副本：正本
`p6g_img_sum_injOn`（本文件 §3b，位于本节之后），同文件禁前向引用，
故按本文件既有约定携逐字副本；后续文件序调整时删除本件并回引正本去重。 -/
private theorem perimSumImageInjOn {α β : Type*} [DecidableEq β] {s : Set α}
    (hs : s.Finite) {φ : α → β} (hφ : Set.InjOn φ s) (g : β → ℝ) :
    setSum (φ '' s) g = setSum s (fun x => g (φ x)) := by
  have hfin : (φ '' s).Finite := hs.image φ
  rw [setSum, setSum, dif_pos hfin, dif_pos hs]
  refine (Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_).symm
  · intro x hx
    exact (Set.Finite.mem_toFinset hfin).mpr
      ⟨x, (Set.Finite.mem_toFinset hs).mp hx, rfl⟩
  · intro x hx y hy heq
    exact hφ ((Set.Finite.mem_toFinset hs).mp hx) ((Set.Finite.mem_toFinset hs).mp hy) heq
  · intro y hy
    obtain ⟨x, hx, hex⟩ := (Set.mem_image φ s y).mp
      ((Set.Finite.mem_toFinset hfin).mp hy)
    exact ⟨x, (Set.Finite.mem_toFinset hs).mpr hx, hex⟩
  · intro x hx
    rfl

/-- HOL `face_eq_image_rho_node1`（`lp_main_estimate-compiled.hl:1494-1512`，
OneFace 节 finalized 形）的 Lean 折算：
`f = IMAGE (\\v. v, rho_node1 f v) (v_prime V f)`。HOL 前提为节假设 `local`
（local_fan (v',e',f)）；经 `localFan_p2.of_LocalFan_noIso` 下潜 p2 世界，
由 `WRGCVDR_BIJ` 供给 `DETER_RHO_NODE`（fst 单射定 ρ）与 `v_prime` 内容。
LA1 `rhoNode1` 与 LA2 `rhoNode1_p2` 同为 `Classical.epsilon` 构造（defeq）。 -/
theorem perimFaceEqImageRhoNode1 (V : Set V3) (E : Set (Set V3))
    (f : Set (V3 × V3))
    (hloc : LocalFan (vPrime_p2 V f) (ePrime_p2 E f) f)
    (hhedge : ∀ v ∈ vPrime_p2 V f, ∃ w, {v, w} ∈ ePrime_p2 E f) :
    f = (fun v : V3 => (v, rhoNode1 f v)) '' vPrime_p2 V f := by
  have hp2 : localFan_p2 (vPrime_p2 V f) (ePrime_p2 E f) f :=
    localFan_p2.of_LocalFan_noIso hloc hhedge
  obtain ⟨hmapsto, hinj, -⟩ := WRGCVDR_BIJ hp2
  -- DETER_RHO_NODE 内容：面上 dart 第二分量由 fst 单射唯一确定 ρ
  have hdeter : ∀ v w : V3, (v, w) ∈ f → rhoNode1 f v = w := by
    intro v w hw
    have hmem : (v, rhoNode1 f v) ∈ f :=
      Classical.epsilon_spec (p := fun x : V3 => (v, x) ∈ f) ⟨w, hw⟩
    exact (congrArg Prod.snd (hinj hw hmem rfl)).symm
  refine Set.ext fun d => ?_
  rcases d with ⟨v, w⟩
  constructor
  · intro hw
    refine ⟨v, ?_, ?_⟩
    · exact hmapsto hw
    · exact congrArg (fun x : V3 => (v, x)) (hdeter v w hw)
  · intro hd
    obtain ⟨x, hx, hd_eq⟩ := hd
    obtain ⟨w0, hw0⟩ := hx.2
    have hmem : ((fun v : V3 => (v, rhoNode1 f v)) x) ∈ f :=
      Classical.epsilon_spec (p := fun y : V3 => (x, y) ∈ f) ⟨w0, hw0⟩
    rwa [hd_eq] at hmem

/-- HOL `sum_face_rho_node1`（`lp_main_estimate-compiled.hl:1514-1520`，
OneFace 节 finalized 形）的 Lean 折算，取主用形 `h = fun d => arcV 0 d.1 d.2`
（周长和）。`hfin` 为 Lean `setSum` 折算所需（HOL `SUM_IMAGE` 对有限集天然
有限；面 = 超映射轨道，有限性由 `orbitMap_finite` 供给）。 -/
theorem perimSumFaceArc (V : Set V3) (E : Set (Set V3))
    (f : Set (V3 × V3))
    (hloc : LocalFan (vPrime_p2 V f) (ePrime_p2 E f) f)
    (hhedge : ∀ v ∈ vPrime_p2 V f, ∃ w, {v, w} ∈ ePrime_p2 E f)
    (hfin : f.Finite) :
    setSum f (fun d => arcV 0 d.1 d.2)
      = setSum (vPrime_p2 V f) (fun v => arcV 0 v (rhoNode1 f v)) := by
  have hinj : Set.InjOn (fun v : V3 => (v, rhoNode1 f v)) (vPrime_p2 V f) :=
    fun _ _ _ _ h => congrArg Prod.fst h
  have hfinV : (vPrime_p2 V f).Finite := by
    refine Set.Finite.subset (hfin.image Prod.fst) ?_
    intro v hv
    obtain ⟨w, hw⟩ := hv.2
    exact ⟨(v, w), hw, rfl⟩
  conv_lhs => rw [perimFaceEqImageRhoNode1 V E f hloc hhedge]
  rw [perimSumImageInjOn hfinV hinj (fun d => arcV 0 d.1 d.2)]

/-! ### 3b. Support Kit for `sum_tauVEF_upper_bound` -/

/-! Local orbit-partition and `HRXEFDM` helper lemmas used in `sum_tauVEF_upper_bound`. -/

/-- 前向阻塞副本：`setSum_setOfOrbits`（§7a）。 -/
private theorem p6g_orbit_partition {α : Type*} [DecidableEq α] (D : Finset α)
    (f : Equiv.Perm α) (hf : PermutesOn f D) (g : α → ℝ) :
    setSum (setOfOrbits D f) (fun o => setSum o g) = setSum (↑D : Set α) g := by
  classical
  have hFO : (setOfOrbits D f).Finite := setOfOrbits_finite D f
  set S : Finset (Set α) := hFO.toFinset with hSdef
  have hmemS : ∀ o ∈ S, o ∈ setOfOrbits D f := by
    intro o ho
    exact (Set.Finite.mem_toFinset hFO).mp (Finset.mem_coe.mp ho)
  have hdisj : (↑S : Set (Set α)).PairwiseDisjoint
      (fun o : Set α => if h : o.Finite then h.toFinset else ∅) := by
    intro o₁ h₁ o₂ h₂ hne
    obtain ⟨x, hx, rfl⟩ := hmemS o₁ h₁
    obtain ⟨y, hy, rfl⟩ := hmemS o₂ h₂
    rcases orbitMap_disjoint_or_eq hf x y with hd | he
    · refine Finset.disjoint_left.mpr ?_
      intro a ha hab
      simp only [dif_pos (orbitMap_finite hf x), dif_pos (orbitMap_finite hf y)] at ha hab
      have hm : a ∈ (orbitMap f x ∩ orbitMap f y : Set α) :=
        ⟨(Set.Finite.mem_toFinset (orbitMap_finite hf x)).mp ha,
          (Set.Finite.mem_toFinset (orbitMap_finite hf y)).mp hab⟩
      rw [hd] at hm
      exact absurd hm (by simp)
    · exact absurd he hne
  have hinner : ∀ o ∈ S, setSum o g
      = ∑ y ∈ (fun o : Set α => if h : o.Finite then h.toFinset else ∅) o, g y := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := hmemS o ho
    rw [setSum, dif_pos (orbitMap_finite hf x)]
    simp only [dif_pos (orbitMap_finite hf x)]
  have huni : (S.biUnion (fun o : Set α => if h : o.Finite then h.toFinset else ∅) : Finset α)
      = D := by
    ext y
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨o, ho, hyo⟩
      obtain ⟨x, hx, rfl⟩ := hmemS o ho
      simp only [dif_pos (orbitMap_finite hf x)] at hyo
      have hyD : y ∈ (orbitMap f x : Set α) :=
        (Set.Finite.mem_toFinset (orbitMap_finite hf x)).mp hyo
      have hsub := orbitMap_subset_of_permutesOn hf hx hyD
      simpa using hsub
    · intro hy
      refine ⟨orbitMap f y, ?_, ?_⟩
      · rw [hSdef]
        exact Set.Finite.mem_toFinset hFO |>.mpr ⟨y, by simpa using hy, rfl⟩
      · simp only [dif_pos (orbitMap_finite hf y)]
        exact (Set.Finite.mem_toFinset (orbitMap_finite hf y)).mpr
          (pow_apply_mem_orbitMap f 0 y)
  have hstep : ∑ o ∈ S,
      ∑ y ∈ (fun o : Set α => if h : o.Finite then h.toFinset else ∅) o, g y
      = ∑ y ∈ D, g y := by
    rw [← huni]
    exact (Finset.sum_biUnion (t := fun (o : Set α) => if h : o.Finite then h.toFinset else ∅)
      (f := fun y => g y) hdisj).symm
  have hD : Set.Finite.toFinset D.finite_toSet = D := by ext y; simp
  rw [setSum, setSum, dif_pos hFO, dif_pos D.finite_toSet, hD, ← hSdef]
  rw [Finset.sum_congr rfl (fun o ho => hinner o ho)]
  exact hstep

/-- 前向阻塞副本：`setSum_image_injOn`（§7a）。 -/
private theorem p6g_img_sum_injOn {α β : Type*} [DecidableEq β] {s : Set α} (hs : s.Finite)
    {φ : α → β} (hφ : Set.InjOn φ s) (g : β → ℝ) :
    setSum (φ '' s) g = setSum s (fun x => g (φ x)) := by
  have hfin : (φ '' s).Finite := hs.image φ
  rw [setSum, setSum, dif_pos hfin, dif_pos hs]
  refine (Finset.sum_bij (fun x _ => φ x) ?_ ?_ ?_ ?_).symm
  · intro x hx
    exact (Set.Finite.mem_toFinset hfin).mpr
      ⟨x, (Set.Finite.mem_toFinset hs).mp hx, rfl⟩
  · intro x hx y hy heq
    exact hφ ((Set.Finite.mem_toFinset hs).mp hx) ((Set.Finite.mem_toFinset hs).mp hy) heq
  · intro y hy
    obtain ⟨x, hx, hex⟩ := (Set.mem_image φ s y).mp
      ((Set.Finite.mem_toFinset hfin).mp hy)
    exact ⟨x, (Set.Finite.mem_toFinset hs).mpr hx, hex⟩
  · intro x hx
    rfl

/-- 前向阻塞副本：`azimDart_iterate_eq`（§4b）。 -/
private theorem p6g_azimDart_iterate_eq (hfan : FAN 0 V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hcard1 : 1 < (setOfEdge v V E).ncard) (i : ℕ)
    (hin : i < (setOfEdge v V E).ncard) :
    azimDart V E (v, (sigmaFan 0 V E v)^[i] u) = azimIfan 0 V E v u i := by
  have hvw : v ≠ (sigmaFan 0 V E v)^[i] u := by
    have he : {v, (sigmaFan 0 V E v)^[i] u} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr
        (iterates_mem_setOfEdge hfan v u
          ((properties_of_setOfEdge_fan 0 V E v u hfan).mp hvu) i)
    exact edge_ne_of_fan hfan he
  show (if (v, _).1 = (v, _).2 then 2 * Real.pi
      else azimFan 0 V E (v, _).1 (v, _).2) = azimIfan 0 V E v u i
  rw [if_neg hvw]
  show (if (setOfEdge v V E).ncard > 1 then
      azim 0 v ((sigmaFan 0 V E v)^[i] u) (sigmaFan 0 V E v ((sigmaFan 0 V E v)^[i] u))
    else 2 * Real.pi) = azim 0 v ((sigmaFan 0 V E v)^[i] u)
      ((sigmaFan 0 V E v)^[i + 1] u)
  rw [if_pos hcard1, Function.iterate_succ_apply']

/-- 前向阻塞副本：`node_sum_azim`（§7b NodeSum）。 -/
private theorem p6g_node_sum_azim (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    setSum ((hypermapOfFanTl V E hfan).node d) (fun y => azimDart V E y)
      = 2 * Real.pi := by
  set H := hypermapOfFanTl V E hfan with hHdef
  rcases Nat.lt_or_ge (setOfEdge d.1 V E).ncard 2 with h1 | h2
  · -- card(soe d.1) ≤ 1：card = 1，node d = {d}，azimDart d = 2π
    have hdm : d.2 ∈ setOfEdge d.1 V E := (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hd).2.2.1
    have hpos : 0 < (setOfEdge d.1 V E).ncard :=
      Iff.mpr (Set.ncard_pos (hs := remark_finite_fan1 d.1 V E hfan.2.2.1.1)) ⟨d.2, hdm⟩
    have hcard1 : (setOfEdge d.1 V E).ncard = 1 := by omega
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard1
    have hx2 : x = d.2 := by
      have h2' : d.2 ∈ setOfEdge d.1 V E := hdm
      rw [hx] at h2'
      exact (Set.mem_singleton_iff.mp h2').symm
    have hsoe : setOfEdge d.1 V E = {d.2} := by rw [hx, hx2]
    have hnode : H.node d = {d} := by
      rw [nodeTl_eq_image hfan hd, hsoe, Set.image_singleton]
    have hncard1 : ¬ ((setOfEdge d.1 V E).ncard > 1) := by
      rw [hsoe, Set.ncard_singleton]
      simp
    have hazim : azimDart V E d = 2 * Real.pi := by
      show (if d.1 = d.2 then 2 * Real.pi
        else if (setOfEdge d.1 V E).ncard > 1 then
          azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2)
        else 2 * Real.pi) = 2 * Real.pi
      rw [if_neg (edge_ne_of_fan hfan hd), if_neg hncard1]
    rw [hnode, setSum, dif_pos (Set.finite_singleton d), Set.Finite.toFinset_singleton,
      Finset.sum_singleton]
    exact hazim
  · -- card ≥ 2：σ-循环双射 + sum_azims_eq_2pi
    have hne_u : setOfEdge d.1 V E ≠ {d.2} := by
      intro he
      rw [he, Set.ncard_singleton] at h2
      omega
    have hdE : {d.1, d.2} ∈ E := hd
    have hfin : (H.node d).Finite := orbitMap_finite H.nodeMap_permutes d
    have step1 : (∑ i ∈ Finset.range (setOfEdge d.1 V E).ncard,
          azimDart V E (d.1, (sigmaFan 0 V E d.1)^[i] d.2))
        = setSum (H.node d) (fun y => azimDart V E y) := by
      rw [setSum, dif_pos hfin]
      refine Finset.sum_bij (fun i _ => (d.1, (sigmaFan 0 V E d.1)^[i] d.2)) ?_ ?_ ?_ ?_
      · intro i hi
        have hmem : (d.1, (sigmaFan 0 V E d.1)^[i] d.2) ∈ H.node d := by
          have h1' : H.nodeMap^[i] d = (d.1, (sigmaFan 0 V E d.1)^[i] d.2) :=
            nodeMapTl_iterate hd i
          rw [← h1']
          exact pow_apply_mem_orbitMap H.nodeMap i d
        exact (Set.Finite.mem_toFinset hfin).mpr hmem
      · intro i hi j hj heq
        have hin : i < (setOfEdge d.1 V E).ncard := Finset.mem_range.mp hi
        have hjn : j < (setOfEdge d.1 V E).ncard := Finset.mem_range.mp hj
        simp only [Prod.mk.injEq] at heq
        rcases lt_trichotomy i j with hlt | heqi | hgt
        · exact absurd heq.2.symm (cyclic_power_sigmaFan 0 V E hfan hdE j i hjn hlt)
        · exact heqi
        · exact absurd heq.2 (cyclic_power_sigmaFan 0 V E hfan hdE i j hin hgt)
      · intro y hy
        have hyn : y ∈ H.node d := (Set.Finite.mem_toFinset hfin).mp hy
        simp only [Hypermap.node, orbitMap, Set.mem_setOf_eq] at hyn
        obtain ⟨n, hn⟩ := hyn
        rw [Equiv.Perm.coe_pow] at hn
        rw [nodeMapTl_iterate hd n] at hn
        have hsoe : (sigmaFan 0 V E d.1)^[n] d.2 ∈ setOfEdge d.1 V E :=
          iterates_mem_setOfEdge hfan d.1 d.2
            ((properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hdE) n
        obtain ⟨j, hj, hj_eq⟩ := iterates_mem_sigmaFan hfan hdE hsoe
        refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
        rw [hj_eq]
        exact hn
      · intro i hi
        rfl
    have step2 : (∑ i ∈ Finset.range (setOfEdge d.1 V E).ncard,
          azimDart V E (d.1, (sigmaFan 0 V E d.1)^[i] d.2))
        = (∑ i ∈ Finset.range (setOfEdge d.1 V E).ncard, azimIfan 0 V E d.1 d.2 i) :=
      Finset.sum_congr rfl (fun i hi =>
        p6g_azimDart_iterate_eq hfan hdE (by omega) i (Finset.mem_range.mp hi))
    calc setSum (H.node d) (fun y => azimDart V E y)
        = ∑ i ∈ Finset.range (setOfEdge d.1 V E).ncard,
            azimDart V E (d.1, (sigmaFan 0 V E d.1)^[i] d.2) := step1.symm
      _ = ∑ i ∈ Finset.range (setOfEdge d.1 V E).ncard, azimIfan 0 V E d.1 d.2 i := step2
      _ = 2 * Real.pi := sum_azims_eq_2pi hfan hdE hne_u

/-- 前向阻塞副本：`node_sum_azim_lmfun`（§7b）。 -/
private theorem p6g_node_sum_azim_lmfun (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    setSum ((hypermapOfFanTl V E hfan).node d)
        (fun y => azimDart V E y * lmfun (hDart_p2 y))
      = 2 * Real.pi * lmfun (hDart_p2 d) := by
  set H := hypermapOfFanTl V E hfan with hHdef
  have hfin : (H.node d).Finite := orbitMap_finite H.nodeMap_permutes d
  have hconst : ∀ y ∈ H.node d, lmfun (hDart_p2 y) = lmfun (hDart_p2 d) := by
    intro y hy
    rw [nodeTl_eq_image hfan hd] at hy
    obtain ⟨q, hq, hyq⟩ := hy
    have hy1 : y.1 = d.1 := by rw [← hyq]
    show lmfun (‖y.1‖ / 2) = lmfun (‖d.1‖ / 2)
    rw [hy1]
  calc setSum (H.node d) (fun y => azimDart V E y * lmfun (hDart_p2 y))
      = setSum (H.node d) (fun y => azimDart V E y * lmfun (hDart_p2 d)) := by
        rw [setSum, setSum, dif_pos hfin, dif_pos hfin]
        exact Finset.sum_congr rfl (fun y hy => by
          rw [hconst y ((Set.Finite.mem_toFinset hfin).mp hy)])
    _ = setSum (H.node d) (fun y => azimDart V E y) * lmfun (hDart_p2 d) := by
        rw [setSum, setSum, dif_pos hfin, dif_pos hfin, Finset.sum_mul]
    _ = 2 * Real.pi * lmfun (hDart_p2 d) := by rw [p6g_node_sum_azim hfan hd]

/-- 前向阻塞副本：`HRXEFDM_lemma1`（§7b）。 -/
private theorem p6g_hrxefdm (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (hns : ∀ v ∈ V, (setOfEdge v V E).Nonempty) :
    setSum (hypermapOfFanTl V E hfan).faceSet
        (fun o => setSum o (fun x => azimDart V E x * lmfun (hDart_p2 x)))
      = 2 * Real.pi * scriptL V := by
  classical
  set H := hypermapOfFanTl V E hfan with hHdef
  have hVfin : V.Finite := hfan.2.2.1.1
  have hex : ∀ v : V3, v ∈ V → ∃ w, (v, w) ∈ dart1OfFan V E := by
    intro v hv
    obtain ⟨w, hw⟩ := hns v hv
    exact ⟨w, (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw⟩
  set dd : V3 → V3 × V3 :=
    fun v => if h : v ∈ V then (v, Classical.choose (hex v h)) else (v, v) with hdddef
  have hdd : ∀ v : V3, v ∈ V → dd v ∈ dart1OfFan V E := by
    intro v hv
    simp only [hdddef, dif_pos hv]
    exact Classical.choose_spec (hex v hv)
  have hddfst : ∀ v : V3, v ∈ V → (dd v).1 = v := by
    intro v hv
    simp only [hdddef, dif_pos hv]
  have himg : H.nodeSet = (fun v : V3 => H.node (dd v)) '' V := by
    ext S
    constructor
    · intro hS
      obtain ⟨d, hd, rfl⟩ := hS.out
      have hvV : d.1 ∈ V := (FAN_in_setOfEdge 0 V E d.1 d.2 hfan (dartsTl_mem hd)).1
      refine ⟨d.1, hvV, ?_⟩
      show H.node (dd d.1) = H.node d
      rw [nodeTl_eq_image hfan (dartsTl_mem hd), nodeTl_eq_image hfan (hdd d.1 hvV),
        hddfst d.1 hvV]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨dd v, mem_dartsTl (hdd v hv),
        (by rfl : orbitMap H.nodeMap (dd v) = (fun v : V3 => H.node (dd v)) v)⟩
  have hinj : Set.InjOn (fun v : V3 => H.node (dd v)) V := by
    intro v hv w hw heq
    simp only [] at heq
    have hmem0 : dd v ∈ H.node (dd v) := mem_orbitMap_self H.nodeMap (dd v)
    rw [nodeTl_eq_image hfan (hdd v hv)] at hmem0
    simp only [Set.mem_image, Set.mem_setOf_eq] at hmem0
    obtain ⟨q, hq, hprod⟩ := hmem0
    rw [hddfst v hv] at hq
    have hddv : dd v = (v, q) := by rw [hprod.symm, hddfst v hv]
    rw [hddv] at heq
    have hmq : (v, q) ∈ H.node (dd w) := by
      rw [← heq, nodeTl_eq_image hfan (by rw [← hddv]; exact hdd v hv)]
      exact ⟨q, hq, rfl⟩
    rw [nodeTl_eq_image hfan (hdd w hw)] at hmq
    simp only [Set.mem_image, Set.mem_setOf_eq] at hmq
    obtain ⟨q2, hq2, hprod2⟩ := hmq
    injection hprod2 with h5 h6
    exact h5.symm.trans (hddfst w hw)
  calc setSum H.faceSet (fun o => setSum o (fun x => azimDart V E x * lmfun (hDart_p2 x)))
      = setSum (↑H.darts : Set (V3 × V3)) (fun x => azimDart V E x * lmfun (hDart_p2 x)) :=
        p6g_orbit_partition H.darts H.faceMap H.faceMap_permutes _
    _ = setSum H.nodeSet (fun o => setSum o (fun x => azimDart V E x * lmfun (hDart_p2 x))) :=
        (p6g_orbit_partition H.darts H.nodeMap H.nodeMap_permutes _).symm
    _ = setSum ((fun v : V3 => H.node (dd v)) '' V)
          (fun o => setSum o (fun x => azimDart V E x * lmfun (hDart_p2 x))) := by rw [himg]
    _ = setSum V (fun v => setSum (H.node (dd v))
          (fun x => azimDart V E x * lmfun (hDart_p2 x))) :=
        p6g_img_sum_injOn hVfin hinj _
    _ = setSum V (fun v => 2 * Real.pi * lmfun (hDart_p2 (dd v))) := by
        rw [setSum, setSum, dif_pos hVfin, dif_pos hVfin]
        exact Finset.sum_congr rfl (fun v hv => p6g_node_sum_azim_lmfun hfan
          (hdd v ((Set.Finite.mem_toFinset hVfin).mp hv)))
    _ = setSum V (fun v => 2 * Real.pi * lmfun (‖v‖ / 2)) := by
        rw [setSum, setSum, dif_pos hVfin, dif_pos hVfin]
        exact Finset.sum_congr rfl (fun v hv => by
          show 2 * Real.pi * lmfun (‖(dd v).1‖ / 2) = 2 * Real.pi * lmfun (‖v‖ / 2)
          rw [hddfst v ((Set.Finite.mem_toFinset hVfin).mp hv)])
    _ = 2 * Real.pi * setSum V (fun v => lmfun (‖v‖ / 2)) := by
        rw [setSum, setSum, dif_pos hVfin, dif_pos hVfin]
        exact (Finset.mul_sum _ _ _).symm
    _ = 2 * Real.pi * scriptL V := by rw [scriptL, dif_pos hVfin, setSum, dif_pos hVfin]

/-- 数值锚：`0 < sol0`（LocalAuto19.sol0Pos_p19 同款，仅用 Mathlib）。 -/
private theorem p6g_sol0_pos : (0 : ℝ) < sol0 := by
  have h2 : (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
  have h3 : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [h2]; exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h4 : Real.arccos (1 / 2) < Real.arccos (1 / 3) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have h5 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
  linarith

/-- 有限集上 `setSum` 与 finsum 的互译桥。 -/
private theorem p6g_setSum_finsum {α : Type*} [DecidableEq α] {s : Set α}
    (hs : s.Finite) (g : α → ℝ) : setSum s g = ∑ᶠ a ∈ s, g a := by
  rw [setSum, dif_pos hs]
  conv_rhs => rw [← hs.coe_toFinset, finsum_mem_coe_finset]

/-- HOL `fully_surrounded_imp_conforming`（add_triangle-compiled.hl:651）：
FAN + fully_surrounded 给 conformingFan。§4 `contraveningConformingTl` 同
模板——其 `surroundedNode` 输入由 `FullySurrounded` 逐 dart 直接弱化给出。 -/
theorem p6g_fullySurrounded_conforming (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E) :
    conformingFan 0 V E hfan := by
  have hsN : ∀ v ∈ V, surroundedNode V E v := fun v _ d hd _ => hsurr d hd
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V E).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hsN v hv)
  have hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard := fun v hv =>
    lt_of_lt_of_le (by omega) (hcard3 v hv)
  have hfan80 : fan80 0 V E := by
    intro v u he
    have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v u hfan he).1
    have hd1 : (v, u) ∈ dart1OfFan V E := he
    have hlt : azimDart V E (v, u) < Real.pi :=
      hsN v hvV (v, u) (Set.mem_union_right _ hd1) rfl
    have hne : v ≠ u := edge_ne_of_fan hfan he
    have heq : azimDart V E (v, u) = azim 0 v u (sigmaFan 0 V E v u) := by
      show (if (v, u).1 = (v, u).2 then 2 * Real.pi else
        if (setOfEdge (v, u).1 V E).ncard > 1 then
          azim 0 (v, u).1 (v, u).2 (sigmaFan 0 V E (v, u).1 (v, u).2)
        else 2 * Real.pi) = _
      have hgt : (setOfEdge (v, u).1 V E).ncard > 1 :=
        lt_of_lt_of_le (by omega : (1:ℕ) < 3) (hcard3 v hvV)
      rw [if_neg hne, if_pos hgt]
    rw [heq] at hlt
    refine ⟨?_, hlt⟩
    refine lt_of_le_of_ne (azim_nonneg 0 v u _) ?_
    intro h0
    have hsoene : setOfEdge v V E ≠ {u} := by
      intro h1
      have hcp := hcard3 v hvV
      rw [h1, Set.ncard_singleton] at hcp
      omega
    have hsig := SIGMA_FAN hsoene hfan
      ((properties_of_setOfEdge_fan 0 V E v u hfan).mp he)
    exact hsig.2.1 (unique_azim0_point_fan hfan he
      ((properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v u) hfan).mpr
        hsig.1) h0.symm).symm
  exact PIIJBJK 0 V E hfan ⟨hfan, hcard, hfan80⟩

/-- HOL `tauVEF_alt2_alt`（tame_lemmas-compiled.hl FullySurrounded section）
的 Lean 折算：面上 `tauVEF` = 对面 leads-into 集 sol × (1 + sol0/π) −
(sol0/π) × 面上 azim·lmfun 和。sol 方程 = `conformingSolidAngleFan`
第五合取项；`azimFan`/`azimDart` 的逐点认同由 fully_surrounded 的
`azimDart < π` 挡死两处 2π 缺省支。 -/
private theorem p6g_face_tauVEF (V : Set V3) (E : Set (Set V3)) (hfan : FAN 0 V E)
    (hsurr : FullySurrounded V E) (hconf : conformingFan 0 V E hfan)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) :
    f.Finite ∧ tauVEF_p2 V E f =
      (1 + sol0 / Real.pi) * sol 0 (dartsetLeadsIntoFan 0 V E f)
        - sol0 / Real.pi * setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x)) := by
  classical
  set H := hypermapOfFanTl V E hfan with hHdef
  obtain ⟨d, hd, hfd⟩ := hf
  have hf0 : f ∈ (hypermapOfFanTl V E hfan).faceSet := ⟨d, hd, hfd⟩
  have hface : H.face d = f := hfd
  have hfin : f.Finite := by
    rw [← hface]
    exact H.face_finite d
  refine ⟨hfin, ?_⟩
  -- `hypermapOfFanTl` is definitionally equal to `hypermapOfFan 0 V E hfan`.
  have hfeq2 : (hypermapOfFanTl V E hfan).faceSet
      = (hypermapOfFan 0 V E hfan).faceSet := rfl
  have hfeq : f ∈ (hypermapOfFan 0 V E hfan).faceSet := by
    rw [← hfeq2]; exact hf0
  -- f 的元素都是 dart
  have hdartmem : ∀ y ∈ f, y ∈ dartOfFan V E := by
    intro y hy
    have hyf : y ∈ H.face d := by rw [hface]; exact hy
    have hy2 : y ∈ (↑H.darts : Set (V3 × V3)) := H.face_subset_darts hd hyf
    rw [dartsTl_coe] at hy2
    exact Set.mem_union_right _ hy2
  -- fully_surrounded 下 azimDart = azimFan（y.1 = y.2 或边集 ≤ 1 均给 2π ≮ π）
  have hA : ∀ y ∈ f, azimDart V E y = azimFan 0 V E y.1 y.2 := by
    intro y hy
    have hlt : azimDart V E y < Real.pi := hsurr y (hdartmem y hy)
    have hyne : y.1 ≠ y.2 := by
      intro heq
      have h2pi : azimDart V E y = 2 * Real.pi := by simp only [azimDart, if_pos heq]
      rw [h2pi] at hlt
      linarith [Real.pi_pos]
    show (if y.1 = y.2 then 2 * Real.pi else azimFan 0 V E y.1 y.2)
      = azimFan 0 V E y.1 y.2
    rw [if_neg hyne]
  -- finsum → toFinset 有限和
  have hz : ∑ᶠ y ∈ f, (azimFan 0 V E y.1 y.2 - Real.pi)
      = ∑ x ∈ hfin.toFinset, (azimFan 0 V E x.1 x.2 - Real.pi) := by
    conv_lhs => rw [← hfin.coe_toFinset, finsum_mem_coe_finset]
  have hS1 : ∑ x ∈ hfin.toFinset, azimFan 0 V E x.1 x.2
      = ∑ x ∈ hfin.toFinset, azimDart V E x :=
    Finset.sum_congr rfl fun x hx =>
      (hA x ((Set.Finite.mem_toFinset hfin).mp hx)).symm
  -- sol 方程（conforming 第五合取项）
  have hsol : sol 0 (dartsetLeadsIntoFan 0 V E f)
      = 2 * Real.pi + (∑ x ∈ hfin.toFinset, azimDart V E x
        - (f.ncard : ℝ) * Real.pi) := by
    have h5 := hconf.2.2.2.2.1 f hfeq
    have h6 : sol 0 (dartsetLeadsIntoFan 0 V E f)
        = 2 * Real.pi + ∑ᶠ y ∈ f, (azimFan 0 V E y.1 y.2 - Real.pi) := h5.2.2
    rw [hz, Finset.sum_sub_distrib, hS1, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card f hfin] at h6
    exact h6
  set S1 : ℝ := ∑ x ∈ hfin.toFinset, azimDart V E x with hS1def
  set S2 : ℝ := ∑ x ∈ hfin.toFinset, azimDart V E x * lmfun (hDart_p2 x) with hS2def
  have hsplit : setSum f
        (fun x => azimDart V E x * (1 + sol0 / Real.pi * (1 - lmfun (hDart_p2 x))))
      = S1 + sol0 / Real.pi * (S1 - S2) := by
    rw [setSum, dif_pos hfin]
    have hpt : ∀ x ∈ hfin.toFinset,
        azimDart V E x * (1 + sol0 / Real.pi * (1 - lmfun (hDart_p2 x)))
          = azimDart V E x
            + sol0 / Real.pi * (azimDart V E x - azimDart V E x * lmfun (hDart_p2 x)) := by
      intro x _; ring
    rw [Finset.sum_congr rfl fun x hx => hpt x hx, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hinner : setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x)) = S2 := by
    rw [setSum, dif_pos hfin]
  have harith : ∀ s1 s2 n : ℝ,
      s1 + sol0 / Real.pi * (s1 - s2) + (Real.pi + sol0) * (2 - n)
        = (2 * Real.pi + (s1 - n * Real.pi)) * (1 + sol0 / Real.pi)
          - sol0 / Real.pi * s2 := by
    intro s1 s2 n
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    field_simp
    ring
  show setSum f
        (fun x => azimDart V E x * (1 + sol0 / Real.pi * (1 - lmfun (hDart_p2 x))))
      + (Real.pi + sol0) * (2 - (f.ncard : ℝ))
    = (1 + sol0 / Real.pi) * sol 0 (dartsetLeadsIntoFan 0 V E f)
      - sol0 / Real.pi * setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x))
  rw [hinner, hsplit, hsol, harith]
  ring

/-- HOL `sum_tauVEF_upper_bound`（`tame/ssreflect/tame_lemmas-compiled.hl:529-538`，
section FullySurrounded（fanV + f_surr，:286-290）finalized 形）。
`tauVEF` ↦ `Kepler.Text.tauVEF_p2`（localization.hl:1559）。
真证明 2026-10-23（Lane G，§3b kit）：confV 桥 `p6g_fullySurrounded_conforming`
+ ConformingAuto6 `SUM_SOL_IN_FACE_SET_EQ_4PI`（面集 sol 和 = 4π，Lean 编码
不需要 HOL 的 iso 传输层与 Euler 关系）+ `p6g_hrxefdm`（前向阻塞副本）+
`p6g_face_tauVEF`（`tauVEF_alt2_alt` 折算）+ 纯算术（12 ≤ scriptL、sol0 > 0）。 -/
theorem sum_tauVEF_upper_bound (V : Set V3) (E : Set (Set V3))
    (hfan : FAN 0 V E) (hsurr : FullySurrounded V E)
    (hscript : 12 ≤ scriptL V) :
    setSum (hypermapOfFanTl V E hfan).faceSet (fun f => tauVEF_p2 V E f)
      ≤ 4 * Real.pi - 20 * sol0 := by
  classical
  set H := hypermapOfFanTl V E hfan with hHdef
  have hconf := p6g_fullySurrounded_conforming V E hfan hsurr
  have hfinFS : H.faceSet.Finite := H.faceSet_finite
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V E).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (fun d hd _ => hsurr d hd)
  have hns : ∀ v ∈ V, (setOfEdge v V E).Nonempty := by
    intro v hv
    by_contra hcon
    push_neg at hcon
    have h0 : (setOfEdge v V E).ncard = 0 := by rw [hcon, Set.ncard_empty]
    have h3 := hcard3 v hv
    omega
  have hHRX := p6g_hrxefdm V E hfan hns
  have h4pi := SUM_SOL_IN_FACE_SET_EQ_4PI hfan hconf
  have pface : ∀ f ∈ H.faceSet, tauVEF_p2 V E f
      = (1 + sol0 / Real.pi) * sol 0 (dartsetLeadsIntoFan 0 V E f)
        - sol0 / Real.pi * setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x)) :=
    fun f hf => (p6g_face_tauVEF V E hfan hsurr hconf hf).2
  -- 面集和按逐面恒等式拆解
  have key : setSum H.faceSet (fun f => tauVEF_p2 V E f)
      = (1 + sol0 / Real.pi) * setSum H.faceSet (fun f => sol 0 (dartsetLeadsIntoFan 0 V E f))
        - sol0 / Real.pi * setSum H.faceSet
            (fun f => setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x))) := by
    have e1 : setSum H.faceSet (fun f => tauVEF_p2 V E f)
        = ∑ f ∈ hfinFS.toFinset, tauVEF_p2 V E f := by rw [setSum, dif_pos hfinFS]
    have e2 : setSum H.faceSet (fun f => sol 0 (dartsetLeadsIntoFan 0 V E f))
        = ∑ f ∈ hfinFS.toFinset, sol 0 (dartsetLeadsIntoFan 0 V E f) := by
      rw [setSum, dif_pos hfinFS]
    have e3 : setSum H.faceSet
          (fun f => setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x)))
        = ∑ f ∈ hfinFS.toFinset,
            setSum f (fun x => azimDart V E x * lmfun (hDart_p2 x)) := by
      rw [setSum, dif_pos hfinFS]
    rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun f hf =>
        pface f ((Set.Finite.mem_toFinset hfinFS).mp hf)]
  -- 面集上 sol 和 = 4π（ConformingAuto6，finsum → setSum 桥）
  have hfeq2 : (hypermapOfFanTl V E hfan).faceSet
      = @Hypermap.faceSet (V3 × V3) (fun a b => instDecidableEqProd a b)
          (hypermapOfFan 0 V E hfan) := rfl
  have h4pi' : setSum H.faceSet (fun f => sol 0 (dartsetLeadsIntoFan 0 V E f))
      = 4 * Real.pi := by
    rw [p6g_setSum_finsum hfinFS, hfeq2]
    exact h4pi
  rw [key, h4pi', hHRX]
  -- 收尾算术：(1 + sol0/π)·4π − (sol0/π)·2π·scriptL = 4π + 4sol0 − 2·scriptL·sol0
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hpos : 0 < sol0 := p6g_sol0_pos
  have e2 : (1 + sol0 / Real.pi) * (4 * Real.pi)
        - sol0 / Real.pi * (2 * Real.pi * scriptL V)
      = 4 * Real.pi + 4 * sol0 - 2 * (scriptL V * sol0) := by
    field_simp
  rw [e2]
  have hU : (12:ℝ) * sol0 ≤ scriptL V * sol0 :=
    mul_le_mul_of_nonneg_right hscript hpos.le
  linarith


end Kepler.Text.TameLp
