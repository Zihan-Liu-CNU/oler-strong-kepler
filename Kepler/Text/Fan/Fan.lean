/-
Kepler.Text.Fan — Flyspeck fan 章定义层（`fan/fan_defs.hl`，304 行）

源：`reference/flyspeck/text_formalization/fan/fan_defs.hl`（经
`general/sphere.hl` 与 HOL Light `Multivariate/flyspeck.ml` 取 azim/wedge/
aff_ge 词汇，见 `Kepler/Geom/Azim.lean` 与 `Kepler/Geom/Aff.lean`）。

移植注记：
- dart 为二元组 `V3 × V3`（HOL fan 章约定；4 元组对应物 `iFan`/
  `extendedDart`/`contractedDart` 一并移植）。
- `hypermapOfFan` 与 `conforming_bijection` **暂缓**：我们的 `Hypermap`
  结构携带 `Equiv.Perm` 与 `PermutesOn` 证明，而 e/n/f_fan 的置换性是
  fan.hl 的定理（后续块）；届时以证明参数化的 def 落地（同 `IsMarked`
  的 hnf 提参模式）。
- `yfan_deprecated`（HOL 注释认定有误）与被注释掉的 `cw_dart_fan` 不移植。
- 选择算子 `@` ↔ `Classical.epsilon`；HOL `CARD s > 1` 的有限性前提由
  `Set.ncard` 的无限集取 0 约定蕴含。
-/

module

public import Kepler.Geom.AzimLemmas
public import Kepler.Geom.Aff
public import Kepler.Text.Hypermap.Quotient
public import Mathlib.Topology.Connected.Basic

@[expose] public section

open Classical
open Complex

namespace Kepler.Text.Fan

open Kepler.Geom

variable {x y v u w : V3} {V : Set V3} {E : Set (Set V3)}

/-! ## Fan Axioms (`fan_defs.hl:36-52`) -/

/-- HOL `graph E`：每条边恰含两点（HAS_SIZE 2 的显式有限版）。 -/
def Graph (E : Set (Set V3)) : Prop :=
  ∀ e ∈ E, ∃ h : e.Finite, h.toFinset.card = 2

/-- HOL `fan1`：基数非平凡（有限非空）。 -/
def fan1 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop := V.Finite ∧ V ≠ ∅

/-- HOL `fan2`：原点不在顶点集。 -/
def fan2 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop := x ∉ V

/-- HOL `fan6`：无平行边（任一边与原点不共线）。 -/
def fan6 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ e ∈ E, ¬ Collinear ℝ (insert x e)

/-- HOL `fan7`：相交性（aff_ge 半空间在边上的分配律）。 -/
def fan7 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ e1 ∈ E ∪ {s | ∃ v ∈ V, s = {v}}, ∀ e2 ∈ E ∪ {s | ∃ v ∈ V, s = {v}},
    affGe {x} e1 ∩ affGe {x} e2 = affGe {x} (e1 ∩ e2)

/-- HOL `FAN(x,V,E)`。 -/
def FAN (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  (⋃₀ E) ⊆ V ∧ Graph E ∧ fan1 x V E ∧ fan2 x V E ∧ fan6 x V E ∧ fan7 x V E

/-! ## Incident Edges and the `sigmaFan` Map (`fan_defs.hl:55-85`) -/

/-- HOL `set_of_edge v V E`：`v` 的邻居集。 -/
def setOfEdge (v : V3) (V : Set V3) (E : Set (Set V3)) : Set V3 :=
  {w | {v, w} ∈ E ∧ w ∈ V}

/-- HOL `sigma_fan x V E v u`：`u` 之后的下一邻居（方位角最小者；唯一
邻居时回自身）。 -/
noncomputable def sigmaFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) :
    V3 :=
  if setOfEdge v V E = {u} then u
  else Classical.epsilon (fun w => w ∈ setOfEdge v V E ∧ w ≠ u ∧
    ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u w ≤ azim x v u w1)

/-- HOL `extension_sigma_fan`：邻居集外恒等。 -/
noncomputable def extensionSigmaFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u : V3) : V3 :=
  if u ∉ setOfEdge v V E then u else sigmaFan x V E v u

/-- HOL `inverse_sigma_fan`（函数逆；HOL `inverse` ↔ `Function.invFun`）。 -/
noncomputable def inverseSigmaFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (v : V3) : V3 → V3 :=
  Function.invFun (extensionSigmaFan x V E v)

/-! ## Fan Darts (`fan_defs.hl:88-128`) -/

/-- HOL `dart1_of_fan (V,E)`：真 dart（有边的对）。 -/
def dart1OfFan (V : Set V3) (E : Set (Set V3)) : Set (V3 × V3) :=
  {d | {d.1, d.2} ∈ E}

/-- HOL `dart_of_fan (V,E)`：dart 集（孤立点补 (v,v)）。 -/
def dartOfFan (V : Set V3) (E : Set (Set V3)) : Set (V3 × V3) :=
  {d | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} ∪ dart1OfFan V E

/-- HOL `i_fan`：4 元组对应物（(x,v,w,w) ↦ (x,v,w,σ w)）。 -/
noncomputable def iFan (x : V3) (V : Set V3) (E : Set (Set V3)) :
    V3 × V3 × V3 × V3 → V3 × V3 × V3 × V3 :=
  fun p => (p.1, p.2.1, p.2.2.1, sigmaFan x V E p.2.1 p.2.2.2)

/-- HOL `extended_dart (V,E) (v,w)`。 -/
noncomputable def extendedDart (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 × V3 × V3 :=
  iFan 0 V E (0, d.1, d.2, d.2)

/-- HOL `contracted_dart`。 -/
def contractedDart (p : V3 × V3 × V3 × V3) : V3 × V3 := (p.2.1, p.2.2.1)

/-! ## Edge, Node, and Face Maps `e`/`n`/`f` (`fan_defs.hl:131-150`) -/

/-- HOL `e_fan_pair (V,E) (v,w) = (w,v)`。 -/
def eFanPair (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : V3 × V3 :=
  (d.2, d.1)

/-- HOL `n_fan_pair (V,E) (v,w) = (v, σ_v w)`（apex 参数化）。 -/
noncomputable def nFanPair (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  (d.1, sigmaFan x V E d.1 d.2)

/-- HOL `f_fan_pair (V,E) (v,w) = (w, σ⁻¹_ w v)`（apex 参数化）。 -/
noncomputable def fFanPair (x : V3) (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    V3 × V3 :=
  (d.2, inverseSigmaFan x V E d.2 d.1)

/-- HOL `res f s`（sphere.hl:503）：集合外恒等的限制。 -/
noncomputable def res {α : Type*} (f : α → α) (s : Set α) : α → α :=
  fun a => if a ∈ s then f a else a

/-- HOL `e_fan_pair_ext`（= `res (e_fan_pair) (dart1_of_fan)`，见
`eFanPairExt_eq`）。 -/
noncomputable def eFanPairExt (V : Set V3) (E : Set (Set V3)) :
    V3 × V3 → V3 × V3 :=
  fun d => if d ∈ dart1OfFan V E then eFanPair V E d else d

/-- HOL `n_fan_pair_ext`（apex 参数化）。 -/
noncomputable def nFanPairExt (x : V3) (V : Set V3) (E : Set (Set V3)) :
    V3 × V3 → V3 × V3 :=
  fun d => if d ∈ dart1OfFan V E then nFanPair x V E d else d

/-- HOL `f_fan_pair_ext`（apex 参数化）。 -/
noncomputable def fFanPairExt (x : V3) (V : Set V3) (E : Set (Set V3)) :
    V3 × V3 → V3 × V3 :=
  fun d => if d ∈ dart1OfFan V E then fFanPair x V E d else d

theorem eFanPairExt_eq (V : Set V3) (E : Set (Set V3)) :
    eFanPairExt V E = res (eFanPair V E) (dart1OfFan V E) := rfl

theorem nFanPairExt_eq (x : V3) (V : Set V3) (E : Set (Set V3)) :
    nFanPairExt x V E = res (nFanPair x V E) (dart1OfFan V E) := rfl

theorem fFanPairExt_eq (x : V3) (V : Set V3) (E : Set (Set V3)) :
    fFanPairExt x V E = res (fFanPair x V E) (dart1OfFan V E) := rfl

/-! ## `xfan`/`yfan` Regions and Wedges (`fan_defs.hl:155-234`) -/

/-- HOL `xfan (x,V,E)`：被边锥覆盖的区域。 -/
def xfan (x : V3) (V : Set V3) (E : Set (Set V3)) : Set V3 :=
  {v | ∃ e ∈ E, v ∈ affGe {x} e}

/-- HOL `yfan (x,V,E)` = 全空间 \\ xfan。 -/
def yfan (x : V3) (V : Set V3) (E : Set (Set V3)) : Set V3 :=
  Set.univ \ xfan x V E

/-- HOL `w_dart_fan x V E (y,v,w,w1)`。 -/
noncomputable def wDartFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (p : V3 × V3 × V3 × V3) : Set V3 :=
  if (setOfEdge p.2.1 V E).ncard > 1 then
    wedge x p.2.1 p.2.2.1 (sigmaFan x V E p.2.1 p.2.2.1)
  else if setOfEdge p.2.1 V E = {p.2.2.1} then
    Set.univ \ affGe {x, p.2.1} {p.2.2.1}
  else if setOfEdge p.2.1 V E = ∅ then
    Set.univ \ (affineSpan ℝ ({x, p.2.1} : Set V3) : Set V3)
  else ∅

/-- HOL `cwedge v0 v1 w1 w2`。 -/
def cwedge (v0 v1 w1 w2 : V3) : Set V3 :=
  {y | 0 ≤ azim v0 v1 w1 y ∧ azim v0 v1 w1 y ≤ azim v0 v1 w1 w2}

/-- HOL `azim_fan x V E v w`。 -/
noncomputable def azimFan (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    ℝ :=
  if (setOfEdge v V E).ncard > 1 then azim x v w (sigmaFan x V E v w)
  else 2 * Real.pi

/-- HOL `azim_dart (V,E) (v,w)`。 -/
noncomputable def azimDart (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) : ℝ :=
  if d.1 = d.2 then 2 * Real.pi else azimFan 0 V E d.1 d.2

/-- HOL `rcone_fan x v h`：半角锥。 -/
def rconeFan (x v : V3) (h : ℝ) : Set V3 :=
  {b | ((b - x : V3) : Fin 3 → ℝ) ⬝ᵥ ((v - x : V3) : Fin 3 → ℝ) >
    dist b x * dist v x * h}

/-- HOL `rw_dart_fan x V E (y,v,w,w1) h`。 -/
noncomputable def rwDartFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (p : V3 × V3 × V3 × V3) (h : ℝ) : Set V3 :=
  wDartFan x V E p ∩ rconeFan x p.2.1 h

/-! ## Topological Components and `dartLeadsInto` (`fan_defs.hl:244-275`) -/

/-- HOL `topological_component_yfan (x,V,E)`。 -/
def topologicalComponentYfan (x : V3) (V : Set V3) (E : Set (Set V3)) :
    Set (Set V3) :=
  {connectedComponentIn (yfan x V E) b | b ∈ yfan x V E}

/-- HOL `dart_leads_into1 (x,V,E) (v,u)`。 -/
noncomputable def dartLeadsInto1 (x : V3) (V : Set V3) (E : Set (Set V3))
    (v u : V3) : Set V3 :=
  Classical.epsilon (fun s => s ∈ topologicalComponentYfan x V E ∧
    ∃ eps < 1, rwDartFan x V E (x, v, u, sigmaFan x V E v u) eps ⊆ s)

/-- HOL `dartset_leads_into (x,V,E) ds`。 -/
noncomputable def dartsetLeadsInto (x : V3) (V : Set V3) (E : Set (Set V3))
    (ds : Set (V3 × V3)) : Set V3 :=
  Classical.epsilon (fun s => ∀ b ∈ ds, s = dartLeadsInto1 x V E b.1 b.2)

/-- HOL `surrounded_node (V,E) v`。 -/
def surroundedNode (V : Set V3) (E : Set (Set V3)) (v : V3) : Prop :=
  ∀ d ∈ dartOfFan V E, d.1 = v → azimDart V E d < Real.pi

/-- HOL `fully_surrounded (V,E)`。 -/
def fullySurrounded (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ d ∈ dartOfFan V E, azimDart V E d < Real.pi

/-- HOL `fan81`。 -/
def fan81 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v u : V3, {v, u} ∈ E → azimFan x V E v u < Real.pi

/-- HOL `fan80`。 -/
def fan80 (x : V3) (V : Set V3) (E : Set (Set V3)) : Prop :=
  ∀ v u : V3, {v, u} ∈ E →
    0 < azim x v u (sigmaFan x V E v u) ∧ azim x v u (sigmaFan x V E v u) < Real.pi


/-! ## Standalone Lemmas from `fan_misc.hl`

Covers the independent lemmas from `fan_misc.hl`; the permutation-dependent
inverse-sigma lemmas follow the `sigmaFan` permutation development below. -/

/-- HOL fan_misc `inverse1_sigma_fan`（ε-形式的三条件逆）。 -/
noncomputable def inverse1SigmaFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (v : V3) : V3 → V3 :=
  Classical.epsilon (fun g => (∀ w : V3, {v, w} ∈ E → {v, g w} ∈ E) ∧
    (∀ w : V3, {v, w} ∈ E → sigmaFan x V E v (g w) = w) ∧
    (∀ w : V3, {v, w} ∈ E → g (sigmaFan x V E v w) = w))

/-- HOL fan_misc `EXTENSION_SIGMA_FAN_EQ_RES`。 -/
theorem extensionSigmaFan_eq_res (x : V3) (V : Set V3) (E : Set (Set V3))
    (v : V3) :
    extensionSigmaFan x V E v = res (sigmaFan x V E v) (setOfEdge v V E) := by
  funext u
  unfold extensionSigmaFan res
  by_cases hu : u ∈ setOfEdge v V E <;> simp [hu]

/-- HOL fan_misc `IN_SET_OF_EDGE`。 -/
theorem in_setOfEdge (V : Set V3) (E : Set (Set V3)) (v w : V3)
    (hsub : ⋃₀ E ⊆ V) (hd : (v, w) ∈ dart1OfFan V E) :
    v ∈ V ∧ w ∈ V ∧ w ∈ setOfEdge v V E ∧ v ∈ setOfEdge w V E := by
  have he : {v, w} ∈ E := hd
  have hv : v ∈ V := hsub (Set.mem_sUnion.mpr ⟨{v, w}, he, by simp⟩)
  have hw : w ∈ V := hsub (Set.mem_sUnion.mpr ⟨{v, w}, he, by simp⟩)
  have he' : {w, v} ∈ E := by
    have h2 : ({w, v} : Set V3) = ({v, w} : Set V3) := by
      apply Set.ext; intro a; simp; tauto
    rw [h2]; exact he
  exact ⟨hv, hw, ⟨he, hw⟩, ⟨he', hv⟩⟩

/-- HOL fan_misc `FAN_IN_SET_OF_EDGE`。 -/
theorem FAN_in_setOfEdge (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3)
    (hfan : FAN x V E) (he : {v, w} ∈ E) :
    v ∈ V ∧ w ∈ V ∧ w ∈ setOfEdge v V E ∧ v ∈ setOfEdge w V E :=
  in_setOfEdge V E v w hfan.1 he


/-! ## `sigmaFan` Specification and Set Membership (`fan.hl:324-565`) -/

/-- HOL fan.hl:324 `remark_finite_fan1`。 -/
theorem remark_finite_fan1 (v : V3) (V : Set V3) (E : Set (Set V3))
    (hV : V.Finite) : (setOfEdge v V E).Finite :=
  hV.subset (fun w hw => hw.2)

/-- HOL fan.hl:330 `properties_of_set_of_edge`。 -/
theorem properties_of_setOfEdge (v : V3) (V : Set V3) (E : Set (Set V3)) (u : V3)
    (hsub : ⋃₀ E ⊆ V) : ({v, u} ∈ E ↔ u ∈ setOfEdge v V E) := by
  constructor
  · intro he
    refine ⟨he, ?_⟩
    exact hsub (Set.mem_sUnion.mpr ⟨{v, u}, he, by simp⟩)
  · intro h
    exact h.1

/-- HOL fan.hl `exists_sigma_fan`（最小方位角见证的存在性）。 -/
theorem exists_sigmaFan (hne : setOfEdge v V E ≠ {u}) (hfan : FAN x V E)
    (hu : u ∈ setOfEdge v V E) :
    ∃ w : V3, w ∈ setOfEdge v V E ∧ w ≠ u ∧
      ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u w ≤ azim x v u w1 := by
  obtain ⟨hsub, -, ⟨hV, -⟩, -⟩ := hfan
  have hfin := remark_finite_fan1 v V E hV
  -- setOfEdge \ {u} 非空
  have hne2 : (setOfEdge v V E \ {u}).Nonempty := by
    by_contra hempty
    apply hne
    rw [Set.eq_singleton_iff_unique_mem]
    refine ⟨hu, ?_⟩
    intro w hw
    by_contra hwu
    exact hempty ⟨w, ⟨hw, by simp [hwu]⟩⟩
  -- 有限非空实值集存在最小元
  have hfin2 : (setOfEdge v V E \ {u}).Finite :=
    hfin.subset (fun w hw => hw.1)
  obtain ⟨w, hwmem, hwmin⟩ :=
    Set.exists_min_image (setOfEdge v V E \ {u}) (fun w => azim x v u w) hfin2 hne2
  rw [Set.mem_sdiff, Set.mem_singleton_iff] at hwmem
  exact ⟨w, hwmem.1, hwmem.2, fun w1 hw1 hw1u => hwmin w1 ⟨hw1, by simp [hw1u]⟩⟩


/-- HOL fan.hl:552 `SIGMA_FAN`（σ 的 ε-witness 三条件）。 -/
theorem SIGMA_FAN (hne : setOfEdge v V E ≠ {u}) (hfan : FAN x V E)
    (hu : u ∈ setOfEdge v V E) :
    sigmaFan x V E v u ∈ setOfEdge v V E ∧ sigmaFan x V E v u ≠ u ∧
      ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u (sigmaFan x V E v u) ≤ azim x v u w1 := by
  unfold sigmaFan
  rw [if_neg hne]
  exact Classical.epsilon_spec (exists_sigmaFan hne hfan hu)

/-- HOL fan.hl:565 `sigma_fan_in_set_of_edge`。 -/
theorem sigma_fan_in_setOfEdge (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    sigmaFan x V E v u ∈ setOfEdge v V E := by
  by_cases h : setOfEdge v V E = {u}
  · rw [sigmaFan, if_pos h, h]
    exact Set.mem_singleton u
  · exact (SIGMA_FAN h hfan hu).1

/-- HOL fan.hl:337 `properties_of_set_of_edge_fan`。 -/
theorem properties_of_setOfEdge_fan (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3)
    (hfan : FAN x V E) : {v, u} ∈ E ↔ u ∈ setOfEdge v V E :=
  properties_of_setOfEdge v V E u hfan.1


/-! ## Uniqueness and Azimuth Additivity (`fan.hl:612-1646`) -/

/-- 边与原点不共线（fan6 的直接推论）。 -/
theorem fan_not_collinear (hfan : FAN x V E) (he : {v, u} ∈ E) :
    ¬ Collinear3 x v u :=
  hfan.2.2.2.2.1 _ he

theorem fan_mem_of_edge (hfan : FAN x V E) (he : {v, u} ∈ E) :
    v ∈ V ∧ u ∈ V := by
  obtain ⟨hsub, -⟩ := hfan
  exact ⟨hsub (Set.mem_sUnion.mpr ⟨{v, u}, he, by simp⟩),
    hsub (Set.mem_sUnion.mpr ⟨{v, u}, he, by simp⟩)⟩

/-- HOL fan.hl:634 `UNIQUE1_POINT_FAN`（aff_gt 射线上的点唯一）。 -/
theorem unique1_point_fan (hfan : FAN x V E) (hu : {v, u} ∈ E) (hw : {v, w} ∈ E)
    (hmem : w ∈ affGt {x, v} {u}) : u = w := by
  obtain ⟨hsub, hgraph, hf1, hfan2, hfan6, hfan7⟩ := hfan
  obtain ⟨hvV, huV⟩ := fan_mem_of_edge ⟨hsub, hgraph, hf1, hfan2, hfan6, hfan7⟩ hu
  obtain ⟨-, hwV⟩ := fan_mem_of_edge ⟨hsub, hgraph, hf1, hfan2, hfan6, hfan7⟩ hw
  have hnc : ¬ Collinear3 x v u := hfan6 _ hu
  have hncw : ¬ Collinear3 x v w := hfan6 _ hw
  have hxv : x ≠ v := fun he => hfan2 (he ▸ hvV)
  have hxu : x ≠ u := fun he => hfan2 (he ▸ huV)
  have hxw : x ≠ w := fun he => hfan2 (he ▸ hwV)
  have hvu : v ≠ u := by
    intro he
    apply hnc
    rw [he]
    exact collinear3_pair_right rfl
  have hvw : v ≠ w := by
    intro he
    apply hncw
    rw [he]
    exact collinear3_pair_right rfl
  obtain ⟨c, hc, h, hcoeff⟩ := affGt_pair_iff (v0 := x) (v1 := v) (x := u)
    (y := w) hxv (Ne.symm hxu) (Ne.symm hvu) |>.mp hmem
  have hcne : c ≠ 0 := ne_of_gt hc
  have hin : {v, u} ∈ E ∪ {s | ∃ a ∈ V, s = {a}} := Or.inl hu
  have hin2 : {v, w} ∈ E ∪ {s | ∃ a ∈ V, s = {a}} := Or.inl hw
  by_contra huw
  have hint : ({v, u} ∩ {v, w} : Set V3) = {v} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz1 | hz1, hz2 | hz2⟩
      all_goals first
        | exact hz2
        | exact hz1
        | exact absurd (hz1.symm.trans hz2) huw
        | exact absurd (hz1.symm.trans hz2) (Ne.symm hvu)
        | exact absurd (hz1.symm.trans hz2) hvw
    · intro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hinter : affGe {x} {v, u} ∩ affGe {x} {v, w} = affGe {x} {v} := by
    rw [hfan7 {v, u} hin {v, w} hin2, hint]
  have hcontra : ∀ t : ℝ, u - x = t • (v - x) → False := fun t ht =>
    hnc ((collinear3_iff_smul (w := v) (v := x) (w1 := u) (Ne.symm hxv)).mpr
      ⟨t, ht⟩)
  by_cases hge : 0 ≤ h
  · have hwmem1 : w ∈ affGe {x} {v, u} := by
      show Affsign (fun r => 0 ≤ r) {x} {v, u} w
      refine Affsign.of_triple h c hge hc.le ?_ hxv hxu hvu
      rw [show w = (w - x) + x from (sub_add_cancel w x).symm, hcoeff]
      module
    have hwmem2 : w ∈ affGe {x} {v, w} := by
      show Affsign (fun r => 0 ≤ r) {x} {v, w} w
      exact Affsign.of_triple 0 1 le_rfl zero_le_one (by module) hxv hxw hvw
    obtain ⟨t, ht⟩ := affGe_ray (x := x) (v := v) hxv
      ((hinter ▸ Set.mem_inter hwmem1 hwmem2) : w ∈ affGe {x} {v})
    have hkey : c • (u - x) = t • (v - x) - h • (v - x) := by
      rw [eq_sub_iff_add_eq, ← hcoeff, ht]
    rcases eq_or_ne t h with rfl | hne
    · rw [sub_self] at hkey
      rcases smul_eq_zero.mp hkey with h0 | h0
      · exact hcne h0
      · exact hxu (sub_eq_zero.mp h0).symm
    · exact hcontra ((t - h) / c) (by
        have h1 : c • (u - x) = c • (((t - h) / c) • (v - x)) := by
          rw [smul_smul, mul_div_cancel₀ _ hcne, sub_smul]
          exact hkey
        have h2 := smul_eq_zero.mp (by rw [smul_sub, h1, sub_self] : c • ((u - x) -
          ((t - h) / c) • (v - x)) = 0)
        rcases h2 with h3 | h3
        · exact absurd h3 hcne
        · exact sub_eq_zero.mp h3)
  · have hlt : h < 0 := lt_of_not_ge hge
    have hco1 : c • (u - x) = (w - x) - h • (v - x) := by
      rw [eq_sub_iff_add_eq, hcoeff]
    have hux : u - x = (1 / c) • (w - x) + (-h / c) • (v - x) := by
      have h1 : c • (u - x) = c • ((1 / c) • (w - x) + (-h / c) • (v - x)) := by
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hcne, one_smul,
          show c * (-h / c) = -h by field_simp, hco1, sub_eq_add_neg, neg_smul]
      have h2 := smul_eq_zero.mp (by rw [smul_sub, h1, sub_self] :
        c • ((u - x) - ((1 / c) • (w - x) + (-h / c) • (v - x))) = 0)
      rcases h2 with h3 | h3
      · exact absurd h3 hcne
      · exact sub_eq_zero.mp h3
    have humem1 : u ∈ affGe {x} {v, u} := by
      show Affsign (fun r => 0 ≤ r) {x} {v, u} u
      exact Affsign.of_triple 0 1 le_rfl zero_le_one (by module) hxv hxu hvu
    have humem2 : u ∈ affGe {x} {v, w} := by
      show Affsign (fun r => 0 ≤ r) {x} {v, w} u
      have hlt0 : (0:ℝ) < -h / c := by
        have h1 : (0:ℝ) < -h := by linarith
        positivity
      refine Affsign.of_triple (-h / c) (1 / c) hlt0.le (by positivity)
        ?_ hxv hxw hvw
      rw [show u = (u - x) + x from (sub_add_cancel u x).symm, hux]
      module
    obtain ⟨t, ht⟩ := affGe_ray (x := x) (v := v) hxv
      ((hinter ▸ Set.mem_inter humem1 humem2) : u ∈ affGe {x} {v})
    exact hcontra t ht



/-- HOL fan.hl:726 `UNIQUE_AZIM_0_POINT_FAN`。 -/
theorem unique_azim0_point_fan (hfan : FAN x V E) (hu : {v, u} ∈ E)
    (hw : {v, w} ∈ E) (h0 : azim x v u w = 0) : u = w :=
  unique1_point_fan hfan hu hw
    ((azim_eq_zero_iff_alt (v0 := x) (v1 := v) (w := u) (x := w)
      (fan_not_collinear hfan hu) (fan_not_collinear hfan hw)).mp h0)

/-- HOL fan.hl:711 `UNIQUE_AZIM_POINT_FAN`。 -/
theorem unique_azim_point_fan (hfan : FAN x V E) (hu : {v, u} ∈ E)
    (hw : {v, w} ∈ E) (hw1 : {v, w1} ∈ E)
    (heq : azim x v u w = azim x v u w1) : w = w1 :=
  unique1_point_fan (v := v) (u := w) (w := w1) hfan hw hw1
    ((azim_eq_azim_iff (v0 := x) (v1 := v) (w := u) (x := w) (y := w1)
      (fan_not_collinear hfan hu) (fan_not_collinear hfan hw)
      (fan_not_collinear hfan hw1)).mp heq)

/-- HOL fan.hl:742 `UNIQUE_SIGMA_FAN`（另处引作 fan.hl:2107）：若 `w` 是
`u` 之后方位角最小的邻居，则 `sigma_fan x V E v u = w`。 -/
theorem UNIQUE_SIGMA_FAN {x : V3} {V : Set V3} {E : Set (Set V3)} {v u w : V3}
    (hne : setOfEdge v V E ≠ {u}) (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E)
    (hw : w ∈ setOfEdge v V E) (hwu : w ≠ u)
    (hmin : ∀ w1 : V3, w1 ∈ setOfEdge v V E → w1 ≠ u →
      azim x v u w ≤ azim x v u w1) :
    sigmaFan x V E v u = w := by
  have hpairu : {v, u} ∈ E := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
  obtain ⟨hσmem, hσne, hσmin⟩ := SIGMA_FAN hne hfan hu
  have hle1 : azim x v u (sigmaFan x V E v u) ≤ azim x v u w := hσmin w hw hwu
  have hle2 : azim x v u w ≤ azim x v u (sigmaFan x V E v u) :=
    hmin (sigmaFan x V E v u) hσmem hσne
  have heq : azim x v u (sigmaFan x V E v u) = azim x v u w :=
    le_antisymm hle1 hle2
  have hσpair : {v, sigmaFan x V E v u} ∈ E :=
    (properties_of_setOfEdge_fan x V E v _ hfan).mpr hσmem
  have hwpair : {v, w} ∈ E := (properties_of_setOfEdge_fan x V E v _ hfan).mpr hw
  exact unique_azim_point_fan hfan hpairu hσpair hwpair heq

/-- HOL fan.hl:1646 `sum2_azim_fan`（三点角加法；证明走标架极表示，
不经 cyclic_set 机制）。 -/
theorem sum2_azim_fan (hfan : FAN x V E)
    (hu : {v, u} ∈ E) (hw1 : {v, w1} ∈ E) (hw2 : {v, w2} ∈ E)
    (hle : azim x v u w1 ≤ azim x v u w2) :
    azim x v u w2 = azim x v u w1 + azim x v w1 w2 := by
  obtain ⟨hsub, -, -, hfan2, hfan6, -⟩ := hfan
  have hvV : v ∈ V := hsub (Set.mem_sUnion.mpr ⟨{v, u}, hu, by simp⟩)
  have hxv : v ≠ x := by
    intro he
    rw [he] at hvV
    exact hfan2 hvV
  have hncu : ¬ Collinear3 x v u := hfan6 _ hu
  have hnc1 : ¬ Collinear3 x v w1 := hfan6 _ hw1
  have hnc2 : ¬ Collinear3 x v w2 := hfan6 _ hw2
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (v - x)
    (sub_ne_zero.mpr (fun he => hxv he))
  have hax : (v - x : V3) = dist v x • f3 := by
    rw [dist_eq_norm]
    exact halign
  obtain ⟨ψ, ru, r1, hru, hr1, hzu, hzw1⟩ := azim_frame_spec hncu hnc1 hon hax hxv
  obtain ⟨ψ2, ru2, r2, hru2, hr2, hzu2, hzw2⟩ := azim_frame_spec hncu hnc2 hon hax hxv
  obtain ⟨ψ', r1', r2', hr1', hr2', hzw1', hzw2'⟩ :=
    azim_frame_spec hnc1 hnc2 hon hax hxv
  -- z_u 的两种极表示 ⟹ e^{iψ} = e^{iψ2}
  have hψu : Complex.exp (((ψ : ℝ) : ℂ) * I)
      = Complex.exp (((ψ2 : ℝ) : ℂ) * I) :=
    exp_pos_mul_eq hru hru2 (hzu.symm.trans hzu2)
  -- z_{w1} 两种表示 ⟹ e^{i(ψ+θ1)} = e^{iψ'}
  have hE2 : Complex.exp ((((ψ + azim x v u w1 : ℝ) : ℂ)) * I)
      = Complex.exp (((ψ' : ℝ) : ℂ) * I) :=
    exp_pos_mul_eq hr1 hr1' (hzw1.symm.trans hzw1')
  -- z_{w2} 两种表示 ⟹ e^{i(ψ2+θ2)} = e^{i(ψ'+φ)}
  have hE1' : Complex.exp ((((ψ2 + azim x v u w2 : ℝ) : ℂ)) * I)
      = Complex.exp ((((ψ' + azim x v w1 w2 : ℝ) : ℂ)) * I) :=
    exp_pos_mul_eq hr2 hr2' (hzw2.symm.trans hzw2')
  rw [exp_add_I, exp_add_I] at hE1'
  rw [exp_add_I] at hE2
  rw [hψu.symm] at hE1'
  -- hE1' : e^{iψ} * e^{iθ2} = e^{iψ'} * e^{iφ}; hE2 : e^{iψ} * e^{iθ1} = e^{iψ'}
  rw [← hE2] at hE1'
  have hE3 : Complex.exp (((azim x v u w2 : ℝ) : ℂ) * I)
      = Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * I) := by
    have hkey : Complex.exp (((ψ : ℝ) : ℂ) * I)
        * Complex.exp (((azim x v u w2 : ℝ) : ℂ) * I)
      = Complex.exp (((ψ : ℝ) : ℂ) * I)
        * Complex.exp ((((azim x v u w1 + azim x v w1 w2 : ℝ) : ℂ)) * I) := by
      rw [hE1', mul_assoc, ← exp_add_I]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE3
  have hc2 : ((azim x v u w2 : ℝ) : ℂ) * Complex.I
      = ((((azim x v u w1 + azim x v w1 w2 : ℝ)
          + (n:ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
    rw [hn]
    push_cast
    ring
  have hc3 : azim x v u w2
      = azim x v u w1 + azim x v w1 w2 + (n:ℝ) * (2 * Real.pi) := by
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hc2
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hr1'0 : (0:ℝ) ≤ azim x v u w1 := azim_nonneg x v u w1
  have hr2'0 : (0:ℝ) ≤ azim x v w1 w2 := azim_nonneg x v w1 w2
  have hr3'0 : (0:ℝ) ≤ azim x v u w2 := azim_nonneg x v u w2
  have hr3'1 : azim x v u w2 < 2 * Real.pi := azim_lt_two_pi x v u w2
  have hφ1 : azim x v w1 w2 < 2 * Real.pi := azim_lt_two_pi x v w1 w2
  rcases Int.lt_trichotomy n 0 with hneg | hzero | hpos
  · exfalso
    have hle2 : ((n:ℤ) : ℝ) ≤ -1 := by
      have := (by omega : (n : ℤ) ≤ -1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≤ (-1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle2 h2pi.le
    linarith
  · rw [hzero] at hc3
    simp only [Int.cast_zero, zero_mul, add_zero] at hc3
    exact hc3
  · exfalso
    have hge : ((n:ℤ) : ℝ) ≥ 1 := by
      have := (by omega : (n : ℤ) ≥ 1)
      exact_mod_cast this
    have hmul : (n:ℝ) * (2 * Real.pi) ≥ (1:ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hge h2pi.le
    linarith



/-! ## Injectivity and Permutation Property of `sigmaFan` (`fan.hl:1974`) -/

set_option maxHeartbeats 800000 in
/-- 邻集内 σ 的单射性（HOL `mono_sigma_fan` 的实质）。 -/
theorem mono_sigma_fan (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E)
    (hw : w ∈ setOfEdge v V E)
    (heq : sigmaFan x V E v u = sigmaFan x V E v w) : u = w := by
  by_cases hne : setOfEdge v V E = {u}
  · -- 单点情形：w = u
    have hwu : w = u := by
      have := hne ▸ hw
      simpa using this
    exact hwu.symm
  · by_contra huw
    have hne2 : setOfEdge v V E ≠ {w} := by
      intro he
      have huw' : u = w := by
        have hmem : u ∈ ({w} : Set V3) := by rw [← he]; exact hu
        simpa using hmem
      exact huw huw'
    obtain ⟨hsu, hsne, hsmin⟩ := SIGMA_FAN hne hfan hu
    obtain ⟨hsw, hsne2, hsmin2⟩ := SIGMA_FAN hne2 hfan hw
    rw [← heq] at hsne2 hsmin2
    -- 边与非退化
    have hsu' : {v, sigmaFan x V E v u} ∈ E :=
      (properties_of_setOfEdge_fan x V E v (sigmaFan x V E v u) hfan).mpr hsu
    have hu' : {v, u} ∈ E := (properties_of_setOfEdge_fan x V E v u hfan).mpr hu
    have hw' : {v, w} ∈ E := (properties_of_setOfEdge_fan x V E v w hfan).mpr hw
    -- 极小性
    have h1 : azim x v u (sigmaFan x V E v u) ≤ azim x v u w := hsmin w hw (fun heq2 => huw heq2.symm)
    have h2 : azim x v w (sigmaFan x V E v u) ≤ azim x v w u :=
      hsmin2 u hu (fun heq2 => huw heq2)
    -- 角加法
    have hA : azim x v u w = azim x v u (sigmaFan x V E v u) + azim x v (sigmaFan x V E v u) w :=
      sum2_azim_fan hfan hu' hsu' hw' h1
    have hB : azim x v w u = azim x v w (sigmaFan x V E v u) + azim x v (sigmaFan x V E v u) u :=
      sum2_azim_fan hfan hw' hsu' hu' h2
    -- 三补角
    have hC1 : azim x v (sigmaFan x V E v u) w
        = if azim x v w (sigmaFan x V E v u) = 0 then 0 else 2 * Real.pi - azim x v w (sigmaFan x V E v u) :=
      azim_compl (z := x) (w := v) (w1 := w) (w2 := sigmaFan x V E v u)
        (fan_not_collinear hfan hw') (fan_not_collinear hfan hsu')
    have hC2 : azim x v (sigmaFan x V E v u) u
        = if azim x v u (sigmaFan x V E v u) = 0 then 0 else 2 * Real.pi - azim x v u (sigmaFan x V E v u) :=
      azim_compl (z := x) (w := v) (w1 := u) (w2 := sigmaFan x V E v u)
        (fan_not_collinear hfan hu') (fan_not_collinear hfan hsu')
    have hC3 : azim x v w u
        = if azim x v u w = 0 then 0 else 2 * Real.pi - azim x v u w :=
      azim_compl (z := x) (w := v) (w1 := u) (w2 := w)
        (fan_not_collinear hfan hu') (fan_not_collinear hfan hw')
    have hnn1 : (0:ℝ) ≤ azim x v u (sigmaFan x V E v u) := azim_nonneg x v u (sigmaFan x V E v u)
    have hnn2 : (0:ℝ) ≤ azim x v w (sigmaFan x V E v u) := azim_nonneg x v w (sigmaFan x V E v u)
    have hnn3 : (0:ℝ) ≤ azim x v (sigmaFan x V E v u) w := azim_nonneg x v (sigmaFan x V E v u) w
    have hnn4 : (0:ℝ) ≤ azim x v (sigmaFan x V E v u) u := azim_nonneg x v (sigmaFan x V E v u) u
    have hlt : azim x v u (sigmaFan x V E v u) < 2 * Real.pi := azim_lt_two_pi x v u (sigmaFan x V E v u)
    have hlt2 : azim x v u w < 2 * Real.pi := azim_lt_two_pi x v u w
    have hlt3 : azim x v w (sigmaFan x V E v u) < 2 * Real.pi := azim_lt_two_pi x v w (sigmaFan x V E v u)
    -- 情形分解
    rcases eq_or_ne (azim x v u w) 0 with hz1 | hz1
    · -- u→w 角为 0：由 A 得 sigmaFan x V E v u→w、u→sigmaFan x V E v u 均为 0 ⟹ sigmaFan x V E v u = u 矛盾
      exfalso
      rw [hz1] at hA
      have hz2 : azim x v u (sigmaFan x V E v u) = 0 := by
        have := hA
        linarith
      exact hsne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v)
        (u := u) (w := sigmaFan x V E v u) hfan hu' hsu' hz2).symm
    · -- u→w 角非 0
      rw [if_neg hz1] at hC3
      rcases eq_or_ne (azim x v w (sigmaFan x V E v u)) 0 with hz3 | hz3
      · -- w→sigmaFan x V E v u 角为 0 ⟹ w = σ w，与 σ w ≠ w 矛盾
        exfalso
        -- w = σ u；但 σ u = σ w 且 σ w ≠ w ⟹ 矛盾
        have hws : w = sigmaFan x V E v u :=
          unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v)
            (u := w) (w := sigmaFan x V E v u) hfan hw' hsu' hz3
        exact hsne2 (heq ▸ hws.symm)
      · rw [if_neg hz3] at hC1
        rcases eq_or_ne (azim x v u (sigmaFan x V E v u)) 0 with hz2 | hz2
        · exfalso
          exact hsne (unique_azim0_point_fan (x := x) (V := V) (E := E) (v := v)
            (u := u) (w := sigmaFan x V E v u) hfan hu' hsu' hz2).symm
        · rw [if_neg hz2] at hC2
          -- 纯算术矛盾：B + C1/C2/C3 + A
          exfalso
          have hsum3 : azim x v u w
              = azim x v u (sigmaFan x V E v u) + azim x v w (sigmaFan x V E v u) := by
            linarith
          have hsum1 : azim x v w u
              = (2 * Real.pi - azim x v w (sigmaFan x V E v u))
                + (2 * Real.pi - azim x v u (sigmaFan x V E v u)) := by
            linarith
          have hsum2 : azim x v w u = 2 * Real.pi - azim x v u w := by
            linarith
          linarith

/-- HOL fan.hl:1974 `permutes_sigma_fan`（setOfEdge 上的置换性）。 -/
theorem permutes_sigma_fan (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    (∀ a ∈ setOfEdge v V E, extensionSigmaFan x V E v a ∈ setOfEdge v V E)
      ∧ (∀ a ∈ setOfEdge v V E, ∀ b ∈ setOfEdge v V E,
          extensionSigmaFan x V E v a = extensionSigmaFan x V E v b → a = b)
      ∧ (∀ a ∉ setOfEdge v V E, extensionSigmaFan x V E v a = a) := by
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · rw [extensionSigmaFan, if_neg (by simpa using ha)]
    exact sigma_fan_in_setOfEdge hfan ha
  · intro a ha b hb heq
    rw [extensionSigmaFan, if_neg (by simpa using ha),
      extensionSigmaFan, if_neg (by simpa using hb)] at heq
    exact mono_sigma_fan hfan ha hb heq
  · intro a ha
    rw [extensionSigmaFan, if_pos ha]


/-- 有限集上的抽屉原理：映内 + 单射 ⟹ 满射。 -/
private theorem finite_surjOf_inj {f : V3 → V3} {S : Set V3} (hfin : S.Finite)
    (hmaps : ∀ a ∈ S, f a ∈ S) (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    ∀ b ∈ S, ∃ a ∈ S, f a = b := by
  have hinj' : Set.InjOn f S := fun a ha b hb hab => hinj a ha b hb hab
  have hcard : (f '' S).ncard = S.ncard := hinj'.ncard_image
  have hle : f '' S ⊆ S := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := hy
    exact hmaps a ha
  intro b hb
  by_contra hnb
  have hsub2 : f '' S ⊆ S \ {b} := by
    intro y hy
    refine ⟨hle hy, ?_⟩
    intro hyb
    rw [Set.mem_singleton_iff] at hyb
    obtain ⟨a, haS, hay⟩ := (Set.mem_image f S y).mp hy
    rw [hyb] at hay
    exact hnb ⟨a, haS, hay⟩
  have hpsub : S \ {b} ⊂ S := by
    refine ⟨fun y hy => hy.1, ?_⟩
    intro heq
    have hmem : b ∈ S \ {b} := heq hb
    exact absurd hmem.2 (by simp)
  have h2 : (S \ {b}).ncard < S.ncard := Set.ncard_lt_ncard hpsub hfin
  have hfin2 : (S \ {b}).Finite := hfin.subset (fun y hy => hy.1)
  have h3 : (f '' S).ncard ≤ (S \ {b}).ncard :=
    Set.ncard_le_ncard hsub2 hfin2
  omega

/-- σ 在 setOfEdge 上的双射性。 -/
theorem sigma_bijOn (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    Set.BijOn (sigmaFan x V E v) (setOfEdge v V E) (setOfEdge v V E) := by
  refine ⟨fun a ha => sigma_fan_in_setOfEdge hfan ha,
    fun a ha b hb heq => mono_sigma_fan hfan ha hb heq, ?_⟩
  intro b hb
  exact finite_surjOf_inj (remark_finite_fan1 v V E hfan.2.2.1.1)
    (fun a ha => sigma_fan_in_setOfEdge hfan ha)
    (fun a ha b hb heq => mono_sigma_fan hfan ha hb heq) b hb

/-- HOL fan_misc:43 `INVERSE_SIGMA_FAN`（extension 的双逆）。 -/
theorem inverse_sigma_fan_comp (hfan : FAN x V E) (hu : u ∈ setOfEdge v V E) :
    (inverseSigmaFan x V E v) ∘ (extensionSigmaFan x V E v) = id
      ∧ (extensionSigmaFan x V E v) ∘ (inverseSigmaFan x V E v) = id := by
  obtain ⟨hmaps, hinjon, hid⟩ := permutes_sigma_fan hfan hu
  have hbij : Function.Bijective (extensionSigmaFan x V E v) := by
    constructor
    · intro a b hab
      by_cases ha : a ∈ setOfEdge v V E
      · have hax : extensionSigmaFan x V E v a = sigmaFan x V E v a := by
          rw [extensionSigmaFan, if_neg (by simpa using ha)]
        by_cases hb : b ∈ setOfEdge v V E
        · have hbx : extensionSigmaFan x V E v b = sigmaFan x V E v b := by
            rw [extensionSigmaFan, if_neg (by simpa using hb)]
          rw [hax, hbx] at hab
          exact mono_sigma_fan hfan ha hb hab
        · rw [hax, hid b hb] at hab
          -- hab : σ a = b；σ a ∈ S 与 b ∉ S 矛盾
          have hsa := sigma_fan_in_setOfEdge hfan ha
          rw [hab] at hsa
          exact absurd hsa hb
      · have hax : extensionSigmaFan x V E v a = a := hid a ha
        by_cases hb : b ∈ setOfEdge v V E
        · rw [hax, extensionSigmaFan, if_neg (by simpa using hb)] at hab
          -- hab : a = σ b；σ b ∈ S 与 a ∉ S 矛盾
          have hsb := sigma_fan_in_setOfEdge hfan hb
          rw [← hab] at hsb
          exact absurd hsb ha
        · rw [hax, hid b hb] at hab
          exact hab
    · intro y
      by_cases hy : y ∈ setOfEdge v V E
      · obtain ⟨a, ha, hay⟩ :=
          finite_surjOf_inj (remark_finite_fan1 v V E hfan.2.2.1.1)
            (fun c hc => sigma_fan_in_setOfEdge hfan hc)
            (fun c hc d hd heq => mono_sigma_fan hfan hc hd heq) y hy
        refine ⟨a, ?_⟩
        rw [extensionSigmaFan, if_neg (by simpa using ha)]
        exact hay
      · exact ⟨y, hid y hy⟩
  unfold inverseSigmaFan
  constructor
  · funext y
    exact Function.leftInverse_invFun hbij.1 y
  · funext y
    exact Function.rightInverse_invFun hbij.2 y

/-- HOL fan_misc `EXTENSION_SIGMA_FAN_INJECTIVE`。 -/
theorem extension_sigma_fan_injective (hfan : FAN x V E)
    (hu : u ∈ setOfEdge v V E) :
    ∀ w1 w2, extensionSigmaFan x V E v w1 = extensionSigmaFan x V E v w2
      → w1 = w2 := by
  intro w1 w2 heq
  have hinv : ∀ y, inverseSigmaFan x V E v (extensionSigmaFan x V E v y) = y := by
    intro y
    have h := (inverse_sigma_fan_comp hfan hu).1
    exact congrFun h y
  calc w1 = inverseSigmaFan x V E v (extensionSigmaFan x V E v w1) := (hinv w1).symm
    _ = inverseSigmaFan x V E v (extensionSigmaFan x V E v w2) := by rw [heq]
    _ = w2 := hinv w2

/-! ## Specification of `inverse1SigmaFan` (`fan.hl:2052`, `fan_misc.hl:60`) -/

/-- 满足三条件的 σ-逆之存在性（`sigma_bijOn` 的 choose 见证）。 -/
theorem exists_inverse1_sigma_fan (hfan : FAN x V E) :
    ∃ g : V3 → V3,
      (∀ w : V3, {v, w} ∈ E → {v, g w} ∈ E) ∧
      (∀ w : V3, {v, w} ∈ E → sigmaFan x V E v (g w) = w) ∧
      (∀ w : V3, {v, w} ∈ E → g (sigmaFan x V E v w) = w) := by
  by_cases hS : ∃ u ∈ setOfEdge v V E, True
  · obtain ⟨u, hu, -⟩ := hS
    obtain ⟨hmaps, hinj, hsurj⟩ := sigma_bijOn hfan hu
    let g : V3 → V3 := fun w =>
      if h : ∃ u ∈ setOfEdge v V E, sigmaFan x V E v u = w then h.choose else w
    refine ⟨g, ?_, ?_, ?_⟩
    · intro w he
      have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp he
      have hsurjw : ∃ u ∈ setOfEdge v V E, sigmaFan x V E v u = w := @hsurj w hw
      have hg : g w = hsurjw.choose := dif_pos hsurjw
      rw [hg]
      exact (properties_of_setOfEdge_fan x V E v hsurjw.choose hfan).mpr
        hsurjw.choose_spec.1
    · intro w he
      have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp he
      have hsurjw : ∃ u ∈ setOfEdge v V E, sigmaFan x V E v u = w := @hsurj w hw
      have hg : g w = hsurjw.choose := dif_pos hsurjw
      rw [hg]
      exact hsurjw.choose_spec.2
    · intro w he
      have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp he
      have hex : ∃ u ∈ setOfEdge v V E, sigmaFan x V E v u = sigmaFan x V E v w :=
        ⟨w, hw, rfl⟩
      have hg : g (sigmaFan x V E v w) = hex.choose := dif_pos hex
      have hchoose_eq : hex.choose = w :=
        hinj hex.choose_spec.1 hw hex.choose_spec.2
      rw [hg, hchoose_eq]
  · -- setOfEdge 空：三条件平凡
    have hSempty : setOfEdge v V E = ∅ := by
      ext w; exact ⟨fun hw => hS ⟨w, hw, trivial⟩, fun h => h.elim⟩
    refine ⟨id, ?_, ?_, ?_⟩
    · intro w he
      have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp he
      exact absurd (hSempty ▸ hw) (by simp)
    · intro w he
      have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp he
      exact absurd (hSempty ▸ hw) (by simp)
    · intro w he
      have hw : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp he
      exact absurd (hSempty ▸ hw) (by simp)

/-- HOL fan.hl:2052 `INVERSE1_SIGMA_FAN`（ε-逆的三条件）。 -/
theorem INVERSE1_SIGMA_FAN (hfan : FAN x V E) :
    (∀ w : V3, {v, w} ∈ E → {v, inverse1SigmaFan x V E v w} ∈ E) ∧
    (∀ w : V3, {v, w} ∈ E → sigmaFan x V E v (inverse1SigmaFan x V E v w) = w) ∧
    (∀ w : V3, {v, w} ∈ E → inverse1SigmaFan x V E v (sigmaFan x V E v w) = w) := by
  unfold inverse1SigmaFan
  exact Classical.epsilon_spec (exists_inverse1_sigma_fan hfan)

/-- HOL fan_misc `INVERSE_SIGMA_FAN_EQ_INVERSE1_SIGMA_FAN`。 -/
theorem inverse_sigma_fan_eq_inverse1 (hfan : FAN x V E) (hw : {v, w} ∈ E) :
    inverse1SigmaFan x V E v w = inverseSigmaFan x V E v w := by
  have hwS : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan x V E v w hfan).mp hw
  have hg0 : {v, inverse1SigmaFan x V E v w} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 w hw
  have hgσ : sigmaFan x V E v (inverse1SigmaFan x V E v w) = w :=
    (INVERSE1_SIGMA_FAN hfan).2.1 w hw
  have hgs : inverse1SigmaFan x V E v w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v (inverse1SigmaFan x V E v w) hfan).mp hg0
  have hg1 : extensionSigmaFan x V E v (inverse1SigmaFan x V E v w) = w := by
    rw [extensionSigmaFan, if_neg (by simpa using hgs)]
    exact hgσ
  have hg2 : extensionSigmaFan x V E v (inverseSigmaFan x V E v w) = w :=
    congrFun (inverse_sigma_fan_comp hfan hwS).2 w
  exact extension_sigma_fan_injective hfan hwS _ _ (hg1.trans hg2.symm)

/-! ## Hypermap Construction of a Fan (`fan.hl:2088-2890`)

Shows `dart1OfFan` is finite, proves `e`/`n`/`f` are bijections preserving
`dart1OfFan`, lifts them to `Equiv.Perm`, and constructs `hypermapOfFan`. -/

/-- HOL fan.hl `set_edges_is_finite_fan`：FAN(x,V,E) → FINITE E。
    证明路线：UNIONS E ⊆ V → E ⊆ 𝒫(V)；V.Finite → 𝒫(V).Finite。 -/
theorem setEdgesFiniteFan (hfan : FAN x V E) : E.Finite := by
  have hV : V.Finite := hfan.2.2.1.1
  have hsub : E ⊆ Set.powerset V := fun e he => fun v hv =>
    hfan.1 (Set.mem_sUnion.mpr ⟨e, he, hv⟩)
  exact hV.powerset.subset hsub

/-- HOL fan.hl `finite_dart1_fan`。 -/
theorem finite_dart1_fan (hfan : FAN x V E) :
    (dart1OfFan V E).Finite := by
  have hV : V.Finite := hfan.2.2.1.1
  have hs : ↑hV.toFinset = V := hV.coe_toFinset
  have hS : (↑(hV.toFinset.product hV.toFinset) : Set (V3 × V3)).Finite :=
    (hV.toFinset.product hV.toFinset).finite_toSet
  refine hS.subset ?_
  intro d hd
  simp only [dart1OfFan, Set.mem_setOf_eq] at hd
  exact (Finset.mem_coe.mpr (Finset.mem_product.mpr
    ⟨by rw [← Finset.mem_coe, hs]; exact hfan.1 (Set.mem_sUnion.mpr ⟨{d.1, d.2}, hd, by simp⟩),
     by rw [← Finset.mem_coe, hs]; exact hfan.1 (Set.mem_sUnion.mpr ⟨{d.1, d.2}, hd, by simp⟩)⟩))

/-- HOL fan.hl `finite_d_fan`。 -/
theorem finite_dart_fan (hfan : FAN x V E) :
    (dartOfFan V E).Finite := by
  have h1 : (dart1OfFan V E).Finite := finite_dart1_fan hfan
  have hV : V.Finite := hfan.2.2.1.1
  -- dartOfFan = {(v,v) | v ∈ V, setOfEdge v = ∅} ∪ dart1OfFan
  -- {(v,v)} ⊆ image of V under diagonal, hence finite
  have hdiag : ((fun v : V3 => (v, v)) '' V).Finite := hV.image _
  have hsub : {d : V3 × V3 | d.1 = d.2 ∧ d.1 ∈ V ∧ setOfEdge d.1 V E = ∅} ⊆
      (fun v : V3 => (v, v)) '' V := by
    intro d ⟨h1, h2, _⟩
    exact ⟨d.1, h2, by simp [Prod.ext_iff, h1]⟩
  exact (hdiag.subset hsub).union h1

theorem eFanPair_mem_dart1 {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    eFanPair V E d ∈ dart1OfFan V E := by
  obtain ⟨a, b⟩ := d
  simp only [dart1OfFan, Set.mem_setOf_eq, eFanPair] at *
  rwa [Set.pair_comm]

theorem nFanPair_mem_dart1 (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    nFanPair x V E d ∈ dart1OfFan V E := by
  obtain ⟨a, b⟩ := d
  simp only [dart1OfFan, Set.mem_setOf_eq, nFanPair] at *
  have hb : b ∈ setOfEdge a V E :=
    ⟨hd, hfan.1 (Set.mem_sUnion.mpr ⟨{a, b}, hd, by simp⟩)⟩
  have hσ : sigmaFan x V E a b ∈ setOfEdge a V E := sigma_fan_in_setOfEdge hfan hb
  exact (properties_of_setOfEdge_fan x V E a (sigmaFan x V E a b) hfan).mpr hσ

theorem fFanPair_mem_dart1 (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPair x V E d ∈ dart1OfFan V E := by
  obtain ⟨a, b⟩ := d
  simp only [dart1OfFan, Set.mem_setOf_eq, fFanPair]
  -- {b, inverseSigmaFan x V E b a} ∈ E
  -- 由 INVERSE1：{b, inverse1 b a} ∈ E；由 eq_inverse1：inverse = inverse1
  have hab : {a, b} ∈ E := hd
  have hba : {b, a} ∈ E := by rwa [Set.pair_comm]
  have h1 : {b, inverse1SigmaFan x V E b a} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 a hba
  rwa [inverse_sigma_fan_eq_inverse1 hfan hba] at h1

theorem mono_eFanPair {a b : V3 × V3} (ha : a ∈ dart1OfFan V E)
    (hb : b ∈ dart1OfFan V E) (heq : eFanPair V E a = eFanPair V E b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [eFanPair] at heq
  have ⟨h2, h1⟩ := Prod.mk.inj heq
  exact Prod.ext h1 h2

theorem mono_nFanPair (hfan : FAN x V E) {a b : V3 × V3} (ha : a ∈ dart1OfFan V E)
    (hb : b ∈ dart1OfFan V E) (heq : nFanPair x V E a = nFanPair x V E b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [nFanPair, Prod.mk.injEq] at heq
  obtain ⟨rfl, h2⟩ := heq
  have ha2 : a2 ∈ setOfEdge a1 V E :=
    ⟨ha, hfan.1 (Set.mem_sUnion.mpr ⟨{a1, a2}, ha, by simp⟩)⟩
  have hb2 : b2 ∈ setOfEdge a1 V E :=
    ⟨hb, hfan.1 (Set.mem_sUnion.mpr ⟨{a1, b2}, hb, by simp⟩)⟩
  congr 1; exact mono_sigma_fan hfan ha2 hb2 h2

theorem mono_fFanPair (hfan : FAN x V E) {a b : V3 × V3} (ha : a ∈ dart1OfFan V E)
    (hb : b ∈ dart1OfFan V E) (heq : fFanPair x V E a = fFanPair x V E b) : a = b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [fFanPair, Prod.mk.injEq] at heq
  obtain ⟨rfl, h2⟩ := heq
  -- h2 : inverseSigmaFan a2 a1 = inverseSigmaFan a2 b1
  -- 由 left-inverse：ext_a(inv_a(a1)) = a1, ext_a(inv_a(b1)) = b1
  have ha_e : {a2, a1} ∈ E := by rwa [Set.pair_comm]
  have hb_e : {a2, b1} ∈ E := by rwa [Set.pair_comm]
  have ha1_mem : a1 ∈ setOfEdge a2 V E :=
    ⟨ha_e, hfan.1 (Set.mem_sUnion.mpr ⟨{a2, a1}, ha_e, by simp⟩)⟩
  have heq1 : extensionSigmaFan x V E a2 (inverseSigmaFan x V E a2 a1) = a1 :=
    congrFun (inverse_sigma_fan_comp hfan ha1_mem).2 a1
  have heq2 : extensionSigmaFan x V E a2 (inverseSigmaFan x V E a2 b1) = b1 :=
    congrFun (inverse_sigma_fan_comp hfan ha1_mem).2 b1
  rw [← heq1, ← heq2, h2]

theorem sur_eFanPair {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ d' ∈ dart1OfFan V E, eFanPair V E d' = d := by
  obtain ⟨a, b⟩ := d
  refine ⟨(b, a), ?_, ?_⟩
  · rwa [dart1OfFan, Set.mem_setOf_eq, Set.pair_comm]
  · simp [eFanPair]

theorem sur_nFanPair (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ d' ∈ dart1OfFan V E, nFanPair x V E d' = d := by
  obtain ⟨a, b⟩ := d
  have hb : b ∈ setOfEdge a V E :=
    ⟨hd, hfan.1 (Set.mem_sUnion.mpr ⟨{a, b}, hd, by simp⟩)⟩
  obtain ⟨hmaps, _, hsurj⟩ := sigma_bijOn hfan hb
  have hsurjw : ∃ u ∈ setOfEdge a V E, sigmaFan x V E a u = b :=
    (Set.mem_image (sigmaFan x V E a) (setOfEdge a V E) b).mp (@hsurj b hb)
  obtain ⟨u, hu, hσ⟩ := hsurjw
  refine ⟨(a, u), (properties_of_setOfEdge_fan x V E a u hfan).mpr hu, ?_⟩
  exact Prod.ext rfl hσ

theorem sur_fFanPair (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    ∃ d' ∈ dart1OfFan V E, fFanPair x V E d' = d := by
  obtain ⟨a, b⟩ := d
  have hb : b ∈ setOfEdge a V E :=
    ⟨hd, hfan.1 (Set.mem_sUnion.mpr ⟨{a, b}, hd, by simp⟩)⟩
  have hσb : sigmaFan x V E a b ∈ setOfEdge a V E := sigma_fan_in_setOfEdge hfan hb
  refine ⟨(sigmaFan x V E a b, a), ?_, ?_⟩
  · -- {σ_a(b), a} ∈ E
    have h1 : {a, sigmaFan x V E a b} ∈ E :=
      (properties_of_setOfEdge_fan x V E a (sigmaFan x V E a b) hfan).mpr hσb
    simp only [dart1OfFan, Set.mem_setOf_eq]
    rwa [Set.pair_comm]
  · simp only [fFanPair]
    congr 1
    -- inverseSigmaFan x V E a (sigmaFan x V E a b) = b
    have hext : extensionSigmaFan x V E a b = sigmaFan x V E a b := by
      rw [extensionSigmaFan, if_neg (by simpa using hb)]
    rw [← hext]
    exact congrFun (inverse_sigma_fan_comp hfan hb).1 b

/-- HOL `condition_hypermap_fan`：e ∘ n ∘ f1 = I on dart1。 -/
theorem condition_hypermap_fan (hfan : FAN x V E) :
    ∀ d ∈ dart1OfFan V E, eFanPair V E (nFanPair x V E (fFanPair x V E d)) = d := by
  intro ⟨a, b⟩ hd
  simp only [eFanPair, nFanPair, fFanPair]
  -- e(n(f(a,b))) = e(n(b, inv_b(a))) = e(b, σ_b(inv_b(a))) = (σ_b(inv_b(a)), b)
  -- 需要 σ_b(inv_b(a)) = a
  have hba : {b, a} ∈ E := by rwa [Set.pair_comm]
  -- inv_b(a) = inv1_b(a)
  have hinv : inverseSigmaFan x V E b a = inverse1SigmaFan x V E b a :=
    (inverse_sigma_fan_eq_inverse1 hfan hba).symm
  -- σ_b(inv1_b(a)) = a（INVERSE1 的第二个条件）
  have hσinv : sigmaFan x V E b (inverse1SigmaFan x V E b a) = a :=
    (INVERSE1_SIGMA_FAN hfan).2.1 a hba
  congr 1
  rw [hinv]
  exact hσinv

/-- HOL `plain_hypermap_fan`：e² = I on dart1。 -/
theorem eFanPair_sq :
    ∀ d ∈ dart1OfFan V E, eFanPair V E (eFanPair V E d) = d := by
  intro ⟨a, b⟩ _
  simp [eFanPair]

/-- HOL `e_fan_no_fix_point`。 -/
theorem e_fan_no_fix (hfan : FAN x V E) :
    ∀ d ∈ dart1OfFan V E, eFanPair V E d ≠ d := by
  obtain ⟨hsub, hgraph, _, hfan2, hfan6, _⟩ := hfan
  intro ⟨a, b⟩ hd heq
  simp only [eFanPair] at heq
  obtain ⟨rfl, _⟩ := heq
  have he : {a} ∈ E := by
    simp only [dart1OfFan, Set.mem_setOf_eq] at hd
    convert hd using 2; ext; simp
  exact hfan6 {a} he (collinear_pair ℝ x a)

/-- HOL `f_fan_no_fix_point`。 -/
theorem f_fan_no_fix (hfan : FAN x V E) :
    ∀ d ∈ dart1OfFan V E, fFanPair x V E d ≠ d := by
  obtain ⟨hsub, hgraph, _, hfan2, hfan6, _⟩ := hfan
  intro ⟨a, b⟩ hd heq
  simp only [fFanPair] at heq
  have h1 : b = a := (Prod.ext_iff.mp heq).1
  have hd' : (a, a) ∈ dart1OfFan V E := by
    simp only [dart1OfFan, Set.mem_setOf_eq] at hd ⊢
    rw [h1] at hd; exact hd
  have he : {a} ∈ E := by
    simp only [dart1OfFan, Set.mem_setOf_eq] at hd'
    simpa using hd'
  exact hfan6 {a} he (collinear_pair ℝ x a)

/-! ## Node Iteration and Distinct Nodes (`fan.hl:2247-2294`) -/

/-- HOL fan.hl:423 `remark1_fan` 的互异性分量：`{v,w} ∈ E → v ≠ w`。 -/
theorem edge_ne_of_fan (hfan : FAN x V E) (he : {v, w} ∈ E) : v ≠ w := by
  intro hveq
  refine fan_not_collinear hfan he ?_
  rw [hveq]
  show Collinear ℝ ({x, w, w} : Set V3)
  simpa using collinear_pair ℝ x w

/-- HOL fan.hl:2255 `power_n_fan`：n-迭代在点对上的显式形态
（二元组移植；纯定义推论，无需 FAN）。 -/
theorem nFanPair_iterate (x : V3) (V : Set V3) (E : Set (Set V3))
    (v w : V3) (l : ℕ) :
    (nFanPair x V E)^[l] (v, w) = (v, (sigmaFan x V E v)^[l] w) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp [nFanPair]

/-- HOL fan.hl:2267 `distinct_nodes`（二元组形态；纯定义推论）。 -/
theorem distinct_nodes (x : V3) (V : Set V3) (E : Set (Set V3))
    (k l : ℕ) (a : V3 × V3) :
    (nFanPair x V E)^[k] (eFanPair V E a) = eFanPair V E ((nFanPair x V E)^[l] a) →
    (nFanPair x V E)^[l] a = a := by
  obtain ⟨v, w⟩ := a
  intro heq
  simp only [eFanPair, nFanPair_iterate, Prod.mk.injEq] at heq
  obtain ⟨h1, _⟩ := heq
  show (nFanPair x V E)^[l] (v, w) = (v, w)
  rw [nFanPair_iterate, ← h1]

/-- HOL fan.hl:2283 `edge_lie_different_nodes`（二元组形态）：e a 与
n-迭代 a 不相等（否则第一分量给 v = w，违反 FAN 互异性）。 -/
theorem edge_lie_different_nodes (hfan : FAN x V E) (n : ℕ) (a : V3 × V3)
    (ha : a ∈ dart1OfFan V E) :
    eFanPair V E a ≠ (nFanPair x V E)^[n] a := by
  obtain ⟨v, w⟩ := a
  simp only [dart1OfFan, Set.mem_setOf_eq] at ha
  simp only [eFanPair]
  intro heq
  simp only [nFanPair_iterate, Prod.mk.injEq] at heq
  exact edge_ne_of_fan hfan ha heq.1.symm

/-- HOL fan.hl:2832+2843 `fully_surrounded_is_non_isolated_fan` /
`dartset_fully_surrounded_is_non_isolated_fan`（二元组移植）：FAN +
每点度数 > 1 ⟹ 无孤立点，即 `dartOfFan = dart1OfFan`。 -/
theorem dartOfFan_eq_dart1_of_surrounded (hfan : FAN x V E)
    (hdeg : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) :
    dartOfFan V E = dart1OfFan V E := by
  rw [dartOfFan, Set.union_eq_right]
  rintro ⟨v, w⟩ ⟨-, hv, hsoe⟩
  simp only at hv hsoe
  have h1 := hdeg _ hv
  rw [hsoe, Set.ncard_empty] at h1
  simp at h1

/-- 有限支撑双射 → Equiv.Perm（identity outside finset）。 -/
noncomputable def Equiv.Perm.ofFiniteSupport {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α) (hf : Set.BijOn f ↑s ↑s) : Equiv.Perm α :=
  let g : α → α := fun x => if x ∈ s then f x else x
  Equiv.ofBijective g (by
    constructor
    · intro a b h
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
      · simp only [g, ha, hb, ite_true] at h
        exact hf.injOn (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h
      · simp only [g, ha, hb, ite_true, ite_false] at h
        exact absurd (h ▸ hf.mapsTo (Finset.mem_coe.mpr ha)) hb
      · simp only [g, ha, hb, ite_false, ite_true] at h
        exact absurd (h.symm ▸ hf.mapsTo (Finset.mem_coe.mpr hb)) ha
      · simp only [g, ha, hb, ite_false] at h; exact h
    · intro y
      by_cases hy : y ∈ s
      · obtain ⟨x, hx, hfx⟩ := hf.surjOn (Finset.mem_coe.mpr hy)
        exact ⟨x, by simp [g, Finset.mem_coe.mp hx, hfx]⟩
      · exact ⟨y, by simp [g, hy]⟩)

/-- BijOn on `s` lifts to BijOn of `res f ↑fs` on `↑fs`（Set 层 membership
分情形，`res` 的 ite 条件 `d ∈ ↑fs` 与 `hd` 句法一致，simp 合同直接点燃）。 -/
theorem bijOn_res {α : Type*} [DecidableEq α] {f : α → α} {s : Set α}
    {fs : Finset α} (hs : ↑fs = s)
    (hf : Set.BijOn f s s) : Set.BijOn (res f ↑fs) ↑fs ↑fs := by
  have hmem : ∀ d, d ∈ (↑fs : Set α) ↔ d ∈ s := fun d => by rw [hs]
  refine ⟨fun d hd => ?_, fun a ha b hb hfab => ?_, fun y hy => ?_⟩
  · simp only [res, hd]
    exact hmem _ |>.mpr (hf.1 (hmem _ |>.mp hd))
  · simp only [res, ha, hb] at hfab
    exact hf.2.1 (hmem _ |>.mp ha) (hmem _ |>.mp hb) hfab
  · obtain ⟨x, hx, hfx⟩ := hf.2.2 (hmem _ |>.mp hy)
    refine ⟨x, hmem _ |>.mpr hx, ?_⟩
    simp only [res, hmem _ |>.mpr hx]
    exact hfx

/-- `res f ↑s` bij → Equiv.Perm（by_cases 直接对 Set 命题分情形）。 -/
noncomputable def extendPerm {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hf : Set.BijOn (res f ↑s) ↑s ↑s) : Equiv.Perm α :=
  Equiv.ofBijective (res f ↑s) (show Function.Bijective (res f ↑s) from by
    constructor
    · intro a b h
      by_cases ha : a ∈ (↑s : Set α) <;> by_cases hb : b ∈ (↑s : Set α)
      · exact hf.2.1 ha hb h
      · simp only [res, ha, hb] at h
        have hma := hf.1 ha
        simp only [res, ha] at hma
        rw [h] at hma
        exact absurd hma hb
      · simp only [res, ha, hb] at h
        have hmb := hf.1 hb
        simp only [res, hb] at hmb
        rw [← h] at hmb
        exact absurd hmb ha
      · simp only [res, ha, hb] at h; exact h
    · intro y
      by_cases hy : y ∈ (↑s : Set α)
      · obtain ⟨x, hx, hfx⟩ := hf.2.2 hy
        exact ⟨x, hfx⟩
      · exact ⟨y, if_neg hy⟩)

/-- `extendPerm` 落在 `↑s` 内时按 `f` 取值。展开链
`extendPerm → Equiv.ofBijective`（两版 Mathlib 均 `toFun := f`）先经 `show`
归约到 `res` 层，再 `unfold res` 让 ite 带上 `res` 自己的 Decidable 实例，
`if_pos/if_neg` 以元变量赋值对齐——避开 4.36 的 simp 引擎与 TC 实例分叉。 -/
theorem apply_extendPerm_of_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → α} {hf : Set.BijOn (res f ↑s) ↑s ↑s} {x : α}
    (hx : x ∈ (↑s : Set α)) : extendPerm s f hf x = f x := by
  show (res f ↑s) x = f x
  unfold res
  exact if_pos hx

/-- `extendPerm` 落在 `↑s` 外时为恒等。 -/
theorem apply_extendPerm_of_not_mem {α : Type*} [DecidableEq α] {s : Finset α}
    {f : α → α} {hf : Set.BijOn (res f ↑s) ↑s ↑s} {x : α}
    (hx : x ∉ (↑s : Set α)) : extendPerm s f hf x = x := by
  show (res f ↑s) x = x
  unfold res
  exact if_neg hx

/-- `extendPerm` permutes `s`。 -/
theorem extendPerm_permutes {α : Type*} [DecidableEq α] {s : Finset α} {f : α → α}
    {hf : Set.BijOn (res f ↑s) ↑s ↑s} :
    PermutesOn (extendPerm s f hf) s := by
  intro x hx
  have hnot : x ∉ (↑s : Set α) := fun hmem => hx (Finset.mem_coe.mp hmem)
  show (extendPerm s f hf) x = x
  exact apply_extendPerm_of_not_mem hnot

/-- HOL fan_defs.hl `hypermap_of_fan`（proof-parameterized）。 -/
noncomputable def hypermapOfFan (x : V3) (V : Set V3) (E : Set (Set V3))
    (hfan : FAN x V E) : Hypermap (V3 × V3) :=
  have hD := finite_dart1_fan hfan
  have hs : ↑hD.toFinset = dart1OfFan V E := hD.coe_toFinset
  -- dart1OfFan 层的 Set 级 BijOn（e/n/f 各一）
  have hset_e : Set.BijOn (eFanPair V E) (dart1OfFan V E) (dart1OfFan V E) :=
    show Set.BijOn (eFanPair V E) (dart1OfFan V E) (dart1OfFan V E) from
    ⟨fun d hd => eFanPair_mem_dart1 hd,
     fun a ha b hb heq => by
       have heq2 : eFanPair V E (eFanPair V E a) = eFanPair V E (eFanPair V E b) :=
         congrArg (eFanPair V E) heq
       rw [← eFanPair_sq a ha, heq2, eFanPair_sq b hb],
     fun y hy => ⟨eFanPair V E y, eFanPair_mem_dart1 hy, eFanPair_sq y hy⟩⟩
  have hset_n : Set.BijOn (nFanPair x V E) (dart1OfFan V E) (dart1OfFan V E) :=
    show Set.BijOn (nFanPair x V E) (dart1OfFan V E) (dart1OfFan V E) from
    ⟨fun d hd => nFanPair_mem_dart1 hfan hd,
     fun a ha b hb heq => mono_nFanPair hfan ha hb heq,
     fun y hy => sur_nFanPair hfan hy⟩
  have hset_f : Set.BijOn (fFanPair x V E) (dart1OfFan V E) (dart1OfFan V E) :=
    show Set.BijOn (fFanPair x V E) (dart1OfFan V E) (dart1OfFan V E) from
    ⟨fun d hd => fFanPair_mem_dart1 hfan hd,
     fun a ha b hb heq => mono_fFanPair hfan ha hb heq,
     fun y hy => sur_fFanPair hfan hy⟩
  -- 提升 Finset 层
  have hbij_e := bijOn_res hs hset_e
  have hbij_n := bijOn_res hs hset_n
  have hbij_f := bijOn_res hs hset_f
  { darts := hD.toFinset
    edgeMap := extendPerm hD.toFinset (eFanPair V E) hbij_e
    nodeMap := extendPerm hD.toFinset (nFanPair x V E) hbij_n
    faceMap := extendPerm hD.toFinset (fFanPair x V E) hbij_f
    edgeMap_permutes := extendPerm_permutes
    nodeMap_permutes := extendPerm_permutes
    faceMap_permutes := extendPerm_permutes
    comp_eq_one := by
      have hmemS : ∀ d, d ∈ (↑hD.toFinset : Set (V3 × V3)) ↔ d ∈ dart1OfFan V E :=
        fun d => by rw [hs]
      refine Equiv.Perm.ext fun d => ?_
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hd : d ∈ (↑hD.toFinset : Set (V3 × V3))
      · have hfd : fFanPair x V E d ∈ (↑hD.toFinset : Set (V3 × V3)) :=
          hmemS _ |>.mpr (fFanPair_mem_dart1 hfan (hmemS _ |>.mp hd))
        have hnfd : nFanPair x V E (fFanPair x V E d) ∈ (↑hD.toFinset : Set (V3 × V3)) :=
          hmemS _ |>.mpr (nFanPair_mem_dart1 hfan
            (fFanPair_mem_dart1 hfan (hmemS _ |>.mp hd)))
        show extendPerm hD.toFinset (eFanPair V E) hbij_e
            (extendPerm hD.toFinset (nFanPair x V E) hbij_n
              (extendPerm hD.toFinset (fFanPair x V E) hbij_f d)) = d
        rw [apply_extendPerm_of_mem hd, apply_extendPerm_of_mem hfd,
          apply_extendPerm_of_mem hnfd]
        exact condition_hypermap_fan hfan d (hmemS _ |>.mp hd)
      · show extendPerm hD.toFinset (eFanPair V E) hbij_e
            (extendPerm hD.toFinset (nFanPair x V E) hbij_n
              (extendPerm hD.toFinset (fFanPair x V E) hbij_f d)) = d
        rw [apply_extendPerm_of_not_mem hd, apply_extendPerm_of_not_mem hd,
          apply_extendPerm_of_not_mem hd] }

/-- HOL fan.hl `edge_map permutes dart` 分量（hypermapOfFan 打包后的一行引理）。 -/
theorem edgePermutesOfFan (hfan : FAN x V E) :
    PermutesOn (hypermapOfFan x V E hfan).edgeMap (hypermapOfFan x V E hfan).darts :=
  (hypermapOfFan x V E hfan).edgeMap_permutes

/-- HOL fan.hl:2875 `AAUHTVE` — hypermap 分量恒等式（打包一行引理）。 -/
theorem compEqOneOfFan (hfan : FAN x V E) :
    (hypermapOfFan x V E hfan).edgeMap * (hypermapOfFan x V E hfan).nodeMap *
      (hypermapOfFan x V E hfan).faceMap = 1 :=
  (hypermapOfFan x V E hfan).comp_eq_one

/-- HOL fan.hl:2872 `AAUHTVE`（二元组 dart1 版本）：hypermapOfFan 的
分量性质总打包。 -/
theorem AAUHTVE (hfan : FAN x V E) :
    (dart1OfFan V E).Finite ∧
    PermutesOn (hypermapOfFan x V E hfan).edgeMap (hypermapOfFan x V E hfan).darts ∧
    PermutesOn (hypermapOfFan x V E hfan).nodeMap (hypermapOfFan x V E hfan).darts ∧
    PermutesOn (hypermapOfFan x V E hfan).faceMap (hypermapOfFan x V E hfan).darts ∧
    (hypermapOfFan x V E hfan).edgeMap * (hypermapOfFan x V E hfan).nodeMap *
      (hypermapOfFan x V E hfan).faceMap = 1 ∧
    (∀ d ∈ dart1OfFan V E, eFanPair V E (eFanPair V E d) = d) ∧
    (∀ d ∈ dart1OfFan V E, eFanPair V E d ≠ d) ∧
    (∀ d ∈ dart1OfFan V E, fFanPair x V E d ≠ d) ∧
    (∀ k l : ℕ, ∀ d ∈ dart1OfFan V E,
      (nFanPair x V E)^[k] (eFanPair V E d) =
        eFanPair V E ((nFanPair x V E)^[l] d) →
      (nFanPair x V E)^[l] d = d) ∧
    (∀ n : ℕ, ∀ d ∈ dart1OfFan V E,
      eFanPair V E d ≠ (nFanPair x V E)^[n] d) :=
  ⟨finite_dart1_fan hfan, edgePermutesOfFan hfan,
    (hypermapOfFan x V E hfan).nodeMap_permutes,
    (hypermapOfFan x V E hfan).faceMap_permutes, compEqOneOfFan hfan,
    eFanPair_sq, e_fan_no_fix hfan, f_fan_no_fix hfan,
    fun k l d hd => distinct_nodes x V E k l d,
    fun n d hd => edge_lie_different_nodes hfan n d hd⟩

end Kepler.Text.Fan

/- 计划（F6）：hypermapOfFan 证明参数化 → conforming_bijection（需
Hypermap.faceSet）→ fan.hl d1_fan/e1/e2/e3_fan 区域引理。 -/
