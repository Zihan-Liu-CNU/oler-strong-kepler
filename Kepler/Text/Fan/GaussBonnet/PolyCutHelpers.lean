/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Standalone elementary 3D affine-cone (`affGt`/`affGe`/`affLt`), coplanarity,
cross-product (`JBDNJJB`), and angle helpers extracted from the retired
`Planarity*` modules for downstream `Polytope`, `Local*`, `Packing*`, and
`TameLp` consumers.
-/
module

public import Kepler.Text.Fan.GaussBonnet.VectorBridge
public import Kepler.Geom.Coplanar

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text

open Kepler.Geom
open Kepler.Text.Fan
open Kepler.Text.Fan.GaussBonnet
open Classical
open scoped Topology BigOperators

/-! ## 1. Elementary set, topology, and angle helpers -/

/-- Angle between two vectors in `V3` (`π/2` if either is zero). -/
noncomputable def vectorAngle (x y : V3) : ℝ :=
  if x = 0 ∨ y = 0 then Real.pi / 2
  else Real.arccos ((x ⬝ᵥ y) / (‖x‖ * ‖y‖))

/-- Distinct pair has cardinality 2. -/
theorem CARD_2_FAN {v w : V3} (h : v ≠ w) : ({v, w} : Set V3).ncard = 2 :=
  Set.ncard_pair h

/-- Every connected component of `yfan` is a subset of `yfan`. -/
theorem topological_component_subset_yfan {x : V3} {V : Set V3} {E : Set (Set V3)}
    {U : Set V3} (hU : U ∈ topologicalComponentYfan x V E) :
    U ⊆ yfan x V E := by
  obtain ⟨y, _, rfl⟩ := hU
  exact connectedComponentIn_subset (yfan x V E) y

/-- Each edge blade `affGe {x} {u, w}` is contained in `xfan x V E`. -/
theorem AFF_GE_SUBSET_XFAN (x : V3) (V : Set V3) (E : Set (Set V3)) (u w : V3)
    (huw : {u, w} ∈ E) :
    affGe ({x} : Set V3) ({u, w} : Set V3) ⊆ xfan x V E := by
  intro y hy
  exact ⟨{u, w}, huw, hy⟩

private theorem collinear3_zero_sub' {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha
    rw [sub_self]
    exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]
    simp only [sub_zero]

private theorem azimSpec_sub' {x a b c : V3} {θ : ℝ} :
    AzimSpec x a b c θ ↔ AzimSpec 0 (a - x) (b - x) (c - x) θ := by
  unfold AzimSpec
  simp only [sub_zero, dist_eq_norm, sub_ne_zero]

/-- Translation invariance of `azim`. -/
theorem azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [collinear3_zero_sub' (x := x) (a := a) (b := b),
    collinear3_zero_sub' (x := x) (a := a) (b := c)]
  have hpred : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) :=
    funext fun _ => propext azimSpec_sub'
  rw [hpred]

/-! ## 2. Generic `Affsign` finite-tuple characterizations -/

private theorem affsign_1_2 {sgn : ℝ → Prop}
    (hadd : ∀ a b, sgn a → sgn b → sgn (a + b))
    (hsplit : ∀ c, sgn c → ∃ a b, sgn a ∧ sgn b ∧ a + b = c)
    {x v w : V3} (hdis : Disjoint ({x} : Set V3) {v, w}) :
    {y | Affsign sgn {x} {v, w} y} =
      {y | ∃ t1 t2 t3 : ℝ, sgn t2 ∧ sgn t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton x) (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton x) (by simp [h])
  ext y
  simp only [Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    by_cases hvw : v = w
    · subst hvw
      have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by
        ext z; simp; tauto
      rw [hfin', Finset.sum_pair hxv] at hsum hone
      obtain ⟨t2, t3, ht2, ht3, ht23⟩ := hsplit (f v) (hsgn v (by simp))
      refine ⟨f x, t2, t3, ht2, ht3, by linarith, ?_⟩
      rw [hsum, ← ht23, add_smul]; abel
    · have hfin' : hfin.toFinset = ({x, v, w} : Finset V3) := by
        ext z; simp; tauto
      rw [hfin', Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw] at hsum hone
      refine ⟨f x, f v, f w, hsgn v (by simp), hsgn w (by simp), by linarith, ?_⟩
      rw [hsum]; abel
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    have hfin : ({x} ∪ ({v, w} : Set V3)).Finite :=
      (Set.finite_singleton x).union ((Set.finite_singleton v).union (Set.finite_singleton w))
    by_cases hvw : v = w
    · subst hvw
      have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by ext z; simp; tauto
      refine ⟨fun z => if z = x then t1 else t2 + t3, hfin, ?_, ?_, ?_⟩
      · rw [hfin', Finset.sum_pair hxv]; simp only [↓reduceIte, hxv.symm]
        rw [add_smul]; abel
      · intro z hz
        have hzv : z = v := by simpa using hz
        subst hzv; simp only [hxv.symm, ↓reduceIte]; exact hadd t2 t3 ht2 ht3
      · rw [hfin', Finset.sum_pair hxv]; simp only [↓reduceIte, hxv.symm]; linarith
    · have hfin' : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
      refine ⟨fun z => if z = x then t1 else if z = v then t2 else t3, hfin, ?_, ?_, ?_⟩
      · rw [hfin', Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw]
        simp only [↓reduceIte, hxv.symm, hxw.symm, Ne.symm hvw]; abel
      · intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · simp only [hxv.symm, ↓reduceIte]; exact ht2
        · simp only [hxw.symm, Ne.symm hvw, ↓reduceIte]; exact ht3
      · rw [hfin', Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw]
        simp only [↓reduceIte, hxv.symm, hxw.symm, Ne.symm hvw]; linarith

private theorem affsign_2_1 {sgn : ℝ → Prop}
    {x v w : V3} (hdis : Disjoint ({x, v} : Set V3) {w}) :
    {y | Affsign sgn {x, v} {w} y} =
      {y | ∃ t1 t2 t3 : ℝ, sgn t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} := by
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert x {v}) (by simp [h])
  have hvw : v ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x rfl) (by simp [h])
  ext y
  simp only [Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    by_cases hxv : x = v
    · subst hxv
      have hfin' : hfin.toFinset = ({x, w} : Finset V3) := by ext z; simp; tauto
      rw [hfin', Finset.sum_pair hxw] at hsum hone
      refine ⟨f x, 0, f w, hsgn w (Set.mem_singleton w), by linarith, ?_⟩
      rw [hsum, zero_smul, add_zero]
    · have hfin' : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
      rw [hfin', Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw] at hsum hone
      refine ⟨f x, f v, f w, hsgn w (Set.mem_singleton w), by linarith, ?_⟩
      rw [hsum]; abel
  · rintro ⟨t1, t2, t3, ht3, hone, rfl⟩
    have hfin : (({x, v} : Set V3) ∪ {w}).Finite :=
      ((Set.finite_singleton x).union (Set.finite_singleton v)).union (Set.finite_singleton w)
    by_cases hxv : x = v
    · subst hxv
      have hfin' : hfin.toFinset = ({x, w} : Finset V3) := by ext z; simp; tauto
      refine ⟨fun z => if z = x then t1 + t2 else t3, hfin, ?_, ?_, ?_⟩
      · rw [hfin', Finset.sum_pair hxw]; simp only [↓reduceIte, hxw.symm]
        rw [add_smul]
      · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
        simp only [hxw.symm, ↓reduceIte]; exact ht3
      · rw [hfin', Finset.sum_pair hxw]; simp only [↓reduceIte, hxw.symm]; linarith
    · have hfin' : hfin.toFinset = ({x, v, w} : Finset V3) := by ext z; simp; tauto
      refine ⟨fun z => if z = x then t1 else if z = v then t2 else t3, hfin, ?_, ?_, ?_⟩
      · rw [hfin', Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw]
        simp only [↓reduceIte, Ne.symm hxv, hxw.symm, hvw.symm]; abel
      · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
        simp only [hxw.symm, hvw.symm, ↓reduceIte]; exact ht3
      · rw [hfin', Finset.sum_insert (by simp [hxv, hxw]), Finset.sum_pair hvw]
        simp only [↓reduceIte, Ne.symm hxv, hxw.symm, hvw.symm]; linarith

private theorem affsign_1_3_pos {x v u w : V3} (hdis : Disjoint ({x} : Set V3) {v, u, w}) :
    affGt ({x} : Set V3) {v, u, w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t2 ∧ 0 < t3 ∧ 0 < t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧ y = t1 • x + t2 • v + t3 • u + t4 • w} := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton x) (by simp [h])
  have hxu : x ≠ u := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton x) (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_singleton x) (by simp [h])
  ext y
  simp only [affGt, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hx_mem : x ∈ hfin.toFinset := by simp
    have hrest : hfin.toFinset.erase x = ({v, u, w} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzx, rfl | hz⟩
        · exact absurd rfl hzx
        · exact hz
      · intro hz
        refine ⟨?_, Or.inr hz⟩
        rintro rfl
        rcases hz with rfl | rfl | rfl <;> contradiction
    rw [← Finset.add_sum_erase _ _ hx_mem, hrest] at hsum hone
    have hpos : ∀ z ∈ ({v, u, w} : Finset V3), 0 < f z := fun z hz =>
      hsgn z (by simpa using hz)
    by_cases hvu : v = u
    · subst hvu
      by_cases hvw : v = w
      · subst hvw
        have hS : ({v, v, v} : Finset V3) = {v} := by ext z; simp
        rw [hS, Finset.sum_singleton] at hsum hone
        have hv0 : 0 < f v := hpos v (by simp)
        refine ⟨f x, f v / 3, f v / 3, f v / 3, by linarith, by linarith, by linarith,
          by linarith, ?_⟩
        rw [hsum]; module
      · have hS : ({v, v, w} : Finset V3) = {v, w} := by ext z; simp
        rw [hS, Finset.sum_pair hvw] at hsum hone
        have hv0 : 0 < f v := hpos v (by simp)
        have hw0 : 0 < f w := hpos w (by simp)
        refine ⟨f x, f v / 2, f v / 2, f w, by linarith, by linarith, hw0, by linarith, ?_⟩
        rw [hsum]; module
    · by_cases hvw : v = w
      · subst hvw
        have hS : ({v, u, v} : Finset V3) = {v, u} := by ext z; simp [or_comm]
        rw [hS, Finset.sum_pair hvu] at hsum hone
        have hv0 : 0 < f v := hpos v (by simp)
        have hu0 : 0 < f u := hpos u (by simp)
        refine ⟨f x, f v / 2, f u, f v / 2, by linarith, hu0, by linarith, by linarith, ?_⟩
        rw [hsum]; module
      · by_cases huw : u = w
        · subst huw
          have hS : ({v, u, u} : Finset V3) = {v, u} := by ext z; simp
          rw [hS, Finset.sum_pair hvu] at hsum hone
          have hv0 : 0 < f v := hpos v (by simp)
          have hu0 : 0 < f u := hpos u (by simp)
          refine ⟨f x, f v, f u / 2, f u / 2, hv0, by linarith, by linarith, by linarith, ?_⟩
          rw [hsum]; module
        · rw [Finset.sum_insert (by simp [hvu, hvw]), Finset.sum_pair huw] at hsum hone
          refine ⟨f x, f v, f u, f w, hpos v (by simp), hpos u (by simp), hpos w (by simp),
            by linarith, ?_⟩
          rw [hsum]; abel
  · rintro ⟨t1, t2, t3, t4, ht2, ht3, ht4, hone, rfl⟩
    have hfin : ({x} ∪ ({v, u, w} : Set V3)).Finite :=
      (Set.finite_singleton x).union
        ((Set.finite_singleton v).union ((Set.finite_singleton u).union (Set.finite_singleton w)))
    let f : V3 → ℝ := fun z =>
      (if z = x then t1 else 0) + (if z = v then t2 else 0) +
      (if z = u then t3 else 0) + (if z = w then t4 else 0)
    have hmem : ∀ z, z ∈ hfin.toFinset ↔ z = x ∨ z = v ∨ z = u ∨ z = w := by
      intro z; simp; tauto
    have hsum_s : ∑ z ∈ hfin.toFinset, f z = t1 + t2 + t3 + t4 := by
      simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem,
        true_or, or_true, ↓reduceIte]
    have hsum_v : ∑ z ∈ hfin.toFinset, f z • z = t1 • x + t2 • v + t3 • u + t4 • w := by
      simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        hmem, true_or, or_true, ↓reduceIte]
    refine ⟨f, hfin, hsum_v.symm, ?_, by linarith⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hzx : z ≠ x := by rintro rfl; rcases hz with rfl | rfl | rfl <;> contradiction
    simp only [f, hzx, ↓reduceIte, zero_add]
    have h2 : 0 ≤ (if z = v then t2 else 0) := by split_ifs <;> linarith
    have h3 : 0 ≤ (if z = u then t3 else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if z = w then t4 else 0) := by split_ifs <;> linarith
    rcases hz with rfl | rfl | rfl
    · simp only [↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith

/-- Explicit 1+2 strict affine cone characterization. -/
theorem aff_gt_1_2 {x v w : V3} (hdis : Disjoint ({x} : Set V3) {v, w}) :
    affGt {x} {v, w} =
      {y | ∃ t1 t2 t3 : ℝ, 0 < t2 ∧ 0 < t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} :=
  affsign_1_2 (fun _ _ ha hb => add_pos ha hb)
    (fun c hc => ⟨c / 2, c / 2, by linarith, by linarith, by ring⟩) hdis

/-- Explicit 1+2 non-strict affine cone characterization. -/
theorem aff_ge_1_2 {x v u : V3} (hdis : Disjoint ({x} : Set V3) {v, u}) :
    affGe {x} {v, u} =
      {y | ∃ t1 t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • u} :=
  affsign_1_2 (fun _ _ ha hb => add_nonneg ha hb)
    (fun c hc => ⟨c, 0, hc, le_rfl, by ring⟩) hdis

/-- Explicit 2+1 negative open half-space characterization. -/
theorem AFF_LT_2_1 {x v w : V3} (hdis : Disjoint ({x, v} : Set V3) {w}) :
    affLt {x, v} {w} =
      {y | ∃ t1 t2 t3 : ℝ, t3 < 0 ∧ t1 + t2 + t3 = 1 ∧
        y = t1 • x + t2 • v + t3 • w} :=
  affsign_2_1 hdis

/-- Explicit 1+3 open solid-cone characterization. -/
theorem AFF_GT_1_3 (x v u w : V3)
    (hdis : Disjoint ({x} : Set V3) {v, u, w}) :
    affGt ({x} : Set V3) {v, u, w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t2 ∧ 0 < t3 ∧ 0 < t4 ∧
        t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • u + t4 • w} :=
  affsign_1_3_pos hdis

/-- Explicit 2+2 open affine wedge characterization. -/
theorem affGt2_2 {x v u w : V3} (hdis : Disjoint ({x, u} : Set V3) {v, w}) :
    affGt {x, u} {v, w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t3 ∧ 0 < t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • u + t3 • v + t4 • w} := by
  have hxv : x ≠ v := fun h => Set.disjoint_left.mp hdis (Set.mem_insert x {u}) (by simp [h])
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert x {u}) (by simp [h])
  have huv : u ≠ v := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x rfl) (by simp [h])
  have huw : u ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x rfl) (by simp [h])
  ext y
  simp only [affGt, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hdisS : Disjoint ({x, u} : Finset V3) ({v, w} : Finset V3) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact Set.disjoint_left.mp hdis (by simpa using h1) (by simpa using h2)
    have hfin' : hfin.toFinset = ({x, u} : Finset V3) ∪ ({v, w} : Finset V3) := by
      ext z; simp; tauto
    rw [hfin', Finset.sum_union hdisS] at hsum hone
    have hA : ∃ t1 t2 : ℝ, (∑ z ∈ ({x, u} : Finset V3), f z) = t1 + t2 ∧
        (∑ z ∈ ({x, u} : Finset V3), f z • z) = t1 • x + t2 • u := by
      by_cases hxu : x = u
      · subst hxu
        exact ⟨f x, 0, by simp, by simp⟩
      · exact ⟨f x, f u, Finset.sum_pair hxu, Finset.sum_pair hxu⟩
    have hB : ∃ t3 t4 : ℝ, 0 < t3 ∧ 0 < t4 ∧
        (∑ z ∈ ({v, w} : Finset V3), f z) = t3 + t4 ∧
        (∑ z ∈ ({v, w} : Finset V3), f z • z) = t3 • v + t4 • w := by
      by_cases hvw : v = w
      · subst hvw
        have hv0 : 0 < f v := hsgn v (by simp)
        refine ⟨f v / 2, f v / 2, by linarith, by linarith, by simp, ?_⟩
        simp; module
      · exact ⟨f v, f w, hsgn v (by simp), hsgn w (by simp),
          Finset.sum_pair hvw, Finset.sum_pair hvw⟩
    obtain ⟨t1, t2, hAs, hAv⟩ := hA
    obtain ⟨t3, t4, ht3, ht4, hBs, hBv⟩ := hB
    refine ⟨t1, t2, t3, t4, ht3, ht4, by linarith, ?_⟩
    rw [hsum, hAv, hBv]; abel
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, hone, rfl⟩
    have hfin : (({x, u} : Set V3) ∪ {v, w}).Finite :=
      ((Set.finite_singleton x).union (Set.finite_singleton u)).union
        ((Set.finite_singleton v).union (Set.finite_singleton w))
    let f : V3 → ℝ := fun z =>
      (if z = x then t1 else 0) + (if z = u then t2 else 0) +
      (if z = v then t3 else 0) + (if z = w then t4 else 0)
    have hmem : ∀ z, z ∈ hfin.toFinset ↔ z = x ∨ z = u ∨ z = v ∨ z = w := by
      intro z; simp; tauto
    have hsum_s : ∑ z ∈ hfin.toFinset, f z = t1 + t2 + t3 + t4 := by
      simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem,
        true_or, or_true, ↓reduceIte]
    have hsum_v : ∑ z ∈ hfin.toFinset, f z • z = t1 • x + t2 • u + t3 • v + t4 • w := by
      simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        hmem, true_or, or_true, ↓reduceIte]
    refine ⟨f, hfin, hsum_v.symm, ?_, by linarith⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    have hzx : z ≠ x := by rintro rfl; rcases hz with rfl | rfl <;> contradiction
    have hzu : z ≠ u := by rintro rfl; rcases hz with rfl | rfl <;> contradiction
    simp only [f, hzx, hzu, ↓reduceIte, zero_add]
    have h3 : 0 ≤ (if z = v then t3 else 0) := by split_ifs <;> linarith
    have h4 : 0 ≤ (if z = w then t4 else 0) := by split_ifs <;> linarith
    rcases hz with rfl | rfl
    · simp only [↓reduceIte]; linarith
    · simp only [↓reduceIte]; linarith

/-- Explicit 3+1 open half-space characterization. -/
theorem AFF_GT_3_1 (x v u w : V3)
    (hdis : Disjoint ({x, v, u} : Set V3) {w}) :
    affGt ({x, v, u} : Set V3) {w} =
      {y | ∃ t1 t2 t3 t4 : ℝ, 0 < t4 ∧ t1 + t2 + t3 + t4 = 1 ∧
        y = t1 • x + t2 • v + t3 • u + t4 • w} := by
  have hxw : x ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert x {v, u}) (by simp [h])
  have hvw : v ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x (Set.mem_insert v {u})) (by simp [h])
  have huw : u ≠ w := fun h => Set.disjoint_left.mp hdis (Set.mem_insert_of_mem x (Set.mem_insert_of_mem v rfl)) (by simp [h])
  ext y
  simp only [affGt, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hw_mem : w ∈ hfin.toFinset := by simp
    have hrest : hfin.toFinset.erase w = ({x, v, u} : Finset V3) := by
      ext z; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzw, hz | rfl⟩
        · exact hz
        · exact absurd rfl hzw
      · intro hz
        refine ⟨?_, Or.inl hz⟩
        rintro rfl
        rcases hz with rfl | rfl | rfl <;> contradiction
    rw [← Finset.add_sum_erase _ _ hw_mem, hrest] at hsum hone
    have hfw : 0 < f w := hsgn w (Set.mem_singleton w)
    by_cases hxv : x = v
    · subst hxv
      by_cases hxu : x = u
      · subst hxu
        have hS : ({x, x, x} : Finset V3) = {x} := by ext z; simp
        rw [hS, Finset.sum_singleton] at hsum hone
        exact ⟨f x, 0, 0, f w, hfw, by linarith, by rw [hsum]; module⟩
      · have hS : ({x, x, u} : Finset V3) = {x, u} := by ext z; simp
        rw [hS, Finset.sum_pair hxu] at hsum hone
        exact ⟨f x, 0, f u, f w, hfw, by linarith, by rw [hsum]; module⟩
    · by_cases hxu : x = u
      · subst hxu
        have hS : ({x, v, x} : Finset V3) = {x, v} := by ext z; simp [or_comm]
        rw [hS, Finset.sum_pair hxv] at hsum hone
        exact ⟨f x, f v, 0, f w, hfw, by linarith, by rw [hsum]; module⟩
      · by_cases hvu : v = u
        · subst hvu
          have hS : ({x, v, v} : Finset V3) = {x, v} := by ext z; simp
          rw [hS, Finset.sum_pair hxv] at hsum hone
          exact ⟨f x, f v, 0, f w, hfw, by linarith, by rw [hsum]; module⟩
        · rw [Finset.sum_insert (by simp [hxv, hxu]), Finset.sum_pair hvu] at hsum hone
          exact ⟨f x, f v, f u, f w, hfw, by linarith, by rw [hsum]; abel⟩
  · rintro ⟨t1, t2, t3, t4, ht4, hone, rfl⟩
    have hfin : (({x, v, u} : Set V3) ∪ {w}).Finite :=
      ((Set.finite_singleton x).union ((Set.finite_singleton v).union (Set.finite_singleton u))).union
        (Set.finite_singleton w)
    let f : V3 → ℝ := fun z =>
      (if z = x then t1 else 0) + (if z = v then t2 else 0) +
      (if z = u then t3 else 0) + (if z = w then t4 else 0)
    have hmem : ∀ z, z ∈ hfin.toFinset ↔ z = x ∨ z = v ∨ z = u ∨ z = w := by
      intro z; simp; tauto
    have hsum_s : ∑ z ∈ hfin.toFinset, f z = t1 + t2 + t3 + t4 := by
      simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq', hmem,
        true_or, or_true, ↓reduceIte]
    have hsum_v : ∑ z ∈ hfin.toFinset, f z • z = t1 • x + t2 • v + t3 • u + t4 • w := by
      simp only [f, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        hmem, true_or, or_true, ↓reduceIte]
    refine ⟨f, hfin, hsum_v.symm, ?_, by linarith⟩
    intro z hz
    rw [Set.mem_singleton_iff] at hz; subst hz
    simp only [f, hxw.symm, hvw.symm, huw.symm, ↓reduceIte, zero_add]; exact ht4

/-- `affGt {x} {v, u} ⊆ affGe {x} {v, u}`. -/
theorem aff_gt_subset_aff_ge {x v u : V3} (hdis : Disjoint ({x} : Set V3) {v, u}) :
    affGt {x} {v, u} ⊆ affGe {x} {v, u} := by
  intro y hy
  rw [aff_gt_1_2 hdis] at hy
  rw [aff_ge_1_2 hdis]
  obtain ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩ := hy
  exact ⟨t1, t2, t3, le_of_lt ht2, le_of_lt ht3, hone, rfl⟩

private theorem disjoint_of_not_collinear3' {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    Disjoint ({x} : Set V3) {v, w} := by
  rw [Set.disjoint_singleton_left]
  rintro (rfl | rfl)
  · exact hnc (collinear3_of_eq rfl)
  · exact hnc (collinear3_pair_left rfl)

private theorem affGe_singleton_eq {x v : V3} (hxv : x ≠ v) :
    affGe ({x} : Set V3) {v} = {y | ∃ t1 t2 : ℝ, 0 ≤ t2 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • v} := by
  ext y
  simp only [affGe, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hsum, hsgn, hone⟩
    have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by ext z; simp; tauto
    rw [hfin', Finset.sum_pair hxv] at hsum hone
    exact ⟨f x, f v, hsgn v (Set.mem_singleton v), hone, hsum⟩
  · rintro ⟨t1, t2, ht2, hone, rfl⟩
    have hfin : ({x} ∪ ({v} : Set V3)).Finite :=
      (Set.finite_singleton x).union (Set.finite_singleton v)
    have hfin' : hfin.toFinset = ({x, v} : Finset V3) := by ext z; simp; tauto
    refine ⟨fun z => if z = x then t1 else t2, hfin, ?_, ?_, ?_⟩
    · rw [hfin', Finset.sum_pair hxv]; simp [hxv.symm]
    · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [hxv.symm, ht2]
    · rw [hfin', Finset.sum_pair hxv]; simp [hxv.symm, hone]

/-- Non-collinear decomposition `affGe {x} {v, w} = affGt {x} {v, w} ∪ affGe {x} {v} ∪ affGe {x} {w}`. -/
theorem aff_ge_eq_aff_gt_union_aff_ge {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGe {x} {v, w} =
      affGt {x} {v, w} ∪ affGe {x} {v} ∪ affGe {x} {w} := by
  have hdis := disjoint_of_not_collinear3' hnc
  have hxv : x ≠ v := fun h => hnc (by rw [h]; exact collinear3_of_eq rfl)
  have hxw : x ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_left rfl)
  ext y
  rw [aff_ge_1_2 hdis, Set.mem_union, Set.mem_union, aff_gt_1_2 hdis,
    affGe_singleton_eq hxv, affGe_singleton_eq hxw]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    rcases lt_or_eq_of_le ht2 with h2 | rfl
    · rcases lt_or_eq_of_le ht3 with h3 | rfl
      · exact Or.inl (Or.inl ⟨t1, t2, t3, h2, h3, hone, rfl⟩)
      · exact Or.inl (Or.inr ⟨t1, t2, ht2, by linarith, by simp⟩)
    · exact Or.inr ⟨t1, t3, ht3, by linarith, by simp⟩
  · rintro ((⟨t1, t2, t3, h2, h3, hone, rfl⟩ | ⟨t1, t2, ht2, hone, rfl⟩) | ⟨t1, t3, ht3, hone, rfl⟩)
    · exact ⟨t1, t2, t3, le_of_lt h2, le_of_lt h3, hone, rfl⟩
    · exact ⟨t1, t2, 0, ht2, le_rfl, by linarith, by simp⟩
    · exact ⟨t1, 0, t3, le_rfl, ht3, by linarith, by simp⟩

/-- `affGt {x} {v, w} = affGt {x, v} {w} ∩ affGt {x, w} {v}` when `¬ Collinear3 x v w`. -/
theorem aff_gt_inter_aff_gt {x v w : V3} (hnc : ¬ Collinear3 x v w) :
    affGt {x} {v, w} = affGt {x, v} {w} ∩ affGt {x, w} {v} := by
  have hxv : x ≠ v := fun h => hnc (by rw [h]; exact collinear3_of_eq rfl)
  have hxw : x ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_left rfl)
  have hvw : v ≠ w := fun h => hnc (by rw [h]; exact collinear3_pair_right rfl)
  have hdis := disjoint_of_not_collinear3' hnc
  ext y
  rw [aff_gt_1_2 hdis, Set.mem_inter_iff, affGt_pair_iff hxv hxw.symm hvw.symm,
    affGt_pair_iff hxw hxv.symm hvw]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩
    have hy : t1 • x + t2 • v + t3 • w - x = t2 • (v - x) + t3 • (w - x) := by
      have : t1 = 1 - t2 - t3 := by linarith
      rw [this]; module
    refine ⟨⟨t3, ht3, t2, by rw [hy]; abel⟩, ⟨t2, ht2, t3, by rw [hy]⟩⟩
  · rintro ⟨⟨c1, hc1, k1, h1⟩, ⟨c2, hc2, k2, h2⟩⟩
    have hlin : (k1 - c2) • (v - x) = (k2 - c1) • (w - x) := by
      have heq : c1 • (w - x) + k1 • (v - x) = c2 • (v - x) + k2 • (w - x) := by
        rw [← h1, h2]
      calc (k1 - c2) • (v - x) = k1 • (v - x) - c2 • (v - x) := sub_smul _ _ _
        _ = k2 • (w - x) - c1 • (w - x) := by
            rw [sub_eq_sub_iff_add_eq_add]; linear_combination (norm := module) heq
        _ = (k2 - c1) • (w - x) := (sub_smul _ _ _).symm
    have hk1 : k1 = c2 := by
      by_contra hne
      have hne0 : k1 - c2 ≠ 0 := sub_ne_zero.mpr hne
      apply hnc
      have hcol_w : Collinear3 x w v := by
        rw [collinear3_iff_smul hxw.symm]
        refine ⟨(k1 - c2)⁻¹ * (k2 - c1), ?_⟩
        calc v - x = ((k1 - c2)⁻¹ * (k1 - c2)) • (v - x) := by
              rw [inv_mul_cancel₀ hne0, one_smul]
          _ = (k1 - c2)⁻¹ • ((k1 - c2) • (v - x)) := by rw [smul_smul]
          _ = (k1 - c2)⁻¹ • ((k2 - c1) • (w - x)) := by rw [hlin]
          _ = ((k1 - c2)⁻¹ * (k2 - c1)) • (w - x) := by rw [smul_smul]
      show Collinear ℝ ({x, v, w} : Set V3)
      have hs : ({x, v, w} : Set V3) = {x, w, v} := by ext z; simp; tauto
      rw [hs]; exact hcol_w
    subst hk1
    refine ⟨1 - k1 - c1, k1, c1, hc2, hc1, by ring, ?_⟩
    have hy : y = x + (y - x) := by abel
    rw [hy, h1]; module

/-- `x ∉ affGt {x} {v, u}` when `u ∉ affineSpan ℝ {x, v}`. -/
theorem origin_is_not_aff_gt_fan {x v u : V3}
    (hu : u ∉ (affineSpan ℝ ({x, v} : Set V3) : Set V3))
    (hdis : Disjoint ({x} : Set V3) {v, u}) : x ∉ affGt {x} {v, u} := by
  rw [aff_gt_1_2 hdis]
  rintro ⟨t1, t2, t3, ht2, ht3, hone, hx⟩
  have hrel : t2 • (v - x) + t3 • (u - x) = 0 := by
    have : t1 = 1 - t2 - t3 := by linarith
    rw [this] at hx
    have h0 : (1 - t2 - t3) • x + t2 • v + t3 • u - x = 0 := by rw [← hx, sub_self]
    linear_combination (norm := module) h0
  have hu_eq : u = (1 + t3⁻¹ * t2) • x + (- (t3⁻¹ * t2)) • v := by
    have ht30 : t3 ≠ 0 := ht3.ne'
    have hux : u - x = (-(t3⁻¹ * t2)) • (v - x) := by
      have h1 : t3 • (u - x) = (-t2) • (v - x) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hrel
      calc u - x = (t3⁻¹ * t3) • (u - x) := by rw [inv_mul_cancel₀ ht30, one_smul]
        _ = t3⁻¹ • (t3 • (u - x)) := by rw [smul_smul]
        _ = t3⁻¹ • ((-t2) • (v - x)) := by rw [h1]
        _ = (-(t3⁻¹ * t2)) • (v - x) := by rw [smul_smul]; ring_nf
    calc u = x + (u - x) := by abel
      _ = x + (-(t3⁻¹ * t2)) • (v - x) := by rw [hux]
      _ = (1 + t3⁻¹ * t2) • x + (-(t3⁻¹ * t2)) • v := by module
  apply hu
  have hx_mem : x ∈ affineSpan ℝ ({x, v} : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have hv_mem : v ∈ affineSpan ℝ ({x, v} : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have hline : (-(t3⁻¹ * t2)) • (v -ᵥ x) +ᵥ x ∈ affineSpan ℝ ({x, v} : Set V3) :=
    AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v} : Set V3)) (-(t3⁻¹ * t2))
      hv_mem hx_mem hx_mem
  have heq : (-(t3⁻¹ * t2)) • (v -ᵥ x) +ᵥ x = u := by
    simp only [vsub_eq_sub, vadd_eq_add]; rw [hu_eq]; module
  rwa [heq] at hline

/-- `affGt {x} {v, u}` is nonempty when `Disjoint {x} {v, u}`. -/
theorem exists_in_aff_gt_disjoint (x v u : V3)
    (hdis : Disjoint ({x} : Set V3) {v, u}) :
    ∃ y : V3, y ∈ affGt {x} {v, u} := by
  refine ⟨(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • u, ?_⟩
  rw [aff_gt_1_2 hdis]
  exact ⟨0, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩

/-- `affGt {x} {v, u}` is nonempty when `¬ Collinear3 x v u`. -/
theorem exists_in_aff_gt {x v u : V3} (hnc : ¬ Collinear3 x v u) :
    ∃ y : V3, y ∈ affGt {x} {v, u} :=
  exists_in_aff_gt_disjoint x v u (disjoint_of_not_collinear3' hnc)

/-- `v ∈ closure (affGt {x} {v, u})` for pairwise distinct `x, v, u`. -/
theorem POINT_IN_CLOSURE_AFF_GT_1_2 (x v u : V3)
    (hxv : x ≠ v) (hxu : x ≠ u) (hvu : v ≠ u) :
    v ∈ closure (affGt ({x} : Set V3) ({v, u} : Set V3)) := by
  have hdis : Disjoint ({x} : Set V3) ({v, u} : Set V3) := by
    rw [Set.disjoint_singleton_left]
    rintro (rfl | rfl) <;> contradiction
  rw [Metric.mem_closure_iff]
  intro ε hε
  have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hvu))
  set t3 : ℝ := min (ε / (2 * ‖u - v‖)) (1 / 2)
  have ht3pos : 0 < t3 := lt_min (div_pos hε (by linarith)) (by norm_num)
  have ht3le : t3 ≤ ε / (2 * ‖u - v‖) := min_le_left _ _
  have ht3half : t3 ≤ 1 / 2 := min_le_right _ _
  refine ⟨(1 - t3) • v + t3 • u, ?_, ?_⟩
  · rw [aff_gt_1_2 hdis]
    exact ⟨0, 1 - t3, t3, by linarith, ht3pos, by ring, by simp⟩
  · rw [dist_eq_norm]
    have hsub : v - ((1 - t3) • v + t3 • u) = t3 • (v - u) := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht3pos, norm_sub_rev]
    have hle : t3 * ‖u - v‖ ≤ ε / 2 := by
      calc t3 * ‖u - v‖ ≤ (ε / (2 * ‖u - v‖)) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right ht3le (norm_nonneg _)
        _ = ε / 2 := by field_simp [huv_pos.ne']
    linarith

/-! ## 3. Non-coplanarity, cross-product, `OPEN_AFF_GT_1_3`, and `JBDNJJB` -/

/-- Non-coplanar 4 points are pairwise distinct. -/
theorem notcoplanar_disjoint (x v u w : V3)
    (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    x ≠ v ∧ x ≠ u ∧ x ≠ w ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w := by
  have helper : ∀ {a b c d : V3}, ({a, b, c, d} : Set V3) = {x, v, u, w} → a ≠ b := by
    intro a b c d heq hab
    apply hcop
    rw [← heq, hab]
    refine ⟨b, c, d, ?_⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)
  exact ⟨helper (c := u) (d := w) rfl,
    helper (c := v) (d := w) (by ext z; simp; tauto),
    helper (c := v) (d := u) (by ext z; simp; tauto),
    helper (c := x) (d := w) (by ext z; simp; tauto),
    helper (c := x) (d := u) (by ext z; simp; tauto),
    helper (c := x) (d := v) (by ext z; simp; tauto)⟩

/-- Non-coplanar 4 points have no collinear triple through `x`. -/
theorem notcoplanar_imp_notcollinear_fan {x v u w : V3}
    (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    ¬ Collinear3 x u w ∧ ¬ Collinear3 x v u ∧ ¬ Collinear3 x v w := by
  have aux : ∀ {a b c : V3}, ({x, a, b, c} : Set V3) = {x, v, u, w} → ¬ Collinear3 x a b := by
    intro a b c heq hcol
    apply hcop
    rw [← heq]
    by_cases hxa : x = a
    · subst hxa
      refine ⟨x, b, c, ?_⟩
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact subset_affineSpan ℝ _ (by simp)
    · obtain ⟨t, ht⟩ := (collinear3_iff_smul (Ne.symm hxa)).mp hcol
      refine ⟨x, a, c, ?_⟩
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
      · have hx_m : x ∈ affineSpan ℝ ({x, a, c} : Set V3) := subset_affineSpan ℝ _ (by simp)
        have ha_m : a ∈ affineSpan ℝ ({x, a, c} : Set V3) := subset_affineSpan ℝ _ (by simp)
        have hmem := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, a, c} : Set V3))
          t ha_m hx_m hx_m
        have hbeq : t • (a -ᵥ x) +ᵥ x = z := by
          simp only [vsub_eq_sub, vadd_eq_add]; rw [← ht]; abel
        rwa [hbeq] at hmem
      · exact subset_affineSpan ℝ _ (by simp)
  exact ⟨aux (c := v) (by ext z; simp; tauto), aux (c := w) rfl, aux (c := u) (by ext z; simp; tauto)⟩

/-- Non-coplanar 4 points have nonzero triple product. -/
theorem coplanar_cross_dot (x v u v1 : V3)
    (hcop : ¬ Coplanar ({x, v, u, v1} : Set V3)) :
    crossProduct ((v - x : V3) : Fin 3 → ℝ) ((u - x : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((v1 - x : V3) : Fin 3 → ℝ) ≠ 0 := by
  intro hzero
  have hnc := (notcoplanar_imp_notcollinear_fan hcop).2.1
  have hnc0 : ¬ Collinear3 0 (v - x) (u - x) := fun h => hnc (collinear3_zero_sub'.mpr h)
  have hcross : crossV (v - x) (u - x) ≠ 0 :=
    crossV_ne_zero_iff_not_collinear3.mpr hnc0
  have hdot : dotV (crossV (v - x) (u - x)) (v1 - x) = 0 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]; exact hzero
  have hcomb := expand_in_plane hcross hdot
  set c1 := dotV (crossV (v1 - x) (u - x)) (crossV (v - x) (u - x)) /
      dotV (crossV (v - x) (u - x)) (crossV (v - x) (u - x))
  set c2 := dotV (crossV (v - x) (v1 - x)) (crossV (v - x) (u - x)) /
      dotV (crossV (v - x) (u - x)) (crossV (v - x) (u - x))
  apply hcop
  refine ⟨x, v, u, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)
  · have hx_m : x ∈ affineSpan ℝ ({x, v, u} : Set V3) := subset_affineSpan ℝ _ (by simp)
    have hv_m : v ∈ affineSpan ℝ ({x, v, u} : Set V3) := subset_affineSpan ℝ _ (by simp)
    have hu_m : u ∈ affineSpan ℝ ({x, v, u} : Set V3) := subset_affineSpan ℝ _ (by simp)
    have hm1 := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v, u} : Set V3))
      c1 hv_m hx_m hx_m
    have hm2 := AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({x, v, u} : Set V3))
      c2 hu_m hx_m hm1
    have heq : c2 • (u -ᵥ x) +ᵥ (c1 • (v -ᵥ x) +ᵥ x) = z := by
      simp only [vsub_eq_sub, vadd_eq_add]
      have : z = x + (z - x) := by abel
      rw [this, hcomb]; abel
    rwa [heq] at hm2

/-- `affGt {x} {v, u, w}` is open whenever `{x, v, u, w}` is not coplanar. -/
theorem OPEN_AFF_GT_1_3 (x v u w : V3)
    (hcop : ¬ Coplanar ({x, v, u, w} : Set V3)) :
    IsOpen (affGt ({x} : Set V3) ({v, u, w} : Set V3)) := by
  have hd := notcoplanar_disjoint x v u w hcop
  have hdis : Disjoint ({x} : Set V3) {v, u, w} := by
    rw [Set.disjoint_singleton_left]; rintro (rfl | rfl | rfl)
    · exact hd.1 rfl
    · exact hd.2.1 rfl
    · exact hd.2.2.1 rfl
  set a := v - x
  set b := u - x
  set c := w - x
  have hdet_ne : dotV (crossV a b) c ≠ 0 := by
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]
    exact coplanar_cross_dot x v u w hcop
  have heq : affGt ({x} : Set V3) ({v, u, w} : Set V3) =
      {y | 0 < dotV (crossV b c) (y - x) / dotV (crossV a b) c} ∩
      {y | 0 < dotV (crossV c a) (y - x) / dotV (crossV a b) c} ∩
      {y | 0 < dotV (crossV a b) (y - x) / dotV (crossV a b) c} := by
    rw [AFF_GT_1_3 x v u w hdis]
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨t1, t2, t3, t4, ht2, ht3, ht4, hone, rfl⟩
      have hy : t1 • x + t2 • v + t3 • u + t4 • w - x = t2 • a + t3 • b + t4 • c := by
        have : t1 = 1 - t2 - t3 - t4 := by linarith
        rw [this]; simp only [a, b, c]; module
      rw [hy]
      have h1 : dotV (crossV b c) (t2 • a + t3 • b + t4 • c) = t2 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, mul_zero, add_zero]
        rw [crossV_dot_cycle a b c]
      have h2 : dotV (crossV c a) (t2 • a + t3 • b + t4 • c) = t3 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, mul_zero, add_zero, zero_add]
        rw [crossV_dot_cycle c a b]
      have h3 : dotV (crossV a b) (t2 • a + t3 • b + t4 • c) = t4 * dotV (crossV a b) c := by
        simp only [dotV_add_right, dotV_smul_right, crossV_dot_self_left,
          crossV_dot_self_right, mul_zero, zero_add]
      rw [h1, h2, h3, mul_div_cancel_right₀ _ hdet_ne, mul_div_cancel_right₀ _ hdet_ne,
        mul_div_cancel_right₀ _ hdet_ne]
      exact ⟨⟨ht2, ht3⟩, ht4⟩
    · rintro ⟨⟨ht2, ht3⟩, ht4⟩
      set t2 := dotV (crossV b c) (y - x) / dotV (crossV a b) c
      set t3 := dotV (crossV c a) (y - x) / dotV (crossV a b) c
      set t4 := dotV (crossV a b) (y - x) / dotV (crossV a b) c
      refine ⟨1 - t2 - t3 - t4, t2, t3, t4, ht2, ht3, ht4, by ring, ?_⟩
      have hcr := cramer_3d a b c (y - x)
      have hy : y - x = t2 • a + t3 • b + t4 • c := by
        have hsc : (dotV (crossV a b) c)⁻¹ • (dotV (crossV a b) c • (y - x)) =
            (dotV (crossV a b) c)⁻¹ • (dotV (crossV b c) (y - x) • a +
              dotV (crossV c a) (y - x) • b + dotV (crossV a b) (y - x) • c) :=
          congrArg ((dotV (crossV a b) c)⁻¹ • ·) hcr
        rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul, smul_add, smul_add,
          smul_smul, smul_smul, smul_smul] at hsc
        simpa only [t2, t3, t4, div_eq_inv_mul] using hsc
      calc y = x + (y - x) := by abel
        _ = x + (t2 • (v - x) + t3 • (u - x) + t4 • (w - x)) := by rw [hy]
        _ = (1 - t2 - t3 - t4) • x + t2 • v + t3 • u + t4 • w := by module
  rw [heq]
  have hcont : ∀ n : V3, Continuous (fun y : V3 => dotV n (y - x) / dotV (crossV a b) c) :=
    fun n => ((dotV_continuous_right n).comp (continuous_id.sub continuous_const)).div_const _
  exact ((isOpen_lt continuous_const (hcont (crossV b c))).inter
    (isOpen_lt continuous_const (hcont (crossV c a)))).inter
    (isOpen_lt continuous_const (hcont (crossV a b)))

/-- HOL `JBDNJJB`: `sin (azim 0 u v w) = t * ((u × v) · w)` for some `t > 0`. -/
theorem JBDNJJB {u v w : V3} (h1 : ¬ Collinear3 0 u v) (h2 : ¬ Collinear3 0 u w) :
    ∃ t : ℝ, 0 < t ∧ Real.sin (azim 0 u v w) =
      t * (crossProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)) ⬝ᵥ (w : Fin 3 → ℝ) := by
  obtain ⟨c, hc, hformula⟩ := crossV_dot_eq_mul_sin_azim h1 h2
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hformula,
    ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- `azim ∈ (0, π)` implies strict positivity of the triple product. -/
theorem cross_dot_fully_surrounded_fan {x v1 v u1 : V3}
    (h1 : ¬ Collinear3 x v1 u1) (h2 : ¬ Collinear3 x v1 v)
    (h0 : 0 < azim x v1 v u1) (hpi : azim x v1 v u1 < Real.pi) :
    0 < (crossProduct ((v1 - x : V3) : Fin 3 → ℝ) ((v - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((u1 - x : V3) : Fin 3 → ℝ) := by
  rw [azim_sub_self] at h0 hpi
  have h1' : ¬ Collinear3 0 (v1 - x) (u1 - x) := fun h => h1 (collinear3_zero_sub'.mpr h)
  have h2' : ¬ Collinear3 0 (v1 - x) (v - x) := fun h => h2 (collinear3_zero_sub'.mpr h)
  obtain ⟨t, ht, hsin⟩ := JBDNJJB h2' h1'
  have hsp := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [hsin] at hsp
  exact (mul_pos_iff_of_pos_left ht).mp hsp

/-- `azim ∈ [0, π]` implies nonnegativity of the triple product. -/
theorem cross_dot_fully_surrounded_ge_fan {x v1 v u1 : V3}
    (h1 : ¬ Collinear3 x v1 u1) (h2 : ¬ Collinear3 x v1 v)
    (h0 : 0 ≤ azim x v1 v u1) (hpi : azim x v1 v u1 ≤ Real.pi) :
    0 ≤ (crossProduct ((v1 - x : V3) : Fin 3 → ℝ) ((v - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((u1 - x : V3) : Fin 3 → ℝ) := by
  rw [azim_sub_self] at h0 hpi
  have h1' : ¬ Collinear3 0 (v1 - x) (u1 - x) := fun h => h1 (collinear3_zero_sub'.mpr h)
  have h2' : ¬ Collinear3 0 (v1 - x) (v - x) := fun h => h2 (collinear3_zero_sub'.mpr h)
  obtain ⟨t, ht, hsin⟩ := JBDNJJB h2' h1'
  have hsp := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  rw [hsin] at hsp
  exact nonneg_of_mul_nonneg_right hsp ht

/-- Double cross product lands in `affGt {x} {v, u}` under opposite-sign dot products. -/
theorem condition_cross_dot_4point (x y z v u : V3) :
    let a1 : V3 := y - x
    let a2 : V3 := z - x
    let a3 : V3 := v - x
    let a4 : V3 := u - x
    let va : Fin 3 → ℝ := crossProduct ((a1 : V3) : Fin 3 → ℝ) ((a2 : V3) : Fin 3 → ℝ)
    let vb : Fin 3 → ℝ := crossProduct ((a3 : V3) : Fin 3 → ℝ) ((a4 : V3) : Fin 3 → ℝ)
    let v3 : V3 := WithLp.toLp 2 (crossProduct va vb) + x
    ¬ Collinear3 x v u →
    (0 < va ⬝ᵥ ((a4 : V3) : Fin 3 → ℝ)) →
    (0 < -(va ⬝ᵥ ((a3 : V3) : Fin 3 → ℝ))) →
    v3 ∈ affGt ({x} : Set V3) ({v, u} : Set V3) := by
  dsimp only
  intro hnc hpos4 hpos3
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq he.symm)
  have hxu : x ≠ u := fun he => hnc (collinear3_pair_left he.symm)
  have hvu : v ≠ u := fun he => hnc (collinear3_pair_right he.symm)
  refine Affsign.of_triple (sgn := fun r => 0 < r)
    ((crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((u - x : V3) : Fin 3 → ℝ))
    (-((crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
      ((v - x : V3) : Fin 3 → ℝ)))
    hpos4 hpos3 ?_ hxv hxu hvu
  have hbac : WithLp.toLp 2
      (crossProduct (crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ))
        (crossProduct ((v - x : V3) : Fin 3 → ℝ) ((u - x : V3) : Fin 3 → ℝ))) =
      ((crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((u - x : V3) : Fin 3 → ℝ)) • (v - x) -
      ((crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((v - x : V3) : Fin 3 → ℝ)) • (u - x) := by
    have h1 : crossV (crossV (y - x) (z - x)) (crossV (v - x) (u - x)) =
        dotV (crossV (y - x) (z - x)) (u - x) • (v - x) -
        dotV (crossV (y - x) (z - x)) (v - x) • (u - x) := by
      rw [crossV_anticomm, crossV_crossV_left, dotV_comm (v - x), dotV_comm (u - x)]
      abel
    have hlhs : crossV (crossV (y - x) (z - x)) (crossV (v - x) (u - x)) =
        WithLp.toLp 2 (crossProduct (crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ))
          (crossProduct ((v - x : V3) : Fin 3 → ℝ) ((u - x : V3) : Fin 3 → ℝ))) := by
      ext i
      have hcr1 : ∀ p q : V3, (crossV p q : Fin 3 → ℝ) = crossProduct (p : Fin 3 → ℝ) (q : Fin 3 → ℝ) :=
        fun p q => crossV_eq_crossProduct p q
      have hcr := congrFun (hcr1 (crossV (y - x) (z - x)) (crossV (v - x) (u - x))) i
      rw [hcr1 (y - x) (z - x), hcr1 (v - x) (u - x)] at hcr
      exact hcr
    rw [hlhs] at h1
    rw [h1, ← dotV_eq_dotProduct, ← dotV_eq_dotProduct,
      crossV_eq_crossProduct (y - x) (z - x)]
  rw [hbac]; module

/-- Membership in `affGt {x, v} {u}` preserves non-collinearity with `{x, v}`. -/
theorem aff_gt_imp_not_collinear {x v u w : V3}
    (hnc : ¬ Collinear3 x v u) (hw : w ∈ affGt {x, v} {u}) :
    ¬ Collinear3 x v w := by
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq he.symm)
  have hux : u ≠ x := fun he => hnc (collinear3_pair_left he)
  have huv : u ≠ v := fun he => hnc (collinear3_pair_right he)
  obtain ⟨c, hc0, k, hw_eq⟩ := (affGt_pair_iff hxv hux huv).mp hw
  intro hcol
  obtain ⟨c', hw_eq2⟩ := (collinear3_iff_smul (Ne.symm hxv)).mp hcol
  have h3 : c • (u - x) = (c' - k) • (v - x) := by
    rw [sub_smul, eq_sub_iff_add_eq, ← hw_eq, hw_eq2]
  exact hnc ((collinear3_iff_smul (Ne.symm hxv)).mpr ⟨c⁻¹ * (c' - k), by
    calc u - x = (c⁻¹ * c) • (u - x) := by rw [inv_mul_cancel₀ hc0.ne', one_smul]
      _ = c⁻¹ • (c • (u - x)) := by rw [smul_smul]
      _ = c⁻¹ • ((c' - k) • (v - x)) := by rw [h3]
      _ = (c⁻¹ * (c' - k)) • (v - x) := by rw [smul_smul]⟩)

/-- A point strictly inside the open sector `affGt {x} {v, u}` is non-collinear with `x, v`. -/
theorem properties_of_collinear4_points_fan {x v u : V3} {v1 : V3}
    (hnc : ¬ Collinear3 x v u) (hv1 : v1 ∈ affGt {x} {v, u}) :
    ¬ Collinear3 x v1 v := by
  have hdis := disjoint_of_not_collinear3' hnc
  rw [aff_gt_1_2 hdis] at hv1
  obtain ⟨t1, t2, t3, ht2, ht3, hone, rfl⟩ := hv1
  intro hcol
  have hv1x : t1 • x + t2 • v + t3 • u - x = t2 • (v - x) + t3 • (u - x) := by
    have : t1 = 1 - t2 - t3 := by linarith
    rw [this]; module
  have hxv : x ≠ v := fun he => hnc (collinear3_of_eq he.symm)
  have hcol' : Collinear3 x v (t1 • x + t2 • v + t3 • u) := by
    show Collinear ℝ ({x, v, t1 • x + t2 • v + t3 • u} : Set V3)
    have hset : ({x, v, t1 • x + t2 • v + t3 • u} : Set V3) =
        {x, t1 • x + t2 • v + t3 • u, v} := by ext z; simp; tauto
    rw [hset]; exact hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hxv)).mp hcol'
  have hu_eq : t3 • (u - x) = (c - t2) • (v - x) := by
    rw [sub_smul, eq_sub_iff_add_eq]
    linear_combination (norm := module) (hv1x.symm.trans hc)
  exact hnc ((collinear3_iff_smul (Ne.symm hxv)).mpr ⟨t3⁻¹ * (c - t2), by
    calc u - x = (t3⁻¹ * t3) • (u - x) := by rw [inv_mul_cancel₀ ht3.ne', one_smul]
      _ = t3⁻¹ • (t3 • (u - x)) := by rw [smul_smul]
      _ = t3⁻¹ • ((c - t2) • (v - x)) := by rw [hu_eq]
      _ = (t3⁻¹ * (c - t2)) • (v - x) := by rw [smul_smul]⟩)

/-- A point strictly inside `affGt {x} {v, u}` sees `v` and `u` at azimuth `π`. -/
theorem aff_gt2_subset_aff_ge {x v u : V3} {v1 : V3}
    (hdis : Disjoint ({x} : Set V3) {v, u})
    (hncu : ¬ Collinear3 x v1 u) (hncv : ¬ Collinear3 x v1 v)
    (hv1 : v1 ∈ affGt {x} {v, u}) :
    azim x v1 v u = Real.pi := by
  rw [aff_gt_1_2 hdis] at hv1
  obtain ⟨t1, t2, t3, ht2, ht3, hone, hv1_eq⟩ := hv1
  have hv1x : v1 - x = t2 • (v - x) + t3 • (u - x) := by
    have : t1 = 1 - t2 - t3 := by linarith
    rw [hv1_eq, this]; module
  rw [azim_sub_self]
  have hncv0 : ¬ Collinear3 0 (v1 - x) (v - x) := fun h => hncv (collinear3_zero_sub'.mpr h)
  have hncu0 : ¬ Collinear3 0 (v1 - x) (u - x) := fun h => hncu (collinear3_zero_sub'.mpr h)
  have hsin0 : Real.sin (azim 0 (v1 - x) (v - x) (u - x)) = 0 := by
    obtain ⟨c, hc, hform⟩ := crossV_dot_eq_mul_sin_azim hncv0 hncu0
    have hdot0 : dotV (crossV (v1 - x) (v - x)) (u - x) = 0 := by
      rw [hv1x, crossV_add_left, crossV_smul_left, crossV_smul_left, crossV_self, smul_zero,
        zero_add, dotV_smul_left, crossV_dot_self_left, mul_zero]
    rw [hdot0] at hform
    exact (mul_eq_zero.mp hform.symm).resolve_left hc.ne'
  have h0le : 0 ≤ azim 0 (v1 - x) (v - x) (u - x) := azim_nonneg 0 (v1 - x) (v - x) (u - x)
  have hlt2pi : azim 0 (v1 - x) (v - x) (u - x) < 2 * Real.pi :=
    azim_lt_two_pi 0 (v1 - x) (v - x) (u - x)
  have hne0 : azim 0 (v1 - x) (v - x) (u - x) ≠ 0 := by
    intro haz0
    have hmem := (azim_eq_zero_iff hncv0 hncu0).mp haz0
    have hxv1 : (0 : V3) ≠ v1 - x := fun h => hncv0 (collinear3_of_eq h.symm)
    have hux : u - x ≠ 0 := fun h => hncu0 (collinear3_pair_left h)
    have huv1 : u - x ≠ v1 - x := fun h => hncu0 (collinear3_pair_right h)
    obtain ⟨c, hc, k, hck⟩ := (affGt_pair_iff hxv1 hux huv1).mp hmem
    simp only [sub_zero] at hck
    have hrel : (c + k * t3) • (u - x) = (1 - k * t2) • (v - x) := by
      rw [hv1x] at hck
      have h0 : v - x - (c • (u - x) + k • (t2 • (v - x) + t3 • (u - x))) = 0 :=
        sub_eq_zero.mpr hck
      have h1 : (1 - k * t2) • (v - x) - (c + k * t3) • (u - x) = 0 := by
        linear_combination (norm := module) h0
      exact (sub_eq_zero.mp h1).symm
    have hzero_c : c + k * t3 = 0 := by
      by_contra hne
      apply hncv0
      have hsub : v1 - x = (t2 + t3 * ((c + k * t3)⁻¹ * (1 - k * t2))) • (v - x) := by
        have hu_v : u - x = ((c + k * t3)⁻¹ * (1 - k * t2)) • (v - x) := by
          calc u - x = ((c + k * t3)⁻¹ * (c + k * t3)) • (u - x) := by
                rw [inv_mul_cancel₀ hne, one_smul]
            _ = (c + k * t3)⁻¹ • ((c + k * t3) • (u - x)) := by rw [smul_smul]
            _ = (c + k * t3)⁻¹ • ((1 - k * t2) • (v - x)) := by rw [hrel]
            _ = ((c + k * t3)⁻¹ * (1 - k * t2)) • (v - x) := by rw [smul_smul]
        rw [hv1x, hu_v]; module
      have hxv0 : v - x ≠ 0 := fun h => hncv0 (collinear3_pair_left h)
      have hcol_sym : Collinear3 0 (v - x) (v1 - x) :=
        (collinear3_iff_smul hxv0).mpr ⟨_, by simpa [sub_zero] using hsub⟩
      show Collinear ℝ ({(0 : V3), v1 - x, v - x} : Set V3)
      have hs : ({(0 : V3), v1 - x, v - x} : Set V3) = {0, v - x, v1 - x} := by ext z; simp; tauto
      rw [hs]; exact hcol_sym
    have hzero_v : 1 - k * t2 = 0 := by
      by_contra hne
      rw [hzero_c, zero_smul] at hrel
      have hv0 : v - x = 0 := (smul_eq_zero.mp hrel.symm).resolve_left hne
      exact hncv0 (collinear3_pair_left hv0)
    have hk_pos : 0 < k := by
      have : k * t2 = 1 := by linarith
      nlinarith
    nlinarith
  have hpi_or : azim 0 (v1 - x) (v - x) (u - x) = 0 ∨
      azim 0 (v1 - x) (v - x) (u - x) = Real.pi := by
    by_cases hle : azim 0 (v1 - x) (v - x) (u - x) ≤ Real.pi
    · rcases eq_or_lt_of_le h0le with h0 | h0
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hle with hp | hp
        · exact Or.inr hp
        · exact absurd hsin0 (Real.sin_pos_of_pos_of_lt_pi h0 hp).ne'
    · push Not at hle
      have hneg : Real.sin (azim 0 (v1 - x) (v - x) (u - x)) < 0 := by
        have hpos := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hle) (by linarith)
        rw [Real.sin_sub_pi] at hpos
        linarith
      exact absurd hsin0 hneg.ne
  exact hpi_or.resolve_left hne0

end Kepler.Text
