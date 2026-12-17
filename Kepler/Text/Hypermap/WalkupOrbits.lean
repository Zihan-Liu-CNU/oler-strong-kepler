module

public import Kepler.Text.Hypermap.Walkup

@[expose] public section

/-!
# Walkup Orbits, Component Decompositions, and Degenerate Identities

Orbit and component analysis under hypermap walkup operations ported from
Flyspeck `hypermap/hypermap.hl`:
* Merge and split predicates (`IsEdgeMerge`, `IsNodeMerge`, `IsFaceMerge`,
  `IsEdgeSplit`, `IsNodeSplit`, `IsFaceSplit`) and the `planarIndex` invariant.
* Edge, node, face, and component decompositions under `edgeWalkup`.
* Degenerate walkup identities and `shift_cycle`.
-/

namespace Kepler.Text

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/-- `hypermap.hl`:2103 `is_edge_merge`。 -/
def IsEdgeMerge (H : Hypermap α) (x : α) : Prop :=
  H.DartNondegenerate x ∧ H.nodeMap x ∉ H.edge x

/-- `hypermap.hl`:2105 `is_node_merge`。 -/
def IsNodeMerge (H : Hypermap α) (x : α) : Prop :=
  H.DartNondegenerate x ∧ H.faceMap x ∉ H.node x

/-- `hypermap.hl`:2107 `is_face_merge`。 -/
def IsFaceMerge (H : Hypermap α) (x : α) : Prop :=
  H.DartNondegenerate x ∧ H.edgeMap x ∉ H.face x

/-- `hypermap.hl`:2109 `is_edge_split`。 -/
def IsEdgeSplit (H : Hypermap α) (x : α) : Prop :=
  H.DartNondegenerate x ∧ H.nodeMap x ∈ H.edge x

/-- `hypermap.hl`:2111 `is_node_split`。 -/
def IsNodeSplit (H : Hypermap α) (x : α) : Prop :=
  H.DartNondegenerate x ∧ H.faceMap x ∈ H.node x

/-- `hypermap.hl`:2113 `is_face_split`。 -/
def IsFaceSplit (H : Hypermap α) (x : α) : Prop :=
  H.DartNondegenerate x ∧ H.edgeMap x ∈ H.face x

/-- `hypermap.hl`:2138 `lemma_edge_identity`。 -/
theorem edge_eq_of_mem (H : Hypermap α) (hy : y ∈ H.edge x) : H.edge x = H.edge y :=
  (orbitMap_eq_of_mem H.edgeMap_permutes hy).symm

/-- `hypermap.hl`:2141 `lemma_node_identity`。 -/
theorem node_eq_of_mem (H : Hypermap α) (hy : y ∈ H.node x) : H.node x = H.node y :=
  (orbitMap_eq_of_mem H.nodeMap_permutes hy).symm

/-- `hypermap.hl`:2144 `lemma_face_identity`。 -/
theorem face_eq_of_mem (H : Hypermap α) (hy : y ∈ H.face x) : H.face x = H.face y :=
  (orbitMap_eq_of_mem H.faceMap_permutes hy).symm

/-- `hypermap.hl`:2170 `planar_index`（HOL 用 `&` 嵌入 ℝ；我们用 `ℤ`，
对计数论证等价且可用 `omega` 收尾）。 -/
noncomputable def planarIndex (H : Hypermap α) : ℤ :=
  H.numberOfEdges + H.numberOfNodes + H.numberOfFaces - H.darts.card -
    2 * H.numberOfComponents

/-- `hypermap.hl`:2175 `lemma_planar_hypermap`。 -/
theorem planar_iff_planarIndex_eq_zero (H : Hypermap α) :
    H.Planar ↔ H.planarIndex = 0 := by
  unfold Planar planarIndex
  omega

/-- `hypermap.hl`:2179 `lemma_null_hypermap_planar_index`。 -/
theorem planarIndex_eq_zero_of_darts_card_eq_zero (H : Hypermap α)
    (h : H.darts.card = 0) : H.planarIndex = 0 := by
  have hd : H.darts = ∅ := Finset.card_eq_zero.mp h
  have ho : ∀ f : Equiv.Perm α, setOfOrbits H.darts f = ∅ := fun f => by
    ext u; simp [setOfOrbits, hd]
  have hc : H.setPartComponents H.darts = ∅ := by
    ext u; simp [setPartComponents, hd]
  simp [planarIndex, numberOfEdges, numberOfNodes, numberOfFaces, numberOfComponents,
    edgeSet, nodeSet, faceSet, setOfComponents, ho, hc, h]

/-- `hypermap.hl`:2190 `lemma_shift_component_invariant`。 -/
theorem setOfComponents_shift (H : Hypermap α) :
    H.setOfComponents = H.shift.setOfComponents := by
  have hstep : ∀ x y : α, H.goOneStep x y ↔ H.shift.goOneStep x y := by
    intro x y
    show (_ ∨ _ ∨ _) ↔ (_ ∨ _ ∨ _)
    tauto
  have hpath : ∀ (p : ℕ → α) (n : ℕ), H.isPath p n ↔ H.shift.isPath p n := by
    intro p n
    rw [H.isPath_iff, H.shift.isPath_iff]
    exact forall_congr' fun i => forall_congr' fun _ => hstep _ _
  have hcomp : ∀ x y : α, H.isInComponent x y ↔ H.shift.isInComponent x y := by
    intro x y
    show (∃ p : ℕ → α, ∃ n : ℕ, p 0 = x ∧ p n = y ∧ H.isPath p n) ↔
      ∃ p : ℕ → α, ∃ n : ℕ, p 0 = x ∧ p n = y ∧ H.shift.isPath p n
    exact exists_congr fun p => exists_congr fun n =>
      and_congr (Iff.refl _) (and_congr (Iff.refl _) (hpath p n))
  have hcc : ∀ x : α, H.combComponent x = H.shift.combComponent x := by
    intro x
    ext y
    exact hcomp x y
  show H.setPartComponents H.darts = H.shift.setPartComponents H.shift.darts
  ext u
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hcc x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hcc x⟩

/-- `hypermap.hl`:2251 `lemma_planar_invariant_shift`。 -/
theorem planarIndex_shift (H : Hypermap α) : H.planarIndex = H.shift.planarIndex := by
  have hE : H.shift.numberOfEdges = H.numberOfNodes := rfl
  have hN : H.shift.numberOfNodes = H.numberOfFaces := rfl
  have hF : H.shift.numberOfFaces = H.numberOfEdges := rfl
  have hD : H.shift.darts.card = H.darts.card := rfl
  have hC := H.setOfComponents_shift
  unfold planarIndex numberOfComponents
  rw [hE, hN, hF, hD, hC]
  omega

/-- `hypermap.hl`:2286/2397 `lemma_walkup_nodes`/`lemma_walkup_faces` 的统一形式。
`p` 取 `nodeMap`（对应 walkup 后 `p' = (edgeWalkup x).nodeMap`）或 `faceMap`。 -/
theorem walkup_orbits_delete (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    {p p' : Equiv.Perm α} (hp : PermutesOn p H.darts)
    (heval : p' x = x ∧ p' (p.symm x) = p x ∧
      ∀ y : α, y ≠ x → y ≠ p.symm x → p' y = p y)
    (hp' : PermutesOn p' (H.darts.erase x)) :
    setOfOrbits H.darts p \ {orbitMap p x} =
      setOfOrbits (H.darts.erase x) p' \ {orbitMap p' (p.symm x)} := by
  obtain ⟨j, hj⟩ := hp.exists_pow_symm_apply x
  ext u
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    have hyx : y ∉ orbitMap p x := fun hcon => hne (orbitMap_eq_of_mem hp hcon)
    have hyx2 : y ≠ x := fun h => hne (by rw [h])
    have hpow : ∀ m : ℕ, (p ^ m) y = (p' ^ m) y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have h1 : (p' ^ m) y ≠ x := by
          rw [← ih]
          exact hp.pow_apply_ne_pow_apply_of_not_mem hyx m 0
        have h2 : (p' ^ m) y ≠ p.symm x := by
          rw [← ih, hj]
          exact hp.pow_apply_ne_pow_apply_of_not_mem hyx m j
        rw [← heval.2.2 _ h1 h2, pow_succ', Equiv.Perm.mul_apply]
    have hu : orbitMap p y = orbitMap p' y := orbitMap_eq_of_pow_apply_eq p p' y hpow
    refine ⟨⟨y, Finset.mem_erase.mpr ⟨hyx2, hy⟩, hu.symm⟩, ?_⟩
    intro hcon
    have hmem : p.symm x ∈ orbitMap p y := by
      have h1 : p.symm x ∈ orbitMap p' (p.symm x) := mem_orbitMap_self _ _
      rwa [← hcon] at h1
    rw [hj] at hmem
    have h3 : orbitMap p x = orbitMap p y :=
      (hp.orbitMap_pow_apply j x).trans (orbitMap_eq_of_mem hp hmem)
    exact hyx (h3.symm ▸ mem_orbitMap_self p y)
  · rintro ⟨⟨y, hy, rfl⟩, hne⟩
    rw [Finset.mem_erase] at hy
    obtain ⟨hyx2, hyD⟩ := hy
    have hpow : ∀ m : ℕ, (p ^ m) y = (p' ^ m) y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        have h1 : (p' ^ m) y ≠ x := by
          have hsub : (p' ^ m) y ∈ H.darts.erase x :=
            hp'.pow_apply_mem m (Finset.mem_erase.mpr ⟨hyx2, hyD⟩)
          exact (Finset.mem_erase.mp hsub).1
        have h2 : (p' ^ m) y ≠ p.symm x := by
          intro hcon
          apply hne
          have hmem : p.symm x ∈ orbitMap p' y := hcon ▸ pow_apply_mem_orbitMap p' m y
          exact (orbitMap_eq_of_mem hp' hmem).symm
        rw [← heval.2.2 _ h1 h2, pow_succ', Equiv.Perm.mul_apply]
    refine ⟨⟨y, hyD, orbitMap_eq_of_pow_apply_eq p p' y hpow⟩, ?_⟩
    intro hcon
    apply hne
    have hmem : p.symm x ∈ orbitMap p x := hj ▸ pow_apply_mem_orbitMap p j x
    rw [← hcon] at hmem
    exact (orbitMap_eq_of_mem hp' hmem).symm

/-- `hypermap.hl`:2286 `lemma_walkup_nodes`。 -/
theorem nodeSet_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.nodeSet \ {H.node x} =
      (H.edgeWalkup x).nodeSet \ {(H.edgeWalkup x).node (H.nodeMap.symm x)} :=
  H.walkup_orbits_delete hx H.nodeMap_permutes
    ⟨(H.nodeMap_walkup x x).1, (H.nodeMap_walkup x x).2.1,
      fun y h1 h2 => (H.nodeMap_walkup x y).2.2 ⟨h1, h2⟩⟩
    (H.edgeWalkup x).nodeMap_permutes

/-- `hypermap.hl`:2397 `lemma_walkup_faces`。 -/
theorem faceSet_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.faceSet \ {H.face x} =
      (H.edgeWalkup x).faceSet \ {(H.edgeWalkup x).face (H.faceMap.symm x)} :=
  H.walkup_orbits_delete hx H.faceMap_permutes
    ⟨(H.faceMap_walkup x x).1, (H.faceMap_walkup x x).2.1,
      fun y h1 h2 => (H.faceMap_walkup x y).2.2 ⟨h1, h2⟩⟩
    (H.edgeWalkup x).faceMap_permutes

/-- `hypermap.hl`:2508 `lemma_walkup_first_edge_eq`。 -/
theorem walkup_first_edge_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (h2 : x ∉ H.edge y) (h4 : H.nodeMap x ∉ H.edge y) :
    H.edge y = (H.edgeWalkup x).edge y ∧ H.edgeMap⁻¹ x ∉ H.edge y := by
  have hpow : ∀ m : ℕ, (H.edgeMap ^ m) y = ((H.edgeWalkup x).edgeMap ^ m) y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have h1 : ((H.edgeWalkup x).edgeMap ^ m) y ≠ x := by
        rw [← ih]
        intro hcon
        exact h2 ⟨m, hcon⟩
      have h2' : ((H.edgeWalkup x).edgeMap ^ m) y ≠ H.edgeMap⁻¹ x := by
        rw [← ih]
        intro hcon
        apply h2
        have h3 : (H.edgeMap ^ (m + 1)) y = x := by
          rw [pow_succ', Equiv.Perm.mul_apply, hcon]
          show H.edgeMap (H.edgeMap.symm x) = x
          exact Equiv.apply_symm_apply _ _
        exact ⟨m + 1, h3⟩
      have h3 : ((H.edgeWalkup x).edgeMap ^ m) y ≠ H.nodeMap x := by
        rw [← ih]
        intro hcon
        exact h4 ⟨m, hcon⟩
      rw [← (H.edgeMap_walkup x _).2.2.2 ⟨h1, h2', h3⟩, pow_succ', Equiv.Perm.mul_apply]
  have horbit : H.edge y = (H.edgeWalkup x).edge y :=
    orbitMap_eq_of_pow_apply_eq H.edgeMap (H.edgeWalkup x).edgeMap y hpow
  refine ⟨horbit, ?_⟩
  intro hcon
  apply h2
  obtain ⟨j, hj⟩ := H.edgeMap_permutes.exists_pow_symm_apply x
  have h1 : H.edge y = H.edge (H.edgeMap.symm x) := H.edge_eq_of_mem hcon
  have h2' : H.edge x = H.edge (H.edgeMap.symm x) := by
    rw [hj]
    exact H.edgeMap_permutes.orbitMap_pow_apply j x
  exact (h2'.trans h1.symm) ▸ H.mem_edge_self x

/-- `hypermap.hl`:2559 `lemma_walkup_second_edge_eq`。 -/
theorem walkup_second_edge_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (hy : y ∈ H.darts) (hyx : y ≠ x)
    (h4 : H.nodeMap x ∉ (H.edgeWalkup x).edge y)
    (h5 : H.edgeMap⁻¹ x ∉ (H.edgeWalkup x).edge y) :
    H.edge y = (H.edgeWalkup x).edge y ∧ x ∉ H.edge y ∧ H.nodeMap x ∉ H.edge y := by
  have hyE : y ∈ H.darts.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
  have hpow : ∀ m : ℕ, (H.edgeMap ^ m) y = ((H.edgeWalkup x).edgeMap ^ m) y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have h0 : ((H.edgeWalkup x).edgeMap ^ m) y ≠ x := by
        have hsub := (H.edgeWalkup x).edgeMap_permutes.pow_apply_mem m hyE
        exact (Finset.mem_erase.mp hsub).1
      have h2' : ((H.edgeWalkup x).edgeMap ^ m) y ≠ H.edgeMap⁻¹ x := by
        intro hcon
        apply h5
        rw [← hcon]
        exact pow_apply_mem_orbitMap _ _ _
      have h3 : ((H.edgeWalkup x).edgeMap ^ m) y ≠ H.nodeMap x := by
        intro hcon
        apply h4
        rw [← hcon]
        exact pow_apply_mem_orbitMap _ _ _
      rw [← (H.edgeMap_walkup x _).2.2.2 ⟨h0, h2', h3⟩, pow_succ', Equiv.Perm.mul_apply]
  have horbit : H.edge y = (H.edgeWalkup x).edge y :=
    orbitMap_eq_of_pow_apply_eq H.edgeMap (H.edgeWalkup x).edgeMap y hpow
  refine ⟨horbit, ?_, ?_⟩
  · intro hcon
    rw [horbit] at hcon
    exact (Finset.mem_erase.mp ((H.edgeWalkup x).edge_subset_darts hyE hcon)).1 rfl
  · rw [horbit]; exact h4

/-- `hypermap.hl`:2612 `lemma_walkup_edges`。 -/
theorem edgeSet_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.edgeSet \ {H.edge x, H.edge (H.nodeMap x)} =
      (H.edgeWalkup x).edgeSet \
        {(H.edgeWalkup x).edge (H.nodeMap x), (H.edgeWalkup x).edge (H.edgeMap⁻¹ x)} := by
  ext u
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h4, h5⟩
    have h6 : x ∉ H.edge y := fun hcon => h4 (H.edge_eq_of_mem hcon)
    have h7 : H.nodeMap x ∉ H.edge y := fun hcon => h5 (H.edge_eq_of_mem hcon)
    obtain ⟨horbit, h8⟩ := H.walkup_first_edge_eq hx h6 h7
    have hyx : y ≠ x := fun h => h4 (by rw [h]; rfl)
    refine ⟨⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, horbit.symm⟩, ?_, ?_⟩
    · intro hcon
      apply h7
      show H.nodeMap x ∈ orbitMap H.edgeMap y
      exact hcon.symm ▸ (H.edgeWalkup x).mem_edge_self _
    · intro hcon
      apply h8
      show H.edgeMap⁻¹ x ∈ orbitMap H.edgeMap y
      exact hcon.symm ▸ (H.edgeWalkup x).mem_edge_self _
  · rintro ⟨⟨y, hy, rfl⟩, h4, h5⟩
    have hy' : y ∈ H.darts.erase x := hy
    rw [Finset.mem_erase] at hy'
    obtain ⟨hyx, hyD⟩ := hy'
    have h6 : H.nodeMap x ∉ (H.edgeWalkup x).edge y := fun hcon =>
      h4 ((H.edgeWalkup x).edge_eq_of_mem hcon)
    have h7 : H.edgeMap⁻¹ x ∉ (H.edgeWalkup x).edge y := fun hcon =>
      h5 ((H.edgeWalkup x).edge_eq_of_mem hcon)
    obtain ⟨horbit, h8, h9⟩ := H.walkup_second_edge_eq hx hyD hyx h6 h7
    refine ⟨⟨y, hyD, horbit⟩, ?_, ?_⟩
    · intro hcon
      apply h8
      rw [horbit]
      show x ∈ orbitMap (H.edgeWalkup x).edgeMap y
      rw [hcon]
      exact H.mem_edge_self x
    · intro hcon
      apply h9
      rw [horbit]
      show H.nodeMap x ∈ orbitMap (H.edgeWalkup x).edgeMap y
      rw [hcon]
      exact H.mem_edge_self _

/-- `hypermap.hl`:2708 `in_set_of_orbits`。 -/
theorem PermutesOn.mem_iff_orbitMap_mem_setOfOrbits {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) (x : α) : x ∈ s ↔ orbitMap p x ∈ setOfOrbits s p := by
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, h⟩
    have hsub := orbitMap_subset_of_permutesOn hp hy
    rw [h] at hsub
    exact hsub (mem_orbitMap_self p x)

/-- `hypermap.hl`:2721 `lemma_in_hypermap_orbits`。 -/
theorem mem_darts_iff (H : Hypermap α) (x : α) :
    (x ∈ H.darts ↔ H.edge x ∈ H.edgeSet) ∧ (x ∈ H.darts ↔ H.node x ∈ H.nodeSet) ∧
      (x ∈ H.darts ↔ H.face x ∈ H.faceSet) :=
  ⟨PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.edgeMap_permutes x,
   PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.nodeMap_permutes x,
   PermutesOn.mem_iff_orbitMap_mem_setOfOrbits H.faceMap_permutes x⟩

/-- `hypermap.hl`:2725 `lemma_in_edge_set`。 -/
theorem mem_darts_iff_edge_mem (H : Hypermap α) (x : α) :
    x ∈ H.darts ↔ H.edge x ∈ H.edgeSet := (H.mem_darts_iff x).1

/-- `hypermap.hl`:2726 `lemma_in_node_set`。 -/
theorem mem_darts_iff_node_mem (H : Hypermap α) (x : α) :
    x ∈ H.darts ↔ H.node x ∈ H.nodeSet := (H.mem_darts_iff x).2.1

/-- `hypermap.hl`:2727 `lemma_in_face_set`。 -/
theorem mem_darts_iff_face_mem (H : Hypermap α) (x : α) :
    x ∈ H.darts ↔ H.face x ∈ H.faceSet := (H.mem_darts_iff x).2.2

/-- `hypermap.hl`:2729 `lemma_edge_representation`。 -/
theorem edge_representation (H : Hypermap α) {u : Set α} (hu : u ∈ H.edgeSet) :
    ∃ x ∈ H.darts, u = H.edge x := hu.imp fun _ h => ⟨h.1, h.2.symm⟩

/-- `hypermap.hl`:2733 `lemma_node_representation`。 -/
theorem node_representation (H : Hypermap α) {u : Set α} (hu : u ∈ H.nodeSet) :
    ∃ x ∈ H.darts, u = H.node x := hu.imp fun _ h => ⟨h.1, h.2.symm⟩

/-- `hypermap.hl`:2737 `lemma_face_representation`。 -/
theorem face_representation (H : Hypermap α) {u : Set α} (hu : u ∈ H.faceSet) :
    ∃ x ∈ H.darts, u = H.face x := hu.imp fun _ h => ⟨h.1, h.2.symm⟩

/-- `hypermap.hl`:3029 `lemma_powers_in_component`。 -/
theorem powers_in_component (H : Hypermap α) (x : α) (j : ℕ) :
    (H.edgeMap ^ j) x ∈ H.combComponent x ∧ (H.nodeMap ^ j) x ∈ H.combComponent x ∧
      (H.faceMap ^ j) x ∈ H.combComponent x :=
  ⟨⟨H.edgePath x, j, H.edgePath_zero x, rfl, H.isPath_edgePath x j⟩,
   ⟨H.nodePath x, j, H.nodePath_zero x, rfl, H.isPath_nodePath x j⟩,
   ⟨H.facePath x, j, H.facePath_zero x, rfl, H.isPath_facePath x j⟩⟩

/-- `hypermap.hl`:3044 `lemma_inverses_in_component`。 -/
theorem inverses_in_component (H : Hypermap α) (x : α) :
    H.edgeMap.symm x ∈ H.combComponent x ∧ H.nodeMap.symm x ∈ H.combComponent x ∧
      H.faceMap.symm x ∈ H.combComponent x := by
  obtain ⟨je, hje⟩ := H.edgeMap_permutes.exists_pow_symm_apply x
  obtain ⟨jn, hjn⟩ := H.nodeMap_permutes.exists_pow_symm_apply x
  obtain ⟨jf, hjf⟩ := H.faceMap_permutes.exists_pow_symm_apply x
  refine ⟨?_, ?_, ?_⟩
  · rw [hje]; exact (H.powers_in_component x je).1
  · rw [hjn]; exact (H.powers_in_component x jn).2.1
  · rw [hjf]; exact (H.powers_in_component x jf).2.2

/-- `hypermap.hl`:3060 `lemma_node_subset_component` 的 edge 版（HOL 未单列，对称补充）。 -/
theorem edge_subset_component (H : Hypermap α) (x : α) :
    H.edge x ⊆ H.combComponent x := by
  rintro y ⟨j, rfl⟩
  exact (H.powers_in_component x j).1

/-- `hypermap.hl`:3060 `lemma_node_subset_component`。 -/
theorem node_subset_component (H : Hypermap α) (x : α) :
    H.node x ⊆ H.combComponent x := by
  rintro y ⟨j, rfl⟩
  exact (H.powers_in_component x j).2.1

/-- `hypermap.hl`:3068 `lemma_face_subset_component`。 -/
theorem face_subset_component (H : Hypermap α) (x : α) :
    H.face x ⊆ H.combComponent x := by
  rintro y ⟨j, rfl⟩
  exact (H.powers_in_component x j).2.2

/-- `hypermap.hl`:3076 `lemma_component_identity`。 -/
theorem combComponent_eq_of_mem (H : Hypermap α) (h : y ∈ H.combComponent x) :
    H.combComponent x = H.combComponent y := by
  rcases H.partition_components x y with h1 | h1
  · exact h1
  · exfalso
    have h2 : y ∈ H.combComponent x ∩ H.combComponent y :=
      ⟨h, H.mem_combComponent_self y⟩
    rw [h1] at h2
    exact h2

/-- 一步扩展：`isInComponent` 与 `goOneStep` 的复合。 -/
theorem isInComponent_trans_step (H : Hypermap α) (h : H.isInComponent x y)
    (hs : H.goOneStep y z) : H.isInComponent x z := by
  obtain ⟨p, n, hp0, hpn, hp⟩ := h
  have hq : H.isPath (fun i => if i = 0 then y else z) 1 := by
    rw [H.isPath_succ]
    exact ⟨trivial, by simp [hs]⟩
  obtain ⟨g, hg0, hgm, hgpath, -, -⟩ := H.concatenate_two_paths hp hq (by simp [hpn])
  exact ⟨g, n + 1, hg0.trans hp0, hgm.trans (by simp), hgpath⟩

/-- walkup 前后的 `goOneStep` 在避开接缝点的位置上一致
（`edgeMap_walkup`/`nodeMap_walkup`/`faceMap_walkup` 第三分量的合取形式）。 -/
theorem goOneStep_edgeWalkup_iff (H : Hypermap α) {x z w : α}
    (h1 : z ≠ x) (h2 : z ≠ H.nodeMap.symm x) (h3 : z ≠ H.faceMap.symm x)
    (h4 : z ≠ H.nodeMap x) (h5 : z ≠ H.edgeMap⁻¹ x) :
    H.goOneStep z w ↔ (H.edgeWalkup x).goOneStep z w := by
  have he : (H.edgeWalkup x).edgeMap z = H.edgeMap z :=
    (H.edgeMap_walkup x z).2.2.2 ⟨h1, h5, h4⟩
  have hn : (H.edgeWalkup x).nodeMap z = H.nodeMap z :=
    (H.nodeMap_walkup x z).2.2 ⟨h1, h2⟩
  have hf : (H.edgeWalkup x).faceMap z = H.faceMap z :=
    (H.faceMap_walkup x z).2.2 ⟨h1, h3⟩
  unfold goOneStep
  rw [he, hn, hf]

/-- 路径上每个点都避开接缝点时，`isPath` 在 walkup 前后一致。 -/
theorem isPath_edgeWalkup_iff (H : Hypermap α) {p : ℕ → α} {n : ℕ} {x : α}
    (h : ∀ i ≤ n, p i ≠ x ∧ p i ≠ H.nodeMap.symm x ∧ p i ≠ H.faceMap.symm x ∧
      p i ≠ H.nodeMap x ∧ p i ≠ H.edgeMap⁻¹ x) :
    H.isPath p n ↔ (H.edgeWalkup x).isPath p n := by
  rw [H.isPath_iff, (H.edgeWalkup x).isPath_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  obtain ⟨h1, h2, h3, h4, h5⟩ := h i (Nat.le_of_lt hi)
  exact H.goOneStep_edgeWalkup_iff h1 h2 h3 h4 h5

/-- `hypermap.hl`:3089 `lemma_walkup_first_component_eq`。 -/
theorem walkup_first_component_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (hy : x ∉ H.combComponent y) :
    H.combComponent y = (H.edgeWalkup x).combComponent y ∧
      H.nodeMap x ∉ H.combComponent y ∧ H.edgeMap⁻¹ x ∉ H.combComponent y := by
  -- 关键观察：`comp y` 中的点都避开五个接缝点（否则 `comp y = comp x`）。
  have key : ∀ w ∈ H.combComponent x, ∀ z ∈ H.combComponent y, z ≠ w := by
    intro w hw z hz hzw
    apply hy
    have h1 : H.combComponent y = H.combComponent z := H.combComponent_eq_of_mem hz
    have h2 : H.combComponent z = H.combComponent x := by
      rw [hzw]; exact (H.combComponent_eq_of_mem hw).symm
    rw [h1, h2]
    exact H.mem_combComponent_self x
  obtain ⟨je, hje⟩ := H.edgeMap_permutes.exists_pow_symm_apply x
  obtain ⟨jn, hjn⟩ := H.nodeMap_permutes.exists_pow_symm_apply x
  obtain ⟨jf, hjf⟩ := H.faceMap_permutes.exists_pow_symm_apply x
  have hav : ∀ z ∈ H.combComponent y,
      z ≠ x ∧ z ≠ H.nodeMap.symm x ∧ z ≠ H.faceMap.symm x ∧
        z ≠ H.nodeMap x ∧ z ≠ H.edgeMap⁻¹ x := by
    intro z hz
    refine ⟨key x (H.mem_combComponent_self x) z hz, ?_, ?_, ?_, ?_⟩
    · rw [hjn]; exact key _ (H.powers_in_component x jn).2.1 z hz
    · rw [hjf]; exact key _ (H.powers_in_component x jf).2.2 z hz
    · exact key (H.nodeMap x) (H.powers_in_component x 1).2.1 z hz
    · show z ≠ H.edgeMap.symm x
      rw [hje]; exact key _ (H.powers_in_component x je).1 z hz
  refine ⟨?_, fun h => (hav _ h).2.2.2.1 rfl, fun h => (hav _ h).2.2.2.2 rfl⟩
  ext z
  constructor
  · rintro ⟨p, m, hp0, hpm, hp⟩
    have hpts : ∀ i ≤ m, p i ∈ H.combComponent y :=
      fun i hi => ⟨p, i, hp0, rfl, H.isPath_mono hp hi⟩
    exact ⟨p, m, hp0, hpm, (H.isPath_edgeWalkup_iff (fun i hi => hav _ (hpts i hi))).mp hp⟩
  · rintro ⟨p, m, hp0, hpm, hp⟩
    have hIH : ∀ k ≤ m, H.isPath p k ∧ p k ∈ H.combComponent y := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨trivial, by rw [hp0]; exact H.mem_combComponent_self y⟩
      | succ k ih =>
        intro hkm
        obtain ⟨hpk, hmem⟩ := ih (Nat.le_of_succ_le hkm)
        have hstep : (H.edgeWalkup x).goOneStep (p k) (p (k + 1)) :=
          ((H.edgeWalkup x).isPath_iff p m).mp hp k hkm
        obtain ⟨h1, h2, h3, h4, h5⟩ := hav _ hmem
        have hstepH : H.goOneStep (p k) (p (k + 1)) :=
          (H.goOneStep_edgeWalkup_iff h1 h2 h3 h4 h5).mpr hstep
        exact ⟨(H.isPath_succ p k).mpr ⟨hpk, hstepH⟩,
          H.isInComponent_trans_step ⟨p, k, hp0, rfl, hpk⟩ hstepH⟩
    exact ⟨p, m, hp0, hpm, (hIH m le_rfl).1⟩

/-- `hypermap.hl`:3272 `lemma_walkup_second_component_eq`。 -/
theorem walkup_second_component_eq (H : Hypermap α) {x y : α}
    (_hx : x ∈ H.darts) (hy : y ∈ H.darts) (hyx : y ≠ x)
    (h4 : H.edgeMap⁻¹ x ∉ (H.edgeWalkup x).combComponent y)
    (h5 : H.nodeMap x ∉ (H.edgeWalkup x).combComponent y) :
    H.combComponent y = (H.edgeWalkup x).combComponent y ∧ y ∉ H.combComponent x := by
  have hyE : y ∈ H.darts.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
  -- walkup 侧组件中的点避开五个接缝点（逐条证明，后面的情形会用到前面的）
  have havx : ∀ z ∈ (H.edgeWalkup x).combComponent y, z ≠ x := by
    intro z hz
    have hsub := (H.edgeWalkup x).combComponent_subset_darts hyE hz
    exact (Finset.mem_erase.mp hsub).1
  have hcomp_eq : ∀ z ∈ (H.edgeWalkup x).combComponent y,
      (H.edgeWalkup x).combComponent z = (H.edgeWalkup x).combComponent y :=
    fun z hz => ((H.edgeWalkup x).combComponent_eq_of_mem hz).symm
  have havn : ∀ z ∈ (H.edgeWalkup x).combComponent y, z ≠ H.nodeMap.symm x := by
    -- 否则 n' z = n x ∈ comp G z = comp G y，与 h5 矛盾
    intro z hz hcon
    apply h5
    have h2 : (H.edgeWalkup x).nodeMap z = H.nodeMap x := by
      rw [hcon]; exact (H.nodeMap_walkup x x).2.1
    have h1 : H.nodeMap x ∈ (H.edgeWalkup x).combComponent z := by
      rw [← h2]
      exact (H.edgeWalkup x).powers_in_component z 1 |>.2.1
    rwa [hcomp_eq z hz] at h1
  have havf : ∀ z ∈ (H.edgeWalkup x).combComponent y, z ≠ H.faceMap.symm x := by
    -- 分三种退化情形（对应 HOL 证明中的 F12）
    intro z hz hcon
    by_cases hf1 : H.faceMap.symm x = x
    · exact havx z hz (by rw [hcon, hf1])
    · by_cases he1 : H.edgeMap⁻¹ x = x
      · -- e⁻¹ x = x ⟹ f x = n⁻¹ x，于是 n⁻¹ x = f' z ∈ comp G z，与 havn 矛盾
        have he : H.edgeMap x = x := (Perm_apply_eq_self_iff_symm _ _).mpr he1
        have hfe : H.faceMap x = H.nodeMap.symm x := (H.edgeMap_fixed_iff x).mp he
        have h2 : (H.edgeWalkup x).faceMap z = H.faceMap x := by
          rw [hcon]; exact (H.faceMap_walkup x x).2.1
        have h1 : H.nodeMap.symm x ∈ (H.edgeWalkup x).combComponent z := by
          rw [← hfe, ← h2]
          exact (H.edgeWalkup x).powers_in_component z 1 |>.2.2
        rw [hcomp_eq z hz] at h1
        exact havn _ h1 rfl
      · -- 非退化情形：e' (e⁻¹ x) = f⁻¹ x，于是 e⁻¹ x = e'⁻¹ z ∈ comp G z，与 h4 矛盾
        have hee : (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x) = H.faceMap⁻¹ x :=
          (H.edgeMap_walkup x x).2.2.1 ⟨hf1, he1⟩
        have h2 : H.edgeMap⁻¹ x = (H.edgeWalkup x).edgeMap.symm z := by
          have h3 : (H.edgeWalkup x).edgeMap.symm z = H.edgeMap⁻¹ x := by
            rw [hcon]
            show (H.edgeWalkup x).edgeMap.symm (H.faceMap⁻¹ x) = H.edgeMap⁻¹ x
            rw [← hee]
            exact Equiv.symm_apply_apply _ _
          exact h3.symm
        have h1 : H.edgeMap⁻¹ x ∈ (H.edgeWalkup x).combComponent z := by
          rw [h2]
          exact (H.edgeWalkup x).inverses_in_component z |>.1
        rw [hcomp_eq z hz] at h1
        exact h4 h1
  have hav : ∀ z ∈ (H.edgeWalkup x).combComponent y,
      z ≠ x ∧ z ≠ H.nodeMap.symm x ∧ z ≠ H.faceMap.symm x ∧
        z ≠ H.nodeMap x ∧ z ≠ H.edgeMap⁻¹ x :=
    fun z hz => ⟨havx z hz, havn z hz, havf z hz,
      fun hcon => h5 (hcon ▸ hz), fun hcon => h4 (hcon ▸ hz)⟩
  have hFF : H.combComponent y = (H.edgeWalkup x).combComponent y := by
    ext z
    constructor
    · rintro ⟨p, m, hp0, hpm, hp⟩
      have hIH : ∀ k ≤ m, (H.edgeWalkup x).isPath p k ∧
          p k ∈ (H.edgeWalkup x).combComponent y := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨trivial, by rw [hp0]; exact (H.edgeWalkup x).mem_combComponent_self y⟩
        | succ k ih =>
          intro hkm
          obtain ⟨hpk, hmem⟩ := ih (Nat.le_of_succ_le hkm)
          have hstep : H.goOneStep (p k) (p (k + 1)) := (H.isPath_iff p m).mp hp k hkm
          obtain ⟨h1, h2, h3, h4, h5⟩ := hav _ hmem
          have hstepG : (H.edgeWalkup x).goOneStep (p k) (p (k + 1)) :=
            (H.goOneStep_edgeWalkup_iff h1 h2 h3 h4 h5).mp hstep
          exact ⟨((H.edgeWalkup x).isPath_succ p k).mpr ⟨hpk, hstepG⟩,
            (H.edgeWalkup x).isInComponent_trans_step ⟨p, k, hp0, rfl, hpk⟩ hstepG⟩
      exact ⟨p, m, hp0, hpm, (hIH m le_rfl).1⟩
    · rintro ⟨p, m, hp0, hpm, hp⟩
      have hpts : ∀ i ≤ m, p i ∈ (H.edgeWalkup x).combComponent y :=
        fun i hi => ⟨p, i, hp0, rfl, (H.edgeWalkup x).isPath_mono hp hi⟩
      exact ⟨p, m, hp0, hpm,
        (H.isPath_edgeWalkup_iff (fun i hi => hav _ (hpts i hi))).mpr hp⟩
  refine ⟨hFF, ?_⟩
  intro hcon
  have h1 : x ∈ H.combComponent y := H.combComponent_symmetry hcon
  rw [hFF] at h1
  exact (hav x h1).1 rfl

/-- `hypermap.hl`:3436 `lemma_walkup_components`。 -/
theorem setOfComponents_walkup (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.setOfComponents \ {H.combComponent x} =
      (H.edgeWalkup x).setOfComponents \
        {(H.edgeWalkup x).combComponent (H.nodeMap x),
          (H.edgeWalkup x).combComponent (H.edgeMap⁻¹ x)} := by
  ext u
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h4⟩
    have h5 : x ∉ H.combComponent y := fun hcon => h4 (H.combComponent_eq_of_mem hcon)
    obtain ⟨horbit, h7, h8⟩ := H.walkup_first_component_eq hx h5
    have hyx : y ≠ x := fun h => h4 (by rw [h])
    refine ⟨⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, horbit.symm⟩, ?_, ?_⟩
    · intro hcon
      apply h7
      show H.nodeMap x ∈ H.combComponent y
      exact hcon.symm ▸ (H.edgeWalkup x).mem_combComponent_self _
    · intro hcon
      apply h8
      show H.edgeMap⁻¹ x ∈ H.combComponent y
      exact hcon.symm ▸ (H.edgeWalkup x).mem_combComponent_self _
  · rintro ⟨⟨y, hy, rfl⟩, h4, h5⟩
    have hy' : y ∈ H.darts.erase x := hy
    rw [Finset.mem_erase] at hy'
    obtain ⟨hyx, hyD⟩ := hy'
    have h6 : H.nodeMap x ∉ (H.edgeWalkup x).combComponent y := fun hcon =>
      h4 ((H.edgeWalkup x).combComponent_eq_of_mem hcon)
    have h7 : H.edgeMap⁻¹ x ∉ (H.edgeWalkup x).combComponent y := fun hcon =>
      h5 ((H.edgeWalkup x).combComponent_eq_of_mem hcon)
    obtain ⟨horbit, h8⟩ := H.walkup_second_component_eq hx hyD hyx h7 h6
    refine ⟨⟨y, hyD, horbit⟩, ?_⟩
    intro hcon
    apply h8
    rw [← hcon]
    exact (H.edgeWalkup x).mem_combComponent_self y

/-- `hypermap.hl`:2744 `lemma_complement_two_edges`。 -/
theorem complement_two_edges (H : Hypermap α) (hx : x ∈ H.darts) (hy : y ∈ H.darts) :
    H.edge x ∪ H.edge y = ↑H.darts \ ⋃₀ (H.edgeSet \ {H.edge x, H.edge y}) := by
  ext z
  constructor
  · intro hz
    have key : z ∉ ⋃₀ (H.edgeSet \ {H.edge x, H.edge y}) := by
      intro hmem
      rw [Set.mem_sUnion] at hmem
      obtain ⟨t, ht, hzt⟩ := hmem
      obtain ⟨htE, htnot⟩ := ht
      obtain ⟨v, hv, rfl⟩ := htE
      have hzv : H.edge v = H.edge z := H.edge_eq_of_mem hzt
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htnot
      rcases hz with hz1 | hz1
      · exact htnot.1 (hzv.trans (H.edge_eq_of_mem hz1).symm)
      · exact htnot.2 (hzv.trans (H.edge_eq_of_mem hz1).symm)
    rcases hz with hz | hz
    · exact ⟨H.edge_subset_darts hx hz, key⟩
    · exact ⟨H.edge_subset_darts hy hz, key⟩
  · intro hz
    obtain ⟨hzD, hznot⟩ := hz
    by_cases hx' : H.edge z = H.edge x
    · exact Or.inl (hx' ▸ H.mem_edge_self z)
    · by_cases hy' : H.edge z = H.edge y
      · exact Or.inr (hy' ▸ H.mem_edge_self z)
      · exfalso
        apply hznot
        apply Set.mem_sUnion.mpr
        exact ⟨H.edge z, ⟨(H.mem_darts_iff_edge_mem z).mp hzD, by
          rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hx', hy'⟩⟩, H.mem_edge_self z⟩

/-- `hypermap.hl`:2791 `lemma_edge_map_walkup_in_dart`。 -/
theorem edgeMap_walkup_mem_darts (H : Hypermap α) (hx : x ∈ H.darts)
    (h : H.edgeMap x ≠ x) :
    H.edgeMap x ∈ (H.edgeWalkup x).darts ∧ H.edgeMap⁻¹ x ∈ (H.edgeWalkup x).darts := by
  show H.edgeMap x ∈ H.darts.erase x ∧ H.edgeMap⁻¹ x ∈ H.darts.erase x
  exact ⟨Finset.mem_erase.mpr ⟨h, H.edgeMap_apply_mem hx⟩,
    Finset.mem_erase.mpr ⟨(Perm_apply_ne_self_iff_symm _ _).mp h, H.edgeMap_symm_apply_mem hx⟩⟩

/-- `hypermap.hl`:2801 `lemma_node_map_walkup_in_dart`。 -/
theorem nodeMap_walkup_mem_darts (H : Hypermap α) (hx : x ∈ H.darts)
    (h : H.nodeMap x ≠ x) :
    H.nodeMap x ∈ (H.edgeWalkup x).darts ∧ H.nodeMap⁻¹ x ∈ (H.edgeWalkup x).darts := by
  show H.nodeMap x ∈ H.darts.erase x ∧ H.nodeMap⁻¹ x ∈ H.darts.erase x
  exact ⟨Finset.mem_erase.mpr ⟨h, H.nodeMap_apply_mem hx⟩,
    Finset.mem_erase.mpr ⟨(Perm_apply_ne_self_iff_symm _ _).mp h, H.nodeMap_symm_apply_mem hx⟩⟩

/-- `hypermap.hl`:2810 `lemma_face_map_walkup_in_dart`。 -/
theorem faceMap_walkup_mem_darts (H : Hypermap α) (hx : x ∈ H.darts)
    (h : H.faceMap x ≠ x) :
    H.faceMap x ∈ (H.edgeWalkup x).darts ∧ H.faceMap⁻¹ x ∈ (H.edgeWalkup x).darts := by
  show H.faceMap x ∈ H.darts.erase x ∧ H.faceMap⁻¹ x ∈ H.darts.erase x
  exact ⟨Finset.mem_erase.mpr ⟨h, H.faceMap_apply_mem hx⟩,
    Finset.mem_erase.mpr ⟨(Perm_apply_ne_self_iff_symm _ _).mp h, H.faceMap_symm_apply_mem hx⟩⟩

/-- `hypermap.hl`:2819 `lemma_walkup_support_edges`。 -/
theorem walkup_support_edges (H : Hypermap α) (hx : x ∈ H.darts)
    (hnd : H.DartNondegenerate x) :
    H.edge x ∪ H.edge (H.nodeMap x) =
      {x} ∪ ((H.edgeWalkup x).edge (H.nodeMap x) ∪
        (H.edgeWalkup x).edge (H.edgeMap⁻¹ x)) := by
  have hnx : H.nodeMap x ∈ H.darts := H.nodeMap_apply_mem hx
  have h1 := H.complement_two_edges hx hnx
  have hnxG : H.nodeMap x ∈ (H.edgeWalkup x).darts :=
    (H.nodeMap_walkup_mem_darts hx hnd.2.1).1
  have hexG : H.edgeMap⁻¹ x ∈ (H.edgeWalkup x).darts :=
    (H.edgeMap_walkup_mem_darts hx hnd.1).2
  have h2 := (H.edgeWalkup x).complement_two_edges hnxG hexG
  have h3 := H.edgeSet_walkup hx
  have hxU : x ∉ ⋃₀ (H.edgeSet \ {H.edge x, H.edge (H.nodeMap x)}) := by
    intro hmem
    rw [Set.mem_sUnion] at hmem
    obtain ⟨t, ht, hxt⟩ := hmem
    obtain ⟨htE, htnot⟩ := ht
    obtain ⟨u, hu, rfl⟩ := htE
    have h4 : H.edge u = H.edge x := H.edge_eq_of_mem hxt
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htnot
    exact htnot.1 h4
  rw [h3] at hxU
  rw [h1, h3, h2]
  ext z
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro ⟨hzD, hzU⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzx, hzD⟩), hzU⟩
  · intro hz
    rcases hz with rfl | ⟨hzE, hzU⟩
    · exact ⟨hx, hxU⟩
    · exact ⟨(Finset.mem_erase.mp (Finset.mem_coe.mp hzE)).2, hzU⟩

/-- `hypermap.hl`:2850 `lemma_in_edge`。 -/
theorem mem_edge_iff (H : Hypermap α) (x y : α) :
    y ∈ H.edge x ↔ ∃ j : ℕ, y = (H.edgeMap ^ j) x := by
  constructor
  · rintro ⟨j, hj⟩; exact ⟨j, hj.symm⟩
  · rintro ⟨j, hj⟩; exact ⟨j, hj.symm⟩

/-- `hypermap.hl`:2853 `lemma_in_edge2`。 -/
theorem pow_edgeMap_mem_edge (H : Hypermap α) (x : α) (n : ℕ) :
    (H.edgeMap ^ n) x ∈ H.edge x := pow_apply_mem_orbitMap _ _ _

/-- `hypermap.hl`:2855 `lemma_edge_cycle`。 -/
theorem edgeMap_pow_card_edge (H : Hypermap α) (x : α) :
    (H.edgeMap ^ ((H.edge x).ncard)) x = x :=
  H.edgeMap_permutes.pow_ncard_orbitMap_apply_self x

/-- 幂链辅助：`(p ^ (k - 1)) (p x) = (p ^ k) x`（`k ≥ 1`）。 -/
theorem Perm.pow_pred_apply {α : Type*} (p : Equiv.Perm α) {k : ℕ} (hk : 0 < k) (x : α) :
    (p ^ (k - 1)) (p x) = (p ^ k) x := by
  rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hk]

/-- `hypermap.hl`:2860 `lemma_edge_split`（split 情形：walkup 把 `x` 所在的边拆开）。 -/
theorem edge_split (H : Hypermap α) {x : α} (hx : x ∈ H.darts) (hsplit : H.IsEdgeSplit x) :
    H.faceMap⁻¹ x ∉ (H.edgeWalkup x).edge (H.nodeMap x) ∧
      H.edge x = {x} ∪ ((H.edgeWalkup x).edge (H.nodeMap x) ∪
        (H.edgeWalkup x).edge (H.faceMap⁻¹ x)) := by
  obtain ⟨hnd, hnx⟩ := hsplit
  set e' := (H.edgeWalkup x).edgeMap with he'
  -- `n x = (e^k) x` 且 `k + 1 < card (edge x)`
  obtain ⟨k, hklt, hkeq⟩ := H.edgeMap_permutes.exists_lt_ncard_pow_apply hnx
  have hEc : (orbitMap H.edgeMap x).ncard = (H.edge x).ncard := rfl
  rw [hEc] at hklt
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hkeq
    simp at hkeq
    exact hnd.2.1 hkeq
  have hfk : H.faceMap⁻¹ x = (H.edgeMap ^ (k + 1)) x := by
    have h1 : H.faceMap⁻¹ x = H.edgeMap (H.nodeMap x) := by
      rw [H.inverse_hypermap_maps.2.2]; rfl
    rw [h1, hkeq, pow_succ', Equiv.Perm.mul_apply]
  have hk1 : k + 1 < (H.edge x).ncard := by
    by_contra hge
    have hkc : k + 1 = (H.edge x).ncard := by omega
    have hfx : H.faceMap x = x := by
      have h2 : H.faceMap⁻¹ x = x := by
        rw [hfk, hkc]
        exact H.edgeMap_pow_card_edge x
      exact (Perm_apply_eq_self_iff_symm _ _).mpr h2
    exact hnd.2.2 hfx
  -- 幂链：`i < k` 时 `(e'^i) (e x) = (e^i) (e x)`
  have hinj : injOrbit H.edgeMap x ((H.edge x).ncard - 1) := by
    apply H.edgeMap_permutes.injOrbit_of_lt_ncard
    rw [hEc]
    omega
  rw [injOrbit_iff_pairwise] at hinj
  have hpart2 : e' (H.nodeMap x) = H.edgeMap x := (H.edgeMap_walkup x x).2.1 ⟨hnd.2.1, hnd.1⟩
  have hchain : ∀ i < k, (e' ^ i) (H.edgeMap x) = (H.edgeMap ^ i) (H.edgeMap x) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hik
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hpa : (H.edgeMap ^ i) (H.edgeMap x) = (H.edgeMap ^ (i + 1)) x :=
        Perm.pow_pred_apply (p := H.edgeMap) (k := i + 1) (by omega) x
      have h1 : (H.edgeMap ^ i) (H.edgeMap x) ≠ x := by
        rw [hpa]
        intro hcon
        have h2 := hinj (i + 1) 0 (by omega) (by omega) (by simpa using hcon)
        omega
      have h2 : (H.edgeMap ^ i) (H.edgeMap x) ≠ H.edgeMap⁻¹ x := by
        rw [hpa]
        intro hcon
        have h3 : (H.edgeMap ^ (i + 2)) x = x := by
          have h4 : H.edgeMap ((H.edgeMap ^ (i + 1)) x) = x := by
            rw [hcon]; show H.edgeMap (H.edgeMap.symm x) = x; exact Equiv.apply_symm_apply _ _
          rwa [pow_succ', Equiv.Perm.mul_apply]
        have h5 := hinj (i + 2) 0 (by omega) (by omega) (by simpa using h3)
        omega
      have h3 : (H.edgeMap ^ i) (H.edgeMap x) ≠ H.nodeMap x := by
        rw [hpa, hkeq]
        intro hcon
        have h4 := hinj (i + 1) k (by omega) (by omega) hcon
        omega
      rw [(H.edgeMap_walkup x _).2.2.2 ⟨h1, h2, h3⟩, pow_succ', Equiv.Perm.mul_apply]
  -- `(e'^k) (n x) = n x`，故 `orbit e' (n x)` 由前 `k` 个幂组成
  have hcycle : (e' ^ k) (H.nodeMap x) = H.nodeMap x := by
    rw [(by omega : k = k - 1 + 1), pow_succ, Equiv.Perm.mul_apply, hpart2,
      hchain (k - 1) (by omega)]
    have hpa : (H.edgeMap ^ (k - 1)) (H.edgeMap x) = (H.edgeMap ^ k) x :=
      Perm.pow_pred_apply (p := H.edgeMap) (k := k) (by omega) x
    rw [hpa, ← hkeq]
  have horb : (H.edgeWalkup x).edge (H.nodeMap x) =
      (fun m => (e' ^ m) (H.nodeMap x)) '' ↑(Finset.range k) := orbit_cyclic e' hk0 hcycle
  refine ⟨?_, ?_⟩
  · -- `f⁻¹ x = (e^(k+1)) x ∉ orbit e' (n x)`：与前 `k` 个幂比对并用 `injOrbit` 排除
    intro hmem
    rw [horb] at hmem
    obtain ⟨m, hmk, hm⟩ := hmem
    change (e' ^ m) (H.nodeMap x) = H.faceMap⁻¹ x at hm
    rw [hfk] at hm
    have hmk' : m < k := Finset.mem_range.mp hmk
    rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
    · simp at hm
      have h4 : (H.edgeMap ^ (k + 1)) x = (H.edgeMap ^ k) x := hm.symm.trans hkeq
      have h5 := hinj (k + 1) k (by omega) (by omega) h4
      omega
    · have h4 : (e' ^ m) (H.nodeMap x) = (H.edgeMap ^ m) x := by
        conv_lhs => rw [(by omega : m = m - 1 + 1)]
        rw [pow_succ, Equiv.Perm.mul_apply, hpart2, hchain (m - 1) (by omega)]
        exact Perm.pow_pred_apply (p := H.edgeMap) (k := m) (by omega) x
      rw [h4] at hm
      have h5 := hinj (k + 1) m (by omega) (by omega) hm.symm
      omega
  · -- `edge H x = {x} ∪ G.edge (n x) ∪ G.edge (f⁻¹ x)`：由 `walkup_support_edges` 代入两条恒等
    have hsup := H.walkup_support_edges hx hnd
    have hid1 : H.edge (H.nodeMap x) = H.edge x := (H.edge_eq_of_mem hnx).symm
    have hpart3 : e' (H.edgeMap⁻¹ x) = H.faceMap⁻¹ x :=
      (H.edgeMap_walkup x x).2.2.1
        ⟨(Perm_apply_ne_self_iff_symm _ _).mp hnd.2.2,
          (Perm_apply_ne_self_iff_symm _ _).mp hnd.1⟩
    have hid2 : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = (H.edgeWalkup x).edge (H.faceMap⁻¹ x) :=
      (H.edgeWalkup x).edge_eq_of_mem (hpart3 ▸ (H.edgeWalkup x).pow_edgeMap_mem_edge _ 1)
    rw [hid1, Set.union_self, hid2] at hsup
    exact hsup

/-- `hypermap.hl`:2966 `lemma_edge_merge`（merge 情形）。 -/
theorem edge_merge (H : Hypermap α) {x : α} (hx : x ∈ H.darts) (hmerge : H.IsEdgeMerge x) :
    {x} ∪ (H.edgeWalkup x).edge (H.nodeMap x) = H.edge x ∪ H.edge (H.nodeMap x) := by
  obtain ⟨hnd, hnx⟩ := hmerge
  set e' := (H.edgeWalkup x).edgeMap with he'
  -- `e⁻¹ x = (e^k) x`，`1 ≤ k < card (edge x)`
  have hinv : H.edgeMap⁻¹ x ∈ H.edge x := H.edgeMap_permutes.symm_apply_mem_orbitMap x
  obtain ⟨k, hklt, hkeq⟩ := H.edgeMap_permutes.exists_lt_ncard_pow_apply hinv
  have hEc : (orbitMap H.edgeMap x).ncard = (H.edge x).ncard := rfl
  rw [hEc] at hklt
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hkeq
    simp at hkeq
    exact (Perm_apply_ne_self_iff_symm _ _).mp hnd.1 hkeq
  have hinj : injOrbit H.edgeMap x ((H.edge x).ncard - 1) := by
    apply H.edgeMap_permutes.injOrbit_of_lt_ncard
    rw [hEc]
    omega
  rw [injOrbit_iff_pairwise] at hinj
  have hpart2 : e' (H.nodeMap x) = H.edgeMap x := (H.edgeMap_walkup x x).2.1 ⟨hnd.2.1, hnd.1⟩
  have hchain : ∀ i < k, (e' ^ i) (H.edgeMap x) = (H.edgeMap ^ i) (H.edgeMap x) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hik
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hpa : (H.edgeMap ^ i) (H.edgeMap x) = (H.edgeMap ^ (i + 1)) x :=
        Perm.pow_pred_apply (p := H.edgeMap) (k := i + 1) (by omega) x
      have h1 : (H.edgeMap ^ i) (H.edgeMap x) ≠ x := by
        rw [hpa]
        intro hcon
        have h2 := hinj (i + 1) 0 (by omega) (by omega) (by simpa using hcon)
        omega
      have h2 : (H.edgeMap ^ i) (H.edgeMap x) ≠ H.edgeMap⁻¹ x := by
        rw [hpa, hkeq]
        intro hcon
        have h3 := hinj (i + 1) k (by omega) (by omega) hcon
        omega
      have h3 : (H.edgeMap ^ i) (H.edgeMap x) ≠ H.nodeMap x := by
        rw [hpa]
        intro hcon
        exact hnx ⟨i + 1, hcon⟩
      rw [(H.edgeMap_walkup x _).2.2.2 ⟨h1, h2, h3⟩, pow_succ', Equiv.Perm.mul_apply]
  -- `(e'^k) (n x) = e⁻¹ x`，故 `G.edge (e⁻¹ x) = G.edge (n x)`
  have hcycle : (e' ^ k) (H.nodeMap x) = H.edgeMap⁻¹ x := by
    rw [(by omega : k = k - 1 + 1), pow_succ, Equiv.Perm.mul_apply, hpart2,
      hchain (k - 1) (by omega)]
    have hpa : (H.edgeMap ^ (k - 1)) (H.edgeMap x) = (H.edgeMap ^ k) x :=
      Perm.pow_pred_apply (p := H.edgeMap) (k := k) (by omega) x
    rw [hpa, ← hkeq]
  have hid : (H.edgeWalkup x).edge (H.edgeMap⁻¹ x) = (H.edgeWalkup x).edge (H.nodeMap x) :=
    ((H.edgeWalkup x).edge_eq_of_mem ⟨k, hcycle⟩).symm
  have hsup := H.walkup_support_edges hx hnd
  rw [hid, Set.union_self] at hsup
  exact hsup.symm

end Hypermap

/-- `hypermap.hl`:1689 `lemma_hypermap_eq` 的结构版：hypermap 由 dart 集合与三个映射决定。 -/
theorem Hypermap.ext' {α : Type*} [DecidableEq α] {H1 H2 : Hypermap α}
    (hd : H1.darts = H2.darts) (he : H1.edgeMap = H2.edgeMap)
    (hn : H1.nodeMap = H2.nodeMap) (hf : H1.faceMap = H2.faceMap) : H1 = H2 := by
  rcases H1 with ⟨D1, e1, n1, f1, a1, b1, c1, d1⟩
  rcases H2 with ⟨D2, e2, n2, f2, a2, b2, c2, d2⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ : D1 = D2 ∧ e1 = e2 ∧ n1 = n2 ∧ f1 = f2 := ⟨hd, he, hn, hf⟩
  rfl

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/-- `(H.edgeWalkup x).edgeMap z = w` 的正规形（`edgeMap_walkup` 证明中 `key` 的独立版本）。 -/
theorem edgeWalkup_edgeMap_eq_iff (H : Hypermap α) (x z w : α) :
    (H.edgeWalkup x).edgeMap z = w ↔
      (Equiv.swap x (H.nodeMap x) * H.nodeMap)
        ((Equiv.swap x (H.faceMap x) * H.faceMap) w) = z := by
  show ((Equiv.swap x (H.faceMap x) * H.faceMap)⁻¹ *
    (Equiv.swap x (H.nodeMap x) * H.nodeMap)⁻¹) z = w ↔ _
  rw [Equiv.Perm.mul_apply, Perm_inv_apply_inv_apply_iff]

/-- `hypermap.hl`:3511 `edge_degenerate_walkup_edge_map`。 -/
theorem edge_degenerate_walkup_edgeMap (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    (h : H.edgeMap x = x) (y : α) : (H.edgeWalkup x).edgeMap y = H.edgeMap y := by
  by_cases hyx : y = x
  · rw [hyx, (H.edgeMap_walkup x y).1, h]
  · by_cases hyn : y = H.nodeMap x
    · subst hyn
      have hfe : H.faceMap x = H.nodeMap.symm x := (H.edgeMap_fixed_iff x).mp h
      rw [H.edgeWalkup_edgeMap_eq_iff]
      have hen : H.edgeMap (H.nodeMap x) = H.faceMap⁻¹ x := by
        rw [H.inverse_hypermap_maps.2.2]; rfl
      rw [hen]
      have h3 : (Equiv.swap x (H.faceMap x) * H.faceMap) (H.faceMap⁻¹ x) = H.faceMap x :=
        (H.faceMap_walkup x x).2.1
      rw [h3, hfe]
      exact (H.nodeMap_walkup x x).2.1
    · exact (H.edgeMap_walkup x y).2.2.2 ⟨hyx, by
        have h2 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp h
        rwa [h2], hyn⟩

/-- `hypermap.hl`:3540 `node_degenerate_walkup_node_map`。 -/
theorem node_degenerate_walkup_nodeMap (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    (h : H.nodeMap x = x) (y : α) : (H.edgeWalkup x).nodeMap y = H.nodeMap y := by
  by_cases hyx : y = x
  · rw [hyx, (H.nodeMap_walkup x y).1, h]
  · have h2 : H.nodeMap.symm x = x := (Perm_apply_eq_self_iff_symm _ _).mp h
    exact (H.nodeMap_walkup x y).2.2 ⟨hyx, by rwa [h2]⟩

/-- `hypermap.hl`:3553 `node_degenerate_walkup_edge_map`。 -/
theorem node_degenerate_walkup_edgeMap (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    (h : H.nodeMap x = x) :
    (H.edgeWalkup x).edgeMap x = x ∧ (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x) = H.edgeMap x ∧
      ∀ y : α, y ≠ x → y ≠ H.edgeMap⁻¹ x → (H.edgeWalkup x).edgeMap y = H.edgeMap y := by
  refine ⟨(H.edgeMap_walkup x x).1, ?_,
    fun y h1 h2 => (H.edgeMap_walkup x y).2.2.2 ⟨h1, h2, by rwa [h]⟩⟩
  rw [H.edgeWalkup_edgeMap_eq_iff]
  have hef : H.edgeMap x = H.faceMap.symm x := (H.nodeMap_fixed_iff x).mp h
  by_cases hfx : H.faceMap x = x
  · have he : H.edgeMap x = x := by
      rw [hef]; exact (Perm_apply_eq_self_iff_symm _ _).mp hfx
    have he2 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp he
    have h1 : (Equiv.swap x (H.faceMap x) * H.faceMap) x = x := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have h2 : (Equiv.swap x (H.nodeMap x) * H.nodeMap) x = x := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [he, he2, h1, h2]
  · have h4 : (Equiv.swap x (H.faceMap x) * H.faceMap) (H.faceMap.symm x) = H.faceMap x := by
      rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left]
    rw [hef, h4]
    have h3 : (Equiv.swap x (H.nodeMap x) * H.nodeMap) (H.faceMap x) = H.nodeMap (H.faceMap x) :=
      (H.nodeMap_walkup x (H.faceMap x)).2.2 ⟨hfx, by
        rwa [(Perm_apply_eq_self_iff_symm _ _).mp h]⟩
    rw [h3]
    show H.nodeMap (H.faceMap x) = H.edgeMap⁻¹ x
    rw [H.inverse_hypermap_maps.1]; rfl

/-- `hypermap.hl`:3588 `face_degenerate_walkup_face_map`。 -/
theorem face_degenerate_walkup_faceMap (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    (h : H.faceMap x = x) (y : α) : (H.edgeWalkup x).faceMap y = H.faceMap y := by
  by_cases hyx : y = x
  · rw [hyx, (H.faceMap_walkup x y).1, h]
  · have h2 : H.faceMap.symm x = x := (Perm_apply_eq_self_iff_symm _ _).mp h
    exact (H.faceMap_walkup x y).2.2 ⟨hyx, by rwa [h2]⟩

/-- `hypermap.hl`:3602 `face_degenerate_walkup_edge_map`。 -/
theorem face_degenerate_walkup_edgeMap (H : Hypermap α) {x : α} (_hx : x ∈ H.darts)
    (h : H.faceMap x = x) :
    (H.edgeWalkup x).edgeMap x = x ∧ (H.edgeWalkup x).edgeMap (H.edgeMap⁻¹ x) = H.edgeMap x ∧
      ∀ y : α, y ≠ x → y ≠ H.edgeMap⁻¹ x → (H.edgeWalkup x).edgeMap y = H.edgeMap y := by
  have hne : H.nodeMap x = H.edgeMap.symm x := (H.faceMap_fixed_iff x).mp h
  refine ⟨(H.edgeMap_walkup x x).1, ?_,
    fun y h1 h2 => (H.edgeMap_walkup x y).2.2.2 ⟨h1, h2, by rwa [hne]⟩⟩
  rw [H.edgeWalkup_edgeMap_eq_iff]
  by_cases hex : H.edgeMap x = x
  · have he2 : H.edgeMap⁻¹ x = x := (Perm_apply_eq_self_iff_symm _ _).mp hex
    have h1 : (Equiv.swap x (H.faceMap x) * H.faceMap) x = x := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    have h2 : (Equiv.swap x (H.nodeMap x) * H.nodeMap) x = x := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    rw [hex, he2, h1, h2]
  · have h2 : H.edgeMap x ≠ H.faceMap.symm x := by
      intro hcon
      apply hex
      have h1 : H.faceMap (H.edgeMap x) = x := by
        rw [hcon]; show H.faceMap (H.faceMap.symm x) = x; exact Equiv.apply_symm_apply _ _
      have h2' : x = H.nodeMap x := (H.nfe_apply x).symm.trans (congrArg H.nodeMap h1)
      rw [hne] at h2'
      exact ((Equiv.symm_apply_eq H.edgeMap).mp h2'.symm).symm
    have hfx : (Equiv.swap x (H.faceMap x) * H.faceMap) (H.edgeMap x) = H.faceMap (H.edgeMap x) :=
      (H.faceMap_walkup x (H.edgeMap x)).2.2 ⟨hex, h2⟩
    rw [hfx]
    have hfe : H.faceMap (H.edgeMap x) = H.nodeMap.symm x :=
      ((Equiv.symm_apply_eq H.nodeMap).mpr (H.nfe_apply x).symm).symm
    have h5 : (Equiv.swap x (H.nodeMap x) * H.nodeMap) (H.nodeMap.symm x) = H.nodeMap x := by
      rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left]
    rw [hfe, h5, hne]
    show H.edgeMap.symm x = H.edgeMap⁻¹ x
    rfl

/-- 两个 hypermap 的 `edgeMap`、`faceMap` 相等则 `nodeMap` 相等（`comp_eq_one` 的消去）。 -/
theorem nodeMap_eq_of_edgeMap_faceMap_eq {α : Type*} [DecidableEq α] {H1 H2 : Hypermap α}
    (he : H1.edgeMap = H2.edgeMap) (hf : H1.faceMap = H2.faceMap) :
    H1.nodeMap = H2.nodeMap := by
  have h1 : H1.nodeMap * H1.faceMap = H1.edgeMap⁻¹ := H1.nodeMap_mul_faceMap
  have h2 : H2.nodeMap * H2.faceMap = H2.edgeMap⁻¹ := H2.nodeMap_mul_faceMap
  rw [he, hf] at h1
  exact mul_right_cancel (h1.trans h2.symm)

/-- `hypermap.hl`:3654 `edge_degenerate_walkup_first_eq`。 -/
theorem edge_degenerate_walkup_first_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.edgeMap x = x) : H.nodeWalkup x = H.edgeWalkup x := by
  have hE1 : (H.nodeWalkup x).edgeMap = H.edgeMap := by
    show Equiv.swap x (H.edgeMap x) * H.edgeMap = H.edgeMap
    rw [h, Equiv.swap_self]; exact one_mul _
  have hE2 : (H.edgeWalkup x).edgeMap = H.edgeMap :=
    Equiv.ext fun y => H.edge_degenerate_walkup_edgeMap hx h y
  have hE : (H.nodeWalkup x).edgeMap = (H.edgeWalkup x).edgeMap := hE1.trans hE2.symm
  exact Hypermap.ext' rfl hE (nodeMap_eq_of_edgeMap_faceMap_eq hE rfl) rfl

/-- `hypermap.hl`:3722 `edge_degenerate_walkup_second_eq`。 -/
theorem edge_degenerate_walkup_second_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.edgeMap x = x) : H.faceWalkup x = H.edgeWalkup x := by
  have hE1 : (H.faceWalkup x).edgeMap = H.edgeMap := by
    show Equiv.swap x (H.edgeMap x) * H.edgeMap = H.edgeMap
    rw [h, Equiv.swap_self]; exact one_mul _
  have hE2 : (H.edgeWalkup x).edgeMap = H.edgeMap :=
    Equiv.ext fun y => H.edge_degenerate_walkup_edgeMap hx h y
  have hE : (H.faceWalkup x).edgeMap = (H.edgeWalkup x).edgeMap := hE1.trans hE2.symm
  have hN : (H.faceWalkup x).nodeMap = (H.edgeWalkup x).nodeMap := rfl
  have hF : (H.faceWalkup x).faceMap = (H.edgeWalkup x).faceMap := by
    have h1 : (H.faceWalkup x).edgeMap * (H.faceWalkup x).nodeMap =
        (H.faceWalkup x).faceMap⁻¹ := (H.faceWalkup x).edgeMap_mul_nodeMap
    have h2 : (H.edgeWalkup x).edgeMap * (H.edgeWalkup x).nodeMap =
        (H.edgeWalkup x).faceMap⁻¹ := (H.edgeWalkup x).edgeMap_mul_nodeMap
    rw [hE, hN] at h1
    exact inv_injective (h1.symm.trans h2)
  exact Hypermap.ext' rfl hE hN hF

/-- `hypermap.hl`:3797 `edge_degenerate_walkup_third_eq`。 -/
theorem edge_degenerate_walkup_third_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.edgeMap x = x) : H.nodeWalkup x = H.faceWalkup x :=
  (H.edge_degenerate_walkup_first_eq hx h).trans (H.edge_degenerate_walkup_second_eq hx h).symm

/-- `hypermap.hl`:3806 `lemma_shift_cycle`。 -/
theorem shift_cycle (H : Hypermap α) : H.shift.shift.shift = H :=
  Hypermap.ext' rfl rfl rfl rfl

/-- `hypermap.hl`:3811 `lemma_eq_iff_shift_eq`。 -/
theorem eq_iff_shift_eq (H H' : Hypermap α) : H = H' ↔ H.shift = H'.shift := by
  constructor
  · intro h; subst h; rfl
  · intro h
    apply Hypermap.ext'
    · change H.shift.darts = H'.shift.darts; rw [h]
    · change H.shift.faceMap = H'.shift.faceMap; rw [h]
    · change H.shift.edgeMap = H'.shift.edgeMap; rw [h]
    · change H.shift.nodeMap = H'.shift.nodeMap; rw [h]

/-- `hypermap.hl`:3818 `lemma_degenerate_walkup_first_eq`。 -/
theorem degenerate_walkup_first_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.DartDegenerate x) : H.nodeWalkup x = H.edgeWalkup x := by
  rcases h with he | hn | hf
  · exact H.edge_degenerate_walkup_first_eq hx he
  · have h1 : (H.shift).edgeMap x = x := hn
    have h2 := (H.shift).edge_degenerate_walkup_second_eq hx h1
    have h3 : (H.edgeWalkup x).shift = (H.shift).edgeWalkup x := by
      have h4 : (H.shift).faceWalkup x = (H.edgeWalkup x).shift := by
        show ((H.shift.shift.shift).edgeWalkup x).shift = (H.edgeWalkup x).shift
        rw [H.shift_cycle]
      rw [h4] at h2
      exact h2
    show (H.shift.edgeWalkup x).shift.shift = H.edgeWalkup x
    rw [← h3]
    exact (H.edgeWalkup x).shift_cycle
  · have h1 : (H.shift.shift).edgeMap x = x := hf
    have h2 := (H.shift.shift).edge_degenerate_walkup_third_eq hx h1
    have h3 : (H.edgeWalkup x).shift.shift = (H.shift.edgeWalkup x).shift := by
      have h4 : (H.shift.shift).nodeWalkup x = (H.edgeWalkup x).shift.shift := by
        show ((H.shift.shift.shift).edgeWalkup x).shift.shift = _
        rw [H.shift_cycle]
      have h5 : (H.shift.shift).faceWalkup x = (H.shift.edgeWalkup x).shift := by
        show ((H.shift.shift.shift.shift).edgeWalkup x).shift = _
        rw [show H.shift.shift.shift.shift = H.shift from H.shift.shift_cycle]
      rw [h4, h5] at h2
      exact h2
    show (H.shift.edgeWalkup x).shift.shift = H.edgeWalkup x
    rw [← h3]
    exact (H.edgeWalkup x).shift_cycle

/-- `hypermap.hl`:3851 `lemma_degenerate_walkup_second_eq`。 -/
theorem degenerate_walkup_second_eq (H : Hypermap α) {x : α} (hx : x ∈ H.darts)
    (h : H.DartDegenerate x) : H.faceWalkup x = H.edgeWalkup x := by
  rcases h with he | hn | hf
  · exact H.edge_degenerate_walkup_second_eq hx he
  · have h1 : (H.shift).edgeMap x = x := hn
    have h2 := (H.shift).edge_degenerate_walkup_third_eq hx h1
    have h3 : (H.shift.shift.edgeWalkup x).shift.shift = (H.edgeWalkup x).shift := by
      have h4 : (H.shift).faceWalkup x = (H.edgeWalkup x).shift := by
        show ((H.shift.shift.shift).edgeWalkup x).shift = _
        rw [H.shift_cycle]
      rw [h4] at h2
      exact h2
    show (H.shift.shift.edgeWalkup x).shift = H.edgeWalkup x
    have h5 := congrArg Hypermap.shift h3
    rw [(H.shift.shift.edgeWalkup x).shift_cycle] at h5
    rw [h5]
    exact (H.edgeWalkup x).shift_cycle
  · have h1 : (H.shift.shift).edgeMap x = x := hf
    have h2 := (H.shift.shift).edge_degenerate_walkup_first_eq hx h1
    have h3 : (H.edgeWalkup x).shift.shift = (H.shift.shift).edgeWalkup x := by
      have h4 : (H.shift.shift).nodeWalkup x = (H.edgeWalkup x).shift.shift := by
        show ((H.shift.shift.shift).edgeWalkup x).shift.shift = _
        rw [H.shift_cycle]
      rw [h4] at h2
      exact h2
    show (H.shift.shift.edgeWalkup x).shift = H.edgeWalkup x
    rw [← h3]
    exact (H.edgeWalkup x).shift_cycle

end Hypermap
end Kepler.Text
