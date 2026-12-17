module

public import Kepler.Text.Hypermap.Loops

@[expose] public section

/-!
# Quotient Hypermaps and Hypermap Isomorphism

Quotient hypermap construction by normal loop families and hypermap isomorphisms
ported from Flyspeck `hypermap/hypermap.hl`:
* Atom `headOfAtom` / `tailOfAtom`, margin lemmas, and tail consistency.
* Quotient maps `fQuotient`, `nQuotient`, and `quotientHypermap`.
* Characterization of quotient faces (`atomsOfLoop`), quotient nodes
  (`supportNode`), and hypermap isomorphism (`Hypermap.Iso`).
-/

namespace Kepler.Text

namespace Hypermap

variable {α : Type*} [DecidableEq α]
variable {H : Hypermap α} {x y z : α} {β : Type*} [DecidableEq β] {γ : Type*} [DecidableEq γ]

/-! ## Atom Head and Tail (`hypermap.hl`:8385–8543) -/

/-- `hypermap.hl`:8385 `lemma_border_of_atom2` 的存在形式（单环版，pair 打包）。 -/
theorem exists_head_tail (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    ∃ p : α × α, p.1 ∈ H.atom L x ∧ p.2 ∈ H.atom L x ∧
      L.map p.1 ≠ H.nodeMap.symm p.1 ∧ p.2 ≠ H.nodeMap.symm (L.invMap p.2) := by
  obtain ⟨y, hy, z, hz, hne⟩ := hnf.2.1 L hL
  obtain ⟨h, hh, t, ht, h1, h2⟩ := H.exists_border_of_atom L x hx ⟨y, hy, z, hz, hne⟩
  exact ⟨(h, t), hh, ht, h1, h2⟩

/-- `hypermap.hl`:8414 `heads_and_tails` 的显式实现（绕过 SKOLEM/new_specification）。 -/
noncomputable def headTailOfAtom (H : Hypermap α) (NF : Set (Loop α)) (x : α) : α × α :=
  open Classical in
  if h : x ∈ dartsOfFamily NF ∧ H.IsNormalFamily NF then
    Classical.choose
      (H.exists_head_tail h.2 (Classical.choose_spec h.1).1 (Classical.choose_spec h.1).2)
  else (x, x)

/-- `hypermap.hl`:8414 `head_of_atom`。 -/
noncomputable def headOfAtom (H : Hypermap α) (NF : Set (Loop α)) (x : α) : α :=
  (H.headTailOfAtom NF x).1

/-- `hypermap.hl`:8414 `tail_of_atom`。 -/
noncomputable def tailOfAtom (H : Hypermap α) (NF : Set (Loop α)) (x : α) : α :=
  (H.headTailOfAtom NF x).2

/-- `lemma_border_of_atom2` 的支撑外合取项。 -/
theorem headTailOfAtom_of_not_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hx : x ∉ dartsOfFamily NF) :
    H.headOfAtom NF x = x ∧ H.tailOfAtom NF x = x := by
  have h : ¬ (x ∈ dartsOfFamily NF ∧ H.IsNormalFamily NF) := fun hh => hx hh.1
  unfold headOfAtom tailOfAtom headTailOfAtom
  rw [dif_neg h]
  exact ⟨rfl, rfl⟩

/-- `heads_and_tails` 的规范：支撑内的 head/tail 属于所属环的原子且满足边界条件。 -/
theorem headTailOfAtom_spec (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    ∃ L ∈ NF, x ∈ L.darts ∧
      H.headOfAtom NF x ∈ H.atom L x ∧ H.tailOfAtom NF x ∈ H.atom L x ∧
      L.map (H.headOfAtom NF x) ≠ H.nodeMap.symm (H.headOfAtom NF x) ∧
      H.tailOfAtom NF x ≠ H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by
  have h : x ∈ dartsOfFamily NF ∧ H.IsNormalFamily NF := ⟨hx, hnf⟩
  have hspec := Classical.choose_spec
    (H.exists_head_tail h.2 (Classical.choose_spec h.1).1 (Classical.choose_spec h.1).2)
  unfold headOfAtom tailOfAtom headTailOfAtom
  rw [dif_pos h]
  exact ⟨Classical.choose h.1, (Classical.choose_spec h.1).1, (Classical.choose_spec h.1).2,
    hspec⟩

/-- `hypermap.hl`:8416 `lemma_unique_head_of_atom`。 -/
theorem headOfAtom_eq (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) (hne : L.map y ≠ H.nodeMap.symm y) :
    H.headOfAtom NF x = y := by
  obtain ⟨L', hL', hx', hh, -, hmap, -⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have hLL : L' = L := hnf.eq_of_mem_of_mem hL' hL hx' hx
  subst L'
  have hatom : H.atom L x = H.atom L y := H.atom_eq_of_mem hy
  have hh' : H.headOfAtom NF x ∈ H.atom L y := hatom ▸ hh
  rcases hh' with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, Equiv.Perm.one_apply] at hk
      exact hk
    · exfalso
      have e := hagree 1 (by omega)
      rw [pow_one, pow_one] at e
      exact hne e
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, Equiv.Perm.one_apply] at hk
      exact hk.symm
    · exfalso
      have e := hagree 1 (by omega)
      rw [pow_one, pow_one] at e
      exact hmap e

/-- `hypermap.hl`:8455 `lemma_unique_tail_of_atom`。 -/
theorem tailOfAtom_eq (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) (hne : y ≠ H.nodeMap.symm (L.invMap y)) :
    H.tailOfAtom NF x = y := by
  obtain ⟨L', hL', hx', -, ht, -, htinv⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have hLL : L' = L := hnf.eq_of_mem_of_mem hL' hL hx' hx
  subst L'
  have hatom : H.atom L x = H.atom L y := H.atom_eq_of_mem hy
  have ht' : H.tailOfAtom NF x ∈ H.atom L y := hatom ▸ ht
  rcases ht' with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩
  · -- `tail = (map^k) y`：k > 0 时 tail = n.symm (invMap tail)，矛盾
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, Equiv.Perm.one_apply] at hk
      exact hk
    · exfalso
      have e1 : H.tailOfAtom NF x = (H.nodeMap.symm ^ k) y := hk.trans (hagree k le_rfl)
      have e2 : L.invMap (H.tailOfAtom NF x) = (L.map ^ (k - 1)) y := by
        have h1 : L.invMap (H.tailOfAtom NF x) = L.invMap ((L.map ^ k) y) :=
          congrArg L.invMap hk
        rw [show k = (k - 1) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply,
          (L.inverse_evaluation _).1] at h1
        exact h1
      have e3 : (L.map ^ (k - 1)) y = (H.nodeMap.symm ^ (k - 1)) y :=
        hagree (k - 1) (by omega)
      have e4 : H.tailOfAtom NF x = H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by
        calc H.tailOfAtom NF x = (H.nodeMap.symm ^ k) y := e1
        _ = H.nodeMap.symm ((H.nodeMap.symm ^ (k - 1)) y) := by
          conv_lhs => rw [show k = (k - 1) + 1 from by omega]
          rw [pow_succ', Equiv.Perm.mul_apply]
        _ = H.nodeMap.symm ((L.map ^ (k - 1)) y) := by rw [← e3]
        _ = H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by rw [← e2]
      exact htinv e4
  · -- `y = (map^k) tail`：k > 0 时 y = n.symm (invMap y)，矛盾
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, Equiv.Perm.one_apply] at hk
      exact hk.symm
    · exfalso
      have e1 : y = (H.nodeMap.symm ^ k) (H.tailOfAtom NF x) := hk.trans (hagree k le_rfl)
      have e2 : L.invMap y = (L.map ^ (k - 1)) (H.tailOfAtom NF x) := by
        have h1 : L.invMap y = L.invMap ((L.map ^ k) (H.tailOfAtom NF x)) :=
          congrArg L.invMap hk
        rw [show k = (k - 1) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply,
          (L.inverse_evaluation _).1] at h1
        exact h1
      have e3 : (L.map ^ (k - 1)) (H.tailOfAtom NF x) =
          (H.nodeMap.symm ^ (k - 1)) (H.tailOfAtom NF x) := hagree (k - 1) (by omega)
      have e4 : y = H.nodeMap.symm (L.invMap y) := by
        calc y = (H.nodeMap.symm ^ k) (H.tailOfAtom NF x) := e1
        _ = H.nodeMap.symm ((H.nodeMap.symm ^ (k - 1)) (H.tailOfAtom NF x)) := by
          conv_lhs => rw [show k = (k - 1) + 1 from by omega]
          rw [pow_succ', Equiv.Perm.mul_apply]
        _ = H.nodeMap.symm ((L.map ^ (k - 1)) (H.tailOfAtom NF x)) := by rw [← e3]
        _ = H.nodeMap.symm (L.invMap y) := by rw [← e2]
      exact hne e4

/-- `hypermap.hl`:8514 `head_of_atom_on_loop`。 -/
theorem headOfAtom_mem_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.headOfAtom NF x ∈ H.atom L x ∧
    L.map (H.headOfAtom NF x) ≠ H.nodeMap.symm (H.headOfAtom NF x) := by
  obtain ⟨L', hL', hx', hh, -, hmap, -⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have hLL : L' = L := hnf.eq_of_mem_of_mem hL' hL hx' hx
  subst L'
  exact ⟨hh, hmap⟩

/-- `hypermap.hl`:8529 `tail_of_atom_on_loop`。 -/
theorem tailOfAtom_mem_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.tailOfAtom NF x ∈ H.atom L x ∧
    H.tailOfAtom NF x ≠ H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by
  obtain ⟨L', hL', hx', -, ht, -, htinv⟩ := H.headTailOfAtom_spec hnf ⟨L, hL, hx⟩
  have hLL : L' = L := hnf.eq_of_mem_of_mem hL' hL hx' hx
  subst L'
  exact ⟨ht, htinv⟩

/-! ## Margin Lemmas (`hypermap.hl`:8544–8759) -/

/-- `hypermap.hl`:8545 `change_to_margin`。 -/
theorem atom_eq_atom_margin (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atom L x = H.atom L (H.tailOfAtom NF x) ∧
    H.atom L x = H.atom L (H.headOfAtom NF x) :=
  ⟨H.atom_eq_of_mem (H.tailOfAtom_mem_atom hnf hL hx).1,
   H.atom_eq_of_mem (H.headOfAtom_mem_atom hnf hL hx).1⟩

/-- `hypermap.hl`:8555 `change_parameters`。 -/
theorem headTailOfAtom_congr (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) :
    H.headOfAtom NF y = H.headOfAtom NF x ∧ H.tailOfAtom NF y = H.tailOfAtom NF x := by
  have hyL : y ∈ L.darts := H.mem_darts_of_mem_atom hx hy
  have hatom : H.atom L y = H.atom L x := (H.atom_eq_of_mem hy).symm
  constructor
  · apply H.headOfAtom_eq hnf hL hyL
    · rw [hatom]; exact (H.headOfAtom_mem_atom hnf hL hx).1
    · exact (H.headOfAtom_mem_atom hnf hL hx).2
  · apply H.tailOfAtom_eq hnf hL hyL
    · rw [hatom]; exact (H.tailOfAtom_mem_atom hnf hL hx).1
    · exact (H.tailOfAtom_mem_atom hnf hL hx).2

/-- `hypermap.hl`:8575 `margin_in_loop`。 -/
theorem headTailOfAtom_mem_darts (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.headOfAtom NF x ∈ L.darts ∧ H.tailOfAtom NF x ∈ L.darts :=
  ⟨H.mem_darts_of_mem_atom hx (H.headOfAtom_mem_atom hnf hL hx).1,
   H.mem_darts_of_mem_atom hx (H.tailOfAtom_mem_atom hnf hL hx).1⟩

/-- `hypermap.hl`:8585/8983 `lemma_map_loop_map`（HOL 中重复出现两次，移植一次）。 -/
theorem map_eq_nodeMap_symm_of_map_mem_atom (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hmem : L.map x ∈ H.atom L x) : L.map x = H.nodeMap.symm x := by
  have hnotsub := H.not_darts_subset_node_of_isNormalFamily hnf hL x
  rcases hmem with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exfalso
      rw [pow_zero, Equiv.Perm.one_apply] at hk
      have horb : orbitMap L.map x = {x} := orbitMap_eq_singleton hk
      have hdart : ↑L.darts = orbitMap L.map x := L.eq_orbitMap_of_mem hx
      apply hnotsub
      rw [hdart, horb]
      rintro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact mem_orbitMap_self _ _
    · have e := hagree 1 (by omega)
      rwa [pow_one, pow_one] at e
  · exfalso
    apply hnotsub
    have hmx : L.map x ∈ H.node x := H.atom_subset_node L x (Or.inr ⟨k, hk, hagree⟩)
    have hnode : H.node (L.map x) = H.node x := (H.node_eq_of_mem hmx).symm
    have hdart : ↑L.darts = orbitMap L.map (L.map x) := L.eq_orbitMap_of_mem (L.map_mem hx)
    have hstep : (L.map ^ (k + 1)) (L.map x) = L.map ((L.map ^ k) (L.map x)) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have hfix : (L.map ^ (k + 1)) (L.map x) = L.map x := hstep.trans (congrArg L.map hk).symm
    rintro y hy
    rw [hdart, orbit_cyclic L.map (Nat.succ_ne_zero k) hfix] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    have e2 : (L.map ^ i) (L.map x) = (H.nodeMap.symm ^ i) (L.map x) := hagree i hi'
    have h3 : (L.map ^ i) (L.map x) ∈ orbitMap H.nodeMap.symm (L.map x) := ⟨i, e2.symm⟩
    have h4 : (L.map ^ i) (L.map x) ∈ orbitMap H.nodeMap (L.map x) :=
      (PermutesOn.orbitMap_symm H.nodeMap_permutes (L.map x)) ▸ h3
    have h5 : (L.map ^ i) (L.map x) ∈ H.node (L.map x) := h4
    rwa [hnode] at h5

/-- `hypermap.hl`:8633 `value_loop_map_of_head_of_atom`。 -/
theorem map_headOfAtom_eq_faceMap (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    L.map (H.headOfAtom NF x) = H.faceMap (H.headOfAtom NF x) := by
  have hhead := H.headOfAtom_mem_atom hnf hL hx
  have hmemL : H.headOfAtom NF x ∈ L.darts := H.mem_darts_of_mem_atom hx hhead.1
  rcases (hnf.1 L hL).1 _ hmemL with h | h
  · exact h
  · exact absurd h hhead.2

/-- `hypermap.hl`:8644 `face_map_on_margin`。 -/
theorem faceMap_on_margin (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.faceMap (H.headOfAtom NF x) ∈ L.darts ∧
    H.faceMap.symm (H.tailOfAtom NF x) ∈ L.darts ∧
    H.faceMap (H.headOfAtom NF x) =
      H.tailOfAtom NF (H.faceMap (H.headOfAtom NF x)) ∧
    H.faceMap.symm (H.tailOfAtom NF x) =
      H.headOfAtom NF (H.faceMap.symm (H.tailOfAtom NF x)) := by
  have hhead := H.headOfAtom_mem_atom hnf hL hx
  have htail := H.tailOfAtom_mem_atom hnf hL hx
  have hheadL : H.headOfAtom NF x ∈ L.darts := H.mem_darts_of_mem_atom hx hhead.1
  have htailL : H.tailOfAtom NF x ∈ L.darts := H.mem_darts_of_mem_atom hx htail.1
  have hval : L.map (H.headOfAtom NF x) = H.faceMap (H.headOfAtom NF x) :=
    H.map_headOfAtom_eq_faceMap hnf hL hx
  have h1 : H.faceMap (H.headOfAtom NF x) ∈ L.darts := hval ▸ L.map_mem hheadL
  have hloop2 := (hnf.1 L hL).1 _ (L.invMap_mem htailL)
  rw [(L.inverse_evaluation _).2] at hloop2
  have hfs : H.faceMap.symm (H.tailOfAtom NF x) = L.invMap (H.tailOfAtom NF x) := by
    rcases hloop2 with h | h
    · exact ((H.faceMap_inverse_representation (L.invMap (H.tailOfAtom NF x))
        (H.tailOfAtom NF x)).mp h).symm
    · exact absurd h htail.2
  have h2 : H.faceMap.symm (H.tailOfAtom NF x) ∈ L.darts := hfs ▸ L.invMap_mem htailL
  refine ⟨h1, h2, ?_, ?_⟩
  · apply (H.tailOfAtom_eq hnf hL h1 (H.atom_reflect _ _) _).symm
    rw [← hval, (L.inverse_evaluation _).1]
    exact hhead.2
  · apply (H.headOfAtom_eq hnf hL h2 (H.atom_reflect _ _) _).symm
    rw [hfs, (L.inverse_evaluation _).2]
    exact htail.2

/-- `hypermap.hl`:8688 `node_map_on_margin` 的第一部分。 -/
theorem nodeMap_tail_eq_headOfAtom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    ∃ L' ∈ NF, H.nodeMap (H.tailOfAtom NF x) ∈ L'.darts ∧
      H.nodeMap (H.tailOfAtom NF x) =
        H.headOfAtom NF (H.nodeMap (H.tailOfAtom NF x)) := by
  have htail := H.tailOfAtom_mem_atom hnf hL hx
  have htailL : H.tailOfAtom NF x ∈ L.darts := H.mem_darts_of_mem_atom hx htail.1
  obtain ⟨L', hL', hm⟩ := hnf.2.2.2 L hL _ _ htailL (apply_mem_orbitMap _ _)
  refine ⟨L', hL', hm, ?_⟩
  apply (H.headOfAtom_eq hnf hL' hm (H.atom_reflect _ _) ?_).symm
  intro hcon
  apply htail.2
  have h1 : L'.map (H.nodeMap (H.tailOfAtom NF x)) ∈ L'.darts := L'.map_mem hm
  rw [hcon, Equiv.symm_apply_apply] at h1
  have h2 : L' = L := hnf.eq_of_mem_of_mem hL' hL h1 htailL
  have h3 : L.map (H.nodeMap (H.tailOfAtom NF x)) =
      H.nodeMap.symm (H.nodeMap (H.tailOfAtom NF x)) := h2 ▸ hcon
  rw [Equiv.symm_apply_apply] at h3
  have h4 : H.nodeMap (H.tailOfAtom NF x) = L.invMap (H.tailOfAtom NF x) := by
    have e := congrArg L.invMap h3
    rwa [(L.inverse_evaluation _).1] at e
  rw [← h4, Equiv.symm_apply_apply]

/-- `hypermap.hl`:8688 `node_map_on_margin` 的第二部分。 -/
theorem nodeMap_symm_head_eq_tailOfAtom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    ∃ P ∈ NF, H.nodeMap.symm (H.headOfAtom NF x) ∈ P.darts ∧
      H.nodeMap.symm (H.headOfAtom NF x) =
        H.tailOfAtom NF (H.nodeMap.symm (H.headOfAtom NF x)) := by
  have hhead := H.headOfAtom_mem_atom hnf hL hx
  have hheadL : H.headOfAtom NF x ∈ L.darts := H.mem_darts_of_mem_atom hx hhead.1
  obtain ⟨P, hP, hm⟩ := hnf.2.2.2 L hL _ _ hheadL
    (H.nodeMap_permutes.symm_apply_mem_orbitMap _)
  refine ⟨P, hP, hm, ?_⟩
  apply (H.tailOfAtom_eq hnf hP hm (H.atom_reflect _ _) ?_).symm
  intro hcon
  apply hhead.2
  have h1 : H.headOfAtom NF x = P.invMap (H.nodeMap.symm (H.headOfAtom NF x)) :=
    H.nodeMap.symm.injective hcon
  have h2 : H.headOfAtom NF x ∈ P.darts := h1 ▸ P.invMap_mem hm
  have h3 : L = P := hnf.eq_of_mem_of_mem hL hP hheadL h2
  have e : P.map (H.headOfAtom NF x) = H.nodeMap.symm (H.headOfAtom NF x) := by
    conv_lhs => rw [h1]
    rw [(P.inverse_evaluation _).2]
  rw [h3]
  exact e

/-- `hypermap.hl`:8758 `node_map_free_loop`。 -/
theorem nodeMap_free_loop (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.nodeMap (H.tailOfAtom NF x) = H.headOfAtom NF (H.nodeMap (H.tailOfAtom NF x)) ∧
    H.nodeMap.symm (H.headOfAtom NF x) =
      H.tailOfAtom NF (H.nodeMap.symm (H.headOfAtom NF x)) := by
  obtain ⟨-, -, -, h1⟩ := H.nodeMap_tail_eq_headOfAtom hnf hL hx
  obtain ⟨-, -, -, h2⟩ := H.nodeMap_symm_head_eq_tailOfAtom hnf hL hx
  exact ⟨h1, h2⟩

/-! ## Consistency Starting from Atom Tails (`hypermap.hl`:8761–8981) -/

/-- `hypermap.hl`:8761 `from_tail_of_atom`。 -/
theorem from_tail_of_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) (i : ℕ)
    (hi : i ≤ L.index (H.tailOfAtom NF x) y) :
    (L.map ^ i) (H.tailOfAtom NF x) = (H.nodeMap.symm ^ i) (H.tailOfAtom NF x) := by
  have htailL := (H.headTailOfAtom_mem_darts hnf hL hx).2
  have hyL : y ∈ L.darts := H.mem_darts_of_mem_atom hx hy
  have hatom : H.atom L x = H.atom L (H.tailOfAtom NF x) :=
    (H.atom_eq_atom_margin hnf hL hx).1
  have hy' : y ∈ H.atom L (H.tailOfAtom NF x) := hatom ▸ hy
  rcases hy' with ⟨k, hk, hagree⟩ | ⟨k, hk, hagree⟩
  · -- `going tail y`：一致性由 going 直接给出
    have hidx := L.index_spec htailL hyL
    by_cases hkn : k ≤ L.preCard
    · have hik : L.index (H.tailOfAtom NF x) y = k :=
        L.index_eq_of_pow_apply htailL hkn hk
      exact hagree i (hik ▸ hi)
    · have hik : i ≤ k := by
        have h1 := hidx.1
        omega
      exact hagree i hik
  · -- `going y tail`：k = 0 则 index = 0；k > 0 与 tail 的边界条件矛盾
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, Equiv.Perm.one_apply] at hk
      have hidx0 : L.index (H.tailOfAtom NF x) y = 0 :=
        L.index_eq_of_pow_apply htailL (Nat.zero_le _)
          (by rw [pow_zero, Equiv.Perm.one_apply]; exact hk.symm)
      rw [hidx0, Nat.le_zero] at hi
      rw [hi, pow_zero, pow_zero]
    · exfalso
      obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
      have e1 : H.tailOfAtom NF x = (H.nodeMap.symm ^ (d + 1)) y :=
        hk.trans (hagree (d + 1) le_rfl)
      have e2 : L.invMap (H.tailOfAtom NF x) = (H.nodeMap.symm ^ d) y := by
        have h1 : L.invMap (H.tailOfAtom NF x) = L.invMap ((L.map ^ (d + 1)) y) :=
          congrArg L.invMap hk
        rw [pow_succ', Equiv.Perm.mul_apply, (L.inverse_evaluation _).1] at h1
        rw [hagree d (by omega)] at h1
        exact h1
      have e3 : H.tailOfAtom NF x = H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by
        calc H.tailOfAtom NF x = (H.nodeMap.symm ^ (d + 1)) y := e1
        _ = H.nodeMap.symm ((H.nodeMap.symm ^ d) y) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        _ = H.nodeMap.symm (L.invMap (H.tailOfAtom NF x)) := by rw [← e2]
      exact (H.tailOfAtom_mem_atom hnf hL hx).2 e3

/-- `hypermap.hl`:8806 `add_steps`：环下标的可加性。 -/
theorem index_add_index (L : Loop α) (hx : x ∈ L.darts) (hy : y ∈ L.darts)
    (hz : z ∈ L.darts) (hle : L.index x y ≤ L.index x z) :
    L.index x y + L.index y z = L.index x z := by
  obtain ⟨h1, h2⟩ := L.index_spec hx hy
  obtain ⟨h3, h4⟩ := L.index_spec hx hz
  obtain ⟨h5, h6⟩ := L.index_spec hy hz
  have h7 : z = (L.map ^ (L.index y z + L.index x y)) x := by
    calc z = (L.map ^ L.index y z) y := h6
    _ = (L.map ^ L.index y z) ((L.map ^ L.index x y) x) := congrArg _ h2
    _ = (L.map ^ (L.index y z + L.index x y)) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add]
  obtain ⟨q, hq⟩ := L.congruence hx h3 (h4.symm.trans h7)
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · omega
  · exfalso
    have hc : L.card = L.preCard + 1 := L.card_pos.2.2
    have hqcard : L.card ≤ q * L.card :=
      calc L.card = 1 * L.card := (one_mul _).symm
      _ ≤ q * L.card := Nat.mul_le_mul_right _ hq0
    omega

/-- `hypermap.hl`:8840 `add_steps_in_atom`。 -/
theorem index_add_index_in_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α} {y : α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hy : y ∈ H.atom L x) :
    L.index (H.tailOfAtom NF x) y + L.index y (H.headOfAtom NF x) =
      L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) := by
  have htailL := (H.headTailOfAtom_mem_darts hnf hL hx).2
  have hheadL := (H.headTailOfAtom_mem_darts hnf hL hx).1
  have hyL : y ∈ L.darts := H.mem_darts_of_mem_atom hx hy
  apply index_add_index L htailL hyL hheadL
  by_contra hcon
  have h1 : L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) + 1 ≤
      L.index (H.tailOfAtom NF x) y := by omega
  have h2 := H.from_tail_of_atom hnf hL hx hy _ h1
  have h3 := H.from_tail_of_atom hnf hL hx hy _
    (by omega : L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) ≤
      L.index (H.tailOfAtom NF x) y)
  have hspec := L.index_spec htailL hheadL
  have hhead2 := (H.headOfAtom_mem_atom hnf hL hx).2
  apply hhead2
  calc L.map (H.headOfAtom NF x)
      = (L.map ^ (L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) + 1))
        (H.tailOfAtom NF x) := by
        conv_lhs => rw [hspec.2]
        rw [pow_succ', Equiv.Perm.mul_apply]
    _ = (H.nodeMap.symm ^ (L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) + 1))
        (H.tailOfAtom NF x) := h2
    _ = H.nodeMap.symm ((H.nodeMap.symm ^
          L.index (H.tailOfAtom NF x) (H.headOfAtom NF x)) (H.tailOfAtom NF x)) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
    _ = H.nodeMap.symm ((L.map ^ L.index (H.tailOfAtom NF x) (H.headOfAtom NF x))
        (H.tailOfAtom NF x)) := by rw [← h3]
    _ = H.nodeMap.symm (H.headOfAtom NF x) := by rw [← hspec.2]

/-- `hypermap.hl`:8867 `lemma_in_atom`（HOL 的 `is_loop` 假设在证明中未用，省去）。 -/
theorem pow_map_mem_atom_of_agree (H : Hypermap α) (L : Loop α) (x : α) (m : ℕ)
    (hagree : ∀ i ≤ m, (L.map ^ i) x = (H.nodeMap.symm ^ i) x) :
    (L.map ^ m) x ∈ H.atom L x := by
  by_cases hx : x ∈ L.darts
  · exact Or.inl ⟨m, rfl, hagree⟩
  · rw [(L.pow_fix_of_not_mem hx m).2]
    exact H.atom_reflect L x

/-- `hypermap.hl`:8881 `atomic_particles`：原子是从 tail 到 head 的一段。 -/
theorem atomic_particles (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atom L x = {y | ∃ i ≤ L.index (H.tailOfAtom NF x) (H.headOfAtom NF x),
        y = (L.map ^ i) (H.tailOfAtom NF x)} ∧
    (∀ i ≤ L.index (H.tailOfAtom NF x) (H.headOfAtom NF x),
      (L.map ^ i) (H.tailOfAtom NF x) = (H.nodeMap.symm ^ i) (H.tailOfAtom NF x)) ∧
    H.atom L x = {y | ∃ i ≤ L.index (H.tailOfAtom NF x) (H.headOfAtom NF x),
        y = (H.nodeMap.symm ^ i) (H.tailOfAtom NF x)} := by
  have htailL := (H.headTailOfAtom_mem_darts hnf hL hx).2
  have hheadL := (H.headTailOfAtom_mem_darts hnf hL hx).1
  have hhead2 := (H.headOfAtom_mem_atom hnf hL hx).2
  set u := H.tailOfAtom NF x with hu
  set v := H.headOfAtom NF x with hv
  obtain ⟨hidx_le, hidx_eq⟩ := L.index_spec htailL hheadL
  -- 第一步：存在首个违反"边界为 node 步"的幂
  have step1 : ∃ n : ℕ, (∀ j ≤ n, (L.map ^ j) u = (H.nodeMap.symm ^ j) u) ∧
      L.map ((L.map ^ n) u) ≠ H.nodeMap.symm ((L.map ^ n) u) := by
    by_contra hcon
    have hcon : ∀ n : ℕ, (∀ j ≤ n, (L.map ^ j) u = (H.nodeMap.symm ^ j) u) →
        L.map ((L.map ^ n) u) = H.nodeMap.symm ((L.map ^ n) u) := by
      intro n hn
      by_contra hne
      exact hcon ⟨n, hn, hne⟩
    have hagree : ∀ n j : ℕ, j ≤ n → (L.map ^ j) u = (H.nodeMap.symm ^ j) u := by
      intro n
      induction n with
      | zero => intro j hj; rw [Nat.le_zero.mp hj, pow_zero, pow_zero]
      | succ k ih =>
        intro j hj
        rcases (by omega : j ≤ k ∨ j = k + 1) with hjk | rfl
        · exact ih j hjk
        · have hstep : L.map ((L.map ^ k) u) = H.nodeMap.symm ((L.map ^ k) u) :=
            hcon k ih
          have e : (L.map ^ (k + 1)) u = L.map ((L.map ^ k) u) := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [e, hstep, ih k le_rfl, pow_succ', Equiv.Perm.mul_apply]
    have horb : orbitMap L.map u = orbitMap H.nodeMap.symm u :=
      orbitMap_eq_of_pow_apply_eq L.map H.nodeMap.symm u (fun n => hagree n n le_rfl)
    have hdart : ↑L.darts = orbitMap L.map u := L.eq_orbitMap_of_mem htailL
    have hsub : (↑L.darts : Set α) ⊆ H.node u := by
      rw [hdart, horb, PermutesOn.orbitMap_symm H.nodeMap_permutes]
      exact fun y hy => hy
    exact H.not_darts_subset_node_of_isNormalFamily hnf hL u hsub
  obtain ⟨n, hn_agree, hn_viol⟩ := step1
  -- 第二步：n ≤ index u v（否则 head 的边界条件被破坏）
  have hn_le : n ≤ L.index u v := by
    by_contra hcon2
    have h1 : L.index u v + 1 ≤ n := by omega
    apply hhead2
    calc L.map v = (L.map ^ (L.index u v + 1)) u := by
          conv_lhs => rw [hidx_eq]
          rw [pow_succ', Equiv.Perm.mul_apply]
      _ = (H.nodeMap.symm ^ (L.index u v + 1)) u := hn_agree _ h1
      _ = H.nodeMap.symm ((H.nodeMap.symm ^ L.index u v) u) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
      _ = H.nodeMap.symm ((L.map ^ L.index u v) u) := by
          rw [← hn_agree (L.index u v) (by omega)]
      _ = H.nodeMap.symm v := by rw [← hidx_eq]
  -- 第三步：第 n 个幂就是 head
  have hw_atom : (L.map ^ n) u ∈ H.atom L u :=
    H.pow_map_mem_atom_of_agree L u n hn_agree
  have hw_head : (L.map ^ n) u = v := by
    have e1 : H.headOfAtom NF ((L.map ^ n) u) = (L.map ^ n) u :=
      H.headOfAtom_eq hnf hL (L.pow_map_mem htailL n) (H.atom_reflect _ _) hn_viol
    have e2 : H.headOfAtom NF ((L.map ^ n) u) = H.headOfAtom NF u :=
      (H.headTailOfAtom_congr hnf hL htailL hw_atom).1
    have e3 : H.headOfAtom NF u = H.headOfAtom NF x :=
      (H.headTailOfAtom_congr hnf hL hx (H.tailOfAtom_mem_atom hnf hL hx).1).1
    rw [← e1, e2, e3]
  have hidx_n : L.index u v = n :=
    L.index_eq_of_pow_apply htailL (hn_le.trans hidx_le) hw_head.symm
  -- 三个结论
  have hagree2 : ∀ i ≤ L.index u v, (L.map ^ i) u = (H.nodeMap.symm ^ i) u := by
    intro i hi
    rw [hidx_n] at hi
    exact hn_agree i hi
  have hatom1 : H.atom L x = {y | ∃ i ≤ L.index u v, y = (L.map ^ i) u} := by
    ext y
    constructor
    · intro hy
      have hyL : y ∈ L.darts := H.mem_darts_of_mem_atom hx hy
      have hadd := H.index_add_index_in_atom hnf hL hx hy
      rw [← hu, ← hv] at hadd
      refine ⟨L.index u y, ?_, (L.index_spec htailL hyL).2⟩
      omega
    · rintro ⟨i, hi, rfl⟩
      have h1 : (L.map ^ i) u ∈ H.atom L u :=
        H.pow_map_mem_atom_of_agree L u i (fun j hj => hagree2 j (hj.trans hi))
      exact (((H.atom_eq_atom_margin hnf hL hx).1).symm) ▸ h1
  have hatom2 : H.atom L x = {y | ∃ i ≤ L.index u v, y = (H.nodeMap.symm ^ i) u} := by
    rw [hatom1]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, hagree2 i hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, (hagree2 i hi).symm⟩
  exact ⟨hatom1, hagree2, hatom2⟩

/-- `hypermap.hl`:8967 `atom_one_point`。 -/
theorem atom_one_point (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts)
    (hht : H.headOfAtom NF x = H.tailOfAtom NF x) :
    H.atom L x = {x} := by
  have htailL := (H.headTailOfAtom_mem_darts hnf hL hx).2
  have hidx : L.index (H.tailOfAtom NF x) (H.headOfAtom NF x) = 0 :=
    L.index_eq_of_pow_apply htailL (Nat.zero_le _)
      (by rw [pow_zero, Equiv.Perm.one_apply]; exact hht)
  have h1 := (H.atomic_particles hnf hL hx).1
  rw [hidx] at h1
  have h2 : H.atom L x = {H.tailOfAtom NF x} := by
    rw [h1]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [Nat.le_zero.mp hi, pow_zero, Equiv.Perm.one_apply]
      exact Set.mem_singleton _
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨0, Nat.zero_le _, by rw [pow_zero, Equiv.Perm.one_apply]; exact hy⟩
  rw [h2]
  have hxm : x ∈ ({H.tailOfAtom NF x} : Set α) := h2 ▸ H.atom_reflect L x
  rw [Set.mem_singleton_iff] at hxm
  rw [← hxm]

/-! ## Quotient Maps `fQuotient` and `nQuotient` (`hypermap.hl`:9031–9326) -/

/-- `hypermap.hl`:9080 `f_quotient` 的显式实现（绕过 SKOLEM；
`lemma_f_quotient`（9031）即其规范，见 `fQuotient_atom`）。
经 `atomChoice` 定义：off-原子恒等，原子上取 `faceMap` 的 head 所在原子。 -/
noncomputable def fQuotient (H : Hypermap α) (NF : Set (Loop α)) (s : Set α) : Set α :=
  open Classical in
  if h : s ∈ H.atomsOfFamily NF then
    H.atomChoice NF (H.faceMap (H.headOfAtom NF (Classical.choose (Classical.choose_spec h).2)))
  else s

/-- `hypermap.hl`:9082 `n_quotient` 的显式实现（`lemma_n_quotient`（9053）同理略去）。 -/
noncomputable def nQuotient (H : Hypermap α) (NF : Set (Loop α)) (s : Set α) : Set α :=
  open Classical in
  if h : s ∈ H.atomsOfFamily NF then
    H.atomChoice NF (H.nodeMap (H.tailOfAtom NF (Classical.choose (Classical.choose_spec h).2)))
  else s

/-- `hypermap.hl`:9084 `unique_f_quotient`。 -/
theorem fQuotient_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.fQuotient NF (H.atom L x) = H.atom L (H.faceMap (H.headOfAtom NF x)) := by
  have hmem : H.atom L x ∈ H.atomsOfFamily NF := H.atom_mem_atomsOfFamily hL hx
  have hspec := Classical.choose_spec (Classical.choose_spec hmem).2
  obtain ⟨hx0, h0⟩ := hspec
  unfold fQuotient
  rw [dif_pos hmem]
  generalize hx0d : Classical.choose (Classical.choose_spec hmem).2 = x0
  rw [hx0d] at h0
  have hx0' : x0 ∈ H.atom L x := h0.symm ▸ H.atom_reflect _ x0
  rw [(H.headTailOfAtom_congr hnf hL hx hx0').1]
  exact H.atomChoice_eq_atom hnf hL (H.faceMap_on_margin hnf hL hx).1

/-- `hypermap.hl`:9104 `unique_n_quotient`。 -/
theorem nQuotient_atom (H : Hypermap α) {NF : Set (Loop α)} {L L' : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hL' : L' ∈ NF) (hx : x ∈ L.darts)
    (hm : H.nodeMap (H.tailOfAtom NF x) ∈ L'.darts) :
    H.nQuotient NF (H.atom L x) = H.atom L' (H.nodeMap (H.tailOfAtom NF x)) := by
  have hmem : H.atom L x ∈ H.atomsOfFamily NF := H.atom_mem_atomsOfFamily hL hx
  have hspec := Classical.choose_spec (Classical.choose_spec hmem).2
  obtain ⟨hx0, h0⟩ := hspec
  unfold nQuotient
  rw [dif_pos hmem]
  generalize hx0d : Classical.choose (Classical.choose_spec hmem).2 = x0
  rw [hx0d] at h0
  have hx0' : x0 ∈ H.atom L x := h0.symm ▸ H.atom_reflect _ x0
  rw [(H.headTailOfAtom_congr hnf hL hx hx0').2]
  exact H.atomChoice_eq_atom hnf hL' hm

/-- `hypermap.hl`:9129 `f_quotient_permute`。 -/
theorem fQuotient_permutes (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    (∀ s : Set α, s ∉ H.atomsOfFamily NF → H.fQuotient NF s = s) ∧
    ∀ t : Set α, ∃! s : Set α, H.fQuotient NF s = t := by
  refine ⟨fun s hs => by unfold fQuotient; rw [dif_neg hs], ?_⟩
  intro t
  by_cases ht : t ∈ H.atomsOfFamily NF
  · obtain ⟨L, hL, x, hx, rfl⟩ := ht
    obtain ⟨hf1, hf2, hf3, hf4⟩ := H.faceMap_on_margin hnf hL hx
    refine ⟨H.atom L (H.faceMap.symm (H.tailOfAtom NF x)), ?_, ?_⟩
    · show H.fQuotient NF (H.atom L (H.faceMap.symm (H.tailOfAtom NF x))) = H.atom L x
      rw [H.fQuotient_atom hnf hL hf2, hf4.symm, Equiv.apply_symm_apply]
      exact ((H.atom_eq_atom_margin hnf hL hx).1).symm
    · intro s' hs'
      by_cases hs'atom : s' ∈ H.atomsOfFamily NF
      · obtain ⟨L', hL', y, hy, rfl⟩ := hs'atom
        rw [H.fQuotient_atom hnf hL' hy] at hs'
        have hxL' : x ∈ L'.darts := by
          have hxa : x ∈ H.atom L' (H.faceMap (H.headOfAtom NF y)) :=
            hs'.symm ▸ H.atom_reflect _ _
          exact H.mem_darts_of_mem_atom (H.faceMap_on_margin hnf hL' hy).1 hxa
        have hLL : L' = L := hnf.eq_of_mem_of_mem hL' hL hxL' hx
        subst L'
        have hmem2 : H.faceMap (H.headOfAtom NF y) ∈ H.atom L x := by
          rw [← hs']; exact H.atom_reflect _ _
        have hty : H.tailOfAtom NF (H.faceMap (H.headOfAtom NF y)) = H.tailOfAtom NF x :=
          (H.headTailOfAtom_congr hnf hL hx hmem2).2
        have hfh : H.faceMap (H.headOfAtom NF y) = H.tailOfAtom NF x :=
          (H.faceMap_on_margin hnf hL hy).2.2.1.trans hty
        have hhy : H.headOfAtom NF y = H.faceMap.symm (H.tailOfAtom NF x) :=
          (Equiv.symm_apply_apply _ _).symm.trans (congrArg H.faceMap.symm hfh)
        rw [(H.atom_eq_atom_margin hnf hL hy).2, hhy]
      · have e : s' = H.atom L x := by
          unfold fQuotient at hs'
          rw [dif_neg hs'atom] at hs'
          exact hs'
        exact absurd (e.symm ▸ H.atom_mem_atomsOfFamily hL hx) hs'atom
  · refine ⟨t, ?_, ?_⟩
    · show H.fQuotient NF t = t
      unfold fQuotient
      rw [dif_neg ht]
    · intro s' hs'
      by_cases hs'atom : s' ∈ H.atomsOfFamily NF
      · obtain ⟨L, hL, x, hx, rfl⟩ := hs'atom
        rw [H.fQuotient_atom hnf hL hx] at hs'
        have hmem : H.atom L (H.faceMap (H.headOfAtom NF x)) ∈ H.atomsOfFamily NF :=
          H.atom_mem_atomsOfFamily hL (H.faceMap_on_margin hnf hL hx).1
        exact absurd (hs' ▸ hmem) ht
      · unfold fQuotient at hs'
        rw [dif_neg hs'atom] at hs'
        exact hs'

/-- `hypermap.hl`:9206 `n_quotient_permute`。 -/
theorem nQuotient_permutes (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    (∀ s : Set α, s ∉ H.atomsOfFamily NF → H.nQuotient NF s = s) ∧
    ∀ t : Set α, ∃! s : Set α, H.nQuotient NF s = t := by
  refine ⟨fun s hs => by unfold nQuotient; rw [dif_neg hs], ?_⟩
  intro t
  by_cases ht : t ∈ H.atomsOfFamily NF
  · obtain ⟨L, hL, x, hx, rfl⟩ := ht
    obtain ⟨P0, hP0, hm0, hteq0⟩ := H.nodeMap_symm_head_eq_tailOfAtom hnf hL hx
    have hheadL := (H.headTailOfAtom_mem_darts hnf hL hx).1
    refine ⟨H.atom P0 (H.nodeMap.symm (H.headOfAtom NF x)), ?_, ?_⟩
    · show H.nQuotient NF (H.atom P0 (H.nodeMap.symm (H.headOfAtom NF x))) = H.atom L x
      have e1 : H.nodeMap (H.tailOfAtom NF (H.nodeMap.symm (H.headOfAtom NF x))) =
          H.headOfAtom NF x :=
        (congrArg H.nodeMap hteq0.symm).trans (Equiv.apply_symm_apply _ _)
      have hm0L : H.nodeMap (H.tailOfAtom NF (H.nodeMap.symm (H.headOfAtom NF x))) ∈
          L.darts := e1.symm ▸ hheadL
      rw [H.nQuotient_atom hnf hP0 hL hm0 hm0L, e1]
      exact ((H.atom_eq_atom_margin hnf hL hx).2).symm
    · intro s' hs'
      by_cases hs'atom : s' ∈ H.atomsOfFamily NF
      · obtain ⟨P, hP, z, hz, rfl⟩ := hs'atom
        obtain ⟨Q, hQ, hmQ, hQeq⟩ := H.nodeMap_tail_eq_headOfAtom hnf hP hz
        rw [H.nQuotient_atom hnf hP hQ hz hmQ] at hs'
        have hxQ : x ∈ Q.darts := by
          have hxa : x ∈ H.atom Q (H.nodeMap (H.tailOfAtom NF z)) :=
            hs'.symm ▸ H.atom_reflect _ _
          exact H.mem_darts_of_mem_atom hmQ hxa
        have hQL : Q = L := hnf.eq_of_mem_of_mem hQ hL hxQ hx
        subst Q
        have hnat : H.nodeMap (H.tailOfAtom NF z) ∈ H.atom L x := by
          rw [← hs']; exact H.atom_reflect _ _
        have h1 : H.headOfAtom NF (H.nodeMap (H.tailOfAtom NF z)) = H.headOfAtom NF x :=
          (H.headTailOfAtom_congr hnf hL hx hnat).1
        have h2 : H.nodeMap (H.tailOfAtom NF z) = H.headOfAtom NF x := hQeq.trans h1
        have h3 : H.tailOfAtom NF z = H.nodeMap.symm (H.headOfAtom NF x) := by
          have e := congrArg H.nodeMap.symm h2
          rwa [Equiv.symm_apply_apply] at e
        have htz : H.tailOfAtom NF z ∈ H.atom P z :=
          ((H.atom_eq_atom_margin hnf hP hz).1).symm ▸ H.atom_reflect _ _
        have htzP : H.tailOfAtom NF z ∈ P.darts := H.mem_darts_of_mem_atom hz htz
        have hPP0 : P = P0 := hnf.eq_of_mem_of_mem hP hP0 (h3 ▸ htzP) hm0
        calc H.atom P z = H.atom P (H.tailOfAtom NF z) :=
              (H.atom_eq_atom_margin hnf hP hz).1
        _ = H.atom P (H.nodeMap.symm (H.headOfAtom NF x)) := by rw [h3]
        _ = H.atom P0 (H.nodeMap.symm (H.headOfAtom NF x)) := by rw [hPP0]
      · have e : s' = H.atom L x := by
          unfold nQuotient at hs'
          rw [dif_neg hs'atom] at hs'
          exact hs'
        exact absurd (e.symm ▸ H.atom_mem_atomsOfFamily hL hx) hs'atom
  · refine ⟨t, ?_, ?_⟩
    · show H.nQuotient NF t = t
      unfold nQuotient
      rw [dif_neg ht]
    · intro s' hs'
      by_cases hs'atom : s' ∈ H.atomsOfFamily NF
      · obtain ⟨L, hL, x, hx, rfl⟩ := hs'atom
        obtain ⟨L', hL', hmL', -⟩ := H.nodeMap_tail_eq_headOfAtom hnf hL hx
        have hmem : H.atom L' (H.nodeMap (H.tailOfAtom NF x)) ∈ H.atomsOfFamily NF :=
          H.atom_mem_atomsOfFamily hL' hmL'
        rw [H.nQuotient_atom hnf hL hL' hx hmL'] at hs'
        exact absurd (hs' ▸ hmem) ht
      · unfold nQuotient at hs'
        rw [dif_neg hs'atom] at hs'
        exact hs'

/-! ## Quotient Hypermap Construction (`hypermap.hl`:9330–9456) -/

/-- 商映射的置换版本（`f_quotient_permute`/`n_quotient_permute` 的双射部分）。 -/
noncomputable def fQuotientPerm (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : Equiv.Perm (Set α) :=
  Equiv.permOfUniquePreimage (H.fQuotient NF) (H.fQuotient_permutes hnf).2

/-- 商映射的置换版本（node 侧）。 -/
noncomputable def nQuotientPerm (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : Equiv.Perm (Set α) :=
  Equiv.permOfUniquePreimage (H.nQuotient NF) (H.nQuotient_permutes hnf).2

theorem fQuotientPerm_apply (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (s : Set α) :
    (H.fQuotientPerm hnf) s = H.fQuotient NF s := rfl

theorem nQuotientPerm_apply (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (s : Set α) :
    (H.nQuotientPerm hnf) s = H.nQuotient NF s := rfl

/-- `hypermap.hl`:9332 `e_quotient_permute`（的逆映射版；`e_quotient`（9330）
即 `faceMap⁻¹ * nodeMap⁻¹`，见 `quotientHypermap` 的 `edgeMap` 字段）。 -/
theorem quotientPerm_inv_apply (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) {s : Set α} (hs : s ∉ H.atomsOfFamily NF) :
    (H.fQuotientPerm hnf)⁻¹ s = s ∧ (H.nQuotientPerm hnf)⁻¹ s = s := by
  constructor
  · have h1 : (H.fQuotientPerm hnf) s = s := by
      rw [H.fQuotientPerm_apply hnf]
      exact (H.fQuotient_permutes hnf).1 s hs
    show (H.fQuotientPerm hnf).symm s = s
    conv_lhs => rw [← h1]
    exact Equiv.symm_apply_apply _ _
  · have h1 : (H.nQuotientPerm hnf) s = s := by
      rw [H.nQuotientPerm_apply hnf]
      exact (H.nQuotient_permutes hnf).1 s hs
    show (H.nQuotientPerm hnf).symm s = s
    conv_lhs => rw [← h1]
    exact Equiv.symm_apply_apply _ _

/-- `hypermap.hl`:9342 `quotient`：商 hypermap。
dart 为原子族（`Set.Finite.toFinset`）；三个映射为商映射的置换版本。 -/
noncomputable def quotientHypermap (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) : Hypermap (Set α) :=
  letI := Classical.decEq (Set α)
  { darts := (H.atomsOfFamily_finite hnf).toFinset
    edgeMap := (H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹
    nodeMap := H.nQuotientPerm hnf
    faceMap := H.fQuotientPerm hnf
    edgeMap_permutes := fun s hs => by
      have h : s ∉ H.atomsOfFamily NF :=
        fun hh => hs ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr hh)
      rw [Equiv.Perm.mul_apply, (H.quotientPerm_inv_apply hnf h).2,
        (H.quotientPerm_inv_apply hnf h).1]
    nodeMap_permutes := fun s hs => by
      have h : s ∉ H.atomsOfFamily NF :=
        fun hh => hs ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr hh)
      rw [H.nQuotientPerm_apply hnf]
      exact (H.nQuotient_permutes hnf).1 s h
    faceMap_permutes := fun s hs => by
      have h : s ∉ H.atomsOfFamily NF :=
        fun hh => hs ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr hh)
      rw [H.fQuotientPerm_apply hnf]
      exact (H.fQuotient_permutes hnf).1 s h
    comp_eq_one := by
      have e : (H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹ =
          (H.nQuotientPerm hnf * H.fQuotientPerm hnf)⁻¹ := (mul_inv_rev _ _).symm
      rw [e, mul_assoc, inv_mul_cancel] }

/-- `hypermap.hl`:9344 `lemma_quotient`。 -/
theorem quotientHypermap_spec (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    ↑(H.quotientHypermap hnf).darts = H.atomsOfFamily NF ∧
    (H.quotientHypermap hnf).edgeMap = (H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹ ∧
    (H.quotientHypermap hnf).nodeMap = H.nQuotientPerm hnf ∧
    (H.quotientHypermap hnf).faceMap = H.fQuotientPerm hnf :=
  ⟨Set.Finite.coe_toFinset _, rfl, rfl, rfl⟩

/-- `hypermap.hl`:9363 `atom_choice_reflect`。 -/
theorem atomChoice_self_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) : x ∈ H.atomChoice NF x := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    rw [H.atomChoice_eq_atom hnf hL hxL]
    exact H.atom_reflect L x
  · rw [H.atomChoice_of_not_mem hx]
    exact Set.mem_singleton x

/-- `hypermap.hl`:9375 `lemma_atom_choice_in_quotient`。 -/
theorem atomChoice_mem_atomsOfFamily_iff (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) :
    H.atomChoice NF x ∈ H.atomsOfFamily NF ↔ x ∈ dartsOfFamily NF := by
  constructor
  · rintro ⟨L, hL, y, hy, heq⟩
    have hx : x ∈ H.atom L y := heq ▸ H.atomChoice_self_mem hnf x
    exact ⟨L, hL, H.mem_darts_of_mem_atom hy hx⟩
  · rintro ⟨L, hL, hx⟩
    rw [H.atomChoice_eq_atom hnf hL hx]
    exact H.atom_mem_atomsOfFamily hL hx

/-- `hypermap.hl`:9394 `atom_via_atom_choice`。 -/
theorem atom_iff_eq_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (a : Set α) :
    a ∈ H.atomsOfFamily NF ↔ ∃ x ∈ dartsOfFamily NF, a = H.atomChoice NF x := by
  constructor
  · rintro ⟨L, hL, x, hx, rfl⟩
    exact ⟨x, ⟨L, hL, hx⟩, (H.atomChoice_eq_atom hnf hL hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact (H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx

/-- `hypermap.hl`:9408 `atom_choice_identity`。 -/
theorem atomChoice_eq_of_mem (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) {x y : α} (hy : y ∈ H.atomChoice NF x) :
    H.atomChoice NF y = H.atomChoice NF x := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    rw [H.atomChoice_eq_atom hnf hL hxL] at hy
    have hyL : y ∈ L.darts := H.mem_darts_of_mem_atom hxL hy
    rw [H.atomChoice_eq_atom hnf hL hyL, H.atomChoice_eq_atom hnf hL hxL]
    exact (H.atom_eq_of_mem hy).symm
  · rw [H.atomChoice_of_not_mem hx] at hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy]

/-- `hypermap.hl`:9430 `atom_choice_at_margin`。 -/
theorem atomChoice_at_margin (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) :
    H.atomChoice NF x = H.atomChoice NF (H.tailOfAtom NF x) ∧
    H.atomChoice NF x = H.atomChoice NF (H.headOfAtom NF x) := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    have h1 : H.atomChoice NF (H.tailOfAtom NF x) = H.atomChoice NF x := by
      apply H.atomChoice_eq_of_mem hnf
      rw [H.atomChoice_eq_atom hnf hL hxL]
      exact (H.tailOfAtom_mem_atom hnf hL hxL).1
    have h2 : H.atomChoice NF (H.headOfAtom NF x) = H.atomChoice NF x := by
      apply H.atomChoice_eq_of_mem hnf
      rw [H.atomChoice_eq_atom hnf hL hxL]
      exact (H.headOfAtom_mem_atom hnf hL hxL).1
    exact ⟨h1.symm, h2.symm⟩
  · have hht := H.headTailOfAtom_of_not_mem hx
    rw [hht.1, hht.2]
    exact ⟨rfl, rfl⟩

/-- `hypermap.hl`:9447 `atom_choice_and_head_of_atom_tail_of_atom`。 -/
theorem headTail_mem_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) :
    H.tailOfAtom NF x ∈ H.atomChoice NF x ∧ H.headOfAtom NF x ∈ H.atomChoice NF x := by
  constructor
  · rw [(H.atomChoice_at_margin hnf x).1]
    exact H.atomChoice_self_mem hnf _
  · rw [(H.atomChoice_at_margin hnf x).2]
    exact H.atomChoice_self_mem hnf _

/-! ## Evaluating Quotient Maps via `atomChoice` (`hypermap.hl`:9459–9514) -/

/-- `hypermap.hl`:9459 `f_quotient_via_atom_choice`。 -/
theorem fQuotient_via_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.faceMap (H.headOfAtom NF x) ∈ dartsOfFamily NF ∧
    H.faceMap (H.headOfAtom NF x) =
      H.tailOfAtom NF (H.faceMap (H.headOfAtom NF x)) ∧
    H.fQuotient NF (H.atomChoice NF x) =
      H.atomChoice NF (H.faceMap (H.headOfAtom NF x)) := by
  obtain ⟨L, hL, hxL⟩ := hx
  obtain ⟨hf1, -, hf3, -⟩ := H.faceMap_on_margin hnf hL hxL
  refine ⟨⟨L, hL, hf1⟩, hf3, ?_⟩
  rw [H.atomChoice_eq_atom hnf hL hxL, H.fQuotient_atom hnf hL hxL,
    H.atomChoice_eq_atom hnf hL hf1]

/-- `hypermap.hl`:9474 `n_quotient_via_atom_choice`。 -/
theorem nQuotient_via_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.nodeMap (H.tailOfAtom NF x) ∈ dartsOfFamily NF ∧
    H.nodeMap (H.tailOfAtom NF x) =
      H.headOfAtom NF (H.nodeMap (H.tailOfAtom NF x)) ∧
    H.nQuotient NF (H.atomChoice NF x) =
      H.atomChoice NF (H.nodeMap (H.tailOfAtom NF x)) := by
  obtain ⟨L, hL, hxL⟩ := hx
  obtain ⟨L', hL', hm, heq⟩ := H.nodeMap_tail_eq_headOfAtom hnf hL hxL
  refine ⟨⟨L', hL', hm⟩, heq, ?_⟩
  rw [H.atomChoice_eq_atom hnf hL hxL, H.nQuotient_atom hnf hL hL' hxL hm,
    H.atomChoice_eq_atom hnf hL' hm]

/-- `hypermap.hl`:9489 `e_quotient_via_atom_choice`。
（`e_quotient` 未单列定义；此处给出商 `edgeMap = fP⁻¹ * nP⁻¹` 的求值。） -/
theorem eQuotientPerm_via_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.edgeMap (H.headOfAtom NF x) ∈ dartsOfFamily NF ∧
    H.edgeMap (H.headOfAtom NF x) = H.headOfAtom NF (H.edgeMap (H.headOfAtom NF x)) ∧
    ((H.fQuotientPerm hnf)⁻¹ * (H.nQuotientPerm hnf)⁻¹) (H.atomChoice NF x) =
      H.atomChoice NF (H.edgeMap (H.headOfAtom NF x)) := by
  obtain ⟨L, hL, hxL⟩ := hx
  have hheadL := (H.headTailOfAtom_mem_darts hnf hL hxL).1
  set w := H.nodeMap.symm (H.headOfAtom NF x) with hw
  obtain ⟨P0, hP0, hm0, hteq0⟩ := H.nodeMap_symm_head_eq_tailOfAtom hnf hL hxL
  rw [← hw] at hm0 hteq0
  -- 关键等式
  have e1 : H.nodeMap (H.tailOfAtom NF w) = H.headOfAtom NF x :=
    (congrArg H.nodeMap hteq0.symm).trans (Equiv.apply_symm_apply _ _)
  have hedge : H.edgeMap (H.headOfAtom NF x) = H.faceMap.symm w := by
    rw [hw, H.inverse2_hypermap_maps.1, Equiv.Perm.mul_apply]
    rfl
  have hzP : H.faceMap.symm w ∈ P0.darts := by
    have e := (H.faceMap_on_margin hnf hP0 hm0).2.1
    rw [hteq0.symm] at e
    exact e
  have e2 : H.headOfAtom NF (H.faceMap.symm w) = H.faceMap.symm w := by
    have e := (H.faceMap_on_margin hnf hP0 hm0).2.2.2
    rw [hteq0.symm] at e
    exact e.symm
  -- nQ 与 fQ 的逆求值
  have hm0L : H.nodeMap (H.tailOfAtom NF w) ∈ L.darts := e1.symm ▸ hheadL
  have hnQ : H.nQuotient NF (H.atomChoice NF w) = H.atomChoice NF x := by
    rw [H.atomChoice_eq_atom hnf hP0 hm0, H.nQuotient_atom hnf hP0 hL hm0 hm0L, e1,
      ← H.atomChoice_eq_atom hnf hL hheadL]
    exact ((H.atomChoice_at_margin hnf x).2).symm
  have hninv : (H.nQuotientPerm hnf)⁻¹ (H.atomChoice NF x) = H.atomChoice NF w := by
    show (H.nQuotientPerm hnf).symm (H.atomChoice NF x) = H.atomChoice NF w
    rw [Equiv.symm_apply_eq, H.nQuotientPerm_apply]
    exact hnQ.symm
  have hfQ : H.fQuotient NF (H.atomChoice NF (H.faceMap.symm w)) = H.atomChoice NF w := by
    rw [H.atomChoice_eq_atom hnf hP0 hzP, H.fQuotient_atom hnf hP0 hzP, e2,
      Equiv.apply_symm_apply]
    exact (H.atomChoice_eq_atom hnf hP0 hm0).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hedge]; exact ⟨P0, hP0, hzP⟩
  · rw [hedge]; exact e2.symm
  · rw [Equiv.Perm.mul_apply, hedge, hninv]
    show (H.fQuotientPerm hnf).symm (H.atomChoice NF w) =
      H.atomChoice NF (H.faceMap.symm w)
    rw [Equiv.symm_apply_eq, H.fQuotientPerm_apply]
    exact hfQ.symm

/-! ## Faces of the Quotient Hypermap (`hypermap.hl`:9685–9825) -/

/-- `hypermap.hl`:9688 `atoms_of_loop`（蓝皮书中的 `F(L)`）。 -/
def atomsOfLoop (H : Hypermap α) (L : Loop α) : Set (Set α) :=
  {a | ∃ x ∈ L.darts, a = H.atom L x}

/-- `hypermap.hl`:9690 `lemma_in_atoms_of_loop2`。 -/
theorem atom_mem_atomsOfLoop (H : Hypermap α) (L : Loop α) (hx : x ∈ L.darts) :
    H.atom L x ∈ H.atomsOfLoop L := ⟨x, hx, rfl⟩

/-- `hypermap.hl`:9693 `lemma_atoms_of_loop_eq`。 -/
theorem atomsOfLoop_inj (H : Hypermap α) {NF : Set (Loop α)} {L L' : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hL' : L' ∈ NF)
    (heq : H.atomsOfLoop L = H.atomsOfLoop L') : L = L' := by
  obtain ⟨-, x, -, hxL⟩ := hnf.1 L hL
  have hmem : H.atom L x ∈ H.atomsOfLoop L := H.atom_mem_atomsOfLoop L hxL
  rw [heq] at hmem
  obtain ⟨y, hyL', hy⟩ := hmem
  have hyx : y ∈ H.atom L x := hy ▸ H.atom_reflect L' y
  have hyL : y ∈ L.darts := H.mem_darts_of_mem_atom hxL hyx
  exact hnf.eq_of_mem_of_mem hL hL' hyL hyL'

/-- `hypermap.hl`:9715 `lemma_atoms_of_loop_is_face`：
环的原子族是商 hypermap 中该环对应的面（`fQuotientPerm` 的轨道）。 -/
theorem atomsOfLoop_eq_orbitMap_fQuotientPerm (H : Hypermap α) {NF : Set (Loop α)}
    {L : Loop α} (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    H.atomsOfLoop L = orbitMap (H.fQuotientPerm hnf) (H.atom L x) := by
  have stepA : ∀ m : ℕ, ∀ u v : α, u ∈ L.darts → v ∈ L.darts →
      v = (L.map ^ m) u →
      ∃ j : ℕ, H.atom L v = ((H.fQuotientPerm hnf) ^ j) (H.atom L u) := by
    intro m
    induction m with
    | zero =>
      intro u v hu hv huv
      rw [pow_zero, Equiv.Perm.one_apply] at huv
      exact ⟨0, by rw [pow_zero, Equiv.Perm.one_apply, huv]⟩
    | succ m ih =>
      intro u v hu hv huv
      have hvw : v = (L.map ^ m) (L.map u) := by
        rw [huv, ← Equiv.Perm.mul_apply, ← pow_succ]
      by_cases hcase : L.map u = H.nodeMap.symm u
      · -- node 步：atom (map u) = atom u
        have habs : H.atom L (L.map u) = H.atom L u :=
          (H.atom_eq_of_mem
            (H.map_mem_atom_of_eq_node_symm (H.atom_reflect L u) hcase)).symm
        obtain ⟨j, hj⟩ := ih (L.map u) v (L.map_mem hu) hv hvw
        exact ⟨j, by rw [habs] at hj; exact hj⟩
      · -- face 步：fQ (atom u) = atom (map u)
        have hhu : H.headOfAtom NF u = u :=
          H.headOfAtom_eq hnf hL hu (H.atom_reflect L u) hcase
        have hfu : H.faceMap u = L.map u := by
          have e := H.map_headOfAtom_eq_faceMap hnf hL hu
          rw [hhu] at e
          exact e.symm
        have hstep : H.atom L (L.map u) = (H.fQuotientPerm hnf) (H.atom L u) := by
          rw [H.fQuotientPerm_apply, H.fQuotient_atom hnf hL hu, hhu, hfu]
        obtain ⟨j, hj⟩ := ih (L.map u) v (L.map_mem hu) hv hvw
        refine ⟨j + 1, ?_⟩
        calc H.atom L v = ((H.fQuotientPerm hnf) ^ j) (H.atom L (L.map u)) := hj
        _ = ((H.fQuotientPerm hnf) ^ j) ((H.fQuotientPerm hnf) (H.atom L u)) := by
          rw [hstep]
        _ = ((H.fQuotientPerm hnf) ^ (j + 1)) (H.atom L u) := by
          rw [pow_succ, Equiv.Perm.mul_apply]
  have stepB : ∀ m : ℕ, ∀ u ∈ L.darts, ∃ y ∈ L.darts,
      ((H.fQuotientPerm hnf) ^ m) (H.atom L u) = H.atom L y := by
    intro m
    induction m with
    | zero => intro u hu; exact ⟨u, hu, by rw [pow_zero, Equiv.Perm.one_apply]⟩
    | succ m ih =>
      intro u hu
      obtain ⟨y, hy, hy'⟩ := ih u hu
      refine ⟨H.faceMap (H.headOfAtom NF y), (H.faceMap_on_margin hnf hL hy).1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hy', H.fQuotientPerm_apply,
        H.fQuotient_atom hnf hL hy]
  ext a
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, -, hn⟩ := L.exists_pow_apply hx hy
    obtain ⟨j, hj⟩ := stepA n x y hx hy hn
    exact ⟨j, hj.symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨y, hy, hy'⟩ := stepB n x hx
    rw [hy']
    exact H.atom_mem_atomsOfLoop L hy

/-- `hypermap.hl`:9783 `lemma_atoms_of_loop_finite`。 -/
theorem atomsOfLoop_finite (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) : (H.atomsOfLoop L).Finite := by
  obtain ⟨-, x, -, hxL⟩ := hnf.1 L hL
  rw [H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hxL]
  exact orbitMap_finite (H.quotientHypermap hnf).faceMap_permutes _

/-- `hypermap.hl`:9792 `lemmaQuotientFace`：商 hypermap 的面正好是各环的原子族。 -/
theorem faceSet_quotient (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) :
    (H.quotientHypermap hnf).faceSet = {a | ∃ L ∈ NF, a = H.atomsOfLoop L} := by
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' : b ∈ H.atomsOfFamily NF :=
      (H.atomsOfFamily_finite hnf).mem_toFinset.mp hb
    obtain ⟨L, hL, x, hx, rfl⟩ := hb'
    exact ⟨L, hL, (H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hx).symm⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨-, x, -, hxL⟩ := hnf.1 L hL
    refine ⟨H.atom L x, ?_, ?_⟩
    · exact (H.atomsOfFamily_finite hnf).mem_toFinset.mpr
        (H.atom_mem_atomsOfFamily hL hxL)
    · show orbitMap (H.fQuotientPerm hnf) (H.atom L x) = H.atomsOfLoop L
      exact (H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hxL).symm

/-- `hypermap.hl`:9816 `lemmaQF`。 -/
theorem face_quotient_atom (H : Hypermap α) {NF : Set (Loop α)} {L : Loop α}
    (hnf : H.IsNormalFamily NF) (hL : L ∈ NF) (hx : x ∈ L.darts) :
    (H.quotientHypermap hnf).face (H.atom L x) = H.atomsOfLoop L := by
  show orbitMap (H.fQuotientPerm hnf) (H.atom L x) = H.atomsOfLoop L
  exact (H.atomsOfLoop_eq_orbitMap_fQuotientPerm hnf hL hx).symm

/-! ## Nodes of the Quotient Hypermap (`hypermap.hl`:9827–10000) -/

/-- `hypermap.hl`:9831 `lemma_node_sub_darts_of_family`。 -/
theorem node_subset_dartsOfFamily (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.node x ⊆ dartsOfFamily NF := by
  rintro y ⟨n, rfl⟩
  exact H.nodeMap_pow_mem_dartsOfFamily hnf hx n

/-- `hypermap.hl`:9839/9842 `lemma_in_node`/`lemma_in_node2`；
10005 `lemma_in_face` 的对应薄封装（`pow_apply_mem_orbitMap`）。 -/
theorem mem_node_iff (H : Hypermap α) (x y : α) :
    y ∈ H.node x ↔ ∃ n : ℕ, y = (H.nodeMap ^ n) x :=
  ⟨fun ⟨n, hn⟩ => ⟨n, hn.symm⟩, fun ⟨n, hn⟩ => ⟨n, hn.symm⟩⟩

/-- `hypermap.hl`:10005 `lemma_in_face`。 -/
theorem pow_faceMap_mem_face (H : Hypermap α) (x : α) (n : ℕ) :
    (H.faceMap ^ n) x ∈ H.face x := pow_apply_mem_orbitMap _ _ _

theorem pow_nodeMap_mem_node (H : Hypermap α) (x : α) (n : ℕ) :
    (H.nodeMap ^ n) x ∈ H.node x := pow_apply_mem_orbitMap _ _ _

/-- `hypermap.hl`:9844 `lemma_atom_choice_sub_node`。 -/
theorem atomChoice_subset_node (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (x : α) : H.atomChoice NF x ⊆ H.node x := by
  by_cases hx : x ∈ dartsOfFamily NF
  · obtain ⟨L, hL, hxL⟩ := hx
    rw [H.atomChoice_eq_atom hnf hL hxL]
    exact H.atom_subset_node L x
  · rw [H.atomChoice_of_not_mem hx]
    exact Set.singleton_subset_iff.mpr (mem_orbitMap_self _ _)

/-- `hypermap.hl`:9829 `support_node`（需要正规性假设来构造商 hypermap）。 -/
noncomputable def supportNode (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (a : Set α) : Set α :=
  ⋃₀ ((H.quotientHypermap hnf).node a)

/-- `hypermap.hl`:9860 `lemma_support_QN`。 -/
theorem supportNode_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    H.supportNode hnf (H.atomChoice NF x) = H.node x := by
  have hxa : H.atomChoice NF x ∈ (H.atomsOfFamily_finite hnf).toFinset :=
    (H.atomsOfFamily_finite hnf).mem_toFinset.mpr
      ((H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx)
  ext y
  constructor
  · rintro ⟨t, ht, hyt⟩
    obtain ⟨n, rfl⟩ := ht
    -- 商节点里的原子幂都包含于 node x
    have claim : ∀ i : ℕ, ((H.nQuotientPerm hnf) ^ i) (H.atomChoice NF x) ⊆
        H.node x := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero, Equiv.Perm.one_apply]
        exact H.atomChoice_subset_node hnf x
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hmem : ((H.nQuotientPerm hnf) ^ i) (H.atomChoice NF x) ∈
            H.atomsOfFamily NF := by
          have h2 := (H.quotientHypermap hnf).nodeMap_permutes.pow_apply_mem i hxa
          exact (H.atomsOfFamily_finite hnf).mem_toFinset.mp h2
        obtain ⟨y', hy', heq⟩ := (H.atom_iff_eq_atomChoice hnf _).mp hmem
        rw [heq, H.nQuotientPerm_apply, (H.nQuotient_via_atomChoice hnf hy').2.2]
        have hyy' : y' ∈ H.atomChoice NF y' := H.atomChoice_self_mem hnf y'
        have hy'x : H.node x = H.node y' := H.node_eq_of_mem (ih (heq ▸ hyy'))
        have hn1 : H.node (H.tailOfAtom NF y') =
            H.node (H.nodeMap (H.tailOfAtom NF y')) :=
          H.node_eq_of_mem (apply_mem_orbitMap _ _)
        have hn2 : H.node y' = H.node (H.tailOfAtom NF y') :=
          H.node_eq_of_mem
            ((H.atomChoice_subset_node hnf y') (H.headTail_mem_atomChoice hnf y').1)
        calc H.atomChoice NF (H.nodeMap (H.tailOfAtom NF y'))
            ⊆ H.node (H.nodeMap (H.tailOfAtom NF y')) :=
              H.atomChoice_subset_node hnf _
        _ = H.node (H.tailOfAtom NF y') := hn1.symm
        _ = H.node y' := hn2.symm
        _ = H.node x := hy'x.symm
    exact claim n hyt
  · intro hy
    obtain ⟨i, rfl⟩ := (H.mem_node_iff x y).mp hy
    -- 正向：（nodeMap^i）x 落在商节点的某个原子幂里
    have claim : ∀ i : ℕ, ∃ j : ℕ, (H.nodeMap ^ i) x ∈
        ((H.nQuotientPerm hnf) ^ j) (H.atomChoice NF x) := by
      intro i
      induction i with
      | zero =>
        refine ⟨0, ?_⟩
        rw [pow_zero, Equiv.Perm.one_apply]
        exact H.atomChoice_self_mem hnf x
      | succ i ih =>
        obtain ⟨k, hk⟩ := ih
        have hy'd : (H.nodeMap ^ i) x ∈ dartsOfFamily NF :=
          H.nodeMap_pow_mem_dartsOfFamily hnf hx i
        have hmem : ((H.nQuotientPerm hnf) ^ k) (H.atomChoice NF x) ∈
            H.atomsOfFamily NF := by
          have h2 := (H.quotientHypermap hnf).nodeMap_permutes.pow_apply_mem k hxa
          exact (H.atomsOfFamily_finite hnf).mem_toFinset.mp h2
        obtain ⟨y', hy', heq⟩ := (H.atom_iff_eq_atomChoice hnf _).mp hmem
        have hy'd := hy'
        obtain ⟨L, hL, hy'L⟩ := hy'
        have hy'mem : (H.nodeMap ^ i) x ∈ H.atom L y' := by
          have e := hk
          rw [heq, H.atomChoice_eq_atom hnf hL hy'L] at e
          exact e
        by_cases hcase : (H.nodeMap ^ i) x =
          H.nodeMap.symm (L.invMap ((H.nodeMap ^ i) x))
        · -- 边界情形：node 步被吸收，j = k 不变
          refine ⟨k, ?_⟩
          have e1 : L.invMap ((H.nodeMap ^ i) x) = (H.nodeMap ^ (i + 1)) x := by
            have e := congrArg H.nodeMap hcase
            rw [Equiv.apply_symm_apply] at e
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact e.symm
          have e2 : L.invMap ((H.nodeMap ^ i) x) ∈ H.atom L y' :=
            H.invMap_mem_atom_of_eq hy'mem hcase
          rw [← e1, heq, H.atomChoice_eq_atom hnf hL hy'L]
          exact e2
        · -- 一般情形：tail y' = (nodeMap^i) x，j = k+1
          refine ⟨k + 1, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, heq, H.nQuotientPerm_apply,
            (H.nQuotient_via_atomChoice hnf hy'd).2.2]
          have htail : H.tailOfAtom NF y' = (H.nodeMap ^ i) x :=
            H.tailOfAtom_eq hnf hL hy'L hy'mem hcase
          rw [htail]
          have e : H.nodeMap ((H.nodeMap ^ i) x) = (H.nodeMap ^ (i + 1)) x := by
            rw [pow_succ', Equiv.Perm.mul_apply]
          rw [e]
          exact H.atomChoice_self_mem hnf _
    obtain ⟨j, hj⟩ := claim i
    exact ⟨((H.nQuotientPerm hnf) ^ j) (H.atomChoice NF x), ⟨j, rfl⟩, hj⟩

/-- `hypermap.hl`:9944 `lemma_QuotientNode`。 -/
theorem node_quotient_atomChoice (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) :
    (H.quotientHypermap hnf).node (H.atomChoice NF x) =
      {a | ∃ y ∈ H.node x, a = H.atomChoice NF y} := by
  ext a
  constructor
  · intro ha
    have hsub : (H.quotientHypermap hnf).node (H.atomChoice NF x) ⊆
        ↑((H.atomsOfFamily_finite hnf).toFinset) :=
      orbitMap_subset_of_permutesOn (H.quotientHypermap hnf).nodeMap_permutes
        ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr
          ((H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx))
    have ha' : a ∈ H.atomsOfFamily NF :=
      (H.atomsOfFamily_finite hnf).mem_toFinset.mp (hsub ha)
    obtain ⟨y, hy, rfl⟩ := (H.atom_iff_eq_atomChoice hnf a).mp ha'
    refine ⟨y, ?_, rfl⟩
    have h1 : y ∈ H.supportNode hnf (H.atomChoice NF x) :=
      ⟨H.atomChoice NF y, ha, H.atomChoice_self_mem hnf y⟩
    rw [H.supportNode_atomChoice hnf hx] at h1
    exact h1
  · rintro ⟨y, hy, rfl⟩
    have h1 : y ∈ H.supportNode hnf (H.atomChoice NF x) := by
      rw [H.supportNode_atomChoice hnf hx]
      exact hy
    obtain ⟨t, ht, hyt⟩ := h1
    have hsub : (H.quotientHypermap hnf).node (H.atomChoice NF x) ⊆
        ↑((H.atomsOfFamily_finite hnf).toFinset) :=
      orbitMap_subset_of_permutesOn (H.quotientHypermap hnf).nodeMap_permutes
        ((H.atomsOfFamily_finite hnf).mem_toFinset.mpr
          ((H.atomChoice_mem_atomsOfFamily_iff hnf x).mpr hx))
    have ht' : t ∈ H.atomsOfFamily NF :=
      (H.atomsOfFamily_finite hnf).mem_toFinset.mp (hsub ht)
    obtain ⟨z, hz, rfl⟩ := (H.atom_iff_eq_atomChoice hnf t).mp ht'
    rw [H.atomChoice_eq_of_mem hnf hyt]
    exact ht

/-- `hypermap.hl`:9980 `lemma_in_QN`。 -/
theorem atomChoice_mem_node_quotient_iff (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) (y : α) :
    H.atomChoice NF y ∈ (H.quotientHypermap hnf).node (H.atomChoice NF x) ↔
    y ∈ H.node x := by
  rw [H.node_quotient_atomChoice hnf hx]
  constructor
  · rintro ⟨a, ha, heq⟩
    have h1 : y ∈ H.atomChoice NF a := heq ▸ H.atomChoice_self_mem hnf y
    have h2 := (H.atomChoice_subset_node hnf a) h1
    have h3 : H.node a = H.node x := (H.node_eq_of_mem ha).symm
    rw [h3] at h2
    exact h2
  · intro hy
    exact ⟨y, hy, rfl⟩

/-- `hypermap.hl`:9998 `lemma_in_node3`。 -/
theorem mem_node_of_atomChoice_mem_node_quotient (H : Hypermap α) {NF : Set (Loop α)}
    (hnf : H.IsNormalFamily NF) (hx : x ∈ dartsOfFamily NF) {y : α}
    (h : H.atomChoice NF y ∈ (H.quotientHypermap hnf).node (H.atomChoice NF x)) :
    y ∈ H.node x :=
  (H.atomChoice_mem_node_quotient_iff hnf hx y).mp h

/-! ## Hypermap Isomorphism (`hypermap.hl`:9612–9684) -/

/-- `hypermap.hl`:9614 `iso`：dart 集合间的双射且与三个映射交换。 -/
def Iso (H : Hypermap α) (G : Hypermap β) : Prop :=
  ∃ f : α → β, Set.BijOn f ↑H.darts ↑G.darts ∧
    ∀ x ∈ H.darts, G.edgeMap (f x) = f (H.edgeMap x) ∧
      G.nodeMap (f x) = f (H.nodeMap x) ∧ G.faceMap (f x) = f (H.faceMap x)

/-- `hypermap.hl`:9612 `I_BIJ`（hypermap 自反性）。 -/
theorem Iso.refl (H : Hypermap α) : H.Iso H :=
  ⟨id, ⟨Set.mapsTo_id _, Set.injOn_id _, Set.surjOn_id _⟩, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- `hypermap.hl`:9617 `iso_sym`。
（HOL 类型恒非空；此处需 `Nonempty α` 以把 `BijOn` 的逆延拓成全局函数。） -/
theorem Iso.symm {H : Hypermap α} {G : Hypermap β} [Nonempty α] (h : H.Iso G) :
    G.Iso H := by
  classical
  obtain ⟨f, hbij, hmaps⟩ := h
  refine ⟨bijOnInvFun hbij, bijOnInvFun_bijOn hbij, fun y hy => ?_⟩
  have hgy : bijOnInvFun hbij y ∈ ↑H.darts := (bijOnInvFun_spec hbij hy).1
  refine ⟨?_, ?_, ?_⟩
  · have key : G.edgeMap y = f (H.edgeMap (bijOnInvFun hbij y)) := by
      have e := (hmaps _ hgy).1
      rwa [(bijOnInvFun_spec hbij hy).2] at e
    rw [key, bijOnInvFun_apply hbij (H.edgeMap_permutes.apply_mem hgy)]
  · have key : G.nodeMap y = f (H.nodeMap (bijOnInvFun hbij y)) := by
      have e := (hmaps _ hgy).2.1
      rwa [(bijOnInvFun_spec hbij hy).2] at e
    rw [key, bijOnInvFun_apply hbij (H.nodeMap_permutes.apply_mem hgy)]
  · have key : G.faceMap y = f (H.faceMap (bijOnInvFun hbij y)) := by
      have e := (hmaps _ hgy).2.2
      rwa [(bijOnInvFun_spec hbij hy).2] at e
    rw [key, bijOnInvFun_apply hbij (H.faceMap_permutes.apply_mem hgy)]

/-- `hypermap.hl`:9660 `iso_trans`。 -/
theorem Iso.trans {H : Hypermap α} {G : Hypermap β} {W : Hypermap γ}
    (h1 : H.Iso G) (h2 : G.Iso W) : H.Iso W := by
  obtain ⟨f, hf, hmaps1⟩ := h1
  obtain ⟨g, hg, hmaps2⟩ := h2
  refine ⟨g ∘ f, hg.comp hf, fun x hx => ?_⟩
  have hfx : f x ∈ ↑G.darts := hf.mapsTo hx
  refine ⟨?_, ?_, ?_⟩
  · show W.edgeMap (g (f x)) = g (f (H.edgeMap x))
    rw [(hmaps2 (f x) hfx).1, (hmaps1 x hx).1]
  · show W.nodeMap (g (f x)) = g (f (H.nodeMap x))
    rw [(hmaps2 (f x) hfx).2.1, (hmaps1 x hx).2.1]
  · show W.faceMap (g (f x)) = g (f (H.faceMap x))
    rw [(hmaps2 (f x) hfx).2.2, (hmaps1 x hx).2.2]

/-- `hypermap.hl`:10233–10252 helper (retained from retired `Hypermap.Part02`). -/
theorem symm_pow_mem_orbitMap' {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) {x y : α} (hy : y ∈ orbitMap p x) (n : ℕ) :
    (p.symm ^ n) y ∈ orbitMap p x := by
  have h1 : orbitMap p x = orbitMap p y := (orbitMap_eq_of_mem hp hy).symm
  have h2 : orbitMap p.symm y = orbitMap p y := hp.orbitMap_symm y
  have h3 : (p.symm ^ n) y ∈ orbitMap p.symm y := pow_apply_mem_orbitMap _ _ _
  rwa [h2, ← h1] at h3

/-- `hypermap.hl`:10233 `lemma_inverse_in_face` (retained from retired `Hypermap.Part02`). -/
theorem faceMap_symm_mem_face (H : Hypermap α) {x y : α} (hy : y ∈ H.face x) :
    H.faceMap.symm y ∈ H.face x := by
  have h := symm_pow_mem_orbitMap' H.faceMap_permutes hy 1
  rwa [pow_one] at h

/-- Inverse face map preserves face membership (retained from retired `Hypermap.Part02`). -/
theorem face_symm_mem {x z : α} (H : Hypermap α) (hz : z ∈ H.face x) :
    H.faceMap.symm z ∈ H.face x :=
  H.faceMap_symm_mem_face hz

end Hypermap

end Kepler.Text
