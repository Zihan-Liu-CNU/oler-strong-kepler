/-
Kepler.Text.Packing.Ox3q1h.LeafOrder — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.LeafRank

@[expose] public section

/-!
# Leaf Cyclic Ordering and 4-Cell Wedge Matching (`Kepler.Text.Packing.Ox3q1h.LeafOrder`)

Proves surjectivity and cardinality properties of the azimuth-ranked leaf sequence
(`LEAF_RANK_ONTO`, `LEAF_RANK_HAS_SIZE`), shows non-null 4-cells around the spine
span full consecutive leaf wedges with dihedral angle `< π` (`MCELL4_FULL_WEDGE`,
`MCELL4_DIHX_AZIM`), and identifies the unique cell-cluster cell in each wedge
(`CC_CELL_SUBSET_WEDGE`, `WEDGE_UNIQUE_CC_CELL`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

theorem LEAF_RANK_ONTO (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (u : V3) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hn : n ≠ 0)
    (hnn : ¬ nullSet (mcell4 V ul)) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3)) :
    ∃ i, i < n ∧ u = f i := by
  have hleaf : leaf V [elV ul 0, elV ul 1, u] := by
    rcases Set.mem_insert_iff.mp hu with hx | hx
    · subst hx
      exact MCELL4_LEAF2 V ul hp hs hb hnn
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact MCELL4_LEAF3 V ul hp hs hb hnn
  have hmem : u ∈ s_leaf V [elV ul 0, elV ul 1] :=
    MCELL4_LEAF_S_LEAF V ul u hp hs hb hnn hleaf hu
  rw [← hr.1] at hmem
  obtain ⟨j, -, rfl⟩ := hmem
  exact ⟨j % n, Nat.mod_lt j (by omega), (p25_f_mod (LEAF_RANK_PERIODIC _ _ _ _ _ hr) j).symm⟩

theorem S_LEAF_IN_WEDGE_GE (V : Set V3) (ul : List V3) (u w0 : V3) (n : ℕ)
    (f : ℕ → V3) (j i' : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hl' : leaf V [elV ul 0, elV ul 1, u])
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hu : u = f i') (hi' : i' < n)
    (hw : u ∈ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1))) :
    u = f j ∨ u = f (j + 1) := by
  obtain ⟨k, hk, hjk, hjk1⟩ := PERIODIC_REDUCE_MOD (by omega) hr.2.1 j
  rw [hjk, hjk1] at hw ⊢
  have hcol : ∀ m, ¬ Collinear3 (elV ul 0) (elV ul 1) (f m) :=
    fun m => LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f m hp hs hr
  have key : ∀ p q, p < q → q < n →
      azim (elV ul 0) (elV ul 1) (f p) (f q)
        = azim (elV ul 0) (elV ul 1) w0 (f q)
          - azim (elV ul 0) (elV ul 1) w0 (f p) := by
    intro p q hpq hqn
    have hchain : azim (elV ul 0) (elV ul 1) w0 (f p)
        < azim (elV ul 0) (elV ul 1) w0 (f q) := hr.2.2 p q (by omega) hqn hpq
    have h := AZIM_BASE_SHIFT_LE (elV ul 0) (elV ul 1) w0 (f p) (f p) (f q)
      hnc (hcol p) (hcol p) (hcol q) (le_refl _) hchain.le
    rw [azim_self] at h
    linarith
  have comp : ∀ p q, p < q → q < n →
      azim (elV ul 0) (elV ul 1) (f q) (f p)
        = 2 * Real.pi - (azim (elV ul 0) (elV ul 1) w0 (f q)
          - azim (elV ul 0) (elV ul 1) w0 (f p)) := by
    intro p q hpq hqn
    have hchain : azim (elV ul 0) (elV ul 1) w0 (f p)
        < azim (elV ul 0) (elV ul 1) w0 (f q) := hr.2.2 p q (by omega) hqn hpq
    have hpos : (0:ℝ) < azim (elV ul 0) (elV ul 1) (f p) (f q) := by
      rw [key p q hpq hqn]; linarith
    have hc := azim_compl (hcol p) (hcol q)
    rw [key p q hpq hqn,
      if_neg (by rw [← key p q hpq hqn]; exact ne_of_gt hpos)] at hc
    exact hc
  rcases Nat.lt_or_ge k (n - 1) with hklt | hkge
  · have hk1 : k + 1 < n := by omega
    rw [wedgeGe, Set.mem_setOf_eq] at hw
    rw [hu] at hw
    rcases Nat.lt_trichotomy i' k with hlt | heq | hgt
    · exfalso
      have hc1 := comp i' k hlt hk
      have hc2 := key k (k + 1) (Nat.lt_succ_self k) hk1
      have hw2 := hw.2
      rw [hc1, hc2] at hw2
      have hch : azim (elV ul 0) (elV ul 1) w0 (f k)
          < azim (elV ul 0) (elV ul 1) w0 (f (k + 1)) :=
        hr.2.2 k (k + 1) hk hk1 (Nat.lt_succ_self k)
      have h2p := azim_lt_two_pi (elV ul 0) (elV ul 1) w0 (f (k + 1))
      have h0 := azim_nonneg (elV ul 0) (elV ul 1) w0 (f i')
      linarith
    · exact Or.inl (by rw [hu, heq])
    · by_cases heq1 : i' = k + 1
      · exact Or.inr (by rw [hu, heq1])
      · exfalso
        have hgt2 : k + 1 < i' := by omega
        have hc1 := key k i' (by omega) hi'
        have hc2 := key k (k + 1) (Nat.lt_succ_self k) hk1
        have hw2 := hw.2
        rw [hc1, hc2] at hw2
        have hch : azim (elV ul 0) (elV ul 1) w0 (f (k + 1))
            < azim (elV ul 0) (elV ul 1) w0 (f i') :=
          hr.2.2 (k + 1) i' hk1 hi' hgt2
        linarith
  · have hk_eq : k = n - 1 := by omega
    have hfn0 : f (k + 1) = f 0 := by
      have h := hr.2.1 0
      rw [Nat.zero_add] at h
      have he : k + 1 = n := by omega
      rw [he]
      exact h
    rw [wedgeGe, Set.mem_setOf_eq] at hw
    rw [hu] at hw
    by_cases hi0 : i' = 0
    · exact Or.inr (by rw [hu, hi0, hfn0])
    · by_cases hin1 : i' = n - 1
      · exact Or.inl (by rw [hu, hin1, hk_eq])
      · exfalso
        have h01 : 0 < i' := by omega
        have hin1' : i' < n - 1 := by omega
        have hc1 := comp i' (n - 1) hin1' (by omega)
        have hc2 := comp 0 (n - 1) (by omega) (by omega)
        have hw2 := hw.2
        rw [hfn0, hk_eq] at hw2
        rw [hc1, hc2] at hw2
        have hch : azim (elV ul 0) (elV ul 1) w0 (f 0)
            < azim (elV ul 0) (elV ul 1) w0 (f i') :=
          hr.2.2 0 i' (by omega) hi' h01
        linarith

theorem LEAF_IN_WEDGE_GE (V : Set V3) (ul : List V3) (u w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hl' : leaf V [elV ul 0, elV ul 1, u]) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul)) (hu : u ∈ ({elV ul 2, elV ul 3} : Set V3))
    (hw : u ∈ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    u = f i ∨ u = f (i + 1) := by
  obtain ⟨i', hi', rfl⟩ :=
    LEAF_RANK_ONTO V ul w0 n f u hp hs hb hr (by omega) hnn hu
  exact S_LEAF_IN_WEDGE_GE V ul (f i') w0 n f i i' hp hs hr hl' hnc hn rfl hi' hw

theorem MCELL4_FI_EL (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    ({elV ul 2, elV ul 3} : Set V3) = {f i, f (i + 1)} := by
  have hcv := MCELL4_CONVEX_HULL V ul hp hs hb hnn
  have hne23 : (elV ul 2 : V3) ≠ elV ul 3 := by
    have hcard := MCELL4_CARD4 V ul hp hs hb hnn
    intro he
    have hle : Set.ncard ({elV ul 0, elV ul 1, elV ul 2} : Set V3) ≤ 3 := by
      have e1 := Set.ncard_insert_le (elV ul 0) ({elV ul 1, elV ul 2} : Set V3)
      have e2 := Set.ncard_insert_le (elV ul 1) ({elV ul 2} : Set V3)
      have e3 : Set.ncard ({elV ul 2} : Set V3) = 1 := Set.ncard_singleton _
      omega
    rw [show ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3)
          = ({elV ul 0, elV ul 1, elV ul 2} : Set V3) from by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [he]; tauto] at hcard
    omega
  have hmem : ∀ x ∈ ({elV ul 2, elV ul 3} : Set V3), x = f i ∨ x = f (i + 1) := by
    intro x hx
    have hxleaf : leaf V [elV ul 0, elV ul 1, x] := by
      rcases Set.mem_insert_iff.mp hx with hx' | hx'
      · subst hx'
        exact MCELL4_LEAF2 V ul hp hs hb hnn
      · rw [Set.mem_singleton_iff] at hx'
        subst hx'
        exact MCELL4_LEAF3 V ul hp hs hb hnn
    have hx4 : x ∈ ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) := by
      rcases Set.mem_insert_iff.mp hx with hx' | hx'
      · subst hx'; simp
      · rw [Set.mem_singleton_iff] at hx'
        subst hx'; simp
    have hxin : x ∈ mcell4 V ul := by rw [hcv]; exact subset_convexHull ℝ _ hx4
    exact LEAF_IN_WEDGE_GE V ul x w0 n f i hp hs hr hxleaf hb hnc hn hnn hx (hw hxin)
  have h23cases : (elV ul 2 = f i ∧ elV ul 3 = f (i + 1)) ∨
      (elV ul 2 = f (i + 1) ∧ elV ul 3 = f i) := by
    rcases hmem _ (Set.mem_insert _ _) with h2 | h2
    · rcases hmem _ (Or.inr (Set.mem_singleton _)) with h3 | h3
      · rw [h2] at hne23
        rw [h3] at hne23
        exact absurd rfl hne23
      · exact Or.inl ⟨h2, h3⟩
    · rcases hmem _ (Or.inr (Set.mem_singleton _)) with h3 | h3
      · exact Or.inr ⟨h2, h3⟩
      · rw [h2] at hne23
        rw [h3] at hne23
        exact absurd rfl hne23
  rcases h23cases with ⟨e2, e3⟩ | ⟨e2, e3⟩
  · ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [e2, e3]
  · ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [e2, e3]; tauto

theorem MCELL4_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    mcell4 V ul = convexHull ℝ ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3) := by
  have hcv := MCELL4_CONVEX_HULL V ul hp hs hb hnn
  have hfe := MCELL4_FI_EL V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have h4set : ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3)
      = ({elV ul 0, elV ul 1} : Set V3) ∪ ({elV ul 2, elV ul 3} : Set V3) := by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  have h4set' : ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3)
      = ({elV ul 0, elV ul 1} : Set V3) ∪ ({f i, f (i + 1)} : Set V3) := by
    ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]; tauto
  rw [hcv, h4set, hfe, ← h4set']

private theorem p25_list4_eq (ul : List V3) (h : ul.length = 4) :
    ul = [ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0] := by
  cases ul with
  | nil => simp at h
  | cons a t1 =>
    cases t1 with
    | nil => simp at h
    | cons b t2 =>
      cases t2 with
      | nil => simp at h
      | cons c t3 =>
        cases t3 with
        | nil => simp at h
        | cons d t4 =>
          cases t4 with
          | nil => rfl
          | cons _ _ => exact absurd h (by simp)

theorem MCELL4_BARV_FI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    barV V 3 [elV ul 0, elV ul 1, f i, f (i + 1)] ∧
      mcell4 V ul = mcell4 V [elV ul 0, elV ul 1, f i, f (i + 1)] := by
  have h4 : ul.length = 4 := hb.1
  have hfe := MCELL4_FI_EL V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hne23 : (elV ul 2 : V3) ≠ elV ul 3 := by
    have hcard := MCELL4_CARD4 V ul hp hs hb hnn
    intro he
    have hle : Set.ncard ({elV ul 0, elV ul 1, elV ul 2} : Set V3) ≤ 3 := by
      have e1 := Set.ncard_insert_le (elV ul 0) ({elV ul 1, elV ul 2} : Set V3)
      have e2 := Set.ncard_insert_le (elV ul 1) ({elV ul 2} : Set V3)
      have e3 : Set.ncard ({elV ul 2} : Set V3) = 1 := Set.ncard_singleton _
      omega
    rw [show ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3)
          = ({elV ul 0, elV ul 1, elV ul 2} : Set V3) from by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rw [he]; tauto] at hcard
    omega
  have hcases : (elV ul 2 = f i ∧ elV ul 3 = f (i + 1)) ∨
      (elV ul 2 = f (i + 1) ∧ elV ul 3 = f i) := by
    have h2in : elV ul 2 ∈ ({f i, f (i + 1)} : Set V3) := by
      have h2m : elV ul 2 ∈ ({elV ul 2, elV ul 3} : Set V3) := Set.mem_insert _ _
      exact hfe ▸ h2m
    have h3in : elV ul 3 ∈ ({f i, f (i + 1)} : Set V3) := by
      have h3m : elV ul 3 ∈ ({elV ul 2, elV ul 3} : Set V3) :=
        Or.inr (Set.mem_singleton _)
      exact hfe ▸ h3m
    rcases Set.mem_insert_iff.mp h2in with h2 | h2
    · rcases Set.mem_insert_iff.mp h3in with h3 | h3
      · rw [h2] at hne23
        rw [h3] at hne23
        exact absurd rfl hne23
      · exact Or.inl ⟨h2, h3⟩
    · rw [Set.mem_singleton_iff] at h2
      rcases Set.mem_insert_iff.mp h3in with h3 | h3
      · exact Or.inr ⟨h2, h3⟩
      · rw [Set.mem_singleton_iff] at h3
        rw [h2] at hne23
        rw [h3] at hne23
        exact absurd rfl hne23
  have hsw : ∀ m : ℕ, Equiv.swap (2:ℕ) 3 m
      = (if m = 2 then 3 else if m = 3 then 2 else m) := by
    intro m
    by_cases h2 : m = 2
    · subst h2; simp
    · by_cases h3 : m = 3
      · subst h3; simp
      · rw [if_neg h2, if_neg h3]
        exact Equiv.swap_apply_of_ne_of_ne h2 h3
  have hs0 : (Equiv.swap (2:ℕ) 3).symm 0 = 0 := by
    rw [Equiv.symm_apply_eq]; simp [hsw]
  have hs1 : (Equiv.swap (2:ℕ) 3).symm 1 = 1 := by
    rw [Equiv.symm_apply_eq]; simp [hsw]
  have hs2 : (Equiv.swap (2:ℕ) 3).symm 2 = 3 := by
    rw [Equiv.symm_apply_eq]; simp [hsw]
  have hs3 : (Equiv.swap (2:ℕ) 3).symm 3 = 2 := by
    rw [Equiv.symm_apply_eq]; simp [hsw]
  have hwl : leftActionList (Equiv.swap (2:ℕ) 3) ul
      = [elV ul 0, elV ul 1, elV ul 3, elV ul 2] := by
    unfold leftActionList
    rw [h4, show List.range 4 = [0, 1, 2, 3] from by decide]
    show [ul.getD ((Equiv.swap (2:ℕ) 3).symm 0) default,
          ul.getD ((Equiv.swap (2:ℕ) 3).symm 1) default,
          ul.getD ((Equiv.swap (2:ℕ) 3).symm 2) default,
          ul.getD ((Equiv.swap (2:ℕ) 3).symm 3) default]
        = [elV ul 0, elV ul 1, elV ul 3, elV ul 2]
    rw [hs0, hs1, hs2, hs3]
    rfl
  have hperm : permutes (Equiv.swap (2:ℕ) 3) (Set.Icc 0 3) := by
    intro x
    simp only [Set.mem_Icc]
    have hx3 : Equiv.swap (2:ℕ) 3 x ≤ 3 ↔ x ≤ 3 := by
      rw [hsw x]
      split
      · omega
      · split
        · omega
        · omega
    constructor
    · intro hc; exact ⟨by omega, hx3.mpr hc.2⟩
    · intro hc; exact ⟨by omega, hx3.mp hc.2⟩
  have hfix : ∀ j, 4 ≤ j → Equiv.swap (2:ℕ) 3 j = j := by
    intro j hj
    rw [hsw j]
    split
    · omega
    · split
      · omega
      · rfl
  have hlt : hl ul < Real.sqrt 2 := by
    by_contra hcon
    have heq : mcell4 V ul = ∅ := by unfold mcell4; rw [if_neg hcon]
    rw [heq] at hnn
    exact absurd measure_empty hnn
  rcases hcases with ⟨e2, e3⟩ | ⟨e2, e3⟩
  · have hul : ul = [elV ul 0, elV ul 1, f i, f (i + 1)] := by
      conv_lhs => rw [p25_list4_eq ul h4]
      show [elV ul 0, elV ul 1, elV ul 2, elV ul 3]
          = [elV ul 0, elV ul 1, f i, f (i + 1)]
      rw [e2, e3]
    rw [← hul]
    exact ⟨hb, rfl⟩
  · have hwlB : [elV ul 0, elV ul 1, f i, f (i + 1)]
        = leftActionList (Equiv.swap (2:ℕ) 3) ul := by
      rw [hwl, e3, e2]
    rw [hwlB]
    refine ⟨YIFVQDV_1 V ul 3 (Equiv.swap (2:ℕ) 3) hp hb hlt hperm, ?_⟩
    rw [show mcell4 V ul = mcell 4 V ul from rfl,
        show mcell4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul)
          = mcell 4 V (leftActionList (Equiv.swap (2:ℕ) 3) ul) from rfl,
        RVFXZBU_p14 (i := 4) (by simp) hs hp hb hperm hfix]

private theorem p25h4_azim0_of_affGe {v0 v1 w z : V3} (hw : ¬ Collinear3 v0 v1 w)
    (hv0v1 : v0 ≠ v1) (hw0 : w ≠ v0) (hw1 : w ≠ v1) (t1 t2 t3 : ℝ) (ht3 : 0 ≤ t3)
    (hsum : t1 + t2 + t3 = 1) (hz : z = t1 • v0 + t2 • v1 + t3 • w) :
    azim v0 v1 w z = 0 := by
  by_cases hcolz : Collinear3 v0 v1 z
  · unfold azim
    exact if_pos (Or.inr hcolz)
  · have ht3pos : 0 < t3 := by
      by_contra hle
      have ht3z : t3 = 0 := le_antisymm (not_lt.mp hle) ht3
      refine hcolz ?_
      have hz2 : z - v0 = t2 • (v1 - v0) := by
        rw [hz, ht3z, zero_smul, add_zero, show t1 = 1 - t2 from by linarith]
        module
      exact (collinear3_iff_smul (v := v0) (w := v1) (w1 := z)
        (Ne.symm hv0v1)).mpr ⟨t2, hz2⟩
    refine (azim_eq_zero_iff_alt hw hcolz).mpr ?_
    refine (affGt_pair_iff hv0v1 hw0 hw1).mpr ⟨t3, ht3pos, t2, ?_⟩
    rw [hz, show t1 = 1 - t2 - t3 from by linarith]
    module

private theorem p25h4_affGe22_coeffs {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hz : z ∈ affGe ({a, b} : Set V3) ({x, y} : Set V3)) :
    ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧ aa + bb + xx + yy = 1 ∧
      z = aa • a + bb • b + xx • x + yy • y := by
  obtain ⟨f, hfin, hval, hpos, hone⟩ := hz
  have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
    ext w
    simp only [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hT] at hval hone
  rw [Finset.sum_insert (by simp [hax, hay, hab]),
    Finset.sum_insert (by simp [hbx, hby]),
    Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hone
  refine ⟨f a, f b, f x, f y, hpos x (by simp), hpos y (by simp), by linarith, ?_⟩
  rw [hval]
  abel

private theorem p25h4_mem_affGt22 {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (aa bb xx yy : ℝ) (hxx : 0 < xx) (hyy : 0 < yy) (hsum : aa + bb + xx + yy = 1)
    (hz : z = aa • a + bb • b + xx • x + yy • y) :
    z ∈ affGt ({a, b} : Set V3) ({x, y} : Set V3) := by
  have hfin : (({a, b} : Set V3) ∪ ({x, y} : Set V3)).Finite :=
    ((Set.finite_singleton b).insert a).union ((Set.finite_singleton y).insert x)
  have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
    ext w
    simp only [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨fun w => if w = x then xx else if w = y then yy else
    if w = b then bb else aa, hfin, ?_, ?_, ?_⟩
  · rw [hT, hz, Finset.sum_insert (by simp [hax, hay, hab]),
      Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only
    rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
      if_neg (Ne.symm hxy)]
    simp only [if_true]
    abel
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw
    · rw [hw]
      show 0 < (if x = x then xx else if x = y then yy else
        if x = b then bb else aa)
      rw [if_pos (rfl : x = x)]
      exact hxx
    · rw [hw]
      show 0 < (if y = x then xx else if y = y then yy else
        if y = b then bb else aa)
      rw [if_neg (Ne.symm hxy), if_pos (rfl : y = y)]
      exact hyy
  · rw [hT, Finset.sum_insert (by simp [hax, hay, hab]),
      Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only
    rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
      if_neg (Ne.symm hxy)]
    simp only [if_true]
    linarith

private theorem p25h4_affGe22_subset_wedgeGe (u0 u1 w1 w2 : V3)
    (hw1 : ¬ Collinear3 u0 u1 w1) (hw2 : ¬ Collinear3 u0 u1 w2)
    (hpos : 0 < azim u0 u1 w1 w2) (hpi : azim u0 u1 w1 w2 < Real.pi) :
    affGe ({u0, u1} : Set V3) ({w1, w2} : Set V3) ⊆ wedgeGe u0 u1 w1 w2 := by
  have hu0u1 : u0 ≠ u1 := fun he => hw1 (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ u0 := fun he => hw1 (collinear3_pair_left he)
  have hw1v1 : w1 ≠ u1 := fun he => hw1 (collinear3_pair_right he)
  have hw2v0 : w2 ≠ u0 := fun he => hw2 (collinear3_pair_left he)
  have hw2v1 : w2 ≠ u1 := fun he => hw2 (collinear3_pair_right he)
  have hw1w2 : w1 ≠ w2 := by
    intro he
    subst he
    rw [azim_self] at hpos
    exact lt_irrefl 0 hpos
  intro z hz
  obtain ⟨aa, bb, xx, yy, hxx0, hyy0, hone, hzy⟩ :=
    p25h4_affGe22_coeffs hu0u1 hw1w2 (Ne.symm hw1v0) (Ne.symm hw2v0) (Ne.symm hw1v1)
      (Ne.symm hw2v1) hz
  rw [wedgeGe, Set.mem_setOf_eq]
  by_cases hyyz : yy = 0
  ·
    have hzy0 : z = aa • u0 + bb • u1 + xx • w1 := by
      rw [hyyz] at hzy
      simpa using hzy
    have hz0 : azim u0 u1 w1 z = 0 :=
      p25h4_azim0_of_affGe hw1 hu0u1 hw1v0 hw1v1 aa bb xx hxx0
        (by rw [hyyz] at hone; linarith) hzy0
    refine ⟨azim_nonneg u0 u1 w1 z, ?_⟩
    rw [hz0]
    exact azim_nonneg u0 u1 w1 w2
  ·
    have hyypos : 0 < yy := lt_of_le_of_ne hyy0 (Ne.symm hyyz)
    by_cases hxxz : xx = 0
    ·
      have haa : aa = 1 - bb - yy := by rw [hxxz] at hone; linarith
      have hzy2 : z - u0 = yy • (w2 - u0) + bb • (u1 - u0) := by
        rw [hzy, hxxz, haa]
        module
      have hzGt : z ∈ affGt ({u0, u1} : Set V3) ({w2} : Set V3) :=
        (affGt_pair_iff hu0u1 hw2v0 hw2v1).mpr ⟨yy, hyypos, bb, hzy2⟩
      have hncz : ¬ Collinear3 u0 u1 z := by
        intro hcol
        obtain ⟨t, ht⟩ :=
          (collinear3_iff_smul (v := u0) (w := u1) (w1 := z) (Ne.symm hu0u1)).mp hcol
        rw [hzy2] at ht
        have hstep : yy • (w2 - u0) = ((t - bb) • (u1 - u0) : V3) := by
          rw [sub_smul]
          linear_combination (norm := module) ht
        have h5 : yy • (w2 - u0) = yy • (((t - bb) / yy) • (u1 - u0) : V3) := by
          rw [smul_smul, mul_comm yy ((t - bb) / yy),
            div_mul_cancel₀ (t - bb) (ne_of_gt hyypos)]
          exact hstep
        have h6 : (w2 - u0 : V3) = ((t - bb) / yy) • (u1 - u0) :=
          smul_right_injective _ (ne_of_gt hyypos) h5
        exact hw2 ((collinear3_iff_smul (v := u0) (w := u1) (w1 := w2)
          (Ne.symm hu0u1)).mpr ⟨(t - bb) / yy, h6⟩)
      exact ⟨azim_nonneg u0 u1 w1 z,
        le_of_eq ((azim_eq_azim_iff_alt hw1 hncz hw2).mpr hzGt)⟩
    ·
      have hzGt : z ∈ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) :=
        p25h4_mem_affGt22 hu0u1 hw1w2 (Ne.symm hw1v0) (Ne.symm hw2v0) (Ne.symm hw1v1)
          (Ne.symm hw2v1) aa bb xx yy (lt_of_le_of_ne hxx0 (Ne.symm hxxz)) hyypos hone hzy
      have hzW : z ∈ Kepler.Geom.wedge u0 u1 w1 w2 := by
        rw [wedge_eq_affGt hw1 hw2 hpos hpi]
        exact hzGt
      exact WEDGE_SUBSET_WEDGE_GE u0 u1 w1 w2 hzW

theorem p25h4_coplanar_hull_null {t : Set V3} (hcop : Coplanar t) :
    nullSet (convexHull ℝ t) := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hsub : (affineSpan ℝ t : Set V3) ⊆ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) :=
    affineSpan_le_of_subset_coe hsp
  exact measure_mono_null ((convexHull_subset_affineSpan (s := t)).trans hsub)
    (Measure.addHaar_affineSubspace volume
      (affineSpan ℝ ({u, v, w} : Set V3)) (p25_affineSpan_three_ne_top u v w))

private theorem p25h4_wedge_ge_almost_disjoint (u0 u1 v1 v2 : V3)
    (h1 : ¬ Collinear3 u0 u1 v1) (h2 : ¬ Collinear3 u0 u1 v2) :
    wedgeGe u0 u1 v1 v2 ∩ wedgeGe u0 u1 v2 v1 ⊆
      affGe ({u0, u1} : Set V3) ({v1} : Set V3) ∪
        affGe ({u0, u1} : Set V3) ({v2} : Set V3) := by
  have hu1u0 : u1 ≠ u0 := fun he => h1 (collinear3_of_eq he)
  intro z hz
  obtain ⟨ha1, ha2⟩ := hz
  simp only [wedgeGe, Set.mem_setOf_eq] at ha1 ha2

  have hzeroL : azim u0 u1 v1 z = 0 → z ∈ affGe ({u0, u1} : Set V3) ({v1} : Set V3) :=
    fun h0 => by
      by_cases hcolz : Collinear3 u0 u1 z
      · exact p25w5_collinear3_line_affGe hcolz h1
      · exact p25w5_affGt_le_affGe _ _ ((azim_eq_zero_iff_alt h1 hcolz).mp h0)
  have hzeroR : azim u0 u1 v2 z = 0 → z ∈ affGe ({u0, u1} : Set V3) ({v2} : Set V3) :=
    fun h0 => by
      by_cases hcolz : Collinear3 u0 u1 z
      · exact p25w5_collinear3_line_affGe hcolz h2
      · exact p25w5_affGt_le_affGe _ _ ((azim_eq_zero_iff_alt h2 hcolz).mp h0)
  by_cases hcolz : Collinear3 u0 u1 z
  · exact Or.inl (hzeroL (by rw [azim, if_pos (Or.inr hcolz)]))
  by_cases hθ0 : azim u0 u1 v1 v2 = 0
  · refine Or.inl (hzeroL (le_antisymm ?_ (azim_nonneg u0 u1 v1 z)))
    exact le_trans ha1.2 (by rw [hθ0])
  by_cases hφ0 : azim u0 u1 v1 z = 0
  · exact Or.inl (hzeroL hφ0)
  by_cases hψ0 : azim u0 u1 v2 z = 0
  · exact Or.inr (hzeroR hψ0)

  have hcomplC : azim u0 u1 z v1 = 2 * Real.pi - azim u0 u1 v1 z := by
    rw [azim_compl h1 hcolz, if_neg hφ0]
  have hcomplD : azim u0 u1 z v2 = 2 * Real.pi - azim u0 u1 v2 z := by
    rw [azim_compl h2 hcolz, if_neg hψ0]
  have hcomplDC : azim u0 u1 v2 v1 = 2 * Real.pi - azim u0 u1 v1 v2 := by
    rw [azim_compl h1 h2, if_neg hθ0]
  by_cases hle : azim u0 u1 z v2 ≤ azim u0 u1 z v1
  ·
    have hfan := sum4_azim_fan hu1u0 hcolz h2 h1 hle
    rw [hcomplC, hcomplD, hcomplDC] at hfan
    have hz0 : azim u0 u1 v1 z = 0 := by linarith
    exact absurd hz0 hφ0
  ·
    have hfan := sum4_azim_fan hu1u0 hcolz h1 h2 (le_of_lt (lt_of_not_ge hle))
    rw [hcomplD, hcomplC] at hfan
    have hz0 : azim u0 u1 v2 z = 0 := by linarith
    exact absurd hz0 hψ0

theorem MCELL4_AZIM_LT_PI (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) < Real.pi := by

  have hcv := MCELL4_CONVEX_HULL V ul hp hs hb hnn
  have hfi := MCELL4_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hnc1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f i) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f (i + 1)) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f (i + 1) hp hs hr
  have hkey : azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ≠ Real.pi ∧
      ¬ (Real.pi < azim (elV ul 0) (elV ul 1) (f i) (f (i + 1))) := by
    constructor
    · intro heq
      have hcop : Coplanar ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3) :=
        AZIM_EQ_0_PI_IMP_COPLANAR _ _ _ _ (Or.inr heq)
      refine hnn ?_
      rw [hfi]
      exact p25h4_coplanar_hull_null hcop
    · intro hpi
      have hA0 : 0 < azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
        linarith [azim_nonneg (elV ul 0) (elV ul 1) (f i) (f (i + 1)), hpi,
          Real.pi_pos]
      have hsum := AZIM_POS_IMP_SUM_2PI_ALT _ _ _ _ hA0
      have hrevpos : 0 < azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i) := by
        rw [show azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i)
          = 2 * Real.pi - azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) from by linarith]
        linarith [azim_lt_two_pi (elV ul 0) (elV ul 1) (f i) (f (i + 1))]
      have hrevpi : azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i) < Real.pi := by
        rw [show azim (elV ul 0) (elV ul 1) (f (i + 1)) (f i)
          = 2 * Real.pi - azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) from by linarith]
        linarith
      have h4 := CONVEX_HULL_4_SUBSET_AFF_GE_2_2 (elV ul 0) (elV ul 1) (f i) (f (i + 1))
      have h4' : (convexHull ℝ ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3)) ⊆
          affGe ({elV ul 0, elV ul 1} : Set V3) ({f (i + 1), f i} : Set V3) := by
        rw [Set.pair_comm (f (i + 1)) (f i)]
        exact h4
      have hsub2 : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f (i + 1)) (f i) := by
        rw [hfi]
        exact h4'.trans (p25h4_affGe22_subset_wedgeGe _ _ _ _ hnc2 hnc1 hrevpos hrevpi)
      have hunion : mcell4 V ul ⊆ affGe ({elV ul 0, elV ul 1} : Set V3) ({f i} : Set V3) ∪
          affGe ({elV ul 0, elV ul 1} : Set V3) ({f (i + 1)} : Set V3) := fun z hz =>
        p25h4_wedge_ge_almost_disjoint _ _ _ _ hnc1 hnc2 ⟨hw hz, hsub2 hz⟩
      exact hnn (measure_mono_null hunion
        (measure_union_null (NULLSET_AFF_2_1 _ _ _) (NULLSET_AFF_2_1 _ _ _)))
  exact lt_of_le_of_ne (le_of_not_gt hkey.2) hkey.1

theorem MCELL4_DIHX_AZIM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    dihX V (mcell4 V ul) (elV ul 0, elV ul 1) =
      azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by

  have hnc1 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f i) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f i hp hs hr
  have hnc2 : ¬ Collinear3 (elV ul 0) (elV ul 1) (f (i + 1)) :=
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f (i + 1) hp hs hr
  have hlt : azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) < Real.pi :=
    MCELL4_AZIM_LT_PI V ul w0 n f i hp hs hr hb hnc hn hnn hw

  have hbarFI := MCELL4_BARV_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hX4 : mcell4 V ul = mcell 4 V [elV ul 0, elV ul 1, f i, f (i + 1)] := by
    rw [hbarFI.2, BumpP4.MCELL4]
  have hD1 := (DIHX_DIH_Y_lemma V (mcell4 V ul) [elV ul 0, elV ul 1, f i, f (i + 1)]
      (elV ul 0) (elV ul 1) (f i) (f (i + 1)) 4
      (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (f i))
      (dist (elV ul 0) (f (i + 1))) (dist (f i) (f (i + 1)))
      (dist (elV ul 1) (f (i + 1))) (dist (elV ul 1) (f i)) hs hp hbarFI.1
      (by norm_num) hX4 hnn rfl rfl rfl rfl rfl rfl rfl).1

  have hD2 := DIHV_EQ_DIH_Y_4PT_B (elV ul 0) (elV ul 1) (f i) (f (i + 1)) hnc1 hnc2
  have hD3 := azim_dihv_same hnc1 hnc2 hlt
  rw [hD1, ← hD2, ← hD3]

theorem LEAF_RANK_HAS_SIZE (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : n ≠ 0) (hp : Packing V) (hs : saturated V) (hr : leaf_rank V ul w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    HasSizeP25 (s_leaf V ul) n := by
  have hper : periodic f n := LEAF_RANK_PERIODIC V ul w0 n f hr
  have himg : f '' {i : ℕ | i < n} = s_leaf V ul := by
    rw [PERIODIC_IMAGE hn hper]
    exact hr.1
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact (Set.finite_Iio n).image f
  · have hinj : Set.InjOn f {i : ℕ | i < n} := by
      intro i hi j hj hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact absurd (hr.2.2 i j hi hj hlt) (by rw [← hij]; exact lt_irrefl _)
      · exact heq
      · exact absurd (hr.2.2 j i hj hi hgt) (by rw [hij]; exact lt_irrefl _)
    rw [← himg, Set.InjOn.ncard_image hinj]
    exact Set.ncard_Iio_nat n

private theorem p25_sum_le_of_subset {α : Type*} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) (hsub : s ⊆ t) (f : α → ℝ)
    (hnn : ∀ a ∈ t, 0 ≤ f a) : setSum s f ≤ setSum t f := by
  unfold setSum
  rw [dif_pos hs, dif_pos ht]
  have hss : hs.toFinset ⊆ ht.toFinset := fun a ha =>
    (Set.Finite.mem_toFinset ht).mpr (hsub ((Set.Finite.mem_toFinset hs).mp ha))
  have hsplit : ∑ x ∈ ht.toFinset \ hs.toFinset, f x + ∑ x ∈ hs.toFinset, f x
      = ∑ x ∈ ht.toFinset, f x := Finset.sum_sdiff hss
  have hdiffnn : 0 ≤ ∑ x ∈ ht.toFinset \ hs.toFinset, f x :=
    Finset.sum_nonneg fun x hx => hnn x
      ((Set.Finite.mem_toFinset ht).mp (Finset.mem_sdiff.mp hx).1)
  linarith [hsplit, hdiffnn]

private theorem p25_setSum_pair {α : Type*} {a b : α} (hab : a ≠ b) (f : α → ℝ) :
    setSum {a, b} f = f a + f b := by
  have hfin : ({a, b} : Set α).Finite := Set.Finite.insert a (Set.finite_singleton b)
  have hI : hfin.toFinset = insert a ({(b : α)} : Finset α) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
  unfold setSum
  rw [dif_pos hfin, hI, Finset.sum_insert (fun hcon => hab (Finset.mem_singleton.mp hcon)),
    Finset.sum_singleton]

theorem MCELL4_FULL_WEDGE (V : Set V3) (X : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul)) (hm : X ∈ mcellSet V)
    (hX : X ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)))
    (he : {elV ul 0, elV ul 1} ∈ edgeX V X)
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    X = mcell4 V ul := by
  classical
  have hm0 := hm
  simp only [mcellSet, Set.mem_setOf_eq] at hm
  obtain ⟨k, ul', hXk, hbul'⟩ := hm
  by_contra hne

  rcases Nat.lt_or_ge k 2 with hkle | _
  · have hempt : edgeX V (mcell k V ul') = ∅ :=
      BumpP4.EDGE_IMP_K2 V ul' k hs hp hbul' (by omega)
    rw [hXk, hempt] at he
    exact Set.notMem_empty _ he

  have h04 : (0 : ℕ) < ul.length := by have := hb.1; omega
  have h14 : (1 : ℕ) < ul.length := by have := hb.1; omega
  have hmem0 : elV ul 0 ∈ setOfList ul := by
    show ul.getD 0 0 ∈ ul
    rw [List.getD_eq_getElem _ _ h04]
    exact List.getElem_mem h04
  have hmem1 : elV ul 1 ∈ setOfList ul := by
    show ul.getD 1 0 ∈ ul
    rw [List.getD_eq_getElem _ _ h14]
    exact List.getElem_mem h14
  have hms : ∀ j, f j ∈ s_leaf V [elV ul 0, elV ul 1] := by
    intro j
    have h1 : f j ∈ f '' (Set.univ : Set ℕ) := ⟨j, Set.mem_univ _, rfl⟩
    rw [hr.1] at h1
    exact h1
  have hnz := LEAF_RANK_AZIM_NZ V [elV ul 0, elV ul 1] w0 n f i hs hp hr hn hnc
  have hvne : f i ≠ f (i + 1) := by
    intro hcon
    rw [hcon] at hnz
    exact hnz (azim_self _ _ _)
  have hsize : HasSizeP25 (s_leaf V [elV ul 0, elV ul 1]) n :=
    LEAF_RANK_HAS_SIZE V [elV ul 0, elV ul 1] w0 n f (by omega) hp hs hr hnc
  have hreu : setSum
      {Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
        Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))}
      (fun Y => dihX V Y (elV ul 0, elV ul 1)) =
      azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) :=
    LEAF_RANK_REUHADY V [elV ul 0, elV ul 1] w0 n f i hn hp hs hsize hnc hr
  have hM4in : mcell4 V ul ∈ {Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} :=
    ⟨⟨4, ul, BumpP4.MCELL4 V ul, hb⟩,
      (BumpP4.MCELL4_EDGE V ul (elV ul 0) (elV ul 1) hp hs hnn hb).2
        ⟨ne₁₂_of_not_collinear hnc, fun z hz => by
          rcases Set.mem_insert_iff.mp hz with rfl | hz2
          · exact hmem0
          · rcases Set.mem_singleton_iff.mp hz2 with rfl
            exact hmem1⟩,
      hw⟩
  have hAfin : ({Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
      Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} : Set (Set V3)).Finite :=
    Set.Finite.subset
      (FINITE_EDGE_X2 V {elV ul 0, elV ul 1} (elV ul 0) (elV ul 1) hp hs rfl)
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hle0 : dihX V X (elV ul 0, elV ul 1) ≤ 0 := by
    have hchain := p25_sum_le_of_subset
      (s := ({X, mcell4 V ul} : Set (Set V3)))
      (t := {Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
        Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))})
      (Set.Finite.insert X (Set.finite_singleton (mcell4 V ul))) hAfin
      (fun z hz => by
        rcases Set.mem_insert_iff.mp hz with rfl | hz2
        · exact ⟨hm0, he, hX⟩
        · rcases Set.mem_singleton_iff.mp hz2 with rfl
          exact hM4in)
      (fun Y => dihX V Y (elV ul 0, elV ul 1))
      (fun z _ => (DIHX_RANGE V z (elV ul 0) (elV ul 1)).1)
    rw [p25_setSum_pair hne (fun Y => dihX V Y (elV ul 0, elV ul 1)), hreu,
      MCELL4_DIHX_AZIM V ul w0 n f i hp hs hr hb hnc hn hnn hw] at hchain
    linarith

  rcases Nat.lt_or_ge k 3 with hk3 | hk3ge
  · have hk2 : k = 2 := by omega
    have hX2 : X = mcell2 V ul' := by
      rw [hk2] at hXk
      exact hXk.trans (BumpP4.MCELL2 V ul').symm
    have he' : {elV ul 0, elV ul 1} ∈ edgeX V (mcell2 V ul') := by
      rw [← hX2]; exact he
    obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL2_EDGE_FIRST hs hp hbul' he'
    have e0 : elV vl 0 = elV ul 0 := hu0.symm
    have e1 : elV vl 1 = elV ul 1 := hu1.symm
    have hpairv : ({elV vl 0, elV vl 1} : Set V3) = ({elV ul 0, elV ul 1} : Set V3) := by
      rw [e0, e1]
    have hpairP : (elV ul 0, elV ul 1) = (elV vl 0, elV vl 1) := by rw [e0, e1]
    have hev : {elV vl 0, elV vl 1} ∈ edgeX V (mcell2 V vl) := by
      rw [hpairv, ← hxv]; exact he'
    have hpos : 0 < dihX V X (elV ul 0, elV ul 1) := by
      rw [hX2, hxv, hpairP]
      exact MCELL2_DIHX_POS V (mcell2 V vl) vl hs hp hbv rfl hev
    exact absurd hpos (not_lt.mpr hle0)

  rcases Nat.lt_or_ge k 4 with hk4 | hk4ge
  · have hk3 : k = 3 := by omega
    have hX3 : X = mcell3 V ul' := by
      rw [hk3] at hXk
      exact hXk.trans (BumpP4.MCELL3 V ul').symm
    have he' : {elV ul 0, elV ul 1} ∈ edgeX V (mcell3 V ul') := by
      rw [← hX3]; exact he
    obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL3_EDGE_FIRST hs hp hbul' he'
    have e0 : elV vl 0 = elV ul 0 := hu0.symm
    have e1 : elV vl 1 = elV ul 1 := hu1.symm
    have hpairv : ({elV vl 0, elV vl 1} : Set V3) = ({elV ul 0, elV ul 1} : Set V3) := by
      rw [e0, e1]
    have hpairP : (elV ul 0, elV ul 1) = (elV vl 0, elV vl 1) := by rw [e0, e1]
    have hev : {elV vl 0, elV vl 1} ∈ edgeX V (mcell3 V vl) := by
      rw [hpairv, ← hxv]; exact he'
    have hpos : 0 < dihX V X (elV ul 0, elV ul 1) := by
      rw [hX3, hxv, hpairP]
      exact MCELL3_DIHX_POS V (mcell3 V vl) vl hs hp hbv rfl hev
    exact absurd hpos (not_lt.mpr hle0)

  have hX4ge : mcell k V ul' = mcell4 V ul' := by
    unfold mcell
    split_ifs with h0 h1 h2 h3
    · omega
    · omega
    · omega
    · omega
    · rfl
  have hX4 : X = mcell4 V ul' := hXk.trans hX4ge
  have he4 : {elV ul 0, elV ul 1} ∈ edgeX V (mcell4 V ul') := by
    rw [← hX4]; exact he
  have hnn4 : ¬ nullSet (mcell4 V ul') := by
    intro hnull
    rw [BumpP4.MCELL4] at hnull
    have hempt := BumpP4.RIJRIED V ul' 4 hnull
    rw [← BumpP4.MCELL4] at hempt
    rw [hempt] at he4
    exact Set.notMem_empty _ he4
  obtain ⟨vl, hbv, hu0, hu1, hxv⟩ := MCELL4_EDGE_FIRST hs hp hbul' he4
  have e0 : elV vl 0 = elV ul 0 := hu0.symm
  have e1 : elV vl 1 = elV ul 1 := hu1.symm
  have hnnv : ¬ nullSet (mcell4 V vl) := by rw [← hxv]; exact hnn4
  have hstem : [elV vl 0, elV vl 1] = [elV ul 0, elV ul 1] := by rw [e0, e1]
  have hrvl : leaf_rank V [elV vl 0, elV vl 1] w0 n f := by rw [hstem]; exact hr
  have hncvl : ¬ Collinear3 (elV vl 0) (elV vl 1) w0 := by rw [e0, e1]; exact hnc
  have hw4 : mcell4 V ul' ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
    rw [← hX4]; exact hX
  have hwv : mcell4 V vl ⊆ wedgeGe (elV vl 0) (elV vl 1) (f i) (f (i + 1)) := by
    rw [e0, e1, ← hxv]; exact hw4
  have hfiul := MCELL4_FI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hfivl := MCELL4_FI V vl w0 n f i hp hs hrvl hbv hncvl hn hnnv hwv
  have hset : ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3)
      = ({elV ul 0, elV ul 1, f i, f (i + 1)} : Set V3) := by
    rw [e0, e1]
  have hkey : mcell4 V vl = mcell4 V ul := by rw [hfivl, hfiul, hset]
  exact hne (hX4.trans (hxv.trans hkey))

private theorem p25r_list4_nodup {ul : List V3} (hlen : ul.length = 4)
    (hc : Set.ncard (setOfList ul) = 4) : ul.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hcard : Nat.card (setOfList ul) = ul.length := by
    rw [Nat.card_coe_set_eq, hc, hlen]
  have hdist := CARD_SET_OF_LIST_EQ_LENGTH_IMP_ALL_DISTINCT ul hcard i.1 j.1 i.2 j.2
    (fun h => hne (Fin.ext h))
  apply hdist
  show elV ul i.1 = elV ul j.1
  have hij' : ul[i.1] = ul[j.1] := hij
  simp only [elV, List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]
  exact hij'

private theorem p25r_getD_mem {l : List V3} {j : ℕ} (hj : j < l.length) :
    l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

private theorem p25r_getD_idxOf {l : List V3} {x : V3} (hx : x ∈ l) :
    l.getD (l.idxOf x) 0 = x := by
  have hlt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  rw [List.getD_eq_getElem _ _ hlt]
  exact List.getElem_idxOf hlt

private theorem p25r_idxOf_getD {l : List V3} (hn : l.Nodup) {j : ℕ}
    (hj : j < l.length) : l.idxOf (l.getD j 0) = j := by
  have hmem : l.getD j 0 ∈ l := p25r_getD_mem hj
  have hlt : l.idxOf (l.getD j 0) < l.length := List.idxOf_lt_length_iff.mpr hmem
  have he : l[l.idxOf (l.getD j 0)] = l[j] := by
    rw [List.getElem_idxOf hlt, List.getD_eq_getElem _ _ hj]
  exact (hn.getElem_inj_iff (hi := hlt) (hj := hj)).mp he

private noncomputable def p25r_idxMap (ul vl : List V3) (j : ℕ) : ℕ :=
  if j < 4 then vl.idxOf (ul.getD j 0) else j

private noncomputable def p25r_idxMapInv (ul vl : List V3) (j : ℕ) : ℕ :=
  if j < 4 then ul.idxOf (vl.getD j 0) else j

private theorem p25r_idxMap_lt (ul vl : List V3) (hul : ul.length = 4)
    (hvl : vl.length = 4) (hset : setOfList ul = setOfList vl)
    {j : ℕ} (hj : j < 4) : p25r_idxMap ul vl j < 4 := by
  have hmem : ul.getD j 0 ∈ vl := by
    have h1 : ul.getD j 0 ∈ setOfList vl := by
      rw [← hset]
      exact p25r_getD_mem (by rw [hul]; exact hj)
    exact h1
  have hlt : vl.idxOf (ul.getD j 0) < vl.length := List.idxOf_lt_length_iff.mpr hmem
  have hmap : p25r_idxMap ul vl j = vl.idxOf (ul.getD j 0) := by
    unfold p25r_idxMap
    rw [if_pos hj]
  rw [hmap]
  simpa [hvl] using hlt

private theorem p25r_idxMapInv_comp (ul vl : List V3) (hul : ul.length = 4)
    (hvl : vl.length = 4) (hset : setOfList ul = setOfList vl) (hnu : ul.Nodup)
    (hnv : vl.Nodup) : ∀ j, p25r_idxMapInv ul vl (p25r_idxMap ul vl j) = j := by
  intro j
  by_cases hj : j < 4
  · have hmem : ul.getD j 0 ∈ vl := by
      have h1 : ul.getD j 0 ∈ setOfList vl := by
        rw [← hset]
        exact p25r_getD_mem (by rw [hul]; exact hj)
      exact h1
    have hlt : vl.idxOf (ul.getD j 0) < 4 := by
      simpa [hvl] using List.idxOf_lt_length_iff.mpr hmem
    have hf : p25r_idxMap ul vl j = vl.idxOf (ul.getD j 0) := by
      unfold p25r_idxMap
      rw [if_pos hj]
    rw [hf]
    have hq : p25r_idxMapInv ul vl (vl.idxOf (ul.getD j 0))
        = ul.idxOf (vl.getD (vl.idxOf (ul.getD j 0)) 0) := by
      unfold p25r_idxMapInv
      rw [if_pos hlt]
    rw [hq, p25r_getD_idxOf hmem]
    exact p25r_idxOf_getD hnu (by rw [hul]; exact hj)
  · have hf : p25r_idxMap ul vl j = j := by
      unfold p25r_idxMap
      rw [if_neg hj]
    rw [hf]
    unfold p25r_idxMapInv
    rw [if_neg hj]

private theorem p25r_idxMap_comp (ul vl : List V3) (hul : ul.length = 4)
    (hvl : vl.length = 4) (hset : setOfList ul = setOfList vl) (hnu : ul.Nodup)
    (hnv : vl.Nodup) : ∀ j, p25r_idxMap ul vl (p25r_idxMapInv ul vl j) = j := by
  intro j
  by_cases hj : j < 4
  · have hmem : vl.getD j 0 ∈ ul := by
      have h1 : vl.getD j 0 ∈ setOfList ul := by
        rw [hset]
        exact p25r_getD_mem (by rw [hvl]; exact hj)
      exact h1
    have hlt : ul.idxOf (vl.getD j 0) < 4 := by
      simpa [hul] using List.idxOf_lt_length_iff.mpr hmem
    have hg : p25r_idxMapInv ul vl j = ul.idxOf (vl.getD j 0) := by
      unfold p25r_idxMapInv
      rw [if_pos hj]
    rw [hg]
    have hf : p25r_idxMap ul vl (ul.idxOf (vl.getD j 0))
        = vl.idxOf (ul.getD (ul.idxOf (vl.getD j 0)) 0) := by
      unfold p25r_idxMap
      rw [if_pos hlt]
    rw [hf, p25r_getD_idxOf hmem]
    exact p25r_idxOf_getD hnv (by rw [hvl]; exact hj)
  · have hg : p25r_idxMapInv ul vl j = j := by
      unfold p25r_idxMapInv
      rw [if_neg hj]
    rw [hg]
    unfold p25r_idxMap
    rw [if_neg hj]

private theorem p25r_mcell4_reparam (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hc : Set.ncard (setOfList ul) = 4)
    (hs' : setOfList ul = setOfList vl) (hl4 : vl.length = 4)
    (hnn : ¬ nullSet (mcell4 V ul)) (hb : barV V 3 ul) :
    mcell4 V ul = mcell4 V vl ∧ barV V 3 vl := by
  have hul : ul.length = 4 := hb.1
  have hnu : ul.Nodup := p25r_list4_nodup hul hc
  have hnv : vl.Nodup := p25r_list4_nodup hl4 (by rw [← hs']; exact hc)
  have hgf := p25r_idxMapInv_comp ul vl hul hl4 hs' hnu hnv
  have hfg := p25r_idxMap_comp ul vl hul hl4 hs' hnu hnv
  let p : Equiv.Perm ℕ := Equiv.ofBijective (p25r_idxMap ul vl)
    ⟨fun a b hab => by rw [← hgf a, hab, hgf b],
     fun b => ⟨p25r_idxMapInv ul vl b, hfg b⟩⟩
  have hp_apply : ∀ j, p j = p25r_idxMap ul vl j := fun j => rfl
  have hperm : permutes p (Set.Icc 0 3) := by
    intro x
    rw [hp_apply x]
    by_cases hx : x < 4
    · have hlt := p25r_idxMap_lt ul vl hul hl4 hs' hx
      constructor
      · intro _
        exact ⟨by omega, by omega⟩
      · intro _
        exact ⟨by omega, by omega⟩
    · have hx' : p25r_idxMap ul vl x = x := by
        unfold p25r_idxMap
        rw [if_neg hx]
      rw [hx']
  have hfix : ∀ j, 4 ≤ j → p j = j := by
    intro j hj
    rw [hp_apply j]
    unfold p25r_idxMap
    rw [if_neg (by omega)]
  have hsymm : ∀ i, p.symm i = p25r_idxMapInv ul vl i := by
    intro i
    exact (Equiv.symm_apply_eq p).mpr (hfg i).symm
  have hqget : ∀ i, i < 4 → ul.getD (p25r_idxMapInv ul vl i) 0 = vl.getD i 0 := by
    intro i hi
    have hq : p25r_idxMapInv ul vl i = ul.idxOf (vl.getD i 0) := by
      unfold p25r_idxMapInv
      rw [if_pos hi]
    rw [hq]
    exact p25r_getD_idxOf (by
      have h1 : vl.getD i 0 ∈ setOfList ul := by
        rw [hs']
        exact p25r_getD_mem (by rw [hl4]; exact hi)
      exact h1)
  have hleft : leftActionList p ul = vl := by
    rw [leftActionList, hul, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [hsymm 0, hsymm 1, hsymm 2, hsymm 3]
    have hdef : (default : V3) = 0 := rfl
    rw [hdef]
    rw [hqget 0 (by norm_num), hqget 1 (by norm_num),
      hqget 2 (by norm_num), hqget 3 (by norm_num)]
    exact (p25_list4_eq vl hl4).symm
  have hlt : Kepler.Text.hl ul < Real.sqrt 2 := by
    by_contra hcon
    apply hnn
    show MeasureTheory.volume (mcell4 V ul) = 0
    unfold mcell4
    rw [if_neg hcon]
    exact measure_empty
  have hhl : Kepler.Text.hl vl = Kepler.Text.hl ul := by
    unfold Kepler.Text.hl
    rw [hs']
  have hmc : mcell4 V ul = mcell4 V vl := by
    unfold mcell4
    rw [if_pos hlt, if_pos (by rw [hhl]; exact hlt), hs']
  have hne4 : mcell 4 V ul ≠ ∅ := by
    intro h0
    apply hnn
    have h0' : mcell4 V ul = ∅ := by
      rw [show mcell 4 V ul = mcell4 V ul from rfl] at h0
      exact h0
    rw [h0']
    exact measure_empty
  have hbarv : barV V 3 vl :=
    QZKSYKG1 (V := V) (ul := ul) (vl := vl) (k := 4) (p := p)
      hs hp hb (by norm_num) hne4 hperm hfix hleft.symm
  exact ⟨hmc, hbarv⟩

theorem MCELL4_REPARAM (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hc : Set.ncard (setOfList ul) = 4)
    (hs' : setOfList ul = setOfList vl) (hl : vl.length = 4)
    (hnn : ¬ nullSet (mcell4 V ul)) (hb : barV V 3 ul) :
    mcell4 V ul = mcell4 V vl ∧ barV V 3 vl := by
  exact p25r_mcell4_reparam V ul vl hp hs hc hs' hl hnn hb

private theorem p25w3_setSum_sing {α : Type*} {c : α} (g : α → ℝ) :
    setSum ({c} : Set α) g = g c := by
  unfold setSum
  have hI : (Set.finite_singleton c).toFinset = ({c} : Finset α) := by
    ext z
    simp [Set.Finite.mem_toFinset]
  rw [dif_pos (Set.finite_singleton c), hI, Finset.sum_singleton]

theorem p25w3_setSum_congr {α : Type*} {s t : Set α} {g : α → ℝ} (h : s = t) :
    setSum s g = setSum t g := by
  unfold setSum
  rw [h]

theorem p25w3_dist_of_pair {a b c d : V3}
    (h : ({a, b} : Set V3) = ({c, d} : Set V3)) : dist a b = dist c d := by
  have hp := Set.pair_eq_pair_iff.mp h
  rcases hp with hc | hc
  · rw [hc.1, hc.2]
  · rw [hc.1, hc.2]
    exact dist_comm d c

theorem MCELL4_GG (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hb : barV V 3 ul)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hX : mcell4 V ul = mcell4 V ul)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    gg_mcell V f (elV ul 0) (elV ul 1) i =
      gammaX V (mcell4 V ul) lmfun * criticalWeight V (mcell4 V ul) +
        betaBumpV1 V {elV ul 0, elV ul 1} (mcell4 V ul) := by

  have h04 : (0 : ℕ) < ul.length := by have := hb.1; omega
  have h14 : (1 : ℕ) < ul.length := by have := hb.1; omega
  have hmem0 : elV ul 0 ∈ setOfList ul := by
    show ul.getD 0 0 ∈ ul
    rw [List.getD_eq_getElem _ _ h04]
    exact List.getElem_mem h04
  have hmem1 : elV ul 1 ∈ setOfList ul := by
    show ul.getD 1 0 ∈ ul
    rw [List.getD_eq_getElem _ _ h14]
    exact List.getElem_mem h14
  have hm4 : mcell4 V ul ∈ mcellSet V := ⟨4, ul, BumpP4.MCELL4 V ul, hb⟩
  have he4 : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V (mcell4 V ul) :=
    (BumpP4.MCELL4_EDGE V ul (elV ul 0) (elV ul 1) hp hs hnn hb).2
      ⟨ne₁₂_of_not_collinear hnc, fun z hz => by
        rcases Set.mem_insert_iff.mp hz with rfl | hz2
        · exact hmem0
        · rcases Set.mem_singleton_iff.mp hz2 with rfl
          exact hmem1⟩
  unfold gg_mcell
  have hset : ({Y | Y ∈ mcellSet V ∧ {elV ul 0, elV ul 1} ∈ edgeX V Y ∧
        Y ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))} : Set (Set V3))
      = {mcell4 V ul} := by
    ext Y
    constructor
    · rintro ⟨hm, he, hsub⟩
      exact MCELL4_FULL_WEDGE V Y ul w0 n f i hp hs hr hb hnc hn hnn hm hsub he hw
    · rintro rfl
      exact ⟨hm4, he4, hw⟩
  rw [p25w3_setSum_congr hset, p25w3_setSum_sing]

theorem LEAF_RANK_S_LEAF (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hr : leaf_rank V ul w0 n f) : f i ∈ s_leaf V ul := by
  have h1 : f i ∈ f '' (univ : Set ℕ) := ⟨i, Set.mem_univ _, rfl⟩
  exact hr.1 ▸ h1

theorem CC_CELL_SUBSET_WEDGE (V : Set V3) (ul : List V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hn : 1 < n)
    (he : ({u0, u1} : Set V3) = {elV ul 0, elV ul 1})
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f j) (f (j + 1)) ∨
      ccCell V [u0, u1, f j] ⊆
        wedgeGe (elV ul 0) (elV ul 1) (f (j + (n - 1))) (f j) := by

  classical
  have hn0 : n ≠ 0 := by omega
  have h01 : elV ul 0 ≠ elV ul 1 := fun hcon => hnc (collinear3_of_eq hcon.symm)
  have hfmod : ∀ k, f (k % n) = f k := fun k => p25_f_mod hr.2.1 k
  have feq_of_mod : ∀ a b, a % n = b % n → f a = f b := by
    intro a b hab
    rw [← hfmod a, ← hfmod b, hab]
  have h1 : (j + 1) % n = (j % n + 1) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (1:ℕ) < n)]
  have h2 : (j + (n - 1)) % n = (j % n + (n - 1)) % n := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : (n:ℕ) - 1 < n)]
  obtain ⟨i, hi, hfji, he1, he2⟩ : ∃ i, i < n ∧ f j = f i ∧ f (j + 1) = f (i + 1) ∧
      f (j + (n - 1)) = f (i + (n - 1)) :=
    ⟨j % n, Nat.mod_lt _ (by omega), (hfmod j).symm,
      by rw [← hfmod (j + 1), ← hfmod (j % n + 1), ← h1],
      by rw [← hfmod (j + (n - 1)), ← hfmod (j % n + (n - 1)), ← h2]⟩
  rw [hfji, he1, he2]
  have hswap : (u0 = elV ul 0 ∧ u1 = elV ul 1) ∨ (u0 = elV ul 1 ∧ u1 = elV ul 0) := by
    have h0 : u0 = elV ul 0 ∨ u0 = elV ul 1 := by
      have hm : u0 ∈ ({u0, u1} : Set V3) := by simp
      rw [he] at hm
      simpa using hm
    have h1' : u1 = elV ul 0 ∨ u1 = elV ul 1 := by
      have hm : u1 ∈ ({u0, u1} : Set V3) := by simp
      rw [he] at hm
      simpa using hm
    rcases h0 with h0 | h0
    · rcases h1' with h1' | h1'
      ·
        exfalso
        rw [h0, h1'] at he
        have hm : elV ul 1 ∈ ({elV ul 0, elV ul 0} : Set V3) := by rw [he]; simp
        have h2m : elV ul 1 = elV ul 0 ∨ elV ul 1 ∈ ({elV ul 0} : Set V3) := hm
        rcases h2m with hcon | hcon
        · exact h01 hcon.symm
        · exact h01 (Set.mem_singleton_iff.1 hcon).symm
      · exact Or.inl ⟨h0, h1'⟩
    · rcases h1' with h1' | h1'
      · exact Or.inr ⟨h0, h1'⟩
      ·
        exfalso
        rw [h0, h1'] at he
        have hm : elV ul 0 ∈ ({elV ul 1, elV ul 1} : Set V3) := by rw [he]; simp
        have h2m : elV ul 0 = elV ul 1 ∨ elV ul 0 ∈ ({elV ul 1} : Set V3) := hm
        rcases h2m with hcon | hcon
        · exact h01 hcon
        · exact h01 (Set.mem_singleton_iff.1 hcon)

  have core : ∀ b b' : V3, leaf V [b, b', f i] →
      ({b, b'} : Set V3) = {elV ul 0, elV ul 1} →
      ccCell V [b, b', f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∨
        ccCell V [b, b', f i] ⊆
          wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by
    intro b b' hlL hbset
    have hcc := MCELL_IN_WEDGE V [elV ul 0, elV ul 1] w0 n f (ccCell V [b, b', f i]) hn hp hs
      (LEAF_RANK_HAS_SIZE V [elV ul 0, elV ul 1] w0 n f hn0 hp hs hr hnc) hnc hr
      (CC_CELL_IN_MCELL_SET hs hp hlL) (CC_CELL_NOT_NULLSET hp hs hlL)
      (by
        have hsE := STEM_EDGEX (V := V) (ul := [b, b', f i]) hp hs hlL
        rw [(EL_CC_UH (V := V) (ul := [b, b', f i]) hp hs hlL).1,
          (EL_CC_UH (V := V) (ul := [b, b', f i]) hp hs hlL).2.1] at hsE
        have hsE' : ({b, b'} : Set V3) ∈ edgeX V (ccCell V [b, b', f i]) := hsE
        rw [hbset] at hsE'
        exact hsE')
    have hu2 : f i ∈ ccCell V [b, b', f i] := by
      have h2u := U2_IN_CC_CELL (V := V) (ul := [b, b', f i]) hp hs hlL
      rw [(EL_CC_UH (V := V) (ul := [b, b', f i]) hp hs hlL).2.2] at h2u
      exact h2u
    obtain ⟨i', hi'', hsub⟩ := hcc
    rcases S_LEAF_IN_WEDGE_GE V [elV ul 0, elV ul 1] (f i) w0 n f i' i hp hs hr
        (s_leaf_leaf V [elV ul 0, elV ul 1] (f i)
          (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr)) hnc hn rfl hi
        (hsub hu2) with hcase | hcase
    ·
      left
      have hem : i % n = i' % n := by
        have haz := LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i i' hs hp hn0 hnc hr
        refine haz.1 ?_
        rw [hcase]
        exact azim_self _ _ _
      have hei : i = i' := by
        rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi''] at hem
        exact hem
      subst hei
      exact hsub
    ·
      right
      have hem : i % n = (i' + 1) % n := by
        have haz := LEAF_RANK_AZIM_INJ V [elV ul 0, elV ul 1] w0 n f i (i' + 1) hs hp hn0 hnc hr
        refine haz.1 ?_
        rw [hcase]
        exact azim_self _ _ _
      have hmod2 : i' % n = (i + (n - 1)) % n := by
        rcases Nat.lt_or_ge (i' + 1) n with hlt | hge
        · have hie : i = i' + 1 := by
            rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hlt] at hem
            exact hem
          rw [hie]
          have hsum : i' + 1 + (n - 1) = i' + n := by omega
          rw [hsum, Nat.add_mod_right]
        · have hi'last : i' = n - 1 := by omega
          have hie : i = 0 := by
            have hi1 : i' + 1 = n := by omega
            rw [Nat.mod_eq_of_lt hi, hi1, Nat.mod_self] at hem
            exact hem
          rw [hie, Nat.zero_add, hi'last]
      have heq2 : f (i + (n - 1)) = f i' := feq_of_mod _ _ hmod2.symm
      rw [← hcase] at hsub
      rw [heq2]
      exact hsub
  rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact core (elV ul 0) (elV ul 1)
      (s_leaf_leaf V [elV ul 0, elV ul 1] (f i)
        (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr)) rfl
  · exact core (elV ul 1) (elV ul 0)
      (ZASUVOR hp hs (s_leaf_leaf V [elV ul 0, elV ul 1] (f i)
        (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr))).1
      (by rw [Set.pair_comm])

theorem WEDGE_UNIQUE_CC_CELL (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f) (hn : 1 < n)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) :
    ¬ (ccCell V [elV ul 0, elV ul 1, f j] ⊆
          wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ∧
        ccCell V [elV ul 1, elV ul 0, f j] ⊆
          wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) := by

  intro hconj
  obtain ⟨hA, hB⟩ := hconj
  classical
  have h01 : elV ul 0 ≠ elV ul 1 := fun hcon => hnc (collinear3_of_eq hcon.symm)

  have core : ∀ u0 u1 : V3, ({u0, u1} : Set V3) = {elV ul 0, elV ul 1} →
      leaf V [u0, u1, f j] → ccKe V [u0, u1, f j] = 4 →
      ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) →
      ccCell V [u1, u0, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) →
      False := by
    intro u0 u1 hpair hlf hke4 hsub1 hsub2
    have hu01 : u0 ≠ u1 := by
      intro hcon
      have hm0 : elV ul 0 ∈ ({u0, u1} : Set V3) := by rw [hpair]; simp
      have hm1 : elV ul 1 ∈ ({u0, u1} : Set V3) := by rw [hpair]; simp
      subst hcon
      have k0 : elV ul 0 = u0 := by simpa using hm0
      have k1 : elV ul 1 = u0 := by simpa using hm1
      exact h01 (k0.trans k1.symm)
    have hleafB : leaf V [u1, u0, f j] := (ZASUVOR hp hs hlf).1

    obtain ⟨e0, e1, e2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f j]) hp hs hlf
    have g0 : (ccUh V [u0, u1, f j]).getD 0 0 = u0 := by rw [e0]; simp
    have g1 : (ccUh V [u0, u1, f j]).getD 1 0 = u1 := by rw [e1]; simp
    have hbaruh : barV V 3 (ccUh V [u0, u1, f j]) :=
      (Classical.choose_spec (cc_uh_exists V [u0, u1, f j])) hp hs hlf |>.1
    have hccA : ccCell V [u0, u1, f j] = mcell4 V (ccUh V [u0, u1, f j]) := by
      show mcell (ccKe V [u0, u1, f j]) V (ccUh V [u0, u1, f j]) = _
      rw [hke4]
      simp [mcell]
    have hnn : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f j])) := by
      rw [← hccA]
      exact CC_CELL_NOT_NULLSET hp hs hlf
    have hstemE : ({u0, u1} : Set V3) ∈ edgeX V (mcell4 V (ccUh V [u0, u1, f j])) := by
      have hsE := STEM_EDGEX (V := V) (ul := [u0, u1, f j]) hp hs hlf
      rw [hccA, g0, g1] at hsE
      exact hsE
    obtain ⟨vl, hbv, he0, he1, heq4⟩ := MCELL4_EDGE_FIRST (V := V)
      (ul := ccUh V [u0, u1, f j]) (u := elV ul 0) (v := elV ul 1) hs hp hbaruh
      (by rw [← hpair]; exact hstemE)

    have c0 : elV vl 0 = elV ul 0 := he0.symm
    have c1 : elV vl 1 = elV ul 1 := he1.symm
    have hrv : leaf_rank V [elV vl 0, elV vl 1] w0 n f := by rw [c0, c1]; exact hr
    have hncl : ¬ Collinear3 (elV vl 0) (elV vl 1) w0 := by rw [c0, c1]; exact hnc
    have hnnv : ¬ nullSet (mcell4 V vl) := by rw [← heq4]; exact hnn
    have hXv : ccCell V [u1, u0, f j] ⊆
        wedgeGe (elV vl 0) (elV vl 1) (f i) (f (i + 1)) := by
      rw [c0, c1]; exact hsub2
    have hEv : ({elV vl 0, elV vl 1} : Set V3) ∈ edgeX V (ccCell V [u1, u0, f j]) := by
      have hEB := STEM_EDGEX (V := V) (ul := [u1, u0, f j]) hp hs hleafB
      obtain ⟨f0, f1, -⟩ := EL_CC_UH (V := V) (ul := [u1, u0, f j]) hp hs hleafB
      have k0 : (ccUh V [u1, u0, f j]).getD 0 0 = u1 := by rw [f0]; simp
      have k1 : (ccUh V [u1, u0, f j]).getD 1 0 = u0 := by rw [f1]; simp
      rw [k0, k1] at hEB
      have eswap : ({elV vl 0, elV vl 1} : Set V3) = ({u1, u0} : Set V3) := by
        rw [c0, c1, ← hpair, Set.pair_comm]
      rw [eswap]
      exact hEB
    have hWv : mcell4 V vl ⊆ wedgeGe (elV vl 0) (elV vl 1) (f i) (f (i + 1)) := by
      have h1 : mcell4 V vl = ccCell V [u0, u1, f j] := heq4.symm.trans hccA.symm
      rw [c0, c1, h1]
      exact hsub1
    have hBW := MCELL4_FULL_WEDGE (V := V) (X := ccCell V [u1, u0, f j]) (ul := vl)
      (w0 := w0) (n := n) (f := f) (i := i) hp hs hrv hbv hncl hn hnnv
      (CC_CELL_IN_MCELL_SET hs hp hleafB) hXv hEv hWv

    have heq : ccCell V [u0, u1, f j] = ccCell V [u1, u0, f j] := by
      rw [hccA, hBW]
      exact heq4
    have hfue := FUEIMOV_4 (V := V) (ul := [u0, u1, f j]) (vl := [u1, u0, f j])
      hs hp hlf hleafB heq (ZASUVOR hp hs hlf).2 hke4
      (by
        intro hcon
        injection hcon with hcons _
        exact hu01 hcons)

    have hB2 := EL_CC_UH (V := V) (ul := [u1, u0, f j]) hp hs hleafB
    rw [hfue] at hB2
    have h3c : (ccUh V [u0, u1, f j]).getD 3 0 = f j := by
      simpa using hB2.2.2
    have h2c : (ccUh V [u0, u1, f j]).getD 2 0 = f j := by
      simpa using e2
    have hk3 : ¬ (ccKe V [u0, u1, f j] = 3) := by
      intro hc
      rw [hc] at hke4
      norm_num at hke4
    have hcard := CC_CELL_EXTREME_CARD (V := V) (ul := [u0, u1, f j])
      (pp := (ccUh V [u0, u1, f j]).getD 3 0) hp hs hlf (by rw [if_neg hk3])
    have hdist := CARD4_ALL_DISTINCT (a := (ccUh V [u0, u1, f j]).getD 0 0)
      (b := (ccUh V [u0, u1, f j]).getD 1 0) (c := (ccUh V [u0, u1, f j]).getD 2 0)
      (d := (ccUh V [u0, u1, f j]).getD 3 0) hcard
    rw [h2c] at hdist
    exact hdist.2.2.2.2.2 h3c.symm

  have hmem : f j ∈ s_leaf V [elV ul 0, elV ul 1] :=
    LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr
  rw [S_LEAF_SET, Set.mem_setOf_eq] at hmem
  obtain ⟨-, hd⟩ := hmem
  have hleafA : leaf V [elV ul 0, elV ul 1, f j] :=
    s_leaf_leaf V [elV ul 0, elV ul 1] (f j)
      (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr)
  rcases hd with hd | hd
  · exact core (elV ul 0) (elV ul 1) rfl hleafA hd hA hB
  · exact core (elV ul 1) (elV ul 0) (by rw [Set.pair_comm])
      ((ZASUVOR hp hs hleafA).1) hd hB hA

theorem p25h4_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha
    rw [sub_self]
    constructor <;> · intro _; exact collinear3_of_eq rfl
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]
    simp only [sub_zero]

end Kepler.Text
