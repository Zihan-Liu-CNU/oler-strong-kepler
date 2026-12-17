module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Fan.Polytope
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Marchal-Cell Edge Kit and Beta-Bump Potential (`bump.hl`)

Port of Flyspeck `packing/bump.hl`:
* `betaBump` and Marchal-cell vertex/edge characterizations (`RIJRIED`, `HDTFNFZ_ALT`,
  `MCELL2_VERTEX`, `MCELL2_EDGE`, `MCELL_EDGE`, `DIFF_EDGEX`).
* Critical-edge complement involution (`BETA_BUMP_INVOLUTION`,
  `BETA_BUMP_INVOLUTION_CRITICAL`, `BETA_BUMP_INVOLUTION_NEG`).
* Cancellation (`SUM_BETA_BUMP_LEMMA`) and uniform bounds (`CRITICAL_EDGEX_BOUND`,
  `BOUND_BETA_BUMP`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical


noncomputable def betaBump (V : Set V3) (e : Set V3) (X : Set V3) : ℝ :=
  let e' := VX V X \ e
  if X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      e' ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = e' ∨ f ∈ subcriticalEdgeX V X then
    bump (radV e) - bump (radV e')
  else 0

namespace BumpP4

private theorem truncateSimplex_spec_p4 {ul : List V3} {j : ℕ} (h : j + 1 ≤ ul.length) :
    (truncateSimplex j ul).length = j + 1 ∧ initialSublist (truncateSimplex j ul) ul := by
  refine Classical.epsilon_spec
    (p := fun vl : List V3 => vl.length = j + 1 ∧ initialSublist vl ul) ⟨ul.take (j + 1), ?_, ?_⟩
  · rw [List.length_take]
    omega
  · exact ⟨ul.drop (j + 1), (List.take_append_drop (j + 1) ul).symm⟩

private theorem initialSublist_length_p4 {xl yl : List V3} (h : initialSublist xl yl)
    (hl : xl.length = yl.length) : xl = yl := by
  obtain ⟨t, ht⟩ := h
  subst ht
  rw [List.length_append] at hl
  have h0 : t.length = 0 := by omega
  rw [List.length_eq_zero_iff.1 h0, List.append_nil]

private theorem setOfList_truncateSimplex0_p4 {ul : List V3} (h : 0 < ul.length) :
    setOfList (truncateSimplex 0 ul) = {hdV ul} := by
  rcases ul with _ | ⟨a, t⟩
  · simp at h
  · obtain ⟨hl, hin⟩ := truncateSimplex_spec_p4 (ul := a :: t) (j := 0) (by omega)
    have heq : truncateSimplex 0 (a :: t) = [a] := by
      obtain ⟨y, hy⟩ := hin
      rcases hc : truncateSimplex 0 (a :: t) with _ | ⟨b, s⟩
      · rw [hc] at hl; simp at hl
      · rw [hc] at hl hy
        have hs0 : s = [] := by
          rw [List.length_cons] at hl
          exact List.length_eq_zero_iff.1 (by omega)
        rw [List.cons_append, hs0, List.nil_append] at hy
        have hba : b = a := (List.cons.inj hy).1.symm
        rw [hs0, hba]
    rw [heq]
    simp [setOfList, hdV]

private theorem setOfList_truncateSimplex3_p4 {ul : List V3} (h : ul.length = 4) :
    setOfList (truncateSimplex 3 ul) = setOfList ul := by
  obtain ⟨hl, hin⟩ := truncateSimplex_spec_p4 (ul := ul) (j := 3) (by omega)
  have heq : truncateSimplex 3 ul = ul := initialSublist_length_p4 hin (by rw [hl, h])
  rw [heq]

private theorem cellParams_spec_p4 {V : Set V3} {ul : List V3} {k : ℕ} {X : Set V3}
    (hbar : barV V 3 ul) (hX : X = mcell k V ul) :
    (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 := by
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 := by
    rcases Nat.lt_or_ge k 4 with hk | hk
    · exact ⟨(k, ul), by omega, hbar, hX⟩
    · refine ⟨(4, ul), le_refl 4, hbar, ?_⟩
      rw [hX]
      have hdispatch : mcell k V ul = mcell4 V ul := by
        simp only [mcell]
        split_ifs with h0 h1 h2 h3
        · omega
        · omega
        · omega
        · omega
        · rfl
      rw [hdispatch]
      rfl
  exact Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2) hex

private theorem hdtfnfz_p4 {V : Set V3} {ul : List V3} {k : ℕ} {X : Set V3}
    (hsat : saturated V) (hpack : Packing V) (hbar : barV V 3 ul)
    (hX : X = mcell k V ul) (hnull : ¬nullSet X) :
    VX V X = V ∩ X := by
  obtain ⟨h4, hbar', hX'⟩ := cellParams_spec_p4 hbar hX
  set N := cellParams V X with hN
  have hne : mcell N.1 V N.2 ≠ ∅ := by
    intro hc
    refine hnull ?_
    show MeasureTheory.volume X = 0
    rw [hX', hc]
    exact MeasureTheory.measure_empty
  have hvx : VX V X = (if N.1 = 0 then ∅
      else setOfList (truncateSimplex (N.1 - 1) N.2)) := by
    simp only [VX, if_neg hnull, ← hN]
  rw [hvx, hX']
  rcases Nat.eq_zero_or_pos N.1 with h0 | h0
  · rw [if_pos h0, h0, LEPJBDJ_0 V N.2 hsat hpack hbar']
  · rw [if_neg (by omega : N.1 ≠ 0),
      LEPJBDJ V N.2 N.1 hsat hpack hbar' (by omega) h4 hne]

private theorem barV_length_inj_p4 {V : Set V3} {ul : List V3} (hb : barV V 3 ul)
    {w1 w2 : List V3} (h1 : initialSublist w1 ul) (h01 : 0 < w1.length)
    (h2 : initialSublist w2 ul) (h02 : 0 < w2.length)
    (hS : setOfList w1 = setOfList w2) : w1.length = w2.length := by
  have hd1 := hb.2 w1 ⟨h1, h01⟩
  have hd2 := hb.2 w2 ⟨h2, h02⟩
  have hvo : voronoiList V w1 = voronoiList V w2 := by
    show voronoiSet V (setOfList w1) = voronoiSet V (setOfList w2)
    rw [hS]
  have e1 : affDim (voronoiList V w1) + (w1.length : ℤ) = 4 := hd1.2.2
  have e2 : affDim (voronoiList V w2) + (w2.length : ℤ) = 4 := hd2.2.2
  rw [hvo] at e1
  omega

private theorem barV_elV_ne_p4 {V : Set V3} {ul : List V3} (hb : barV V 3 ul)
    {i j : ℕ} (hi : i < 4) (hj : j < 4) (hij : i ≠ j) : elV ul i ≠ elV ul j := by
  obtain ⟨u0, u1, u2, u3, hul⟩ := BARV_3_EXPLICIT V ul hb
  subst hul
  have key : ∀ (w1 w2 : List V3), initialSublist w1 [u0, u1, u2, u3] →
      initialSublist w2 [u0, u1, u2, u3] → 0 < w1.length → 0 < w2.length →
      setOfList w1 = setOfList w2 → w1.length = w2.length :=
    fun w1 w2 ha1 ha2 hl1 hl2 hS => barV_length_inj_p4 hb ha1 hl1 ha2 hl2 hS
  intro hcon
  interval_cases i <;> interval_cases j <;> simp [elV] at hcon
  · omega
  · -- (0, 1): u0 = u1
    exact absurd (key [u0] [u0, u1] ⟨[u1, u2, u3], rfl⟩ ⟨[u2, u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (0, 2): u0 = u2
    exact absurd (key [u0, u1] [u0, u1, u2] ⟨[u2, u3], rfl⟩ ⟨[u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (0, 3): u0 = u3
    exact absurd (key [u0, u1, u2] [u0, u1, u2, u3] ⟨[u3], rfl⟩ ⟨[], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (1, 0): u1 = u0
    exact absurd (key [u0, u1] [u0] ⟨[u2, u3], rfl⟩ ⟨[u1, u2, u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · omega
  · -- (1, 2): u1 = u2
    exact absurd (key [u0, u1] [u0, u1, u2] ⟨[u2, u3], rfl⟩ ⟨[u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (1, 3): u1 = u3
    exact absurd (key [u0, u1, u2] [u0, u1, u2, u3] ⟨[u3], rfl⟩ ⟨[], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (2, 0): u2 = u0
    exact absurd (key [u0, u1, u2] [u0, u1] ⟨[u3], rfl⟩ ⟨[u2, u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (2, 1): u2 = u1
    exact absurd (key [u0, u1, u2] [u0, u1] ⟨[u3], rfl⟩ ⟨[u2, u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · omega
  · -- (2, 3): u2 = u3
    exact absurd (key [u0, u1, u2] [u0, u1, u2, u3] ⟨[u3], rfl⟩ ⟨[], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (3, 0): u3 = u0
    exact absurd (key [u0, u1, u2, u3] [u0, u1, u2] ⟨[], rfl⟩ ⟨[u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (3, 1): u3 = u1
    exact absurd (key [u0, u1, u2, u3] [u0, u1, u2] ⟨[], rfl⟩ ⟨[u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · -- (3, 2): u3 = u2
    exact absurd (key [u0, u1, u2, u3] [u0, u1, u2] ⟨[], rfl⟩ ⟨[u3], rfl⟩ (by simp) (by simp)
      (by ext x; simp [setOfList, hcon] <;> try tauto)) (by simp)
  · omega

private theorem edgeX_empty_p4 {V : Set V3} {X : Set V3} (h : VX V X = ∅) :
    edgeX V X = ∅ := by
  ext e
  simp only [edgeX, Set.mem_setOf_eq, Set.mem_empty_iff_false, false_iff]
  constructor
  · rintro ⟨u, v, rfl, hu, -, -⟩
    rw [h] at hu
    exact hu
  · exact fun hc => hc.elim

private theorem edgeX_subsingleton_p4 {V : Set V3} {X : Set V3} {v : V3}
    (h : VX V X ⊆ {v}) : edgeX V X = ∅ := by
  ext e
  simp only [edgeX, Set.mem_setOf_eq, Set.mem_empty_iff_false, false_iff]
  constructor
  · rintro ⟨u, w, rfl, hu, hw, huvw⟩
    have hu' : u = v := h hu
    have hw' : w = v := h hw
    rw [hu', hw'] at huvw
    exact huvw rfl
  · exact fun hc => hc.elim

private theorem hdV_elV_p4 (ul : List V3) : hdV ul = elV ul 0 := by
  cases ul with
  | nil => simp [hdV, elV]
  | cons a t => simp [hdV, elV]

private theorem edgeX_pair_iff_p4 {V : Set V3} {X : Set V3} {s : Set V3}
    (hvx : VX V X = s) {u v : V3} :
    ({u, v} : Set V3) ∈ edgeX V X ↔ u ≠ v ∧ {u, v} ⊆ s := by
  simp only [edgeX, Set.mem_setOf_eq, hvx]
  constructor
  · rintro ⟨u', v', hpair, hu', hv', hne'⟩
    have h1 : u ∈ ({u', v'} : Set V3) := by rw [← hpair]; simp
    have h2 : v ∈ ({u', v'} : Set V3) := by rw [← hpair]; simp
    refine ⟨?_, ?_⟩
    · intro huv
      subst huv
      have hsub' : ({u', v'} : Set V3) ⊆ {u} := by
        rw [← hpair]
        exact Set.insert_subset_iff.2 ⟨by simp, Set.Subset.rfl⟩
      have h3 : u' = u := Set.mem_singleton_iff.1 (hsub' (by simp))
      have h4 : v' = u := Set.mem_singleton_iff.1 (hsub' (by simp))
      exact absurd (h3.trans h4.symm) hne'
    · intro x hx
      have hx' : x ∈ ({u', v'} : Set V3) := by rw [← hpair]; exact hx
      rcases Set.mem_insert_iff.1 hx' with hxe | hxe
      · rw [hxe]
        exact hu'
      · rw [Set.mem_singleton_iff.1 hxe]
        exact hv'
  · rintro ⟨huv, hsub⟩
    exact ⟨u, v, rfl, hsub (by simp), hsub (by simp : v ∈ ({u, v} : Set V3)), huv⟩

private theorem mcell1_dispatch_p4 (V : Set V3) (ul : List V3) :
    mcell1 V ul = mcell 1 V ul := by
  simp [mcell]

end BumpP4

namespace BumpP4

theorem set_of_list4_explicit {α : Type} (a b c d : α) :
    setOfList [a, b, c, d] = {a, b, c, d} := by
  ext x
  simp [setOfList]

/-- Explicit vertex set of the 1-truncation of a list of length at least 2 (Flyspeck `bump.hl`). -/
theorem SET_OF_LIST_TRUNCATE_1 (ul : List V3) (h : 2 ≤ ul.length) :
    setOfList (truncateSimplex 1 ul) = {elV ul 0, elV ul 1} := by
  cases ul with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b t2 =>
      have hw : (truncateSimplex 1 (a :: b :: t2)).length = 1 + 1 ∧
          initialSublist (truncateSimplex 1 (a :: b :: t2)) (a :: b :: t2) :=
        Classical.epsilon_spec
          (p := fun vl : List V3 => vl.length = 1 + 1 ∧ initialSublist vl (a :: b :: t2))
          ⟨[a, b], rfl, ⟨t2, rfl⟩⟩
      have heqL : truncateSimplex 1 (a :: b :: t2) = [a, b] := by
        -- same-length initial sublists coincide (PA5 INITIAL_SUBLIST_UNIQUE, inlined)
        have hgen : ∀ xl yl : List V3, initialSublist xl (a :: b :: t2) → xl.length = 2 →
            initialSublist yl (a :: b :: t2) → yl.length = 2 → xl = yl := by
          intro xl yl hp1 hp2 hp3 hp4
          obtain ⟨t1, ht1⟩ := hp1
          obtain ⟨t2', ht2⟩ := hp3
          have heq : xl ++ t1 = yl ++ t2' := by rw [← ht1, ht2]
          rcases List.append_eq_append_iff.1 heq with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
          · rw [List.length_append, hp2] at hp4
            have ht0 : t.length = 0 := by omega
            rw [List.length_eq_zero_iff.1 ht0, List.append_nil]
          · rw [List.length_append, hp4] at hp2
            have ht0 : t.length = 0 := by omega
            rw [List.length_eq_zero_iff.1 ht0, List.append_nil]
        exact hgen _ _ hw.2 hw.1 ⟨t2, rfl⟩ rfl
      rw [heqL]
      ext x
      simp [setOfList, elV]

/-- Explicit vertex set of the 2-truncation of a list of length at least 3 (Flyspeck `bump.hl`). -/
theorem SET_OF_LIST_TRUNCATE_2 (ul : List V3) (h : 3 ≤ ul.length) :
    setOfList (truncateSimplex 2 ul) = {elV ul 0, elV ul 1, elV ul 2} := by
  cases ul with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b t2 =>
      cases t2 with
      | nil => simp at h
      | cons c t3 =>
        have hw : (truncateSimplex 2 (a :: b :: c :: t3)).length = 2 + 1 ∧
            initialSublist (truncateSimplex 2 (a :: b :: c :: t3)) (a :: b :: c :: t3) :=
          Classical.epsilon_spec
            (p := fun vl : List V3 => vl.length = 2 + 1 ∧ initialSublist vl (a :: b :: c :: t3))
            ⟨[a, b, c], rfl, ⟨t3, rfl⟩⟩
        have heqL : truncateSimplex 2 (a :: b :: c :: t3) = [a, b, c] := by
          -- same-length initial sublists coincide (PA5 INITIAL_SUBLIST_UNIQUE, inlined)
          have hgen : ∀ xl yl : List V3, initialSublist xl (a :: b :: c :: t3) →
              xl.length = 3 → initialSublist yl (a :: b :: c :: t3) → yl.length = 3 →
              xl = yl := by
            intro xl yl hp1 hp2 hp3 hp4
            obtain ⟨t1, ht1⟩ := hp1
            obtain ⟨t3', ht2⟩ := hp3
            have heq : xl ++ t1 = yl ++ t3' := by rw [← ht1, ht2]
            rcases List.append_eq_append_iff.1 heq with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
            · rw [List.length_append, hp2] at hp4
              have ht0 : t.length = 0 := by omega
              rw [List.length_eq_zero_iff.1 ht0, List.append_nil]
            · rw [List.length_append, hp4] at hp2
              have ht0 : t.length = 0 := by omega
              rw [List.length_eq_zero_iff.1 ht0, List.append_nil]
          exact hgen _ _ hw.2 hw.1 ⟨t3, rfl⟩ rfl
        rw [heqL]
        ext x
        simp [setOfList, elV]

theorem VX_EMPTY (V : Set V3) (vl : List V3) (k : ℕ) (h : nullSet (mcell k V vl)) :
    VX V (mcell k V vl) = ∅ := by
  simp [VX, h]

/-- Flyspeck `RIJRIED` (`bump.hl`): a null Marchal cell has no edges (`edgeX V X = ∅`). -/
theorem RIJRIED (V : Set V3) (vl : List V3) (k : ℕ) (h : nullSet (mcell k V vl)) :
    edgeX V (mcell k V vl) = ∅ := by
  have := VX_EMPTY V vl k h
  simp [edgeX, this]

/-- Flyspeck `HDTFNFZ_ALT` (`bump.hl`): the vertex set of a non-null Marchal cell `X` is `V ∩ X`. -/
theorem HDTFNFZ_ALT (V : Set V3) (ul : List V3) (k : ℕ) (X : Set V3)
    (_hs : saturated V) (_hp : Packing V) (_hb : barV V 3 ul)
    (_hX : X = mcell k V ul) (_hn : ¬nullSet X) :
    VX V X = V ∩ X := by
  exact hdtfnfz_p4 _hs _hp _hb _hX _hn

theorem V_CELL1_SINGLE (V : Set V3) (vl : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 vl) :
    V ∩ mcell1 V vl ⊆ {hdV vl} := by
  by_cases h0 : mcell 1 V vl = ∅
  · simp [mcell1_dispatch_p4, h0]
  · have hkey := LEPJBDJ V vl 1 _hs _hp _hb (by omega) (by omega) h0
    rw [mcell1_dispatch_p4, hkey,
      setOfList_truncateSimplex0_p4 (by have := _hb.1; omega)]

theorem EDGE_IMP_K2 (V : Set V3) (vl : List V3) (k : ℕ) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 vl) (_hk : k ≤ 1) :
    edgeX V (mcell k V vl) = ∅ := by
  have hVX0 : ∀ X : Set V3, nullSet X → VX V X = ∅ := by
    intro X hn
    simp only [VX, if_pos hn]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- k = 0: the vertex set is empty (LEPJBDJ_0)
    have hVX : VX V (mcell 0 V vl) = ∅ := by
      by_cases hn : nullSet (mcell 0 V vl)
      · exact hVX0 _ hn
      · rw [hdtfnfz_p4 _hs _hp _hb rfl hn, LEPJBDJ_0 V vl _hs _hp _hb]
    rw [edgeX_empty_p4 hVX]
  · -- k = 1: the vertex set is empty (null case) or the singleton {hdV vl}
    have hk1 : k = 1 := by omega
    subst hk1
    by_cases hn : nullSet (mcell 1 V vl)
    · rw [edgeX_empty_p4 (hVX0 _ hn)]
    · have hne : mcell 1 V vl ≠ ∅ := by
        intro hc
        refine hn ?_
        rw [hc]
        exact MeasureTheory.measure_empty
      have hVX : VX V (mcell 1 V vl) ⊆ {hdV vl} := by
        rw [hdtfnfz_p4 _hs _hp _hb rfl hn,
          LEPJBDJ V vl 1 _hs _hp _hb (by omega) (by omega) hne,
          setOfList_truncateSimplex0_p4 (by have := _hb.1; omega)]
      rw [edgeX_subsingleton_p4 hVX]

theorem MCELL2_VERTEX (V : Set V3) (ul : List V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) :
    VX V (mcell2 V ul) ⊆ {elV ul 0, elV ul 1} := by
  have hdis : mcell2 V ul = mcell 2 V ul := by simp [mcell]
  rw [hdis]
  by_cases hn : nullSet (mcell 2 V ul)
  · simp only [VX, if_pos hn]
    exact Set.empty_subset _
  · have hne : mcell 2 V ul ≠ ∅ := by
      intro hc
      refine hn ?_
      rw [hc]
      exact MeasureTheory.measure_empty
    rw [hdtfnfz_p4 _hs _hp _hb rfl hn,
      LEPJBDJ V ul 2 _hs _hp _hb (by omega) (by omega) hne,
      show (2 : ℕ) - 1 = 1 from rfl,
      SET_OF_LIST_TRUNCATE_1 ul (by have := _hb.1; omega)]

theorem MCELL2_EDGE (V : Set V3) (ul : List V3) (e : Set V3) (_hs : saturated V)
    (_hp : Packing V) (_hb : barV V 3 ul) (_he : e ∈ edgeX V (mcell2 V ul)) :
    e = {elV ul 0, elV ul 1} := by
  obtain ⟨u, v, rfl, hu, hv, huv⟩ := _he
  have hsub : VX V (mcell2 V ul) ⊆ {elV ul 0, elV ul 1} :=
    MCELL2_VERTEX V ul _hs _hp _hb
  have hu' : u = elV ul 0 ∨ u = elV ul 1 := by
    rcases Set.mem_insert_iff.1 (hsub hu) with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_singleton_iff.1 h)
  have hv' : v = elV ul 0 ∨ v = elV ul 1 := by
    rcases Set.mem_insert_iff.1 (hsub hv) with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_singleton_iff.1 h)
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact absurd rfl huv

theorem MCELL4 (V : Set V3) (ul : List V3) : mcell4 V ul = mcell 4 V ul := by
  simp [mcell]

theorem MCELL3 (V : Set V3) (ul : List V3) : mcell3 V ul = mcell 3 V ul := by
  simp [mcell]

theorem MCELL2 (V : Set V3) (ul : List V3) : mcell2 V ul = mcell 2 V ul := by
  simp [mcell]

theorem MCELL1 (V : Set V3) (ul : List V3) : mcell1 V ul = mcell 1 V ul := by
  simp [mcell]

theorem MCELL4_EDGE (V : Set V3) (ul : List V3) (u v : V3) (_hp : Packing V)
    (_hs : saturated V) (_hn : ¬nullSet (mcell4 V ul)) (_hb : barV V 3 ul) :
    ({u, v} : Set V3) ∈ edgeX V (mcell4 V ul) ↔
      u ≠ v ∧ {u, v} ⊆ setOfList ul := by
  have hdis : mcell4 V ul = mcell 4 V ul := by simp [mcell]
  have hn' : ¬nullSet (mcell 4 V ul) := fun hc => _hn (by rw [hdis]; exact hc)
  have hne : mcell 4 V ul ≠ ∅ := fun hc =>
    hn' (by rw [hc]; exact MeasureTheory.measure_empty)
  have hvx : VX V (mcell 4 V ul) = setOfList ul := by
    rw [hdtfnfz_p4 _hs _hp _hb rfl hn',
      LEPJBDJ V ul 4 _hs _hp _hb (by omega) (by omega) hne,
      setOfList_truncateSimplex3_p4 (by have := _hb.1; omega)]
  rw [hdis]
  exact edgeX_pair_iff_p4 hvx

theorem MCELL3_EDGE (V : Set V3) (ul : List V3) (u v : V3) (_hp : Packing V)
    (_hs : saturated V) (_hn : ¬nullSet (mcell3 V ul)) (_hb : barV V 3 ul) :
    ({u, v} : Set V3) ∈ edgeX V (mcell3 V ul) ↔
      u ≠ v ∧ {u, v} ⊆ setOfList (truncateSimplex 2 ul) := by
  have hdis : mcell3 V ul = mcell 3 V ul := by simp [mcell]
  have hn' : ¬nullSet (mcell 3 V ul) := fun hc => _hn (by rw [hdis]; exact hc)
  have hne : mcell 3 V ul ≠ ∅ := fun hc =>
    hn' (by rw [hc]; exact MeasureTheory.measure_empty)
  have hvx : VX V (mcell 3 V ul) = setOfList (truncateSimplex 2 ul) := by
    rw [hdtfnfz_p4 _hs _hp _hb rfl hn',
      LEPJBDJ V ul 3 _hs _hp _hb (by omega) (by omega) hne]
  rw [hdis]
  exact edgeX_pair_iff_p4 hvx

theorem MCELL_EDGE (V : Set V3) (ul : List V3) (k : ℕ) (e : Set V3) (_hk : k < 4)
    (_hp : Packing V) (_hs : saturated V) (_hn : ¬nullSet (mcell k V ul))
    (_hb : barV V 3 ul) (_he : e ∈ edgeX V (mcell k V ul)) :
    e ⊆ setOfList (truncateSimplex 2 ul) := by
  have hne : mcell k V ul ≠ ∅ := by
    intro hc
    refine _hn ?_
    rw [hc]
    exact MeasureTheory.measure_empty
  have hle : 3 ≤ ul.length := by have := _hb.1; omega
  obtain ⟨p, q, rfl, hp, hq, -⟩ := _he
  have hVX : VX V (mcell k V ul) = V ∩ mcell k V ul :=
    hdtfnfz_p4 _hs _hp _hb rfl _hn
  have hp' : p ∈ V ∩ mcell k V ul := by rw [← hVX]; exact hp
  have hq' : q ∈ V ∩ mcell k V ul := by rw [← hVX]; exact hq
  interval_cases k
  · rw [LEPJBDJ_0 V ul _hs _hp _hb] at hp'
    exact hp'.elim
  · rw [LEPJBDJ V ul 1 _hs _hp _hb (by omega) (by omega) hne,
      setOfList_truncateSimplex0_p4 (by have := _hb.1; omega)] at hp' hq'
    rw [SET_OF_LIST_TRUNCATE_2 ul hle]
    intro y hy
    rcases Set.mem_insert_iff.1 hy with hxe | hxe
    · rw [hxe, Set.mem_singleton_iff.1 hp', hdV_elV_p4]
      simp
    · rw [hxe, Set.mem_singleton_iff.1 hq', hdV_elV_p4]
      simp
  · rw [LEPJBDJ V ul 2 _hs _hp _hb (by omega) (by omega) hne,
      show (2 : ℕ) - 1 = 1 from rfl,
      SET_OF_LIST_TRUNCATE_1 ul (by have := _hb.1; omega)] at hp' hq'
    rw [SET_OF_LIST_TRUNCATE_2 ul hle]
    intro y hy
    have hsub21 : ({elV ul 0, elV ul 1} : Set V3) ⊆ {elV ul 0, elV ul 1, elV ul 2} := by
      intro z hz
      rcases Set.mem_insert_iff.1 hz with h | h
      · rw [h]
        simp
      · rw [Set.mem_singleton_iff.1 h]
        simp
    rcases Set.mem_insert_iff.1 hy with hxe | hxe
    · rw [hxe]
      exact hsub21 hp'
    · rw [Set.mem_singleton_iff.1 hxe]
      exact hsub21 hq'
  · rw [LEPJBDJ V ul 3 _hs _hp _hb (by omega) (by omega) hne,
      show (3 : ℕ) - 1 = 2 from rfl,
      SET_OF_LIST_TRUNCATE_2 ul hle] at hp' hq'
    rw [SET_OF_LIST_TRUNCATE_2 ul hle]
    intro y hy
    rcases Set.mem_insert_iff.1 hy with hxe | hxe
    · rw [hxe]
      exact hp'
    · rw [Set.mem_singleton_iff.1 hxe]
      exact hq'

theorem DIFF_EDGEX (V : Set V3) (X : Set V3) (ul : List V3) (k : ℕ) (e : Set V3)
    (_hk : k < 4) (_hp : Packing V) (_hs : saturated V) (_hX : X = mcell k V ul)
    (_hn : ¬nullSet X) (_hb : barV V 3 ul) (_he : e ∈ edgeX V X) :
    VX V X \ e ∉ edgeX V X := by
  -- AJRIPQN-port note: direct pigeonhole — both `e` and `VX \ e` sit inside
  -- the 3-point truncation set (MCELL_EDGE twice), are disjoint, and carry
  -- two distinct points each: four distinct points in a three-point set.
  intro hcon
  rw [_hX] at _he hcon
  have hn' : ¬nullSet (mcell k V ul) := by rw [← _hX]; exact _hn
  obtain ⟨p, q, rfl, hp, hq, hpq⟩ := _he
  obtain ⟨p', q', heq', hp', hq', hpq'⟩ := hcon
  have hp'sub : p' ∈ VX V (mcell k V ul) \ ({p, q} : Set V3) := by rw [heq']; simp
  have hq'sub : q' ∈ VX V (mcell k V ul) \ ({p, q} : Set V3) := by rw [heq']; simp
  have hd1 : p' ≠ p ∧ p' ≠ q := by
    have h1 : p' ∉ ({p, q} : Set V3) ∧ p' ∈ VX V (mcell k V ul) := by
      simp only [Set.mem_sdiff] at hp'sub
      tauto
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h])⟩
  have hd2 : q' ≠ p ∧ q' ≠ q := by
    have h1 : q' ∉ ({p, q} : Set V3) ∧ q' ∈ VX V (mcell k V ul) := by
      simp only [Set.mem_sdiff] at hq'sub
      tauto
    exact ⟨fun h => h1.1 (by simp [h]), fun h => h1.1 (by simp [h])⟩
  have hE : ({p, q} : Set V3) ⊆ setOfList (truncateSimplex 2 ul) :=
    MCELL_EDGE V ul k ({p, q}) _hk _hp _hs hn' _hb (⟨p, q, rfl, hp, hq, hpq⟩)
  have hE' : (VX V (mcell k V ul) \ ({p, q} : Set V3))
      ⊆ setOfList (truncateSimplex 2 ul) :=
    MCELL_EDGE V ul k (VX V (mcell k V ul) \ {p, q}) _hk _hp _hs hn' _hb
      (⟨p', q', heq', hp', hq', hpq'⟩)
  rw [heq'] at hE'
  have hS : ({p, q, p', q'} : Set V3) ⊆ setOfList (truncateSimplex 2 ul) := by
    intro z hz
    rcases Set.mem_insert_iff.1 hz with hz | hz
    · exact hE (by rw [hz]; simp)
    rcases Set.mem_insert_iff.1 hz with hz | hz
    · exact hE (by rw [hz]; simp)
    rcases Set.mem_insert_iff.1 hz with hz | hz
    · exact hE' (by rw [hz]; simp)
    · exact hE' (by rw [hz]; simp)
  have hsub : ({p, q, p', q'} : Set V3)
      ⊆ ({elV ul 0, elV ul 1, elV ul 2} : Set V3) := by
    intro z hz
    have hz' : z ∈ setOfList (truncateSimplex 2 ul) := hS hz
    rw [SET_OF_LIST_TRUNCATE_2 ul (by have := _hb.1; omega)] at hz'
    exact hz'
  have h4 : ({p, q, p', q'} : Set V3).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (s := ({q, p', q'} : Set V3))
        (by simp [hpq, Ne.symm hd1.1, Ne.symm hd1.2, Ne.symm hd2.1, Ne.symm hd2.2]),
      Set.ncard_insert_of_notMem (s := ({p', q'} : Set V3))
        (by simp [hpq', Ne.symm hd1.2, Ne.symm hd2.2]),
      Set.ncard_insert_of_notMem (s := ({q'} : Set V3)) (by simp [hpq'])]
    simp
  have h3 : ({elV ul 0, elV ul 1, elV ul 2} : Set V3).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (s := ({elV ul 1, elV ul 2} : Set V3))
        (by simp [barV_elV_ne_p4 _hb (i := 0) (j := 1) (by omega) (by omega) (by omega),
          barV_elV_ne_p4 _hb (i := 0) (j := 2) (by omega) (by omega) (by omega)]),
      Set.ncard_insert_of_notMem (s := ({elV ul 2} : Set V3))
        (by simp [barV_elV_ne_p4 _hb (i := 1) (j := 2) (by omega) (by omega) (by omega)])]
    simp
  have hle : ({p, q, p', q'} : Set V3).ncard
      ≤ ({elV ul 0, elV ul 1, elV ul 2} : Set V3).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h4, h3] at hle
  exact absurd hle (by omega)

theorem MCELL_BUMP_0 (V : Set V3) (ul : List V3) (e : Set V3) (k : ℕ)
    (_hk : k < 4) (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul)
    (_hn : ¬nullSet (mcell k V ul)) :
    betaBump V e (mcell k V ul) = 0 := by
  -- AJRIPQN-port note: discharged WITHOUT the cellParams-uniqueness cluster —
  -- the bump condition needs BOTH `e` and `e' = VX \ e` critical, and either
  -- `e ∈ edgeX` (then DIFF_EDGEX kills `e' ∈ edgeX`) or `e ∉ edgeX` (then
  -- `e ∉ criticalEdgeX` by the defining setOf) makes the condition fail.
  by_cases he : e ∈ edgeX V (mcell k V ul)
  · have hdiff : VX V (mcell k V ul) \ e ∉ edgeX V (mcell k V ul) :=
      DIFF_EDGEX V (mcell k V ul) ul k e _hk _hp _hs rfl _hn _hb he
    simp only [betaBump]
    rw [if_neg (fun hcon => by
      have hc := hcon.2.2.2.1
      simp only [criticalEdgeX, Set.mem_setOf_eq] at hc
      obtain ⟨u, v, -, hxe, -, -⟩ := hc
      exact hdiff hxe)]
  · simp only [betaBump]
    rw [if_neg (fun hcon => by
      have hc := hcon.2.2.1
      simp only [criticalEdgeX, Set.mem_setOf_eq] at hc
      obtain ⟨u, v, -, hxe, -, -⟩ := hc
      exact he hxe)]

/-- Flyspeck `BETA_BUMP_INVOLUTION` (`bump.hl`): complementing a critical edge inside `VX V X` is an involution. -/
theorem BETA_BUMP_INVOLUTION (V : Set V3) (X : Set V3) (r : Set V3 → Set V3)
    (e : Set V3) (_hs : saturated V) (_hp : Packing V) (_hm : X ∈ mcellSet V)
    (_he : e ∈ criticalEdgeX V X) (hr : (fun e => VX V X \ e) = r) :
    r (r e) = e := by
  have hsub : e ⊆ VX V X := by
    obtain ⟨u, v, rfl, hu, -, -⟩ := _he
    simp only [edgeX, Set.mem_setOf_eq] at hu
    obtain ⟨w, w', heq, hw, hw', -⟩ := hu
    have h1 : u ∈ ({u, v} : Set V3) := by simp
    have h2 : v ∈ ({u, v} : Set V3) := by simp
    rw [heq] at h1 h2
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rcases (by simpa using h1 : x = w ∨ x = w') with hue | hue
      · subst hue; exact hw
      · subst hue; exact hw'
    · rcases (by simpa using h2 : x = w ∨ x = w') with hve | hve
      · subst hve; exact hw
      · subst hve; exact hw'
  rw [← hr]
  show VX V X \ (VX V X \ e) = e
  ext x
  simp only [Set.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc
    exact h2 ⟨h1, hc⟩
  · intro hx
    refine ⟨hsub hx, ?_⟩
    intro hcon
    exact hcon.2 hx

/-- Flyspeck `BETA_BUMP_INVOLUTION_CRITICAL` (`bump.hl`): when `betaBump V e X ≠ 0`, the complementary edge is also critical. -/
theorem BETA_BUMP_INVOLUTION_CRITICAL (V : Set V3) (X : Set V3)
    (r : Set V3 → Set V3) (e : Set V3) (_hs : saturated V) (_hp : Packing V)
    (_hm : X ∈ mcellSet V) (_he : e ∈ criticalEdgeX V X)
    (_hb : betaBump V e X ≠ 0) (hr : (fun e => VX V X \ e) = r) :
    r e ∈ criticalEdgeX V X := by
  have hr' : ∀ w : Set V3, r w = VX V X \ w := fun w => by rw [← hr]
  by_contra hcon
  simp only [betaBump] at _hb
  rw [if_neg (fun hconj => hcon (by rw [hr']; exact hconj.2.2.2.1))] at _hb
  exact _hb rfl

/-- Flyspeck `BETA_BUMP_INVOLUTION_NEG` (`bump.hl`): `betaBump` is odd under complementary-edge involution. -/
theorem BETA_BUMP_INVOLUTION_NEG (V : Set V3) (X : Set V3) (r : Set V3 → Set V3)
    (e : Set V3) (_hs : saturated V) (_hp : Packing V) (_hm : X ∈ mcellSet V)
    (_he : e ∈ criticalEdgeX V X) (_hb : betaBump V e X ≠ 0)
    (hr : (fun e => VX V X \ e) = r) :
    betaBump V (r e) X = -betaBump V e X := by
  have hr' : ∀ w : Set V3, r w = VX V X \ w := fun w => by rw [← hr]
  have hsub : e ⊆ VX V X := by
    simp only [criticalEdgeX, Set.mem_setOf_eq] at _he
    obtain ⟨u, v, rfl, hxe, -, -⟩ := _he
    obtain ⟨w, w', heq, hw, hw', -⟩ := hxe
    have hu' : u = w ∨ u = w' := by
      have hmem : u ∈ ({w, w'} : Set V3) := by rw [← heq]; simp
      simpa using hmem
    have hv' : v = w ∨ v = w' := by
      have hmem : v ∈ ({w, w'} : Set V3) := by rw [← heq]; simp
      simpa using hmem
    intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | rfl
    · rcases hu' with h | h
      · rw [h]
        exact hw
      · rw [h]
        exact hw'
    · rcases hv' with h | h
      · rw [h]
        exact hw
      · rw [h]
        exact hw'
  have hE0 : VX V X \ (VX V X \ e) = e := by
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hx
      exact h2 ⟨h1, hx⟩
    · intro hx
      exact ⟨hsub hx, fun h => h.2 hx⟩
  have hcond : X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      VX V X \ e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = VX V X \ e ∨ f ∈ subcriticalEdgeX V X := by
    by_contra hcf
    simp only [betaBump] at _hb
    rw [if_neg (fun hconj => hcf ⟨hconj.1, hconj.2.1, hconj.2.2.1, hconj.2.2.2.1,
      hconj.2.2.2.2⟩)] at _hb
    exact _hb rfl
  have hc2 : X ∈ mcellSet V ∧ ¬nullSet X ∧ VX V X \ e ∈ criticalEdgeX V X ∧
      e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = VX V X \ e ∨ f = e ∨ f ∈ subcriticalEdgeX V X :=
    ⟨hcond.1, hcond.2.1, hcond.2.2.2.1, hcond.2.2.1, fun f hf => by
      rcases hcond.2.2.2.2 f hf with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)⟩
  simp only [betaBump, hr', hE0]
  rw [if_pos hc2, if_pos hcond]
  ring

theorem SUM_BETA_BUMP_LEMMA (V : Set V3) (X : Set V3) (_hs : saturated V)
    (_hp : Packing V) (_hm : X ∈ mcellSet V) :
    setSum {e | e ∈ criticalEdgeX V X} (fun e => betaBump V e X) = 0 := by
  classical
  set r : Set V3 → Set V3 := fun e => VX V X \ e with hrdef
  have hr' : (fun e => VX V X \ e) = r := rfl
  -- the vertex set of `X` is (empty or) a list-point-set, hence finite
  have hfinVX : (VX V X).Finite := by
    by_cases hn : nullSet X
    · simp only [VX, if_pos hn]
      exact Set.finite_empty
    · simp only [VX, if_pos hn]
      split_ifs
      · exact Set.finite_empty
      · exact Set.Finite.ofFinset
          (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).toFinset
          (fun x => by simp [setOfList])
  have hfinE : (edgeX V X).Finite := by
    have hsub : edgeX V X
        ⊆ (fun p : V3 × V3 => ({p.1, p.2} : Set V3)) '' (VX V X ×ˢ VX V X) := by
      rintro e ⟨u, v, rfl, hu, hv, -⟩
      exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
    exact (Set.Finite.image _ (hfinVX.prod hfinVX)).subset hsub
  have hfin : {e : Set V3 | e ∈ criticalEdgeX V X}.Finite := by
    refine Set.Finite.subset hfinE ?_
    intro e he
    simp only [criticalEdgeX, Set.mem_setOf_eq] at he
    obtain ⟨u, v, rfl, hxe, -, -⟩ := he
    exact hxe
  haveI : Fintype ↥({e : Set V3 | e ∈ criticalEdgeX V X} : Set (Set V3)) := hfin.fintype
  set F := hfin.toFinset.filter (fun e => betaBump V e X ≠ 0) with hFdef
  -- split the sum: the `β = 0` part contributes nothing
  have hsplit : ∑ e ∈ hfin.toFinset, betaBump V e X
      = ∑ e ∈ F, betaBump V e X := by
    rw [hFdef, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e he => ?_)
    by_cases hm : betaBump V e X = 0
    · rw [if_neg (fun hne => absurd hm hne), hm]
    · rw [if_pos hm]
  have hFmaps : ∀ e ∈ F, r e ∈ F := by
    intro e he
    have hne : betaBump V e X ≠ 0 := (Finset.mem_filter.1 he).2
    have hcrit : e ∈ criticalEdgeX V X := by simpa using (Finset.mem_filter.1 he).1
    have hrc := BETA_BUMP_INVOLUTION_CRITICAL V X r e _hs _hp _hm hcrit hne hr'
    have hrne := BETA_BUMP_INVOLUTION_NEG V X r e _hs _hp _hm hcrit hne hr'
    refine Finset.mem_filter.2 ⟨by simpa using hrc, fun hzero => hne ?_⟩
    rw [hrne] at hzero
    linarith
  have hFinv : ∀ e ∈ F, r (r e) = e := fun e he =>
    BETA_BUMP_INVOLUTION V X r e _hs _hp _hm (by simpa using
      (Finset.mem_filter.1 he).1) hr'
  have hFpair : ∀ e ∈ F, betaBump V (r e) X = -betaBump V e X := fun e he =>
    BETA_BUMP_INVOLUTION_NEG V X r e _hs _hp _hm (by simpa using
      (Finset.mem_filter.1 he).1) (by simpa using (Finset.mem_filter.1 he).2) hr'
  have hFsum : ∑ e ∈ F, betaBump V e X = 0 := by
    have hinj : ∀ e ∈ F, ∀ f ∈ F, r e = r f → e = f := by
      intro e he f hf hcon
      rw [← hFinv e he, ← hFinv f hf, hcon]
    have hFimg : F.image r = F := by
      ext e
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact hFmaps f hf
      · intro he
        exact ⟨r e, hFmaps e he, hFinv e he⟩
    have hre : ∑ e ∈ F.image r, betaBump V e X
        = ∑ e ∈ F, betaBump V (r e) X := by
      rw [Finset.sum_image (fun x hx y hy hcon =>
        hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hcon)]
    have hFI : ∑ e ∈ F.image r, betaBump V e X
        = ∑ e ∈ F, betaBump V e X := by
      rw [hFimg]
    have hpairS : ∑ e ∈ F, betaBump V (r e) X
        = -∑ e ∈ F, betaBump V e X := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun e he => hFpair e he)
    linarith [hre, hFI, hpairS]
  rw [setSum, dif_pos hfin, hsplit, hFsum]

/-- Flyspeck `CRITICAL_EDGEX_BOUND` (`bump.hl`): uniform bound on `|radV e - h0|` over critical edges. -/
theorem CRITICAL_EDGEX_BOUND :
    ∃ c1 : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3),
      e ∈ criticalEdgeX V X → abs (radV e - h0) ≤ c1 := by
  refine ⟨max (abs (hminus - h0)) (abs (hplus - h0)), fun V X e he => ?_⟩
  simp only [criticalEdgeX, Set.mem_setOf_eq] at he
  obtain ⟨u, v, rfl, -, hlo, hhi⟩ := he
  have hlr : hl [u, v] = radV ({u, v} : Set V3) := by
    simp only [hl, setOfList]
    congr 1
    ext x
    simp
  rw [hlr] at hlo hhi
  rcases le_or_gt (radV ({u, v} : Set V3)) h0 with hr | hr
  · rw [abs_of_nonpos (show radV ({u, v} : Set V3) - h0 ≤ 0 from by linarith)]
    calc -(radV ({u, v} : Set V3) - h0) = h0 - radV ({u, v} : Set V3) := by ring
      _ ≤ h0 - hminus := by linarith
      _ = abs (h0 - hminus) :=
          (abs_of_nonneg (show 0 ≤ h0 - hminus from by linarith)).symm
      _ = abs (hminus - h0) := abs_sub_comm _ _
      _ ≤ max (abs (hminus - h0)) (abs (hplus - h0)) := le_max_left _ _
  · rw [abs_of_nonneg (show 0 ≤ radV ({u, v} : Set V3) - h0 from by linarith)]
    calc radV ({u, v} : Set V3) - h0 ≤ hplus - h0 := by linarith
      _ = abs (hplus - h0) :=
          (abs_of_nonneg (show 0 ≤ hplus - h0 from by linarith)).symm
      _ ≤ max (abs (hminus - h0)) (abs (hplus - h0)) := le_max_right _ _

theorem ABS_BUMP (h c1 : ℝ) (hc : abs (h - h0) ≤ c1) :
    abs (bump h) ≤ abs 0.005 * (1 + c1 ^ 2 / abs ((hplus - h0) ^ 2)) := by
  have hden : (0:ℝ) < abs ((hplus - h0) ^ 2) :=
    abs_pos.mpr (pow_ne_zero 2 (show hplus - h0 ≠ 0 by norm_num [hplus, h0]))
  have hsq : abs (h - h0) ^ 2 ≤ c1 ^ 2 := by
    nlinarith [abs_nonneg (h - h0), hc]
  unfold bump
  have h1 : abs (1 - (h - h0) ^ 2 / (hplus - h0) ^ 2)
      ≤ 1 + abs ((h - h0) ^ 2) / abs ((hplus - h0) ^ 2) := by
    have hq : abs ((h - h0) ^ 2 / (hplus - h0) ^ 2)
        ≤ abs ((h - h0) ^ 2) / abs ((hplus - h0) ^ 2) := by
      rw [abs_div]
    rcases le_or_gt 1 ((h - h0) ^ 2 / (hplus - h0) ^ 2) with hx | hx
    · rw [abs_of_nonpos (by linarith)]
      linarith [le_abs_self ((h - h0) ^ 2 / (hplus - h0) ^ 2), hq]
    · rw [abs_of_pos (by linarith)]
      linarith [neg_le_abs ((h - h0) ^ 2 / (hplus - h0) ^ 2), hq]
  have hD : (0:ℝ) < (abs ((hplus - h0) ^ 2))⁻¹ := inv_pos.mpr hden
  have hsq2 : abs ((h - h0) ^ 2) ≤ c1 ^ 2 := by rw [abs_pow]; exact hsq
  have h2 : abs ((h - h0) ^ 2) / abs ((hplus - h0) ^ 2)
      ≤ c1 ^ 2 / abs ((hplus - h0) ^ 2) := by
    rw [div_eq_inv_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsq2 (le_of_lt hD)
  calc abs (0.005 * (1 - (h - h0) ^ 2 / (hplus - h0) ^ 2))
      = abs 0.005 * abs (1 - (h - h0) ^ 2 / (hplus - h0) ^ 2) := abs_mul _ _
    _ ≤ abs 0.005 * (1 + c1 ^ 2 / abs ((hplus - h0) ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [h1, h2]) (abs_nonneg _)

theorem BOUND_BETA_BUMP :
    ∃ c : ℝ, ∀ (V : Set V3) (X : Set V3) (e : Set V3), saturated V → Packing V →
      X ∈ mcellSet V → e ∈ criticalEdgeX V X → betaBump V e X ≤ c := by
  obtain ⟨c1, hc1⟩ := CRITICAL_EDGEX_BOUND
  have hbound : (0:ℝ) ≤ abs 0.005 * (1 + c1 ^ 2 / abs ((hplus - h0) ^ 2)) := by
    refine mul_nonneg (abs_nonneg _) ?_
    have h1 : (0:ℝ) ≤ c1 ^ 2 := sq_nonneg c1
    have h2 : (0:ℝ) ≤ abs ((hplus - h0) ^ 2) := abs_nonneg _
    have h3 : (0:ℝ) ≤ c1 ^ 2 / abs ((hplus - h0) ^ 2) := div_nonneg h1 h2
    linarith
  refine ⟨2 * abs 0.005 * (1 + c1 ^ 2 / abs ((hplus - h0) ^ 2)),
    fun V X e _ _ _ he => ?_⟩
  by_cases hcond : X ∈ mcellSet V ∧ ¬nullSet X ∧ e ∈ criticalEdgeX V X ∧
      VX V X \ e ∈ criticalEdgeX V X ∧
      ∀ f ∈ edgeX V X, f = e ∨ f = VX V X \ e ∨ f ∈ subcriticalEdgeX V X
  · have hb : betaBump V e X = bump (radV e) - bump (radV (VX V X \ e)) := by
      simp only [betaBump]
      rw [if_pos hcond]
    rw [hb]
    have hab := ABS_BUMP (radV e) c1 (hc1 V X e he)
    have hab' := ABS_BUMP (radV (VX V X \ e)) c1 (hc1 V X (VX V X \ e) hcond.2.2.2.1)
    calc bump (radV e) - bump (radV (VX V X \ e))
        ≤ abs (bump (radV e)) + abs (bump (radV (VX V X \ e))) := by
          linarith [le_abs_self (bump (radV e)),
            neg_le_abs (bump (radV (VX V X \ e)))]
      _ ≤ 2 * abs 0.005 * (1 + c1 ^ 2 / abs ((hplus - h0) ^ 2)) := by linarith
  · simp only [betaBump]
    rw [if_neg hcond]
    linarith

end BumpP4

end Kepler.Text
