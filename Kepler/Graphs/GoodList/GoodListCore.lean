/-
  Kepler/Graphs/GoodList/GoodListCore — Zero-Mathlib `GoodList` core definitions
  and linear-time bitmask Bool checker (`goodListFastB`) + pure-kernel soundness.

  Decoupled from `PlaneGraphIso` / Mathlib / `ArchiveData` so all archive
  `GoodListShard*` modules compile in `farm0` (Zero-Mathlib, < 0.4 GiB RSS)
  without loading Mathlib or all four archives.
-/
module

@[expose] public section

namespace Kepler.Assembly

/-! ### Core `list_hypermap` definitions (Zero-Mathlib, defeq to `fgraph ℕ := List (List ℕ)`) -/

/-- HOL `list_pairs`（list_hypermap-compiled.hl:19）：`list_pairs list = zip list (rot 1 list)`，
其中 ssreflect `rot n s = drop n s ++ take n s`（已内联 `n = 1`）。 -/
def listPairsFast (l : List α) : List (α × α) := l.zip (l.drop 1 ++ l.take 1)

/-- HOL `list_of_darts`（list_hypermap-compiled.hl:20-21）：
`foldr (λlist a. (list_pairs list) ++ a) [] L`，即 `flatten (map list_pairs L)`。 -/
def listOfDartsFast (L : List (List Nat)) : List (Nat × Nat) := (L.map listPairsFast).flatten

/-- HOL `good_list`（list_hypermap-compiled.hl:62-65）逐句镜像（Zero-Mathlib 副本，与 `GoodList` defeq）。 -/
def GoodListProp (L : List (List Nat)) : Prop :=
  (listOfDartsFast L).Nodup ∧ (∀ l ∈ L, l ≠ []) ∧
    ∀ d ∈ listOfDartsFast L, (d.2, d.1) ∈ listOfDartsFast L

/-- HOL `ALL good_list a`（Zero-Mathlib 副本，与 `AllGoodList` defeq）。 -/
def AllGoodListProp (a : List (List (List Nat))) : Prop := ∀ L ∈ a, GoodListProp L

/-! ### Linear-time Zero-Mathlib bitmask Bool checker (`goodListFastB`) -/

/-- Bit test `m[i]` using native C++ kernel `Nat` primitives. -/
@[inline] def glBitTest (m i : Nat) : Bool :=
  !Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0

/-- Bit set `m | (1 <<< i)` using native C++ kernel `Nat` primitives. -/
@[inline] def glBitSet (m i : Nat) : Nat :=
  Nat.lor m (Nat.shiftLeft 1 i)

/-- Pure `Bool` non-empty face check (no Prop `Decidable`). -/
def faceNonEmptyB : List (List Nat) → Bool
  | [] => true
  | [] :: _ => false
  | (_ :: _) :: rest => faceNonEmptyB rest

/-- Single linear pass over `ds = listOfDarts L` checking:
1. every vertex index `< 16` (all Flyspeck archive graphs have vertices in `0..14`),
2. no duplicate dart (`!glBitTest fwd (u*16 + v)`),
3. symmetry (`fwd == rev` at the end, where `rev` records `(v, u)`). -/
def insertDarts (ds : List (Nat × Nat)) (fwd rev : Nat) : Bool :=
  match ds with
  | [] => Nat.beq fwd rev
  | (u, v) :: rest =>
    if Nat.blt u 16 && Nat.blt v 16 then
      let kf := Nat.add (Nat.shiftLeft u 4) v
      if glBitTest fwd kf then false
      else
        let kr := Nat.add (Nat.shiftLeft v 4) u
        insertDarts rest (glBitSet fwd kf) (glBitSet rev kr)
    else false

/-- Fast Zero-Mathlib `GoodList` Bool checker (computes `listOfDarts L` once, O(|ds|) bit ops). -/
def goodListFastB (L : List (List Nat)) : Bool :=
  faceNonEmptyB L && insertDarts (listOfDartsFast L) 0 0

/-! ### Pure-kernel soundness (`goodListFastB L = true → GoodList L`) -/

private def dartKey (d : Nat × Nat) : Nat := Nat.add (Nat.shiftLeft d.1 4) d.2

private theorem dartKey_eq (d : Nat × Nat) : dartKey d = d.1 * 16 + d.2 := by
  change (d.1 <<< 4) + d.2 = d.1 * 16 + d.2
  rw [Nat.shiftLeft_eq]

private theorem dartKey_inj {a b : Nat × Nat}
    (ha2 : a.2 < 16) (hb2 : b.2 < 16) (h : dartKey a = dartKey b) : a = b := by
  rw [dartKey_eq, dartKey_eq] at h
  cases a; cases b
  simp only at ha2 hb2 h ⊢
  exact Prod.ext (by omega) (by omega)

private theorem glBitTest_eq_testBit (m i : Nat) : glBitTest m i = m.testBit i := by
  change (!(Nat.beq (m &&& (1 <<< i)) 0)) = m.testBit i
  have hsh : (1 <<< i : Nat) = 2 ^ i := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh]
  cases h : m.testBit i with
  | true =>
    have hne : m &&& 2 ^ i ≠ 0 := by
      intro hz
      have htb := congrArg (fun n => n.testBit i) hz
      simp [Nat.testBit_and, Nat.testBit_two_pow_self, h] at htb
    cases hb : Nat.beq (m &&& 2 ^ i) 0
    · rfl
    · exact absurd (Nat.beq_eq.mp hb) hne
  | false =>
    have heq : m &&& 2 ^ i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hji : i = j
      · subst hji; simp [h]
      · simp [hji]
    rw [heq]; rfl

private theorem glBitTest_glBitSet (m i j : Nat) :
    glBitTest (glBitSet m i) j = (decide (i = j) || glBitTest m j) := by
  rw [glBitTest_eq_testBit, glBitTest_eq_testBit]
  change (m ||| (1 <<< i)).testBit j = (decide (i = j) || m.testBit j)
  have hsh : (1 <<< i : Nat) = 2 ^ i := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hsh, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_comm]

private theorem faceNonEmptyB_sound :
    ∀ {L : List (List Nat)}, faceNonEmptyB L = true → ∀ l ∈ L, l ≠ []
  | [], _, _, h => by cases h
  | [] :: _, h, _, _ => by simp [faceNonEmptyB] at h
  | (_ :: _) :: rest, h, l, hl => by
    simp only [faceNonEmptyB] at h
    cases hl with
    | head => exact List.cons_ne_nil _ _
    | tail _ hmem => exact faceNonEmptyB_sound h l hmem

private theorem nodup_append_singleton {α : Type} {l : List α} {x : α}
    (hl : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false, not_or] at hl hx ⊢
    exact ⟨⟨hl.1, fun h => hx.1 h.symm⟩, ih hl.2 hx.2⟩

private theorem insertDarts_sound :
    ∀ (ds seen : List (Nat × Nat)) (fwd rev : Nat),
      seen.Nodup →
      (∀ d ∈ seen, d.1 < 16 ∧ d.2 < 16) →
      (∀ d, d.1 < 16 → d.2 < 16 → (glBitTest fwd (dartKey d) = true ↔ d ∈ seen)) →
      (∀ d, d.1 < 16 → d.2 < 16 → (glBitTest rev (dartKey d) = true ↔ (d.2, d.1) ∈ seen)) →
      insertDarts ds fwd rev = true →
      (seen ++ ds).Nodup ∧ ∀ d ∈ seen ++ ds, (d.2, d.1) ∈ seen ++ ds
  | [], seen, fwd, rev, hnd, hlt, hfwd, hrev, hins => by
    simp only [insertDarts, Nat.beq_eq] at hins
    rw [List.append_nil]
    refine ⟨hnd, fun d hd => ?_⟩
    obtain ⟨h1, h2⟩ := hlt d hd
    have hf : glBitTest fwd (dartKey d) = true := (hfwd d h1 h2).mpr hd
    rw [hins] at hf
    exact (hrev d h1 h2).mp hf
  | (u, v) :: rest, seen, fwd, rev, hnd, hlt, hfwd, hrev, hins => by
    simp only [insertDarts] at hins
    split at hins
    · rename_i huv
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at huv
      obtain ⟨hu, hv⟩ := huv
      split at hins
      · cases hins
      · rename_i hnot
        have hnot_true : glBitTest fwd (dartKey (u, v)) = false := by
          cases hbt : glBitTest fwd (dartKey (u, v))
          · rfl
          · exact absurd hbt hnot
        have hnotmem : (u, v) ∉ seen := by
          intro hm
          have ht := (hfwd (u, v) hu hv).mpr hm
          rw [hnot_true] at ht
          cases ht
        have hnd' : (seen ++ [(u, v)]).Nodup := nodup_append_singleton hnd hnotmem
        have hlt' : ∀ d ∈ seen ++ [(u, v)], d.1 < 16 ∧ d.2 < 16 := by
          intro d hd
          rw [List.mem_append, List.mem_singleton] at hd
          cases hd with
          | inl hs => exact hlt d hs
          | inr heq => subst heq; exact ⟨hu, hv⟩
        have hfwd' : ∀ d, d.1 < 16 → d.2 < 16 →
            (glBitTest (glBitSet fwd (dartKey (u, v))) (dartKey d) = true ↔ d ∈ seen ++ [(u, v)]) := by
          intro d hd1 hd2
          rw [glBitTest_glBitSet, Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro h
            cases h with
            | inl hkeq =>
              exact Or.inr (dartKey_inj hd2 hv hkeq.symm)
            | inr hold =>
              exact Or.inl ((hfwd d hd1 hd2).mp hold)
          · intro h
            cases h with
            | inl hs => exact Or.inr ((hfwd d hd1 hd2).mpr hs)
            | inr heq => subst heq; exact Or.inl rfl
        have hrev' : ∀ d, d.1 < 16 → d.2 < 16 →
            (glBitTest (glBitSet rev (dartKey (v, u))) (dartKey d) = true ↔ (d.2, d.1) ∈ seen ++ [(u, v)]) := by
          intro d hd1 hd2
          rw [glBitTest_glBitSet, Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton]
          constructor
          · intro h
            cases h with
            | inl hkeq =>
              have hdeq : d = (v, u) := dartKey_inj hd2 hu hkeq.symm
              subst hdeq
              exact Or.inr rfl
            | inr hold =>
              exact Or.inl ((hrev d hd1 hd2).mp hold)
          · intro h
            cases h with
            | inl hs => exact Or.inr ((hrev d hd1 hd2).mpr hs)
            | inr heq =>
              cases d with | mk d1 d2 =>
                simp only [Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl⟩ := heq
                exact Or.inl rfl
        have hres := insertDarts_sound rest (seen ++ [(u, v)])
          (glBitSet fwd (dartKey (u, v))) (glBitSet rev (dartKey (v, u)))
          hnd' hlt' hfwd' hrev' hins
        simpa [List.append_assoc] using hres
    · cases hins

/-- Pure-kernel soundness of `goodListFastB`: `goodListFastB L = true → GoodListProp L`. -/
theorem good_of_goodListFastB {L : List (List Nat)} (h : goodListFastB L = true) :
    GoodListProp L := by
  unfold goodListFastB at h
  rw [Bool.and_eq_true] at h
  have hne : ∀ l ∈ L, l ≠ [] := faceNonEmptyB_sound h.1
  have h0 : ∀ d : Nat × Nat, d.1 < 16 → d.2 < 16 → (glBitTest 0 (dartKey d) = true ↔ d ∈ ([] : List (Nat × Nat))) := by
    intro d _ _
    simp [glBitTest]
  have h0r : ∀ d : Nat × Nat, d.1 < 16 → d.2 < 16 → (glBitTest 0 (dartKey d) = true ↔ (d.2, d.1) ∈ ([] : List (Nat × Nat))) := by
    intro d _ _
    simp [glBitTest]
  have hds := insertDarts_sound (listOfDartsFast L) [] 0 0 List.nodup_nil
    (fun _ hm => by cases hm) h0 h0r h.2
  exact ⟨hds.1, hne, hds.2⟩

/-- Pure-kernel list soundness: `l.all goodListFastB = true → ∀ L ∈ l, GoodListProp L`. -/
theorem good_of_allFast {l : List (List (List Nat))} (h : l.all goodListFastB = true) :
    AllGoodListProp l :=
  fun L hL => good_of_goodListFastB ((List.all_eq_true.mp h) L hL)

end Kepler.Assembly
