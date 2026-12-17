module

public import Kepler.Text.Local.TameLp.Crttxat

@[expose] public section

/-!
# List Hypermaps (`hypermapOfList`) and `REVERSE`/`MAP` Transport

Combinatorial list-hypermap construction and transport lemmas ported from
Flyspeck `list_hypermap-compiled.hl`, `tame_defs2.hl`, `ELLLNYZ.hl`, and
`tame_list.hl`:
* Generic list navigation (`getD`, `idxOf`, `nextEl`, `prevEl`), `BEq`-instance
  independence (`li_*`), `findFaceDarts`, and `hypermapOfList`.
* `Hypermap.Iso` equivalence bridges, `GoodGraphV4`, and `GoodListNodes`.
* Rotation, list reversal (`REVERSE` conjugation), and map isomorphism (`MAP`
  transport) at both list and `Hypermap` levels (`IsHypermapOfListTl`).
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

/-! ## 1. `hypermapOfList` Construction (`list_hypermap-compiled.hl`:152–517) -/

section S1HypermapOfList
open Kepler.Assembly (listPairs listOfDarts findFaceDarts eList fList nList nextEl prevEl GoodList)
open Kepler.Graphs (fgraph)

theorem listPairs_nil_iff : listPairs ([] : List ℕ) = [] := by
  simp [listPairs]

theorem findFaceDarts_none {L : fgraph ℕ} {z : ℕ × ℕ}
    (hn : L.find? (fun l => decide (z ∈ listPairs l)) = none) :
    findFaceDarts L z = [] := by
  unfold findFaceDarts
  rw [hn]
  simp [listPairs_nil_iff]

theorem findFaceDarts_some {L : fgraph ℕ} {z : ℕ × ℕ} {l' : List ℕ}
    (hs : L.find? (fun l => decide (z ∈ listPairs l)) = some l') :
    findFaceDarts L z = listPairs l' ∧ z ∈ listPairs l' ∧ l' ∈ L := by
  refine ⟨?_, ?_, List.mem_of_find?_eq_some hs⟩
  · unfold findFaceDarts
    rw [hs]
    simp
  · have h2 := List.find?_some hs
    simpa using h2

/-! ### 1a. Generic `getD` and `idxOf` Layer -/

section GenericList
variable {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]

theorem getD_eq_getElem_of_lt {s : List α} {j : ℕ} (hj : j < s.length) (d : α) :
    s.getD j d = s[j]'hj := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp

theorem headD_eq_getD_zero (s : List α) (d : α) :
    s.headD d = s.getD 0 d := by
  cases s with
  | nil => rfl
  | cons a t => rfl

theorem getD_next {s : List α} {j : ℕ} (hj1 : j + 1 < s.length) (d : α) :
    s.getD ((j + 1) % s.length) d = s.getD (j + 1) d := by
  rw [Nat.mod_eq_of_lt hj1]

theorem getD_prev {s : List α} {j : ℕ} (hj : j < s.length) (hj0 : j ≠ 0)
    (d : α) : s.getD ((j + s.length - 1) % s.length) d = s.getD (j - 1) d := by
  have h2 : j + s.length - 1 = (j - 1) + s.length := by omega
  have hjm1 : j - 1 < s.length := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hjm1]

theorem getD_wrap_next {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getD ((s.length - 1 + 1) % s.length) d = s.getD 0 d := by
  have h0 : (s.length - 1 + 1) % s.length = 0 := by
    have e : s.length - 1 + 1 = s.length := by omega
    rw [e, Nat.mod_self]
  rw [h0]

theorem getD_wrap_prev {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getD ((0 + s.length - 1) % s.length) d = s.getD (s.length - 1) d := by
  have h0 : (0 + s.length - 1) % s.length = s.length - 1 := by
    rw [Nat.zero_add, Nat.mod_eq_of_lt (show s.length - 1 < s.length from by omega)]
  rw [h0]

theorem getElem_idxOf {s : List α} {x : α} (hx : x ∈ s) :
    s[s.idxOf x]'(List.idxOf_lt_length_iff.mpr hx) = x := by
  induction s with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hxa : x = a
    · subst hxa
      simp only [List.idxOf_cons_self]
      rfl
    · have hmem : x ∈ t := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h hxa
        · exact h
      have hne : a ≠ x := fun h => hxa h.symm
      simp only [List.idxOf_cons_ne t hne, List.getElem_cons_succ]
      exact ih hmem

theorem idxOf_getElem {s : List α} (hn : s.Nodup) {i : ℕ} (hi : i < s.length) :
    s.idxOf s[i] = i := by
  induction s generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      exact List.idxOf_cons_self
    | succ j =>
      have hlen : (a :: t).length = t.length + 1 := List.length_cons
      have hj : j < t.length := by omega
      have hmem : t[j] ∈ t := List.getElem_mem hj
      have hne : a ≠ t[j] := fun h => (List.nodup_cons.mp hn).1 (h ▸ hmem)
      simp only [List.getElem_cons_succ, List.idxOf_cons_ne t hne]
      exact congrArg Nat.succ (ih (List.nodup_cons.mp hn).2 hj)

/-! ### 1b. `nextEl` and `prevEl` Layer -/

theorem nextEl_eq_getD {s : List α} {x : α} (hx : x ∈ s) :
    nextEl s x = s.getD ((s.idxOf x + 1) % s.length) x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hlt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  unfold nextEl
  by_cases he : s.idxOf x = s.length - 1
  · have hz : (s.idxOf x + 1) % s.length = (s.length - 1 + 1) % s.length := by
      rw [he]
    rw [if_pos he, hz, getD_wrap_next hpos, headD_eq_getD_zero]
  · have hj1 : s.idxOf x + 1 < s.length := by omega
    rw [if_neg he, getD_next hj1]

theorem nextEl_mem_of_mem {s : List α} {x : α} (hx : x ∈ s) :
    nextEl s x ∈ s := by
  rw [nextEl_eq_getD hx]
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  rw [getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
  exact List.getElem_mem (Nat.mod_lt _ hpos)

theorem getD_mem {s : List α} {j : ℕ} (d : α) : s.getD j d ∈ s ∨ s.getD j d = d := by
  by_cases hj : j < s.length
  · left
    rw [getD_eq_getElem_of_lt hj]
    exact List.getElem_mem hj
  · right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    simp

theorem getLastD_eq_getElem_last {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getLastD d = s[s.length - 1]'(by omega) := by
  induction s with
  | nil => simp at hpos
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem
          (show (a :: b :: u).length - 1 < (a :: b :: u).length from by omega)]
      simp

theorem prevEl_mem_of_mem {s : List α} {x : α} (hx : x ∈ s) : prevEl s x ∈ s := by
  unfold prevEl
  split
  · exact hx
  split
  · rename_i h0
    have hmem : s.getD (s.length - 1) x ∈ s ∨ s.getD (s.length - 1) x = x :=
      getD_mem (j := s.length - 1) (d := x)
    rw [List.getD_eq_getElem?_getD] at hmem
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
    rcases hmem with hmem | heq
    · exact hmem
    · rw [heq]
      exact hx
  · rename_i h0
    rcases getD_mem
      (j := @List.idxOf α (instBEqOfDecidableEq (α := α)) x s - 1) (d := x) with hmem | heq
    · exact hmem
    · rw [heq]
      exact hx

/-! ### 1c. `BEq`-Instance Independence for `idxOf` (`li_*`) -/

/-- `List.idxOf` 对 LawfulBEq 实例不敏感：同一列表同一元，两个 LawfulBEq
实例给出的下标逐点一致。 -/
theorem li_idxOf_of_lawful {α : Type*} {e f : BEq α}
    (he : @LawfulBEq α e) (hf : @LawfulBEq α f) (s : List α) (x : α) :
    @List.idxOf α e x s = @List.idxOf α f x s := by
  induction s generalizing x with
  | nil => rfl
  | cons b t ih =>
    rw [@List.idxOf_cons α b t x e, @List.idxOf_cons α b t x f]
    by_cases h : b = x
    · subst h
      have e1 : @BEq.beq α e b b = true := @beq_self_eq_true α e he.toReflBEq b
      have f1 : @BEq.beq α f b b = true := @beq_self_eq_true α f hf.toReflBEq b
      rw [e1, f1, ih]
    · have h1 : @BEq.beq α e b x = false := by
        cases hb : @BEq.beq α e b x with
        | false => rfl
        | true => exact absurd ((@beq_iff_eq α e he).mp hb) h
      have h2 : @BEq.beq α f b x = false := by
        cases hb : @BEq.beq α f b x with
        | false => rfl
        | true => exact absurd ((@beq_iff_eq α f hf).mp hb) h
      rw [h1, h2, ih]

/-- 双世界 idxOf 桥：`prevEl` def-body 内部（`instBEqOfDecidableEq`）与外部
（`[BEq α]`，ℕ×ℕ 处 `instBEqProd`）的 `idxOf` 逐点一致。 -/
theorem li_idxOf_congr (s : List α) (x : α) :
    @List.idxOf α (instBEqOfDecidableEq (α := α)) x s = List.idxOf x s :=
  li_idxOf_of_lawful (by infer_instance) (by infer_instance) s x

/-- 越界默认元无关：下标在界内时 `getD` 与默认元取值无关（getD 无证明分量，
可安全被 `rw` 抽象）。 -/
theorem li_getD_congr_default {s : List α} {j : ℕ} (hj : j < s.length) {d d' : α} :
    s.getD j d = s.getD j d' := by
  rw [getD_eq_getElem_of_lt hj, getD_eq_getElem_of_lt hj]

/-- `getLastD` 的 getD 形（沿用 `getLastD_eq_getElem_last`，但无 getElem
证明分量）。 -/
theorem li_getLastD_getD {s : List α} (hpos : 0 < s.length) (d : α) :
    s.getLastD d = s.getD (s.length - 1) d := by
  rw [getLastD_eq_getElem_last hpos,
    getD_eq_getElem_of_lt (show s.length - 1 < s.length from by omega)]

theorem prevEl_nextEl {s : List α} (hn : s.Nodup) {x : α} (hx : x ∈ s) :
    prevEl s (nextEl s x) = x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hmem : nextEl s x ∈ s := nextEl_mem_of_mem hx
  have hx1 : s.getD (s.idxOf x) x = x := by
    rw [getD_eq_getElem_of_lt hilt]
    exact getElem_idxOf hx
  have hnext_idx : s.idxOf (nextEl s x) = (s.idxOf x + 1) % s.length := by
    rw [nextEl_eq_getD hx, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
    exact idxOf_getElem hn (Nat.mod_lt _ hpos)
  unfold prevEl
  rw [if_neg (show ¬(nextEl s x ∉ s) from by simp [hmem]), li_idxOf_congr, hnext_idx]
  split
  · rename_i hmod
    have hi1 : s.idxOf x + 1 ≤ s.length := by omega
    have hlen : s.idxOf x = s.length - 1 := by
      rcases Nat.eq_or_lt_of_le hi1 with he | hlt
      · omega
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    rw [li_getLastD_getD hpos, ← hlen]
    exact (li_getD_congr_default hilt).trans hx1
  · rename_i hmodne
    have hi1 : s.idxOf x + 1 ≤ s.length := by omega
    have hlt : s.idxOf x + 1 < s.length := by
      rcases Nat.eq_or_lt_of_le hi1 with he | hlt2
      · rw [he, Nat.mod_self] at hmodne; exact absurd rfl hmodne
      · exact hlt2
    have hmod : (s.idxOf x + 1) % s.length = s.idxOf x + 1 := Nat.mod_eq_of_lt hlt
    have him1 : s.idxOf x + 1 - 1 = s.idxOf x := by omega
    rw [hmod, him1]
    exact (li_getD_congr_default hilt).trans hx1

theorem nextEl_prevEl {s : List α} (hn : s.Nodup) {x : α} (hx : x ∈ s) :
    nextEl s (prevEl s x) = x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  have hmem : prevEl s x ∈ s := prevEl_mem_of_mem hx
  have hx1 : s.getD (s.idxOf x) x = x := by
    rw [getD_eq_getElem_of_lt hilt]
    exact getElem_idxOf hx
  have hy_getD : prevEl s x = s.getD ((s.idxOf x + s.length - 1) % s.length) x := by
    unfold prevEl
    rw [if_neg (show ¬(x ∉ s) from by simp [hx]), li_idxOf_congr]
    split
    · rename_i h0
      rw [h0, getD_wrap_prev hpos]
      exact li_getLastD_getD hpos x
    · rename_i hne
      exact (getD_prev hilt hne x).symm
  have hy_idx : s.idxOf (prevEl s x) = (s.idxOf x + s.length - 1) % s.length := by
    rw [hy_getD, getD_eq_getElem_of_lt (Nat.mod_lt _ hpos)]
    exact idxOf_getElem hn (Nat.mod_lt _ hpos)
  rw [nextEl_eq_getD hmem, hy_idx]
  rcases Nat.eq_zero_or_pos (s.idxOf x) with h0 | hne0
  · have hm : (0 + s.length - 1) % s.length = s.length - 1 := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h0, hm, getD_wrap_next hpos]
    calc s.getD 0 (prevEl s x) = s.getD 0 x := li_getD_congr_default hpos
      _ = x := by rw [h0] at hx1; exact hx1
  · have hk : (s.idxOf x + s.length - 1) % s.length = s.idxOf x - 1 := by
      have e : s.idxOf x + s.length - 1 = (s.idxOf x - 1) + s.length := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show s.idxOf x - 1 < s.length from by omega)]
    have hidx1 : s.idxOf x - 1 + 1 = s.idxOf x := by omega
    rw [hk, hidx1, Nat.mod_eq_of_lt hilt]
    exact (li_getD_congr_default hilt).trans hx1

/-! ### 1d. `flatten` Layer -/

theorem flatten_nodup_inj {β : Type*} [DecidableEq β] {S : List (List β)}
    (hn : S.flatten.Nodup) {s₁ s₂ : List β} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S)
    {d : β} (hd₁ : d ∈ s₁) (hd₂ : d ∈ s₂) : s₁ = s₂ := by
  induction S with
  | nil => cases h₁
  | cons s t ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
    · rfl
    · exact absurd rfl (hn.2.2 d hd₁ d (List.mem_flatten.mpr ⟨s₂, h₂, hd₂⟩))
    · exact absurd rfl (hn.2.2 d hd₂ d (List.mem_flatten.mpr ⟨s₁, h₁, hd₁⟩))
    · exact ih hn.2.1 h₁ h₂

theorem flatten_nodup_mem {β : Type*} [DecidableEq β] {S : List (List β)}
    (hn : S.flatten.Nodup) {s : List β} (hs : s ∈ S) : s.Nodup := by
  induction S with
  | nil => cases hs
  | cons s t ih =>
    rw [List.flatten_cons, List.nodup_append] at hn
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hn.1
    · exact ih hn.2.1 hs

end GenericList

/-! ### 1e. `findFaceDarts` Layer -/

theorem dart_in_face (L : fgraph ℕ) (d : ℕ × ℕ) :
    d ∈ findFaceDarts L d ↔ d ∈ listOfDarts L := by
  unfold listOfDarts
  by_cases hval : L.find? (fun l => decide (d ∈ listPairs l)) = none
  · rw [findFaceDarts_none hval]
    constructor
    · intro hm
      exact absurd hm (by simp)
    · intro hm
      obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hm
      rw [List.mem_map] at hl
      obtain ⟨l', hl', hdl'⟩ := hl
      exact absurd (by rw [hdl']; simpa using hdl) (List.find?_eq_none.mp hval l' hl')
  · obtain ⟨l', hl''⟩ := Option.ne_none_iff_exists.mp hval
    have hfeq : L.find? (fun l => decide (d ∈ listPairs l)) = some l' := hl''.symm
    obtain ⟨heq, hdl', hl'mem⟩ := findFaceDarts_some hfeq
    rw [heq]
    constructor
    · intro hm
      exact List.mem_flatten.mpr ⟨listPairs l', List.mem_map.mpr ⟨l', hl'mem, rfl⟩, hm⟩
    · intro _
      exact hdl'

theorem mem_darts_of_mem_findFace (L : fgraph ℕ) {y d : ℕ × ℕ}
    (h : y ∈ findFaceDarts L d) : y ∈ listOfDarts L := by
  by_cases hval : L.find? (fun l => decide (d ∈ listPairs l)) = none
  · rw [findFaceDarts_none hval] at h
    simp at h
  · obtain ⟨l', hl''⟩ := Option.ne_none_iff_exists.mp hval
    have hfeq : L.find? (fun l => decide (d ∈ listPairs l)) = some l' := hl''.symm
    obtain ⟨heq, _, hl'mem⟩ := findFaceDarts_some hfeq
    rw [heq] at h
    exact List.mem_flatten.mpr ⟨listPairs l',
      List.mem_map.mpr ⟨l', hl'mem, rfl⟩, h⟩

/-- 自我定位：`z ∈ findFaceDarts L z` 给出 face 列表见证。 -/
theorem findFaceDarts_ex_of_self {L : fgraph ℕ} {z : ℕ × ℕ} (hz : z ∈ findFaceDarts L z) :
    ∃ l : List ℕ, l ∈ L ∧ findFaceDarts L z = listPairs l ∧ z ∈ listPairs l := by
  by_cases hval : L.find? (fun l => decide (z ∈ listPairs l)) = none
  · rw [findFaceDarts_none hval] at hz
    simp at hz
  · obtain ⟨l', hl''⟩ := Option.ne_none_iff_exists.mp hval
    have hfeq : L.find? (fun l => decide (z ∈ listPairs l)) = some l' := hl''.symm
    obtain ⟨heq, hzl', hl'mem⟩ := findFaceDarts_some hfeq
    exact ⟨l', hl'mem, heq, hzl'⟩

theorem findFaceDarts_eq_of_mem {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {l : List ℕ} (hl : l ∈ L) {d : ℕ × ℕ} (hd : d ∈ listPairs l) :
    findFaceDarts L d = listPairs l := by
  have hflat : ((L.map listPairs).flatten).Nodup := hn
  by_cases hval : L.find? (fun l => decide (d ∈ listPairs l)) = none
  · rw [List.find?_eq_none] at hval
    have hnc := hval l hl
    simp at hnc
    exact absurd hd hnc
  · obtain ⟨l', hl''⟩ := Option.ne_none_iff_exists.mp hval
    have hfeq : L.find? (fun l => decide (d ∈ listPairs l)) = some l' := hl''.symm
    obtain ⟨heq, hdl', hl'mem⟩ := findFaceDarts_some hfeq
    rw [heq]
    exact flatten_nodup_inj hflat (List.mem_map.mpr ⟨l', hl'mem, rfl⟩)
      (List.mem_map.mpr ⟨l, hl, rfl⟩) hdl' hd

/-- face 列表相容：同处一面的两个 dart 有相同 face。 -/
theorem findFaceDarts_congr_of_mem {L : fgraph ℕ} (hn : (listOfDarts L).Nodup)
    {z d : ℕ × ℕ} (hd : d ∈ listOfDarts L) (hz : z ∈ findFaceDarts L d) :
    findFaceDarts L z = findFaceDarts L d := by
  have hz' : z ∈ findFaceDarts L z := dart_in_face L z |>.mpr
    (mem_darts_of_mem_findFace L hz)
  have hd' : d ∈ findFaceDarts L d := dart_in_face L d |>.mpr hd
  obtain ⟨l1, hl1, e1, hd1⟩ := findFaceDarts_ex_of_self hz'
  obtain ⟨l0, hl0, e0, _⟩ := findFaceDarts_ex_of_self hd'
  have hz0 : z ∈ listPairs l0 := by rw [← e0]; exact hz
  have hpl : listPairs l1 = listPairs l0 :=
    flatten_nodup_inj hn (List.mem_map.mpr ⟨l1, hl1, rfl⟩) (List.mem_map.mpr ⟨l0, hl0, rfl⟩)
      hd1 hz0
  rw [e1, hpl, ← e0]

theorem findFaceDarts_nodup {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) (d : ℕ × ℕ) :
    (findFaceDarts L d).Nodup := by
  by_cases hval : L.find? (fun l => decide (d ∈ listPairs l)) = none
  · rw [findFaceDarts_none hval]
    simp
  · obtain ⟨l', hl''⟩ := Option.ne_none_iff_exists.mp hval
    have hfeq : L.find? (fun l => decide (d ∈ listPairs l)) = some l' := hl''.symm
    have h1 := (findFaceDarts_some hfeq).1
    rw [h1]
    exact flatten_nodup_mem hn (List.mem_map.mpr ⟨l', List.mem_of_find?_eq_some hfeq, rfl⟩)

/-! ### 1f. `fList`, `nList`, and `eList` Layer -/

theorem findFace_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : findFaceDarts L (fList L d) = findFaceDarts L d :=
  findFaceDarts_congr_of_mem hn hd (nextEl_mem_of_mem (dart_in_face L d |>.mpr hd))

theorem fList_mem_darts {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : fList L d ∈ listOfDarts L :=
  mem_darts_of_mem_findFace L (nextEl_mem_of_mem (dart_in_face L d |>.mpr hd))

theorem fList_prev_inverse {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : fList L (prevEl (findFaceDarts L d) d) = d := by
  have hdn : d ∈ findFaceDarts L d := dart_in_face L d |>.mpr hd
  show nextEl (findFaceDarts L (prevEl (findFaceDarts L d) d))
      (prevEl (findFaceDarts L d) d) = d
  rw [show findFaceDarts L (prevEl (findFaceDarts L d) d) = findFaceDarts L d from
    findFaceDarts_congr_of_mem hn hd (prevEl_mem_of_mem hdn)]
  have hnod : (findFaceDarts L d).Nodup := findFaceDarts_nodup hn d
  exact nextEl_prevEl hnod hdn

theorem prev_fList_inverse {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) :
    prevEl (findFaceDarts L (fList L d)) (fList L d) = d := by
  rw [findFace_fList hn hd]
  show prevEl (findFaceDarts L d) (nextEl (findFaceDarts L d) d) = d
  exact prevEl_nextEl (findFaceDarts_nodup hn d) (dart_in_face L d |>.mpr hd)

theorem eList_inj {a b : ℕ × ℕ} (h : eList a = eList b) : a = b := by
  have h1 : a.2 = b.2 := congrArg Prod.fst h
  have h2 : a.1 = b.1 := congrArg Prod.snd h
  exact Prod.ext h2 h1

theorem bijOn_eList {L : fgraph ℕ} (hL : GoodList L) :
    Set.BijOn eList {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} :=
  ⟨fun d hd => hL.2.2 d hd, fun a _ b _ heq => eList_inj heq,
    fun y hy => ⟨eList y, hL.2.2 y hy, rfl⟩⟩

theorem nList_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : nList L (fList L d) = eList d := by
  show eList (prevEl (findFaceDarts L (fList L d)) (fList L d)) = _
  rw [findFace_fList hn hd]
  show eList (prevEl (findFaceDarts L d) (nextEl (findFaceDarts L d) d)) = eList d
  exact congrArg eList (prevEl_nextEl (findFaceDarts_nodup hn d)
    (dart_in_face L d |>.mpr hd))

theorem bijOn_fList {L : fgraph ℕ} (hn : (listOfDarts L).Nodup) :
    Set.BijOn (fList L) {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} := by
  refine ⟨fun d hd => fList_mem_darts hn hd, fun a ha b hb heq => ?_, fun y hy => ?_⟩
  · have hla := prev_fList_inverse hn ha
    have hlb := prev_fList_inverse hn hb
    calc a = prevEl (findFaceDarts L (fList L a)) (fList L a) := hla.symm
      _ = prevEl (findFaceDarts L (fList L b)) (fList L b) :=
            congrArg (fun z => prevEl (findFaceDarts L z) z) heq
      _ = b := hlb
  · exact ⟨prevEl (findFaceDarts L y) y,
      mem_darts_of_mem_findFace L (prevEl_mem_of_mem (dart_in_face L y |>.mpr hy)),
      fList_prev_inverse hn hy⟩

theorem bijOn_nList {L : fgraph ℕ} (hL : GoodList L) :
    Set.BijOn (nList L) {d | d ∈ listOfDarts L} {d | d ∈ listOfDarts L} := by
  have hn : (listOfDarts L).Nodup := hL.1
  refine ⟨fun d hd => ?_, fun a ha b hb heq => ?_, fun y hy => ?_⟩
  · show eList (prevEl (findFaceDarts L d) d) ∈ listOfDarts L
    exact hL.2.2 _ (mem_darts_of_mem_findFace L (prevEl_mem_of_mem
      (dart_in_face L d |>.mpr hd)))
  · change eList (prevEl (findFaceDarts L a) a)
      = eList (prevEl (findFaceDarts L b) b) at heq
    have hprev : prevEl (findFaceDarts L a) a = prevEl (findFaceDarts L b) b :=
      eList_inj heq
    have k1 : fList L (prevEl (findFaceDarts L a) a) = a := fList_prev_inverse hn ha
    have k2 : fList L (prevEl (findFaceDarts L b) b) = b := fList_prev_inverse hn hb
    calc a = fList L (prevEl (findFaceDarts L a) a) := k1.symm
      _ = fList L (prevEl (findFaceDarts L b) b) := by rw [hprev]
      _ = b := k2
  · refine ⟨fList L (eList y), fList_mem_darts hn (hL.2.2 y hy), ?_⟩
    show nList L (fList L (eList y)) = y
    rw [nList_fList hn (d := eList y) (hL.2.2 y hy)]
    rfl

/-! ### 1g. `hypermapOfList` Structure Construction -/

noncomputable def hypermapOfList (L : fgraph ℕ) (hL : GoodList L) : Hypermap (ℕ × ℕ) :=
  have hN : (listOfDarts L).Nodup := hL.1
  have hsd : ((listOfDarts L).toFinset : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L} := by
    ext d
    exact List.mem_toFinset
  have hbe' := bijOn_res (fs := (listOfDarts L).toFinset)
    (s := {d | d ∈ listOfDarts L}) hsd (bijOn_eList hL)
  have hbn' := bijOn_res (fs := (listOfDarts L).toFinset)
    (s := {d | d ∈ listOfDarts L}) hsd (bijOn_nList hL)
  have hbf' := bijOn_res (fs := (listOfDarts L).toFinset)
    (s := {d | d ∈ listOfDarts L}) hsd (bijOn_fList hN)
  { darts := (listOfDarts L).toFinset
    edgeMap := extendPerm (listOfDarts L).toFinset eList hbe'
    nodeMap := extendPerm (listOfDarts L).toFinset (nList L) hbn'
    faceMap := extendPerm (listOfDarts L).toFinset (fList L) hbf'
    edgeMap_permutes := extendPerm_permutes
    nodeMap_permutes := extendPerm_permutes
    faceMap_permutes := extendPerm_permutes
    comp_eq_one := by
      refine Equiv.Perm.ext fun d => ?_
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
      by_cases hd : d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ))
      · have hd' : d ∈ listOfDarts L := List.mem_toFinset.mp hd
        have hfd : fList L d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) :=
          List.mem_toFinset.mpr (fList_mem_darts hN hd')
        have hnd : nList L (fList L d) ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) :=
          List.mem_toFinset.mpr (by rw [nList_fList hN hd']; exact hL.2.2 d hd')
        simp only [extendPerm, Equiv.ofBijective_apply, Fan.res, hd, hfd, hnd, if_true]
        rw [nList_fList hN hd']
        rfl
      · simp only [extendPerm, Equiv.ofBijective_apply, Fan.res, hd, if_false] }

theorem darts_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) :
    (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L} := by
  ext d
  exact List.mem_toFinset

theorem edgeMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) : (hypermapOfList L hL).edgeMap d = eList d := by
  have hd' : d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) := hd
  unfold hypermapOfList
  simp only [extendPerm, Equiv.ofBijective_apply, Fan.res, hd', if_true]

theorem nodeMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) :
    (hypermapOfList L hL).nodeMap d = nList L d := by
  have hd' : d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) := hd
  unfold hypermapOfList
  simp only [extendPerm, Equiv.ofBijective_apply, Fan.res, hd', if_true]

theorem faceMap_hypermapOfList (L : fgraph ℕ) (hL : GoodList L) {d : ℕ × ℕ}
    (hd : d ∈ (hypermapOfList L hL).darts) :
    (hypermapOfList L hL).faceMap d = fList L d := by
  have hd' : d ∈ ((listOfDarts L).toFinset : Set (ℕ × ℕ)) := hd
  unfold hypermapOfList
  simp only [extendPerm, Equiv.ofBijective_apply, Fan.res, hd', if_true]

end S1HypermapOfList


/-! ### 1h. `Hypermap.Iso` Equivalence Bridges (`refl`/`symm`/`trans`) -/
-- Hypermap.Iso 与其 refl/symm/trans 已在 Kepler/Text/Hypermap.lean:8249-8296
-- 真证明（`Hypermap.Iso` 与 Assembly §1b `HypermapIso` 逐字同体）；装配 lane
-- 以 `Assembly.HypermapIso H G ↔ H.Iso G`（Iff.rfl，两 def 体逐字同体）桥接。
-- 此处补 ℕ×ℕ/ℕ 实例化形（hypermapOfList 与其被消费侧的常用形）。
-- （S1 section 内的 scoped open 已随 section 结束失效，S3/S11 重申。）
open Kepler.Assembly (listOfDarts GoodList)
open Kepler.Graphs (fgraph)

/-! ### 1i. `GoodGraphV4` and `GoodListNodes` Definitions (`tame_defs2.hl`:31–80) -/

/-- HOL `list_of_elements`（list_hypermap-compiled.hl:28）。 -/
def listOfElements (L : fgraph ℕ) : List ℕ := L.flatten.eraseDups

/-- HOL `elements_of_list`（list_hypermap-compiled.hl:29）。 -/
def elementsOfList (L : fgraph ℕ) : Set ℕ := {x | x ∈ listOfElements L}

/-- HOL `nodes_of_list` 的集合形态：
`MAP (λx. filter (λd. FST d = x) (list_of_darts L)) (list_of_elements L)`
经 `set_of_list`（list_hypermap-compiled.hl:30-32）。 -/
def nodesOfListSet (L : fgraph ℕ) : Set (Set (ℕ × ℕ)) :=
  (fun x : ℕ => {d | d ∈ listOfDarts L ∧ d.1 = x}) '' {x | x ∈ listOfElements L}

/-- HOL `good_list_nodes`（tame_defs2.hl:67-68）的忠实 def 层。
Assembly §1b `GoodListNodes`（现为 `True` 占位）的补全源；装配 lane 以
DEF-FIX 折算登记后切换。 -/
def GoodListNodesTl (L : fgraph ℕ) (hL : GoodList L) : Prop :=
  (hypermapOfList L hL).nodeSet = nodesOfListSet L


/-! ## 2. List Rotation, Reversal, and Map Transport (`ELLLNYZ.hl` & `tame_list.hl`) -/

section LA7ReverseMap
open Kepler.Assembly (listPairs listOfDarts findFaceDarts eList fList nList nextEl prevEl
  GoodList)
open scoped List
open Kepler.Graphs (fgraph)

variable {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]

/-- ssreflect `rot 1 s`（Mathlib `List.rotate 1` 的 la7 别名）。 -/
def la7RotOne {α : Type*} (l : List α) : List α := l.rotate 1

theorem la7_eList_involutory (d : ℕ × ℕ) : eList (eList d) = d := by
  cases d with
  | mk a b => rfl

/-- Nodup 对 map 的 on-集单射形式。 -/
theorem la7_nodup_map_on {α β : Type*} {f : α → β} {l : List α}
    (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) (hn : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih (fun u hu v hv => hinj u (List.mem_cons_of_mem a hu)
      v (List.mem_cons_of_mem a hv)) h2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
    have hba : b = a := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    exact absurd (hba ▸ hb : a ∈ t) h1

/-- `rotOne` 保元素。 -/
theorem la7_mem_rotOne {α : Type*} {l : List α} {z : α} : z ∈ la7RotOne l ↔ z ∈ l :=
  List.mem_rotate

theorem la7_length_rotOne {α : Type*} (l : List α) :
    (la7RotOne l).length = l.length :=
  List.length_rotate l 1

/-- `rotOne` 的逐点取值（Mathlib `List.getElem_rotate` 的 la7 形）。 -/
theorem la7_getElem_rotOne {l : List α} {i : ℕ} (hi : i < l.length) :
    (la7RotOne l)[i]'(Nat.lt_of_lt_of_eq hi (la7_length_rotOne l).symm)
      = l[(i + 1) % l.length]'(Nat.mod_lt (i + 1) (show 0 < l.length from by omega)) :=
  List.getElem_rotate l 1 i (Nat.lt_of_lt_of_eq hi (la7_length_rotOne l).symm)

/-- HOL `Seq2.index_rot`（rot 1 后的下标；n = 1 情形）。 -/
theorem la7_idxOf_rotOne {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    (la7RotOne l).idxOf x = (l.idxOf x + l.length - 1) % l.length := by
  cases l with
  | nil => exact absurd hx (by simp)
  | cons y t =>
    have hyt : la7RotOne (y :: t) = t ++ [y] := by
      show (y :: t).rotate 1 = t ++ [y]
      rw [List.rotate_cons_succ, List.rotate_zero]
    have hnd : y ∉ t := (List.nodup_cons.mp hn).1
    rw [hyt]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [List.idxOf_append_of_notMem hnd, List.idxOf_cons_self, List.idxOf_cons_self,
        List.length_cons, Nat.zero_add, Nat.add_sub_cancel,
        Nat.mod_eq_of_lt (show t.length < t.length + 1 from by omega), Nat.add_zero]
    · have hyx : y ≠ x := fun hc => (List.nodup_cons.mp hn).1 (hc ▸ hxt)
      rw [List.idxOf_append_of_mem hxt, List.idxOf_cons_ne t hyx, Nat.succ_eq_add_one,
        List.length_cons]
      have hlt : t.idxOf x < t.length := List.idxOf_lt_length_iff.mpr hxt
      have e : t.idxOf x + 1 + (t.length + 1) - 1 = t.idxOf x + (t.length + 1) := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (show t.idxOf x < t.length + 1 from by omega)]

/-- rotOne 位置转移：x 在 rotOne 中下标 +1 的模位置 = 原表下标。 -/
theorem la7_idxOf_rotOne_shift {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    ((la7RotOne l).idxOf x + 1) % l.length = l.idxOf x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  rw [la7_idxOf_rotOne hn hx]
  rcases Nat.eq_zero_or_pos (l.idxOf x) with h0 | hp
  · have hme : l.length - 1 + 1 = l.length := by omega
    rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (show l.length - 1 < l.length from by omega),
      hme, Nat.mod_self]
  · have he : l.idxOf x + l.length - 1 = (l.idxOf x - 1) + l.length := by omega
    have him1 : l.idxOf x - 1 < l.length := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt him1,
      Nat.sub_add_cancel (show 1 ≤ l.idxOf x from by omega), Nat.mod_eq_of_lt hilt]

/-- HOL `Seq.index_map` 的 on-集单射形式（首现语义，无需 uniq）。 -/
theorem la7_idxOf_map {β : Type*} [BEq β] [LawfulBEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    (l.map f).idxOf (f d) = l.idxOf d := by
  induction l with
  | nil => exact absurd hd (by simp)
  | cons a t ih =>
    rw [List.map_cons]
    by_cases hfa : f a = f d
    · rcases List.mem_cons.mp hd with rfl | hmem
      · rw [List.idxOf_cons_self, List.idxOf_cons_self]
      · have hda : a = d := hinj a List.mem_cons_self d (List.mem_cons_of_mem a hmem) hfa
        rw [hda, List.idxOf_cons_self, List.idxOf_cons_self]
    · have had : a ≠ d := fun hc => hfa (by rw [hc])
      have hdt : d ∈ t := by
        rcases List.mem_cons.mp hd with hle | hin
        · exact absurd hle.symm had
        · exact hin
      rw [List.idxOf_cons_ne (l := List.map f t) (a := f d) (b := f a) hfa,
        List.idxOf_cons_ne (l := t) (a := d) (b := a) had]
      exact congrArg Nat.succ (ih (fun u hu v hv => hinj u (List.mem_cons_of_mem a hu)
        v (List.mem_cons_of_mem a hv)) hdt)

/-- HOL `indexl_rev`（ELLLNYZ.hl:316）。 -/
theorem la7_idxOf_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    l.reverse.idxOf x = l.length - (l.idxOf x + 1) := by
  induction l with
  | nil => exact absurd hx (by simp)
  | cons a t ih =>
    have hnd : a ∉ t := (List.nodup_cons.mp hn).1
    rw [List.reverse_cons]
    rcases List.mem_cons.mp hx with rfl | hxt
    · rw [List.idxOf_append_of_notMem (List.mem_reverse.not.mpr hnd),
        List.idxOf_cons_self, List.length_reverse, List.idxOf_cons_self,
        List.length_cons, Nat.zero_add, Nat.add_sub_cancel, Nat.add_zero]
    · have hax : a ≠ x := fun hc => hnd (hc ▸ hxt)
      rw [List.idxOf_append_of_mem (List.mem_reverse.mpr hxt),
        ih (List.nodup_cons.mp hn).2 hxt,
        List.idxOf_cons_ne t hax, Nat.succ_eq_add_one, List.length_cons]
      omega

/-- `prevEl` 的 getD 统一形（两分支折算）。 -/
theorem la7_prevEl_getD {l : List α} {x : α} (hx : x ∈ l) :
    prevEl l x = l.getD ((l.idxOf x + l.length - 1) % l.length) x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  unfold prevEl
  rw [if_neg (show ¬(x ∉ l) from by simp [hx]), li_idxOf_congr]
  split
  · rename_i h0
    rw [h0, getD_wrap_prev hpos]
    exact li_getLastD_getD hpos x
  · rename_i hne
    exact (getD_prev hilt hne x).symm

/-- BEq-only 世界（无 [DecidableEq]）的 `nextEl_eq_getD` 独立形：`nextEl` 的
def-body 只用外部 `s.idxOf`（同一 [BEq α] 实例），无实例迁移。 -/
private theorem la7_nextEl_getD_form {α : Type*} [BEq α] [LawfulBEq α] {s : List α} {x : α}
    (hx : x ∈ s) : nextEl s x = s.getD ((s.idxOf x + 1) % s.length) x := by
  have hpos : 0 < s.length := List.length_pos_of_mem hx
  have hilt : s.idxOf x < s.length := List.idxOf_lt_length_iff.mpr hx
  unfold nextEl
  by_cases he : s.idxOf x = s.length - 1
  · have hz : (s.idxOf x + 1) % s.length = (s.length - 1 + 1) % s.length := by rw [he]
    rw [if_pos he, hz, getD_wrap_next hpos, headD_eq_getD_zero]
  · have hj1 : s.idxOf x + 1 < s.length := by omega
    rw [if_neg he, getD_next hj1]

/-- BEq-only 世界：`x ∉ s` 时 `nextEl` 退化为默认元 `x`（`s.idxOf x = s.length`，
len = 0 走 headD 分支、len ≥ 1 走越界 getD 分支，两者均取 `x`）。 -/
private theorem la7_nextEl_of_notMem {α : Type*} [BEq α] [LawfulBEq α] {s : List α} {x : α}
    (hx : x ∉ s) : nextEl s x = x := by
  unfold nextEl
  by_cases h0 : s.length = 0
  · have hs : s = [] := List.length_eq_zero_iff.mp h0
    subst hs
    simp
  · have hidx : s.idxOf x = s.length := List.idxOf_eq_length_iff.mpr hx
    have hne1 : ¬(s.idxOf x = s.length - 1) := by rw [hidx]; omega
    rw [if_neg hne1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [hidx]; omega)]
    simp

/-- HOL `Seq2.next_el_rot_eq`（n = 1 情形，函数形式逐字）。 -/
theorem la7_nextEl_rotOne {l : List α} (hn : l.Nodup) :
    ∀ x, nextEl (la7RotOne l) x = nextEl l x := by
  intro x
  by_cases hx : x ∈ l
  · have hpos : 0 < l.length := List.length_pos_of_mem hx
    have hmem1 : x ∈ la7RotOne l := la7_mem_rotOne.mpr hx
    have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
    have hilt' : l.idxOf x < (la7RotOne l).length := by rw [la7_length_rotOne]; exact hilt
    have hb2 : (l.idxOf x + 1) % l.length < l.length := Nat.mod_lt _ hpos
    rw [nextEl_eq_getD hmem1, nextEl_eq_getD hx, la7_length_rotOne,
      la7_idxOf_rotOne_shift hn hx, getD_eq_getElem_of_lt hilt',
      la7_getElem_rotOne hilt, getD_eq_getElem_of_lt hb2]
  · -- x ∉ l：la7RotOne 保元素，两侧均退化为默认元 x
    exact (la7_nextEl_of_notMem (fun hc => hx (la7_mem_rotOne.mp hc))).trans
      (la7_nextEl_of_notMem hx).symm

/-- HOL `Seq2.prev_el_rot_eq` 对偶件（n = 1，点态形式）。位置转移经
`Nat.mod_add_mod` 一步折算：((idx' + len - 1) % len + 1) % len = (idx' + len) % len
= (idx + len - 1) % len（idx = (idx'+1) % len）。 -/
theorem la7_prevEl_rotOne {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    prevEl (la7RotOne l) x = prevEl l x := by
  by_cases hx : x ∈ l
  · have hpos : 0 < l.length := List.length_pos_of_mem hx
    have hmem1 : x ∈ la7RotOne l := la7_mem_rotOne.mpr hx
    have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
    have hshift : ((la7RotOne l).idxOf x + 1) % l.length = l.idxOf x :=
      la7_idxOf_rotOne_shift hn hx
    rw [la7_prevEl_getD hmem1, la7_prevEl_getD hx, la7_length_rotOne]
    have hj : ((la7RotOne l).idxOf x + l.length - 1) % l.length
        < (la7RotOne l).length := by
      rw [la7_length_rotOne]; exact Nat.mod_lt _ hpos
    have hj2 : (l.idxOf x + l.length - 1) % l.length < l.length :=
      Nat.mod_lt _ hpos
    have hjl : ((la7RotOne l).idxOf x + l.length - 1) % l.length < l.length :=
      Nat.mod_lt _ hpos
    have hjl : ((la7RotOne l).idxOf x + l.length - 1) % l.length < l.length :=
      Nat.mod_lt _ hpos
    have hkey : (((la7RotOne l).idxOf x + l.length - 1) % l.length + 1) % l.length
        = (l.idxOf x + l.length - 1) % l.length := by
      have e0 : (la7RotOne l).idxOf x + l.length - 1 + 1
          = (la7RotOne l).idxOf x + 1 + (l.length - 1) := by omega
      have e1 : l.idxOf x + l.length - 1 = l.idxOf x + (l.length - 1) := by omega
      calc (((la7RotOne l).idxOf x + l.length - 1) % l.length + 1) % l.length
          = ((la7RotOne l).idxOf x + l.length - 1 + 1) % l.length :=
            Nat.mod_add_mod _ _ _
        _ = ((la7RotOne l).idxOf x + 1 + (l.length - 1)) % l.length := by rw [e0]
        _ = (((la7RotOne l).idxOf x + 1) % l.length + (l.length - 1) % l.length) % l.length :=
            Nat.add_mod _ _ _
        _ = (l.idxOf x + (l.length - 1)) % l.length := by
              rw [hshift, Nat.mod_eq_of_lt (show l.length - 1 < l.length from by omega)]
        _ = (l.idxOf x + l.length - 1) % l.length := by rw [e1]
    rw [getD_eq_getElem_of_lt hj x, getD_eq_getElem_of_lt hj2 x]
    simp only [la7_getElem_rotOne hjl, hkey]
  · -- x ∉ l：prevEl 的 junk 首分支，两侧均取默认元 x
    have hnx : x ∉ la7RotOne l := fun hc => hx (la7_mem_rotOne.mp hc)
    unfold prevEl
    rw [if_pos hnx, if_pos hx]


/-- HOL `prev_el_map`（tame_list.hl:948，on-集单射形式）。 -/
theorem la7_prevEl_map {β : Type*} [BEq β] [LawfulBEq β] [DecidableEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    prevEl (l.map f) (f d) = f (prevEl l d) := by
  have hpos : 0 < l.length := List.length_pos_of_mem hd
  have hilt : l.idxOf d < l.length := List.idxOf_lt_length_iff.mpr hd
  have hmem : f d ∈ l.map f := List.mem_map_of_mem hd
  have hb : l.length - 1 < l.length := by omega
  have hb1 : l.length - 1 < (l.map f).length := by rw [List.length_map]; omega
  rw [la7_prevEl_getD hd]
  unfold prevEl
  rw [if_neg (show ¬(f d ∉ l.map f) from by simp [hmem]), li_idxOf_congr (α := β),
    la7_idxOf_map hinj hd]
  split
  · rename_i h0
    rw [h0, li_getLastD_getD (by rw [List.length_map]; omega), List.length_map,
      Nat.zero_add, Nat.mod_eq_of_lt hb, getD_eq_getElem_of_lt hb1, List.getElem_map,
      getD_eq_getElem_of_lt hb]
  · rename_i hne
    have he : l.idxOf d + l.length - 1 = (l.idxOf d - 1) + l.length := by omega
    have hmod : (l.idxOf d - 1) % l.length = l.idxOf d - 1 :=
      Nat.mod_eq_of_lt (show l.idxOf d - 1 < l.length from by omega)
    have hb1' : l.idxOf d - 1 < (l.map f).length := by rw [List.length_map]; omega
    have hb0 : l.idxOf d - 1 < l.length := by omega
    rw [he, Nat.add_mod_right, hmod, getD_eq_getElem_of_lt hb1', List.getElem_map,
      getD_eq_getElem_of_lt (show l.idxOf d - 1 < l.length from hb0)]

/-- HOL `next_el_MEM_map`（tame_list.hl:1011，on-集单射形式）。`nextEl` 的
def-body 只用外部 `s.idxOf`（同一 [BEq β] 实例），故无需 prevEl 侧的
`li_idxOf_congr` 双实例桥，直接 getElem_map 逐点搬运。 -/
theorem la7_nextEl_map {β : Type*} [BEq β] [LawfulBEq β] {f : α → β}
    {l : List α} (hinj : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) {d : α} (hd : d ∈ l) :
    nextEl (l.map f) (f d) = f (nextEl l d) := by
  have hpos : 0 < l.length := List.length_pos_of_mem hd
  have hmem : f d ∈ l.map f := List.mem_map_of_mem hd
  have hj : (l.idxOf d + 1) % l.length < l.length := Nat.mod_lt _ hpos
  have hj' : (l.idxOf d + 1) % l.length < (l.map f).length := by
    rw [List.length_map]; exact hj
  rw [la7_nextEl_getD_form hmem, la7_idxOf_map hinj hd, List.length_map,
    la7_nextEl_getD_form hd, getD_eq_getElem_of_lt hj' (f d), List.getElem_map,
    getD_eq_getElem_of_lt hj d]

/-! ### 2b. `REVERSE` Conjugation Chain and `MAP` Transport -/

/-- HOL `next_el_rev`（ELLLNYZ.hl:337）。 -/
theorem la7_nextEl_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    nextEl l.reverse x = prevEl l x := by
  have hpos : 0 < l.length := List.length_pos_of_mem hx
  have hilt : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  have hmemr : x ∈ l.reverse := List.mem_reverse.mpr hx
  rw [la7_nextEl_getD_form hmemr, la7_idxOf_reverse hn hx, List.length_reverse,
    la7_prevEl_getD hx]
  rcases Nat.eq_zero_or_pos (l.idxOf x) with h0 | hp
  · have e : l.length - (l.idxOf x + 1) + 1 = l.length := by rw [h0]; omega
    rw [e, h0, getD_wrap_prev hpos, Nat.mod_self,
      getD_eq_getElem_of_lt (show 0 < l.reverse.length from by
        rw [List.length_reverse]; omega),
      List.getElem_reverse,
      getD_eq_getElem_of_lt (show l.length - 1 < l.length from by omega)]
    congr 1
  · have e : l.length - (l.idxOf x + 1) + 1 = l.length - l.idxOf x := by omega
    have hmod : (l.length - l.idxOf x) % l.length = l.length - l.idxOf x :=
      Nat.mod_eq_of_lt (show l.length - l.idxOf x < l.length from by omega)
    rw [e, hmod, getD_prev hilt (by omega),
      getD_eq_getElem_of_lt (show l.length - l.idxOf x < l.reverse.length from by
        rw [List.length_reverse]; omega),
      List.getElem_reverse,
      getD_eq_getElem_of_lt (show l.idxOf x - 1 < l.length from by omega)]
    congr 1
    omega

/-- HOL `prev_el_rev`（`next_el_rev` 对偶件，经 `l.reverse.reverse = l` 折算）。 -/
theorem la7_prevEl_reverse {l : List α} (hn : l.Nodup) {x : α} (hx : x ∈ l) :
    prevEl l.reverse x = nextEl l x := by
  have hmemr : x ∈ l.reverse := List.mem_reverse.mpr hx
  have hndr : l.reverse.Nodup := List.nodup_reverse.mpr hn
  have h1r := la7_nextEl_reverse (l := l.reverse) hndr hmemr
  rw [List.reverse_reverse] at h1r
  exact h1r.symm

theorem la7_length_listPairs {α : Type*} (l : List α) :
    (listPairs l).length = l.length := by
  unfold listPairs
  rw [List.length_zip, List.length_append, List.length_drop, List.length_take]
  omega

/-- HOL `list_pairs2_rev`（tame_list.hl:1156）：`list_pairs (REVERSE x)
= rot 1 (REVERSE (MAP e_list (list_pairs x)))`。逐点 `List.ext_get`，分支一/二由
`(i+1) % len` 的两支折算，getElem zip/rotate/reverse/map 逐层搬运。 -/
theorem la7_listPairs_reverse (l : List α) :
    listPairs l.reverse
      = la7RotOne (((listPairs l).map (fun d : α × α => (d.2, d.1))).reverse) := by
  have hzlp : (l.zip (l.drop 1 ++ l.take 1)).length = l.length := la7_length_listPairs l
  have hlen : (listPairs l.reverse).length
      = (la7RotOne (((listPairs l).map (fun d : α × α => (d.2, d.1))).reverse)).length := by
    simp only [la7_length_rotOne, List.length_reverse, List.length_map, la7_length_listPairs]
  refine List.ext_get hlen ?_
  intro i hi1 hi2
  show (listPairs l.reverse)[i]'hi1
    = (la7RotOne (((listPairs l).map (fun d : α × α => (d.2, d.1))).reverse))[i]'hi2
  have hilt : i < l.length := by
    have h2 : (listPairs l.reverse).length = l.length := by
      rw [la7_length_listPairs, List.length_reverse]
    omega
  have hrev : l.reverse.length = l.length := List.length_reverse
  rcases Nat.lt_or_ge i (l.length - 1) with hA | hB
  · -- 分支一：i + 1 < l.length
    have hA1 : i < (l.reverse.drop 1).length := by rw [List.length_drop]; omega
    have hA2 : l.length - 1 - (i + 1) < (l.drop 1).length := by
      rw [List.length_drop]; omega
    have hAmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    have hAnorm : l.length - 1 - i = l.length - 1 - (i + 1) + 1 := by omega
    simp only [listPairs, la7RotOne, hzlp, List.getElem_zip, List.getElem_rotate, hAmod,
      List.getElem_append_left hA1, List.getElem_append_left hA2,
      List.getElem_drop, Nat.add_comm 1 i, Nat.add_comm 1 (l.length - 1 - (i + 1)),
      List.getElem_reverse, List.length_reverse, List.length_map, List.getElem_map, hAnorm]
  · -- 分支二：i + 1 = l.length
    obtain hiB : i = l.length - 1 := by omega
    subst hiB
    have hB1 : (l.reverse.drop 1).length ≤ l.length - 1 := by
      rw [List.length_drop, List.length_reverse]
    have hB2 : (l.drop 1).length ≤ l.length - 1 := by rw [List.length_drop]
    have hB3 : l.length - 1 - (l.reverse.drop 1).length = 0 := by
      rw [List.length_drop, List.length_reverse]; omega
    have hB4 : l.length - 1 - (l.drop 1).length = 0 := by rw [List.length_drop]; omega
    have hB5 : l.length - 1 - (l.length - 1) = 0 := by omega
    have hBmod : (l.length - 1 + 1) % l.length = 0 := by
      rw [Nat.sub_add_cancel (show 1 ≤ l.length from by omega), Nat.mod_self]
    simp only [listPairs, la7RotOne, hzlp, List.getElem_zip, List.getElem_rotate, hBmod,
      List.getElem_append_right hB1, List.getElem_append_right hB2, hB3, hB4, hB5,
      List.getElem_reverse, Nat.sub_zero, List.length_reverse, List.length_map,
      List.getElem_take, List.getElem_map]

/-- tame_list.hl:1229 `list_pairs_rev_eq`。 -/
theorem la7_mem_listPairs_reverse {l : List α} {d : α × α} :
    d ∈ listPairs l.reverse ↔ (d.2, d.1) ∈ listPairs l := by
  rw [la7_listPairs_reverse, la7_mem_rotOne, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨c, hc, hcd⟩
    rw [← hcd]
    exact hc
  · intro h
    exact ⟨(d.2, d.1), h, rfl⟩

/-- `d ∈ listOfDarts L` 展开到所属面。 -/
private theorem la7_mem_listOfDarts_iff_face (L : fgraph ℕ) (d : ℕ × ℕ) :
    d ∈ listOfDarts L ↔ ∃ l ∈ L, d ∈ listPairs l := by
  unfold listOfDarts
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨b, hb, hdb⟩
    obtain ⟨l, hl, hlb⟩ := hb
    subst hlb
    exact ⟨l, hl, hdb⟩
  · rintro ⟨l, hl, hdl⟩
    exact ⟨listPairs l, ⟨l, hl, rfl⟩, hdl⟩

/-- tame_list.hl:1239 `list_of_darts_rev`。 -/
theorem la7_listOfDarts_reverse (L : fgraph ℕ) (d : ℕ × ℕ) :
    (d.2, d.1) ∈ listOfDarts (L.map List.reverse) ↔ d ∈ listOfDarts L := by
  rw [la7_mem_listOfDarts_iff_face, la7_mem_listOfDarts_iff_face]
  constructor
  · rintro ⟨l', hl', hmem⟩
    obtain ⟨l, hl, hlr⟩ := List.mem_map.mp hl'
    subst hlr
    exact ⟨l, hl, (la7_mem_listPairs_reverse (l := l) (d := (d.2, d.1))).mp hmem⟩
  · rintro ⟨l, hl, hmem⟩
    refine ⟨List.reverse l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      (la7_mem_listPairs_reverse (l := l) (d := (d.2, d.1))).mpr hmem⟩

theorem la7_dart_in_findFace (L : fgraph ℕ) (d : ℕ × ℕ)
    (hd : d ∈ listOfDarts L) : d ∈ findFaceDarts L d := by
  obtain ⟨l, hl, hdl⟩ := (la7_mem_listOfDarts_iff_face L d).mp hd
  unfold findFaceDarts
  cases hf : List.find? (fun l => decide (d ∈ listPairs l)) L with
  | none =>
    have hnone : ¬ d ∈ listOfDarts L := by
      intro hmem
      obtain ⟨x, hx, hdx⟩ := (la7_mem_listOfDarts_iff_face L d).mp hmem
      have h2 := List.find?_eq_none.mp hf x hx
      exact h2 (decide_eq_true hdx)
    exact absurd hd hnone
  | some m =>
    have hmt : d ∈ listPairs m := by
      have h2 := List.find?_some hf
      simpa using h2
    exact hmt

theorem la7_findFace_nodup (L : fgraph ℕ) (d : ℕ × ℕ)
    (hnd : (listOfDarts L).Nodup) : (findFaceDarts L d).Nodup := by
  unfold findFaceDarts
  cases hf : List.find? (fun l => decide (d ∈ listPairs l)) L with
  | none => simp [listPairs]
  | some m =>
    have hms : m ∈ L := List.mem_of_find?_eq_some hf
    show (listPairs m).Nodup
    exact (List.nodup_flatten.mp hnd).1 (listPairs m) (List.mem_map.mpr ⟨m, hms, rfl⟩)

/-- 逐面 Perm：`list_pairs (REVERSE l)` 与 `eList`-像同元素（rotate + reverse）。 -/
private theorem la7_listPairs_reverse_perm (l : List ℕ) :
    listPairs (List.reverse l) ~ (listPairs l).map (fun d : ℕ × ℕ => (d.2, d.1)) := by
  rw [la7_listPairs_reverse]
  show ((listPairs l).map (fun d : ℕ × ℕ => (d.2, d.1))).reverse.rotate 1
    ~ (listPairs l).map (fun d : ℕ × ℕ => (d.2, d.1))
  exact List.Perm.trans (List.rotate_perm _ 1) (List.reverse_perm _)

theorem la7_findFace_reverse (L : fgraph ℕ) (hgood : GoodList L) (p1 p2 : ℕ)
    (hd : (p1, p2) ∈ listOfDarts L) :
    findFaceDarts (L.map List.reverse) (p1, p2)
      = la7RotOne (((findFaceDarts L (p2, p1)).map (fun d : ℕ × ℕ => (d.2, d.1))).reverse) := by
  unfold findFaceDarts
  rw [List.find?_map]
  show listPairs ((Option.map List.reverse
    (L.find? (fun l => decide ((p1, p2) ∈ listPairs (List.reverse l))))).getD [])
    = la7RotOne (((findFaceDarts L (p2, p1)).map (fun d : ℕ × ℕ => (d.2, d.1))).reverse)
  have hpred : ∀ l ∈ L, decide ((p1, p2) ∈ listPairs (List.reverse l))
      = decide ((p2, p1) ∈ listPairs l) := fun l _ =>
    Bool.decide_congr (la7_mem_listPairs_reverse (l := l) (d := (p1, p2)))
  rw [List.find?_congr rfl hpred]
  cases hf : List.find? (fun l => decide ((p2, p1) ∈ listPairs l)) L with
  | none =>
    exfalso
    have hswap : (p2, p1) ∈ listOfDarts L := hgood.2.2 _ hd
    obtain ⟨l, hl, hdl⟩ := (la7_mem_listOfDarts_iff_face L (p2, p1)).mp hswap
    have hnone := List.find?_eq_none.mp hf
    exact hnone l hl (decide_eq_true hdl)
  | some m =>
    have hFF : findFaceDarts L (p2, p1) = listPairs m := by
      unfold findFaceDarts
      rw [hf]
      rfl
    rw [hFF]
    exact la7_listPairs_reverse m

/-- flatten-逐面 Perm 提升。 -/
private theorem la7_flatMap_congr {γ δ : Type*} {f g : List γ → List δ} :
    ∀ (L : List (List γ)), (∀ x ∈ L, f x ~ g x) →
      (L.map f).flatten ~ (L.map g).flatten := by
  intro L
  induction L with
  | nil => intro _; exact List.Perm.nil
  | cons a t ih =>
    intro h
    show f a ++ (t.map f).flatten ~ g a ++ (t.map g).flatten
    exact List.Perm.append (h a List.mem_cons_self)
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- `eList` 全局单射（swap 对合）。 -/
private theorem la7_eList_injective : ∀ u v : ℕ × ℕ, (u.2, u.1) = (v.2, v.1) → u = v :=
  fun u v h => by
    rw [Prod.mk.injEq] at h
    show Prod.mk u.1 u.2 = Prod.mk v.1 v.2
    rw [h.2, h.1]

theorem la7_goodList_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    GoodList (L.map List.reverse) := by
  obtain ⟨hnd, hne, hswap⟩ := hgood
  refine ⟨?_, ?_, ?_⟩
  · have hperm : listOfDarts (L.map List.reverse)
        ~ (listOfDarts L).map (fun d : ℕ × ℕ => (d.2, d.1)) := by
      show ((L.map List.reverse).map listPairs).flatten
        ~ List.map (fun d : ℕ × ℕ => (d.2, d.1)) ((L.map listPairs).flatten)
      rw [List.map_map]
      show List.flatMap (listPairs ∘ List.reverse) L
        ~ List.map (fun d : ℕ × ℕ => (d.2, d.1)) (List.flatMap listPairs L)
      rw [List.map_flatMap]
      exact la7_flatMap_congr L (f := listPairs ∘ List.reverse)
        (g := fun l : List ℕ => (listPairs l).map (fun d : ℕ × ℕ => (d.2, d.1)))
        (fun l _ => la7_listPairs_reverse_perm l)
    exact (List.Perm.nodup_iff hperm).mpr
      (la7_nodup_map_on (l := listOfDarts L)
        (fun u _ v _ huv => la7_eList_injective u v huv) hnd)
  · intro l hl
    obtain ⟨m, hm, hme⟩ := List.mem_map.mp hl
    rw [← hme]
    intro hc
    exact hne m hm (List.reverse_eq_nil_iff.mp hc)
  · intro d hd
    have h1 : (d.2, d.1) ∈ listOfDarts L :=
      (la7_listOfDarts_reverse L (d.2, d.1)).mp
        (show (d.1, d.2) ∈ listOfDarts (L.map List.reverse) from hd)
    exact (la7_listOfDarts_reverse L (d.1, d.2)).mpr (hswap (d.2, d.1) h1)

theorem la7_darts_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    {d : ℕ × ℕ | d ∈ listOfDarts (L.map List.reverse)}
      = {d : ℕ × ℕ | d ∈ listOfDarts L} := by
  ext d
  simp only [Set.mem_setOf_eq]
  constructor
  · intro h
    exact hgood.2.2 _ ((la7_listOfDarts_reverse L (eList d)).mp h)
  · intro h
    exact (la7_listOfDarts_reverse L (d.2, d.1)).mpr (hgood.2.2 d h)

theorem la7_faceMap_reverse (L : fgraph ℕ) (hgood : GoodList L) (d : ℕ × ℕ)
    (hd : d ∈ listOfDarts L) :
    fList (L.map List.reverse) (eList d) = nList L d := by
  have hnd : (listOfDarts L).Nodup := hgood.1
  have hd' : (d.2, d.1) ∈ listOfDarts L := hgood.2.2 d hd
  have hFd : d ∈ findFaceDarts L (d.1, d.2) := la7_dart_in_findFace L d hd
  have hFF := la7_findFace_reverse L hgood d.2 d.1 hd'
  have hmem : (d.2, d.1) ∈ (findFaceDarts L (d.1, d.2)).map (fun x : ℕ × ℕ => (x.2, x.1)) :=
    List.mem_map.mpr ⟨d, hFd, rfl⟩
  have hinjF : ∀ u ∈ findFaceDarts L (d.1, d.2), ∀ v ∈ findFaceDarts L (d.1, d.2),
      (u.2, u.1) = (v.2, v.1) → u = v :=
    fun u _ v _ huv => la7_eList_injective u v huv
  have hFnodup : (findFaceDarts L (d.1, d.2)).Nodup :=
    la7_findFace_nodup L (d.1, d.2) hnd
  have hmapnodup : ((findFaceDarts L (d.1, d.2)).map (fun x : ℕ × ℕ => (x.2, x.1))).Nodup :=
    la7_nodup_map_on (l := findFaceDarts L (d.1, d.2)) hinjF hFnodup
  have hRnodup : (((findFaceDarts L (d.1, d.2)).map (fun x : ℕ × ℕ => (x.2, x.1))).reverse).Nodup :=
    List.nodup_reverse.mpr hmapnodup
  unfold fList nList
  show nextEl (findFaceDarts (L.map List.reverse) (d.2, d.1)) (d.2, d.1)
    = eList (prevEl (findFaceDarts L d) d)
  rw [hFF, la7_nextEl_rotOne hRnodup, la7_nextEl_reverse hmapnodup hmem,
    la7_prevEl_map (f := fun x : ℕ × ℕ => (x.2, x.1)) hinjF hFd]
  rfl

theorem la7_nodeMap_reverse (L : fgraph ℕ) (hgood : GoodList L) (d : ℕ × ℕ)
    (hd : d ∈ listOfDarts L) :
    nList (L.map List.reverse) (eList d) = fList L d := by
  have hnd : (listOfDarts L).Nodup := hgood.1
  have hd' : (d.2, d.1) ∈ listOfDarts L := hgood.2.2 d hd
  have hFF := la7_findFace_reverse L hgood d.2 d.1 hd'
  have hFd : d ∈ findFaceDarts L (d.1, d.2) := la7_dart_in_findFace L d hd
  have hmem : (d.2, d.1) ∈ (findFaceDarts L (d.1, d.2)).map (fun x : ℕ × ℕ => (x.2, x.1)) :=
    List.mem_map.mpr ⟨d, hFd, rfl⟩
  have hinjF : ∀ u ∈ findFaceDarts L (d.1, d.2), ∀ v ∈ findFaceDarts L (d.1, d.2),
      (u.2, u.1) = (v.2, v.1) → u = v :=
    fun u _ v _ huv => la7_eList_injective u v huv
  have hFnodup : (findFaceDarts L (d.1, d.2)).Nodup :=
    la7_findFace_nodup L (d.1, d.2) hnd
  have hmapnodup : ((findFaceDarts L (d.1, d.2)).map (fun x : ℕ × ℕ => (x.2, x.1))).Nodup :=
    la7_nodup_map_on (l := findFaceDarts L (d.1, d.2)) hinjF hFnodup
  have hRnodup : (((findFaceDarts L (d.1, d.2)).map (fun x : ℕ × ℕ => (x.2, x.1))).reverse).Nodup :=
    List.nodup_reverse.mpr hmapnodup
  unfold fList nList
  show eList (prevEl (findFaceDarts (L.map List.reverse) (d.2, d.1)) (d.2, d.1))
    = nextEl (findFaceDarts L d) d
  rw [hFF, la7_prevEl_rotOne hRnodup (List.mem_reverse.mpr hmem),
    la7_prevEl_reverse hmapnodup hmem,
    la7_nextEl_map (f := fun x : ℕ × ℕ => (x.2, x.1)) hinjF hFd]
  exact la7_eList_involutory _

end LA7ReverseMap

/-! ## 3. Hypermap-Level Bridges (`IsHypermapOfListTl`, `REVERSE`, and `MAP`) -/

section HypermapTypeBridge
open Kepler.Assembly (listOfDarts eList fList nList GoodList)
open Kepler.Graphs (fgraph)

/-- Assembly §1b `IsHypermapOfList`（Assembly.lean:108-117）的逐字段同体孪生：
dart 集恰为 `listOfDarts L` 的像集，且三映射在 dart 上与 `eList`/`nList L`/
`fList L` 一致（HOL `hypermap_of_list` 规格级镜像，list_hypermap-compiled.hl:60；
HOL 侧 `res` 的"dart 集外恒等"约定由 `Hypermap` 的 `PermutesOn` 字段内置）。
装配 lane 折算：`Assembly.IsHypermapOfList L H ↔ IsHypermapOfListTl L H`
（两结构体字段名/类型逐槽同体，匿名构造器四槽一步）。 -/
structure IsHypermapOfListTl (L : fgraph ℕ) (H : Hypermap (ℕ × ℕ)) : Prop where
  /-- `dart (hypermap_of_list L) = darts_of_list L`（list_hypermap-compiled.hl:22,60）。 -/
  darts_eq : (↑H.darts : Set (ℕ × ℕ)) = {d | d ∈ listOfDarts L}
  /-- `edge_map` 在 dart 上 = `e_list`（:54,57,60）。 -/
  edgeMap_eq : ∀ d ∈ H.darts, H.edgeMap d = eList d
  /-- `node_map` 在 dart 上 = `n_list`（:55,58,60）。 -/
  nodeMap_eq : ∀ d ∈ H.darts, H.nodeMap d = nList L d
  /-- `face_map` 在 dart 上 = `f_list`（:53,56,60）。 -/
  faceMap_eq : ∀ d ∈ H.darts, H.faceMap d = fList L d

/-- 规格实例定理（Assembly 侧待证件 `IsHypermapOfList L (hypermapOfList L)` 的
TameLp 侧构造件）：§9 构造逐字段满足规格桥——四槽 = §9 四定理直接组装
（`comp_eq_one` 由 `Hypermap` 打包字段承载，无需在此重述）。 -/
theorem hypermapOfList_isHypermapOfListTl (L : fgraph ℕ) (hL : GoodList L) :
    IsHypermapOfListTl L (hypermapOfList L hL) :=
  ⟨darts_hypermapOfList L hL, fun _ hd => edgeMap_hypermapOfList L hL hd,
    fun _ hd => nodeMap_hypermapOfList L hL hd, fun _ hd => faceMap_hypermapOfList L hL hd⟩

/-! ### 3a. Hypermap-Level `REVERSE` Conjugation Bundle (`ELLLNYZ.hl`:235–440) -/

/-- HOL `dart_REVERSE`（ELLLNYZ.hl:235）的类型层折算：REVERSE 后构造的超映射
与原构造有同一 dart 集。 -/
theorem darts_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L) :
    (↑(hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).darts :
        Set (ℕ × ℕ))
      = (↑(hypermapOfList L hgood).darts : Set (ℕ × ℕ)) := by
  rw [darts_hypermapOfList, darts_hypermapOfList]
  exact la7_darts_reverse L hgood

/-- REVERSE 侧 dart 集成员转移（dart 集相等 + `GoodList` 交换性；eList 自逆
使 eList d 回落原 dart 集）。 -/
theorem mem_darts_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    eList d ∈ (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).darts := by
  have hdL : d ∈ listOfDarts L := by
    have h5 : d ∈ (↑(hypermapOfList L hgood).darts : Set (ℕ × ℕ)) := hd
    rw [darts_hypermapOfList] at h5
    exact h5
  have h : (eList d : ℕ × ℕ) ∈
      (↑(hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).darts :
        Set (ℕ × ℕ)) := by
    rw [darts_hypermapOfList_reverse L hgood, darts_hypermapOfList L hgood]
    exact hgood.2.2 d hdL
  exact h

/-- HOL `face_map_reverse`（ELLLNYZ.hl:370；`hypermap_of_list_reverse` 的
opposite_hypermap 语义）的类型层形：REVERSE 侧 faceMap 与原侧 nodeMap 经
eList 互换。 -/
theorem faceMap_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).faceMap (eList d)
      = (hypermapOfList L hgood).nodeMap d := by
  have hmem := mem_darts_hypermapOfList_reverse L hgood hd
  have hdL : d ∈ listOfDarts L := by
    have h4 : d ∈ (↑(hypermapOfList L hgood).darts : Set (ℕ × ℕ)) := hd
    rw [darts_hypermapOfList] at h4
    exact h4
  rw [faceMap_hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood) hmem,
    la7_faceMap_reverse L hgood d hdL]
  exact (nodeMap_hypermapOfList L hgood hd).symm

/-- HOL `face_map_reverse` 的对偶（nodeMap 侧，REVERSE 共轭的 node/face 互换
另一半，la7_nodeMap_reverse = tame_list 列表层件）。 -/
theorem nodeMap_hypermapOfList_reverse (L : fgraph ℕ) (hgood : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ (hypermapOfList L hgood).darts) :
    (hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood)).nodeMap (eList d)
      = (hypermapOfList L hgood).faceMap d := by
  have hmem := mem_darts_hypermapOfList_reverse L hgood hd
  have hdL : d ∈ listOfDarts L := by
    have h4 : d ∈ (↑(hypermapOfList L hgood).darts : Set (ℕ × ℕ)) := hd
    rw [darts_hypermapOfList] at h4
    exact h4
  rw [nodeMap_hypermapOfList (L.map List.reverse) (la7_goodList_reverse L hgood) hmem,
    la7_nodeMap_reverse L hgood d hdL]
  exact (faceMap_hypermapOfList L hgood hd).symm

/-! ### 3b. Hypermap-Level `MAP` Isomorphism (`tame_list.hl`:3486) -/

end HypermapTypeBridge


end Kepler.Text.TameLp
