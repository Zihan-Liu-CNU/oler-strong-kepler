/-
  Kepler.LP.StaticBridge.LpNodesS7 — Pure-kernel `GoodListNodesTl` archive
  theorem for ALL `3,129` S7 graphs (`tameArchiveListsS7`).

  Combines:
  * `S7FilterFgraph.goodListArchiveS7` (`GoodList L` for all `L ∈ tameArchiveListsS7`)
  * `S7CoverCheck.tameArchiveListsS7_mem_fleets` (`L ∈ m3All ∨ L ∈ m25All ∨ L ∈ mxAll`)
  * 4 zero-Mathlib `decide +kernel` shards `NodesS7.{M3_00,M3_01,M3_02,M25Mx}`
    verifying `nodesWheelB L = true` for all `3,129` S7 graphs
  * Pure-kernel soundness `goodListNodesTl_of_nodesWheelB`

  True Standard Three: `[propext, Classical.choice, Quot.sound]`, ZERO `sorry`,
  ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.LP.StaticBridge.S7FilterFgraph
public import Kepler.LP.StaticBridge.NodesS7.Base
public import Kepler.LP.StaticBridge.NodesS7.M3_00
public import Kepler.LP.StaticBridge.NodesS7.M3_01
public import Kepler.LP.StaticBridge.NodesS7.M3_02
public import Kepler.LP.StaticBridge.NodesS7.M25Mx
public import Kepler.LP.GeoCore.LpNodesCheck
public import Kepler.LP.DenseCore.Fleet.S7CoverCheck

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.LP.StaticBridge

open Kepler.Graphs (fgraph)
open Kepler.Assembly (listPairs listOfDarts GoodList nList eList prevEl findFaceDarts)
open Kepler.Text (orbitMap)
open Kepler.Text.TameLp (listOfElements GoodListNodesTl hypermapOfList
  darts_hypermapOfList idxOf_getElem li_idxOf_congr getD_eq_getElem_of_lt)
open Kepler.Text.LP.GeoCore.Nodes (iterNList iterNList_add iterNList_mem iterNList_fst
  mem_orbitMap_iff_iterNList fst_mem_listOfElements)
open Kepler.Text.LP.DenseCore (tameArchiveListsS7 goodListArchiveS7)
open Kepler.Text.LP.DenseCore.Fleet.S7CoverCheck (tameArchiveListsS7_mem_fleets)
open Kepler.LP.StaticBridge.NodesS7

/-! ## §1 `prevEl` from adjacent / wrap-around pairs in `listPairs` -/

private theorem prevEl_of_adj {s s1 s2 : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hN : s.Nodup) (hs : s = s1 ++ a :: b :: s2) :
    prevEl s b = a := by
  have hb : b ∈ s := by rw [hs]; simp
  have hlt1 : s1.length + 1 < s.length := by rw [hs]; simp
  have hget1 : s[s1.length + 1]'hlt1 = b := by
    subst hs
    rw [List.getElem_append_right (by omega)]
    have hsub : s1.length + 1 - s1.length = 1 := by omega
    simp [hsub]
  have hidx : s.idxOf b = s1.length + 1 := by
    rw [← hget1]
    exact idxOf_getElem hN hlt1
  unfold prevEl
  rw [if_neg (not_not.mpr hb), li_idxOf_congr, hidx, if_neg (by omega)]
  have hlt0 : s1.length < s.length := by omega
  rw [show s1.length + 1 - 1 = s1.length from by omega,
    getD_eq_getElem_of_lt hlt0]
  subst hs
  rw [List.getElem_append_right (by omega)]
  simp

private theorem prevEl_of_head_last {s s1 : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hs : s = b :: (s1 ++ [a])) :
    prevEl s b = a := by
  have hb : b ∈ s := by rw [hs]; simp
  unfold prevEl
  rw [if_neg (not_not.mpr hb), li_idxOf_congr]
  subst hs
  rw [List.idxOf_cons_self]
  simp [List.getLastD]

/-! ## §2 `faceTriples` soundness and coverage -/

private theorem faceTriplesLoop_spec (first second : ℕ) :
    ∀ (l : List ℕ) (prev : ℕ) (pre : List (ℕ × ℕ)) (s : List (ℕ × ℕ)),
      s.Nodup →
      (hne : l ≠ []) →
      s = pre ++ (prev, l.head hne) :: l.zip (l.tail ++ [first]) →
      (∃ pre', pre ++ [(prev, l.head hne)] = (first, second) :: pre') →
      (∀ u v w, (u, v, w) ∈ faceTriplesLoop first second prev l →
        (u, v) ∈ s ∧ prevEl s (u, v) = (w, u)) ∧
      (∀ d ∈ (first, second) :: l.zip (l.tail ++ [first]),
        ∃ w, (d.1, d.2, w) ∈ faceTriplesLoop first second prev l) := by
  intro l
  induction l with
  | nil => intro _ _ _ _ hne; exact absurd rfl hne
  | cons cur rest ih =>
    cases rest with
    | nil =>
      intro prev pre s hN _ hs ⟨pre', hhead⟩
      simp only [List.head_cons, List.tail_cons, List.nil_append, List.zip_cons_cons,
        List.zip_nil_right] at hs hhead ⊢
      constructor
      · intro u v w hm
        simp only [faceTriplesLoop, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨by rw [hs]; simp, prevEl_of_adj hN hs⟩
        · have hs2 : s = (u, v) :: (pre' ++ [(w, u)]) := by
            rw [hs, show pre ++ (prev, w) :: [(w, u)] = (pre ++ [(prev, w)]) ++ [(w, u)] by simp,
              hhead, List.cons_append]
          exact ⟨by rw [hs2]; simp, prevEl_of_head_last hs2⟩
      · intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact ⟨cur, by simp [faceTriplesLoop]⟩
        · exact ⟨prev, by simp [faceTriplesLoop]⟩
    | cons next rest' =>
      intro prev pre s hN _ hs ⟨pre', hhead⟩
      simp only [List.head_cons, List.tail_cons, List.cons_append, List.zip_cons_cons] at hs hhead ⊢
      have hne' : next :: rest' ≠ [] := List.cons_ne_nil _ _
      have hs' : s = (pre ++ [(prev, cur)]) ++ (cur, next) :: (next :: rest').zip (rest' ++ [first]) := by
        simpa [List.append_assoc] using hs
      have hhead' : ∃ pre'', (pre ++ [(prev, cur)]) ++ [(cur, next)] = (first, second) :: pre'' :=
        ⟨pre' ++ [(cur, next)], by rw [hhead, List.cons_append]⟩
      have hrec := ih cur (pre ++ [(prev, cur)]) s hN hne' hs' hhead'
      constructor
      · intro u v w hm
        simp only [faceTriplesLoop, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | hm'
        · exact ⟨by rw [hs]; simp, prevEl_of_adj hN hs⟩
        · exact hrec.1 u v w hm'
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd'
        · obtain ⟨w, hw⟩ := hrec.2 (first, second) (List.mem_cons_self ..)
          exact ⟨w, List.mem_cons_of_mem _ hw⟩
        · exact ⟨prev, List.mem_cons_self ..⟩
        · obtain ⟨w, hw⟩ := hrec.2 d (List.mem_cons_of_mem _ hd')
          exact ⟨w, List.mem_cons_of_mem _ hw⟩

private theorem faceTriples_spec {f : List ℕ} (hN : (listPairs f).Nodup) :
    (∀ u v w, (u, v, w) ∈ faceTriples f →
      (u, v) ∈ listPairs f ∧ prevEl (listPairs f) (u, v) = (w, u)) ∧
    (∀ d ∈ listPairs f, ∃ w, (d.1, d.2, w) ∈ faceTriples f) := by
  cases f with
  | nil =>
    simp [faceTriples, listPairs]
  | cons a rest =>
    cases rest with
    | nil =>
      constructor
      · intro u v w hm
        simp only [faceTriples, List.mem_singleton, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩
        have hlp : listPairs [w] = [(w, w)] := rfl
        rw [hlp]
        exact ⟨by simp, by unfold prevEl; simp⟩
      · intro d hd
        have hlp : listPairs [a] = [(a, a)] := rfl
        rw [hlp, List.mem_singleton] at hd
        subst hd
        exact ⟨a, by simp [faceTriples]⟩
    | cons b rest' =>
      have hlp : listPairs (a :: b :: rest') =
          [] ++ (a, b) :: (b :: rest').zip (rest' ++ [a]) := by
        simp [listPairs]
      exact faceTriplesLoop_spec a b (b :: rest') a [] (listPairs (a :: b :: rest'))
        hN (List.cons_ne_nil _ _) hlp ⟨[], rfl⟩

/-! ## §3 `allTriples` and `nList` correspondence -/

private theorem find?_eq_some_of_nodup :
    ∀ {L : fgraph ℕ} {f : List ℕ} {d : ℕ × ℕ},
      (L.map listPairs).flatten.Nodup → f ∈ L → d ∈ listPairs f →
      L.find? (fun l => decide (d ∈ listPairs l)) = some f
  | [], _, _, _, hf, _ => by cases hf
  | x :: xs, f, d, hN, hf, hd => by
    rw [List.map_cons, List.flatten_cons, List.nodup_append] at hN
    simp only [List.find?]
    by_cases hdx : d ∈ listPairs x
    · rw [decide_eq_true hdx]
      rcases List.mem_cons.mp hf with rfl | hf'
      · rfl
      · exfalso
        have hm : d ∈ (xs.map listPairs).flatten :=
          List.mem_flatten.mpr ⟨listPairs f, List.mem_map.mpr ⟨f, hf', rfl⟩, hd⟩
        exact hN.2.2 d hdx d hm rfl
    · rw [decide_eq_false hdx]
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact absurd hd hdx
      · exact find?_eq_some_of_nodup hN.2.1 hf' hd

private theorem listPairs_nodup_of_mem {L : fgraph ℕ} (hN : (listOfDarts L).Nodup)
    {f : List ℕ} (hf : f ∈ L) : (listPairs f).Nodup :=
  (List.nodup_flatten.mp hN).1 (listPairs f) (List.mem_map.mpr ⟨f, hf, rfl⟩)

private theorem mem_allTriples_iff (L : fgraph ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ allTriples L ↔ ∃ f ∈ L, t ∈ faceTriples f := by
  induction L with
  | nil => simp [allTriples]
  | cons f fs ih =>
    simp only [allTriples, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨g, hg, ht⟩)
      · exact ⟨f, Or.inl rfl, h⟩
      · exact ⟨g, Or.inr hg, ht⟩
    · rintro ⟨g, rfl | hg, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨g, hg, ht⟩

private theorem nList_of_mem_allTriples {L : fgraph ℕ} (hL : GoodList L)
    {u v w : ℕ} (ht : (u, v, w) ∈ allTriples L) :
    (u, v) ∈ listOfDarts L ∧ nList L (u, v) = (u, w) := by
  obtain ⟨f, hf, htf⟩ := (mem_allTriples_iff L (u, v, w)).mp ht
  have hNf : (listPairs f).Nodup := listPairs_nodup_of_mem hL.1 hf
  obtain ⟨hmem, hprev⟩ := (faceTriples_spec hNf).1 u v w htf
  have hdart : (u, v) ∈ listOfDarts L :=
    List.mem_flatten.mpr ⟨listPairs f, List.mem_map.mpr ⟨f, hf, rfl⟩, hmem⟩
  have hfind : findFaceDarts L (u, v) = listPairs f := by
    unfold findFaceDarts
    rw [find?_eq_some_of_nodup hL.1 hf hmem, Option.getD_some]
  refine ⟨hdart, ?_⟩
  unfold nList
  rw [hfind, hprev]
  rfl

private theorem exists_triple_of_mem_listOfDarts {L : fgraph ℕ} (hL : GoodList L)
    {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    ∃ w, (d.1, d.2, w) ∈ allTriples L := by
  obtain ⟨ps, hps, hdp⟩ := List.mem_flatten.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hps
  have hNf : (listPairs f).Nodup := listPairs_nodup_of_mem hL.1 hf
  obtain ⟨w, hw⟩ := (faceTriples_spec hNf).2 d hdp
  exact ⟨w, (mem_allTriples_iff L _).mpr ⟨f, hf, hw⟩⟩

/-! ## §4 Cycle checker soundness (`nodesWheelB` → `GoodListNodesTl`) -/

private theorem maxVertTriples_ge :
    ∀ (ts : List (ℕ × ℕ × ℕ)) (m : ℕ),
      m ≤ maxVertTriples ts m ∧ ∀ t ∈ ts, t.1 ≤ maxVertTriples ts m
  | [], m => ⟨Nat.le_refl m, fun _ h => by cases h⟩
  | (u, v, w) :: rest, m => by
    unfold maxVertTriples
    have hrec := maxVertTriples_ge rest (if m < u then u else m)
    have hle1 : m ≤ (if m < u then u else m) := by split <;> omega
    have hle2 : u ≤ (if m < u then u else m) := by split <;> omega
    refine ⟨Nat.le_trans hle1 hrec.1, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hrest
    · exact Nat.le_trans hle2 hrec.1
    · exact hrec.2 t hrest

private theorem mem_filterVert_iff {u : ℕ} {ts : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ filterVert u ts ↔ (u, e.1, e.2) ∈ ts := by
  induction ts with
  | nil => simp [filterVert]
  | cons t rest ih =>
    rcases t with ⟨u', v, w⟩
    unfold filterVert
    by_cases h : Nat.beq u' u = true
    · have heq : u' = u := Nat.eq_of_beq_eq_true h
      subst heq
      rw [if_pos h, List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | hm)
        · exact Or.inl rfl
        · exact Or.inr hm
      · rintro (he | hm)
        · cases he; exact Or.inl rfl
        · exact Or.inr hm
    · have hne : u' ≠ u := fun heq => h (by subst heq; simp)
      rw [if_neg h, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (he | hm)
        · cases he; exact absurd rfl hne
        · exact hm

private theorem checkAllVerts_spec {ts : List (ℕ × ℕ × ℕ)} :
    ∀ {n : ℕ}, checkAllVerts ts n = true → ∀ u ≤ n, checkVertWheel (filterVert u ts) = true
  | 0, h, u, hu => by
    have h0 : u = 0 := by omega
    subst h0; exact h
  | n + 1, h, u, hu => by
    unfold checkAllVerts at h
    rw [Bool.and_eq_true] at h
    by_cases htop : u = n + 1
    · subst htop; exact h.1
    · exact checkAllVerts_spec h.2 u (by omega)

private theorem popEdge_spec {cur : ℕ} :
    ∀ {rem : List (ℕ × ℕ)} {nxt : ℕ} {rem' : List (ℕ × ℕ)},
      popEdge cur rem = some (nxt, rem') →
      (cur, nxt) ∈ rem ∧ ∀ e ∈ rem, e = (cur, nxt) ∨ e ∈ rem'
  | [], _, _, h => by cases h
  | (v, w) :: rest, nxt, rem', h => by
    unfold popEdge at h
    by_cases hv : Nat.beq v cur = true
    · have hveq : v = cur := Nat.eq_of_beq_eq_true hv
      subst hveq
      rw [if_pos hv] at h
      cases h
      exact ⟨List.mem_cons_self .., fun e he => List.mem_cons.mp he⟩
    · rw [if_neg hv] at h
      cases hp : popEdge cur rest with
      | none => rw [hp] at h; cases h
      | some val =>
        rcases val with ⟨w', rest'⟩
        rw [hp] at h
        cases h
        obtain ⟨hmem, hsub⟩ := popEdge_spec hp
        refine ⟨List.mem_cons_of_mem _ hmem, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | hrest
        · exact Or.inr (List.mem_cons_self ..)
        · rcases hsub e hrest with rfl | hr'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hr')

private theorem popEdge_sub {cur : ℕ} :
    ∀ {rem : List (ℕ × ℕ)} {nxt : ℕ} {rem' : List (ℕ × ℕ)},
      popEdge cur rem = some (nxt, rem') →
      ∀ e ∈ rem', e ∈ rem
  | [], _, _, h, _, _ => by cases h
  | (v, w) :: rest, nxt, rem', h, e, he => by
    unfold popEdge at h
    by_cases hv : Nat.beq v cur = true
    · rw [if_pos hv] at h; cases h; exact List.mem_cons_of_mem _ he
    · rw [if_neg hv] at h
      cases hp : popEdge cur rest with
      | none => rw [hp] at h; cases h
      | some val =>
        rcases val with ⟨w', rest'⟩
        rw [hp] at h; cases h
        rcases List.mem_cons.mp he with rfl | he'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (popEdge_sub hp e he')

private theorem iterNList_succ_left (L : fgraph ℕ) (k : ℕ) (d : ℕ × ℕ) :
    iterNList L (k + 1) d = iterNList L k (nList L d) := by
  have h1 := iterNList_add L 1 k d
  rw [Nat.add_comm] at h1
  simpa [iterNList] using h1

private theorem walkCycle_spec (L : fgraph ℕ) (u target : ℕ) :
    ∀ (k cur : ℕ) (rem : List (ℕ × ℕ)),
      walkCycle target k cur rem = true →
      (∀ e ∈ rem, nList L (u, e.1) = (u, e.2)) →
      iterNList L k (u, cur) = (u, target) ∧
      ∀ e ∈ rem, ∃ j < k, iterNList L j (u, cur) = (u, e.1)
  | 0, cur, [], h, _ => by
    unfold walkCycle at h
    have heq : cur = target := Nat.eq_of_beq_eq_true h
    subst heq
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | 0, _, _ :: _, h, _ => by cases h
  | k + 1, cur, rem, h, hstep => by
    unfold walkCycle at h
    cases hp : popEdge cur rem with
    | none => rw [hp] at h; cases h
    | some val =>
      rcases val with ⟨nxt, rem'⟩
      rw [hp] at h
      obtain ⟨hmem, hsub⟩ := popEdge_spec hp
      have hn : nList L (u, cur) = (u, nxt) := hstep (cur, nxt) hmem
      have hstep' : ∀ e ∈ rem', nList L (u, e.1) = (u, e.2) :=
        fun e he => hstep e (popEdge_sub hp e he)
      obtain ⟨hend, hcov⟩ := walkCycle_spec L u target k nxt rem' h hstep'
      refine ⟨by rw [iterNList_succ_left, hn, hend], ?_⟩
      intro e he
      rcases hsub e he with rfl | he'
      · exact ⟨0, Nat.zero_lt_succ k, rfl⟩
      · obtain ⟨j, hj, hje⟩ := hcov e he'
        exact ⟨j + 1, Nat.succ_lt_succ hj, by rw [iterNList_succ_left, hn, hje]⟩

private theorem orbitMap_eq_class_of_nodesWheelB {L : fgraph ℕ} (hL : GoodList L)
    (hB : nodesWheelB L = true) {d : ℕ × ℕ} (hd : d ∈ listOfDarts L) :
    orbitMap (hypermapOfList L hL).nodeMap d = {e | e ∈ listOfDarts L ∧ e.1 = d.1} := by
  obtain ⟨wd, htd⟩ := exists_triple_of_mem_listOfDarts hL hd
  have hle : d.1 ≤ maxVertTriples (allTriples L) 0 :=
    (maxVertTriples_ge (allTriples L) 0).2 (d.1, d.2, wd) htd
  have hcw : checkVertWheel (filterVert d.1 (allTriples L)) = true :=
    checkAllVerts_spec hB d.1 hle
  have hd_in_fv : (d.2, wd) ∈ filterVert d.1 (allTriples L) :=
    mem_filterVert_iff.mpr htd
  cases hfv : filterVert d.1 (allTriples L) with
  | nil => rw [hfv] at hd_in_fv; cases hd_in_fv
  | cons p0 rest =>
    rcases p0 with ⟨v0, w0⟩
    rw [hfv] at hcw
    unfold checkVertWheel at hcw
    have hstep_all : ∀ e ∈ (v0, w0) :: rest, nList L (d.1, e.1) = (d.1, e.2) := by
      intro e he
      rw [← hfv] at he
      exact (nList_of_mem_allTriples hL (mem_filterVert_iff.mp he)).2
    have hstep0 : nList L (d.1, v0) = (d.1, w0) := hstep_all (v0, w0) (List.mem_cons_self ..)
    have hstep_rest : ∀ e ∈ rest, nList L (d.1, e.1) = (d.1, e.2) :=
      fun e he => hstep_all e (List.mem_cons_of_mem _ he)
    obtain ⟨hend, hcov⟩ := walkCycle_spec L d.1 v0 rest.length w0 rest hcw hstep_rest
    let M := rest.length + 1
    have hcyc : iterNList L M (d.1, v0) = (d.1, v0) := by
      show iterNList L (rest.length + 1) (d.1, v0) = (d.1, v0)
      rw [iterNList_succ_left, hstep0, hend]
    have hreach : ∀ e : ℕ × ℕ, e ∈ listOfDarts L → e.1 = d.1 →
        ∃ j < M, iterNList L j (d.1, v0) = e := by
      intro e he he1
      obtain ⟨we, hte⟩ := exists_triple_of_mem_listOfDarts hL he
      rw [he1] at hte
      have hmem_fv : (e.2, we) ∈ (v0, w0) :: rest := by
        rw [← hfv]; exact mem_filterVert_iff.mpr hte
      rcases List.mem_cons.mp hmem_fv with h0 | hr
      · cases h0
        exact ⟨0, Nat.zero_lt_succ _, by exact Prod.ext he1.symm rfl⟩
      · obtain ⟨j, hj, hje⟩ := hcov (e.2, we) hr
        exact ⟨j + 1, Nat.succ_lt_succ hj, by
          rw [iterNList_succ_left, hstep0, hje]
          exact Prod.ext he1.symm rfl⟩
    ext e
    constructor
    · intro he
      obtain ⟨k, hk⟩ := (mem_orbitMap_iff_iterNList hL hd e).mp he
      rw [← hk]
      exact ⟨iterNList_mem hL hd k, iterNList_fst hL hd k⟩
    · rintro ⟨he, he1⟩
      obtain ⟨jd, hjd, hjd_eq⟩ := hreach d hd rfl
      obtain ⟨je, _, hje_eq⟩ := hreach e he he1
      refine (mem_orbitMap_iff_iterNList hL hd e).mpr ⟨je + (M - jd), ?_⟩
      calc iterNList L (je + (M - jd)) d
          = iterNList L ((M - jd) + je) d := by rw [Nat.add_comm]
        _ = iterNList L je (iterNList L (M - jd) d) := iterNList_add L (M - jd) je d
        _ = iterNList L je (iterNList L (M - jd) (iterNList L jd (d.1, v0))) := by rw [hjd_eq]
        _ = iterNList L je (iterNList L (jd + (M - jd)) (d.1, v0)) := by rw [← iterNList_add L jd (M - jd) (d.1, v0)]
        _ = iterNList L je (iterNList L M (d.1, v0)) := by rw [Nat.add_sub_cancel' (Nat.le_of_lt hjd)]
        _ = iterNList L je (d.1, v0) := by rw [hcyc]
        _ = e := hje_eq

/-- **Soundness of `nodesWheelB`**: `nodesWheelB L = true → GoodListNodesTl L hL`. -/
theorem goodListNodesTl_of_nodesWheelB {L : fgraph ℕ} (hL : GoodList L)
    (hB : nodesWheelB L = true) :
    GoodListNodesTl L hL := by
  show (hypermapOfList L hL).nodeSet = Kepler.Text.TameLp.nodesOfListSet L
  apply Set.Subset.antisymm
  · intro O hO
    have hO' : O ∈ Kepler.Text.setOfOrbits (hypermapOfList L hL).darts
        (hypermapOfList L hL).nodeMap := hO
    unfold Kepler.Text.setOfOrbits at hO'
    obtain ⟨d, hdF, hOeq⟩ := hO'
    have hdL : d ∈ listOfDarts L := by
      have h1 : d ∈ (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := Finset.mem_coe.mpr hdF
      rwa [darts_hypermapOfList] at h1
    have horb := orbitMap_eq_class_of_nodesWheelB hL hB hdL
    refine ⟨d.1, fst_mem_listOfElements hdL, ?_⟩
    show ({d' | d' ∈ listOfDarts L ∧ d'.1 = d.1} : Set (ℕ × ℕ)) = O
    rw [← hOeq, ← horb]
  · intro O hO
    obtain ⟨x, hx, rfl⟩ := hO
    obtain ⟨d, hdL, hd1⟩ := Kepler.Text.LP.GeoCore.Cond.lpElementsCoverage hx
    have horb := orbitMap_eq_class_of_nodesWheelB hL hB hdL
    refine ⟨d, Finset.mem_coe.mpr (List.mem_toFinset.mpr hdL), ?_⟩
    show orbitMap (hypermapOfList L hL).nodeMap d
      = ({d' | d' ∈ listOfDarts L ∧ d'.1 = x} : Set (ℕ × ℕ))
    rw [horb, hd1]

/-! ## §5 Master S7 Archive Theorem (`goodListNodesArchiveS7`) -/

private theorem m3All_nodesWheelB :
    Kepler.Text.LP.DenseCore.Fleet.S7ListsA.m3All.all nodesWheelB = true := by
  unfold Kepler.Text.LP.DenseCore.Fleet.S7ListsA.m3All
  simp only [List.all_append, NodesS7.M3_00.ok, NodesS7.M3_01.ok, NodesS7.M3_02.ok]
  rfl

/-- **All `3,129` S7 tame archive graphs satisfy `GoodList` and `GoodListNodesTl`**
(pure kernel `decide +kernel`, zero `sorry`, zero `native_decide`). -/
theorem goodListNodesArchiveS7 :
    ∀ L ∈ tameArchiveListsS7,
      ∃ hL : GoodList L, GoodListNodesTl L hL := by
  intro L hL
  have hGL : GoodList L := goodListArchiveS7 L hL
  have hB : nodesWheelB L = true := by
    rcases tameArchiveListsS7_mem_fleets L hL with h | h | h
    · exact List.all_eq_true.mp m3All_nodesWheelB L h
    · exact List.all_eq_true.mp NodesS7.M25Mx.ok_m25All L h
    · exact List.all_eq_true.mp NodesS7.M25Mx.ok_mxAll L h
  exact ⟨hGL, goodListNodesTl_of_nodesWheelB hGL hB⟩


end Kepler.LP.StaticBridge
