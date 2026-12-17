/-
  LpSparseCheck — O(nnz) sparse Farkas checker (lane `lp-sparse-packed-checker-w1`,
  2026-12-02).

  The landed `Kepler.Text.LP.farkasCheckCol` is O(rows × cols): every column is
  materialised densely and dotted against the multiplier list.  This module adds a
  **purely additive** sparse checker `farkasCheckSp` whose column loop touches
  exactly the nonzero entries.  Two constant-factor layers matter at fleet scale:

  * each column is a `(row, coef)` list sorted by row (O(support) per column);
  * the row multipliers are held in **chunks of 32** (`List (List Nat)`), so the
    per-entry multiplier read is `chunkGet` (chunk index + ≤ 32-element walk)
    instead of a full `List.getD` walk (average row index ~283 at the median).

  Main results:

  * `spToDense`            — column-major core with each sparse column scattered
                             to the dense column (`range nrows`-lookup) and the
                             multipliers flattened by `multsFlat`;
  * `farkasCheckSp_toDense`— bridge: sparse pass ⇒ landed `farkasCheckCol` on the
                             scattered core passes (`coreShapeCol` + every column
                             weighted sum + rhs sum);
  * `farkasCheckSp_sound`  — soundness of the sparse row system (standard three
                             axioms, via the landed `farkasCheckCol_sound`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; definitions and proofs
  only.  Statement/definition of the landed checker is untouched.
-/
module

public import Kepler.LP.LPFarkas

@[expose] public section

namespace LpSparseCheck

open Kepler.Text.LP

/-! ## §1 Data carrier (column-major sparse; chunked multipliers) -/

/-- Sparse Farkas core: per-column sparse supports `(row, coefficient)` (sorted,
    strictly increasing row index), parallel `rhs` per row, and the row
    multipliers in chunks of 32 (last chunk zero-padded to 32). -/
structure LpFarkasCoreSp where
  /-- columns; entry `(row, coef)` with 10^p-scaled integer coefficient -/
  cols : List (List (Nat × Int))
  /-- right-hand sides, per row -/
  rhs : List Int
  /-- Farkas multipliers (nonnegative), 32 per chunk, last chunk padded with 0 -/
  mults : List (List Nat)
  deriving DecidableEq

/-- Coefficient of row `j` in sparse column `c` (0 if absent). -/
def spLookup (c : List (Nat × Int)) (j : Nat) : Int :=
  match c.find? (fun p => p.1 == j) with
  | some p => p.2
  | none => 0

/-- Dense image of a sparse column (`n` rows; absent rows read 0). -/
def spDense (c : List (Nat × Int)) (n : Nat) : List Int :=
  (List.range n).map (fun j => spLookup c j)

/-- Multiplier of row `j` from the chunked table (0 past the last full slot). -/
def chunkGet (cs : List (List Nat)) (j : Nat) : Nat :=
  (cs.getD (j / 32) []).getD (j % 32) 0

/-- Dense multiplier vector (`n` rows) read from the chunked table. -/
def multsFlat (cs : List (List Nat)) (n : Nat) : List Nat :=
  (List.range n).map (fun j => chunkGet cs j)

/-- Flat-multiplier column dot (proof-side mirror of the checker's `spDot`). -/
def spDotF : List (Nat × Int) → List Nat → Int
  | [], _ => 0
  | (j, a) :: c, ms => a * (ms.getD j 0 : Int) + spDotF c ms

/-- Sparse column · multiplier sum `∑_{(j,a) ∈ c} a · mⱼ` (kernel-evaluable;
    multiplier read is a chunk lookup). -/
def spDot : List (Nat × Int) → List (List Nat) → Int
  | [], _ => 0
  | (j, a) :: c, cs => a * (chunkGet cs j : Int) + spDot c cs

/-- Strictly increasing row indices (Bool, structural, kernel-evaluable). -/
def sortedRows : List (Nat × Int) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest => decide (p.1 < q.1) && sortedRows (q :: rest)

/-! ## §2 Sortedness lemmas -/

theorem sortedRows_single (p : Nat × Int) : sortedRows [p] = true := rfl

theorem sortedRows_cons_cons {p q : Nat × Int} {rest : List (Nat × Int)}
    (h : sortedRows (p :: q :: rest) = true) :
    p.1 < q.1 ∧ sortedRows (q :: rest) = true := by
  simp only [sortedRows, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem sortedRows_tail {p : Nat × Int} :
    ∀ {rest : List (Nat × Int)}, sortedRows (p :: rest) = true → sortedRows rest = true
  | [], _ => rfl
  | q :: rest, h => (sortedRows_cons_cons h).2

/-- The head row index is strictly below every later row index. -/
theorem sortedRows_head_lt {p : Nat × Int} :
    ∀ {rest : List (Nat × Int)}, sortedRows (p :: rest) = true → ∀ q ∈ rest, p.1 < q.1
  | [], _, q, hq => by simp at hq
  | q :: rest, h, r, hr => by
      have h1 := (sortedRows_cons_cons h).1
      have h2 := (sortedRows_cons_cons h).2
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact h1
      · exact Nat.lt_trans h1 (sortedRows_head_lt h2 r hr')

/-! ## §3 Lookup lemmas -/

theorem spLookup_cons (p : Nat × Int) (c : List (Nat × Int)) (j : Nat) :
    spLookup (p :: c) j = if p.1 == j then p.2 else spLookup c j := by
  simp only [spLookup, List.find?_cons]
  cases h : p.1 == j <;> simp [h]

/-- Lookup in a column whose rows are all strictly above `j0` is 0. -/
theorem spLookup_eq_zero_of_gt {j0 : Nat} :
    ∀ {c : List (Nat × Int)}, (∀ p ∈ c, j0 < p.1) → spLookup c j0 = 0
  | [], _ => rfl
  | p :: c, h => by
      rw [spLookup_cons]
      have hlt : j0 < p.1 := h p List.mem_cons_self
      have hne : (p.1 == j0) = false := by
        rw [beq_eq_false_iff_ne]
        omega
      rw [hne]
      simp only [Bool.false_eq_true, if_false]
      exact spLookup_eq_zero_of_gt (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Dense image length. -/
theorem spDense_length (c : List (Nat × Int)) (n : Nat) : (spDense c n).length = n := by
  simp [spDense]

/-- Dense image lookup = sparse lookup (in range). -/
theorem spDense_getD (c : List (Nat × Int)) (n j : Nat) (hj : j < n) :
    (spDense c n).getD j 0 = spLookup c j := by
  rw [spDense, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa [spDense] using hj)]
  simp only [Option.getD_some]
  rw [List.getElem_map, List.getElem_range]

/-- Flat multiplier vector lookup = chunk lookup (in range). -/
theorem multsFlat_getD (cs : List (List Nat)) (n j : Nat) (hj : j < n) :
    (multsFlat cs n).getD j 0 = chunkGet cs j := by
  rw [multsFlat, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa [multsFlat] using hj)]
  simp only [Option.getD_some]
  rw [List.getElem_map, List.getElem_range]

/-! ## §4 Core dot product in Finset form -/

theorem coreColDot_eq_sum (a : List Int) (ms : List Nat) :
    coreColDot a ms = ∑ j ∈ Finset.range a.length, (ms.getD j 0 : Int) * (a.getD j 0) := by
  induction a generalizing ms with
  | nil =>
      cases ms with
      | nil => simp [coreColDot]
      | cons m ms => simp [coreColDot]
  | cons x xs ih =>
      cases ms with
      | nil =>
          have h0 : coreColDot (x :: xs) [] = 0 := by simp [coreColDot]
          rw [h0, List.length_cons, Finset.sum_range_succ']
          simp
      | cons m ms =>
          have h0 : coreColDot (x :: xs) (m :: ms) = x * (m : Int) + coreColDot xs ms := by
            simp [coreColDot]
          rw [h0, ih ms, List.length_cons, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          ring

/-! ## §5 Support identity: sparse column dot = dense column dot -/

/-- **Support identity**: for a strictly increasing, in-range sparse column, the
    sparse (flat) multiplier sum equals the dense column dot product. -/
theorem spDense_dot_eq_spDotF (c : List (Nat × Int)) (n : Nat) (ms : List Nat)
    (hsorted : sortedRows c = true) (hbound : ∀ p ∈ c, p.1 < n) :
    coreColDot (spDense c n) ms = spDotF c ms := by
  induction c with
  | nil =>
      rw [spDotF, coreColDot_eq_sum, spDense_length]
      apply Finset.sum_eq_zero
      intro j hj
      rw [spDense_getD [] n j (Finset.mem_range.mp hj)]
      have hz : spLookup ([] : List (Nat × Int)) j = 0 := rfl
      rw [hz, Int.mul_zero]
  | cons p rest ih =>
      have hrest_sorted : sortedRows rest = true := sortedRows_tail hsorted
      have hrest_bound : ∀ q ∈ rest, q.1 < n :=
        fun q hq => hbound q (List.mem_cons_of_mem _ hq)
      have hhead : ∀ q ∈ rest, p.1 < q.1 := sortedRows_head_lt hsorted
      have hzero : spLookup rest p.1 = 0 := spLookup_eq_zero_of_gt hhead
      have hj0 : p.1 < n := hbound p List.mem_cons_self
      have hsum_rest :
          (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup rest j) = spDotF rest ms := by
        rw [← ih hrest_sorted hrest_bound, coreColDot_eq_sum, spDense_length]
        apply Finset.sum_congr rfl
        intro j hj
        rw [spDense_getD rest n j (Finset.mem_range.mp hj)]
      have hstep :
          (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup (p :: rest) j)
            = (ms.getD p.1 0 : Int) * p.2
              + (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup rest j) := by
        have h1 : ∀ j, (ms.getD j 0 : Int) * spLookup (p :: rest) j
            = (if p.1 = j then (ms.getD j 0 : Int) * p.2 else 0)
              + (ms.getD j 0 : Int) * spLookup rest j := by
          intro j
          rw [spLookup_cons]
          by_cases h : p.1 = j
          · subst h
            have hb : (p.1 == p.1) = true := by rw [beq_iff_eq]
            rw [if_pos hb, if_pos rfl, hzero]
            simp
          · have hb : (p.1 == j) = false := by rw [beq_eq_false_iff_ne]; exact h
            have hbf : ¬ ((p.1 == j) = true) := by rw [hb]; simp
            rw [if_neg hbf, if_neg h, zero_add]
        rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib,
          Finset.sum_ite_eq]
        rw [if_pos (Finset.mem_range.mpr hj0)]
      have hpt2 :
          (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * (spDense (p :: rest) n).getD j 0)
            = (∑ j ∈ Finset.range n, (ms.getD j 0 : Int) * spLookup (p :: rest) j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [spDense_getD (p :: rest) n j (Finset.mem_range.mp hj)]
      rw [spDotF, coreColDot_eq_sum, spDense_length, hpt2, hstep, hsum_rest]
      ring

/-- Flat-multiplier dot = chunk-lookup dot (same row multipliers, in range). -/
theorem spDotF_eq_spDot (c : List (Nat × Int)) (cs : List (List Nat)) (n : Nat)
    (hbound : ∀ p ∈ c, p.1 < n) :
    spDotF c (multsFlat cs n) = spDot c cs := by
  induction c with
  | nil => rfl
  | cons p rest ih =>
      have hp : p.1 < n := hbound p List.mem_cons_self
      have hrest : ∀ q ∈ rest, q.1 < n :=
        fun q hq => hbound q (List.mem_cons_of_mem _ hq)
      simp only [spDotF, spDot, multsFlat_getD cs n p.1 hp, ih hrest]

/-! ## §6 Sparse checker and bridge to the landed checker -/

/-- Per-column invariants: sorted rows and in-range row indices. -/
def spColOk (nrows : Nat) (c : List (Nat × Int)) : Bool :=
  sortedRows c && c.all (fun p => decide (p.1 < nrows))

/-- **O(nnz) sparse Farkas checker**: multiplier coverage + per-column
    sorted/in-range + every sparse column weighted sum zero + rhs weighted sum
    negative.  Kernel-evaluable; column cost is the column's support length. -/
def farkasCheckSp (d : LpFarkasCoreSp) : Bool :=
  decide (d.rhs.length ≤ d.mults.length * 32) &&
  d.cols.all (fun c => spColOk d.rhs.length c) &&
  d.cols.all (fun c => spDot c d.mults == 0) &&
  (coreRhsSum d.rhs (multsFlat d.mults d.rhs.length) < 0)

/-- Scatter the sparse core to the landed dense column-major core. -/
def spToDense (d : LpFarkasCoreSp) : LpFarkasCoreCol :=
  ⟨d.cols.length, d.cols.map (fun c => spDense c d.rhs.length), d.rhs,
    multsFlat d.mults d.rhs.length⟩

/-- `map` getD at an in-range index (local copy; zero API deps). -/
private theorem map_getD {α β : Type} (f : α → β) (d : β) (a : α) :
    ∀ (l : List α) (i : Nat), i < l.length → (l.map f).getD i d = f (l.getD i a) := by
  intro l
  induction l with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons x t ih =>
      intro i hi
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.length_cons] at hi
          simp only [List.map_cons, List.getD_cons_succ]
          exact ih k (by omega)

/-- In-range `getD` membership. -/
private theorem getD_mem {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [Option.getD_some]
  exact List.getElem_mem h

/-- Column of the scattered dense core at an in-range index. -/
theorem spToDense_cols_getD (d : LpFarkasCoreSp) (i : Nat) (hi : i < d.cols.length) :
    (spToDense d).cols.getD i [] = spDense (d.cols.getD i []) d.rhs.length := by
  simp only [spToDense]
  exact map_getD (fun c => spDense c d.rhs.length) [] [] d.cols i hi

/-- **Bridge**: sparse checker pass ⇒ landed dense checker pass on the scatter. -/
theorem farkasCheckSp_toDense (d : LpFarkasCoreSp) (h : farkasCheckSp d = true) :
    farkasCheckCol (spToDense d) = true := by
  have h' := h
  simp only [farkasCheckSp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  obtain ⟨⟨⟨-, hcolsok⟩, hcolsum⟩, hrhs⟩ := h'
  have hshape : coreShapeCol (spToDense d) = true := by
    rw [coreShapeCol]
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · simp [spToDense]
    · simp [spToDense, multsFlat]
    · rw [List.all_eq_true]
      intro c hc
      simp only [spToDense] at hc
      rw [List.mem_map] at hc
      obtain ⟨c0, -, rfl⟩ := hc
      simp [spDense, spToDense]
  have hcol : (List.range (spToDense d).nvars).all
      (fun i => coreColSumCol (spToDense d).cols (spToDense d).mults i == 0) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hi' : i < d.cols.length := by simpa [spToDense] using hi
    have hci_mem : d.cols.getD i [] ∈ d.cols := getD_mem d.cols i [] hi'
    have hok := hcolsok _ hci_mem
    simp only [spColOk, Bool.and_eq_true, List.all_eq_true] at hok
    have hci_of : ∀ p ∈ d.cols.getD i [], p.1 < d.rhs.length :=
      fun p hp => decide_eq_true_eq.mp (hok.2 p hp)
    have hdense : coreColSumCol (spToDense d).cols (spToDense d).mults i
        = spDot (d.cols.getD i []) d.mults := by
      simp only [coreColSumCol]
      rw [spToDense_cols_getD d i hi']
      rw [spDense_dot_eq_spDotF _ _ _ hok.1 hci_of]
      exact spDotF_eq_spDot _ _ _ hci_of
    rw [hdense]
    exact hcolsum _ hci_mem
  have hrhs' : decide (coreRhsSum (spToDense d).rhs (spToDense d).mults < 0) = true := by
    rw [decide_eq_true_eq]
    simpa [spToDense] using hrhs
  simp only [farkasCheckCol, Bool.and_eq_true]
  exact ⟨⟨hshape, hcol⟩, hrhs'⟩

/-! ## §7 Soundness of the sparse system (standard three) -/

/-- Row `j` of the sparse system: `∑ᵢ A[i,j]·wᵢ` (lookup semantics). -/
def spRowSum (d : LpFarkasCoreSp) (j : Nat) (w : Nat → ℚ) : ℚ :=
  ∑ i ∈ Finset.range d.cols.length, ((spLookup (d.cols.getD i []) j : Int) : ℚ) * w i

/-- **Soundness**: checker pass ⇒ no rational assignment satisfies all sparse rows. -/
theorem farkasCheckSp_sound (d : LpFarkasCoreSp) (h : farkasCheckSp d = true)
    (w : Nat → ℚ) :
    ¬ ∀ j < d.rhs.length, spRowSum d j w ≤ (d.rhs.getD j 0 : ℚ) := by
  intro hsat
  have hdense := farkasCheckSp_toDense d h
  apply farkasCheckCol_sound (spToDense d) hdense w
  intro j hj
  have hj' : j < d.rhs.length := by simpa [spToDense] using hj
  have hcongr :
      (∑ i ∈ Finset.range (spToDense d).nvars,
        (((spToDense d).cols.getD i []).getD j 0 : ℚ) * w i)
        = ∑ i ∈ Finset.range d.cols.length,
          ((spLookup (d.cols.getD i []) j : Int) : ℚ) * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < d.cols.length := by simpa [spToDense] using (Finset.mem_range.mp hi)
    rw [spToDense_cols_getD d i hi', spDense_getD _ _ _ hj']
  rw [hcongr]
  simpa [spRowSum, spToDense] using hsat j hj'

end LpSparseCheck

/-! ## Packed Sparse Farkas Checker (`LpPackedCheck`) -/

namespace LpPackedCheck

open LpSparseCheck

/-- Zigzag decode: `2k ↦ k`, `2k+1 ↦ -(k+1)`. -/
def unzig (u : Nat) : Int :=
  if u % 2 = 0 then Int.ofNat (u / 2) else Int.negSucc (u / 2)

/-- One-pass entry decoder: `k × (row, coef)` (`Wc = 2^coef-width`). -/
def decEntries (Wc : Nat) (s : Nat) (k : Nat) : List (Nat × Int) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let r := s % 65536
      let s1 := s / 65536
      let u := s1 % Wc
      let s2 := s1 / Wc
      let (rest, s3) := decEntries Wc s2 k
      ((r, unzig u) :: rest, s3)

/-- One-pass column decoder: `k` columns of `count × (row, coef)`. -/
def decCols (Wc : Nat) (s : Nat) (k : Nat) : List (List (Nat × Int)) × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let c := s % 65536
      let s1 := s / 65536
      let (es, s2) := decEntries Wc s1 c
      let (rest, s3) := decCols Wc s2 k
      (es :: rest, s3)

/-- One-pass rhs decoder (`k` zigzag fields, `Wr = 2^rhs-width`). -/
def decRhss (Wr : Nat) (s : Nat) (k : Nat) : List Int × Nat :=
  match k with
  | 0 => ([], s)
  | k + 1 =>
      let u := s % Wr
      let s1 := s / Wr
      let (rest, s2) := decRhss Wr s1 k
      (unzig u :: rest, s2)

/-- One-pass multiplier decoder into **chunks of 32** (last chunk padded with 0);
    `k` fields of `Wm = 2^mult-width`, `acc` reversed current chunk, `n` its size. -/
def decMults (Wm : Nat) (s : Nat) (k : Nat) (acc : List Nat) (n : Nat) :
    List (List Nat) × Nat :=
  match k with
  | 0 =>
      if n = 0 then ([], s)
      else ([acc.reverse ++ List.replicate (32 - n) 0], s)
  | k + 1 =>
      let m := s % Wm
      let s1 := s / Wm
      if n + 1 = 32 then
        let (rest, s2) := decMults Wm s1 k [] 0
        ((m :: acc).reverse :: rest, s2)
      else
        decMults Wm s1 k (m :: acc) (n + 1)

/-- **Packed certificate decoder**: header, columns, rhs, multiplier chunks. -/
def decodePacked (Wc Wr Wm : Nat) (s : Nat) : LpFarkasCoreSp :=
  let nr := s % 65536
  let s1 := s / 65536
  let nc := s1 % 65536
  let s2 := s1 / 65536
  let (cols, s3) := decCols Wc s2 nc
  let (rhs, s4) := decRhss Wr s3 nr
  let (mults, _) := decMults Wm s4 nr [] 0
  ⟨cols, rhs, mults⟩

/-- **Packed checker**: decode + the O(nnz) sparse checker. -/
def farkasCheckPacked (Wc Wr Wm : Nat) (s : Nat) : Bool :=
  farkasCheckSp (decodePacked Wc Wr Wm s)

/-- Soundness of the packed check (the decoded sparse system is infeasible). -/
theorem farkasCheckPacked_sound (Wc Wr Wm : Nat) (s : Nat)
    (h : farkasCheckPacked Wc Wr Wm s = true) (w : Nat → ℚ) :
    ¬ ∀ j < (decodePacked Wc Wr Wm s).rhs.length,
      spRowSum (decodePacked Wc Wr Wm s) j w
        ≤ ((decodePacked Wc Wr Wm s).rhs.getD j 0 : ℚ) :=
  farkasCheckSp_sound (decodePacked Wc Wr Wm s) h w

end LpPackedCheck
