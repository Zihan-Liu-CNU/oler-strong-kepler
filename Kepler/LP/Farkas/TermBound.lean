/-
  LpTermBBound — the bound-route terminal soundness over `ℝ`
  (lane `lp-archivecert-phaseA-w1`, companion of `LpTermB`).

  Layers:

  * `cmRowEvalR_cmOfMapped` / `cmRowEvalR_eq_scatter` — the built LP's row
    evaluation is the accumulated coefficient of the `i`-th mapped row
    (sparse-column semantics + the ℝ scatter identity);
  * `pointOf` — the LP point of a terminal point;
  * `rowSatXR_sparse` — the sparse form of `rowSatXR`;
  * `objSum_eq_lsumR` / `cmObjR_cmOfMapped_ln` — the objective (the `ln`
    indicator on `cols`) sums exactly to the real `ln` column sum;
  * `coreOfLit_eq_coreOfData` — the landed-literal LP is the definitional
    `.dat` LP (one generic proof, `TermB.litRowB_spec`);
  * `TermBound` — the landed pin payload + the per-record payload binding;
  * `TermBound.sound` — **terminal soundness**: a passing kernel dual check
    with `G < 12·D`, a nonnegative real point satisfying every archived
    instance (`semOfXR`), all row variables inside `cols`, and the main row
    `12 ≤ Σ ln` is impossible;
  * `TermB.ofPin` — packages a landed pin + the record data + the payload
    binding into a `TermBound`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.Farkas.TermB
public import Kepler.LP.Farkas.ColMajorRealSound
public import Kepler.LP.Model.RealSem
public import Kepler.LP.M05.PinKit
public import Kepler.LP.Farkas.PackedCheck

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text.LP.G5

open Kepler.Text.LP
open Kepler.LP

/-- Equality of propositions from an equality proof (lane-local). -/
theorem iff_of_eq' {a b : Prop} (h : a = b) : a ↔ b :=
  ⟨fun x => h ▸ x, fun y => h.symm ▸ y⟩

/-- `getD` at the index of a member is the member (lane-local; mirrors
`LpTermX.idxOf_lt_succ`'s toolkit). -/
theorem getD_idxOf_self {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (a d : α), a ∈ l → l.getD (l.idxOf a) d = a := by
  intro l
  induction l with
  | nil => intro a d h; cases h
  | cons b bs ih =>
    intro a d h
    by_cases hba : a = b
    · subst hba
      rw [List.idxOf_cons_self]
      rfl
    · have hb : (b == a) = false := by
        rw [Bool.eq_false_iff]
        intro h'
        exact hba (beq_iff_eq.mp h').symm
      rw [List.idxOf_cons, hb]
      show (b :: bs).getD (List.idxOf a bs + 1) d = a
      rw [List.getD_cons_succ]
      exact ih a d (by
        cases h with
        | head => exact absurd rfl hba
        | tail _ hm => exact hm)

/-! ## §7 Sparse-column semantics of the builder -/

/-- `Kepler.LP.SparseI.get` on a cons with a non-matching key passes
through. -/
theorem get_cons_of_ne {s : Kepler.LP.SparseI} (p : Nat × Int) (k : Nat)
    (h : p.1 ≠ k) :
    Kepler.LP.SparseI.get (p :: s) k = Kepler.LP.SparseI.get s k := by
  simp only [Kepler.LP.SparseI.get, List.foldr_cons, if_neg h]

/-- `Kepler.LP.SparseI.get` on a cons with a matching key adds the
coefficient. -/
theorem get_cons_eq {s : Kepler.LP.SparseI} (i : Nat) (a : Int) (k : Nat)
    (h : i = k) :
    Kepler.LP.SparseI.get ((i, a) :: s) k = a + Kepler.LP.SparseI.get s k := by
  simp only [Kepler.LP.SparseI.get, List.foldr_cons, if_pos h]

/-- Entries of rows `≥ i+1` have keys `≥ i+1`, so a smaller key reads 0. -/
theorem get_colEntriesM_gt (j : Nat) : ∀ (ms : List (List (Nat × Int)))
    (i k : Nat), k < i → Kepler.LP.SparseI.get (TermB.colEntriesM j i ms) k = 0 := by
  intro ms
  induction ms with
  | nil => intro i k _; rfl
  | cons m ms ih =>
    intro i k hk
    simp only [TermB.colEntriesM]
    by_cases ha : TermB.denseCoeffM m j = 0
    · rw [if_pos ha]
      exact ih (i + 1) k (by omega)
    · rw [if_neg ha, get_cons_of_ne (i, TermB.denseCoeffM m j) k (by
        intro h
        simp at h
        omega)]
      exact ih (i + 1) k (by omega)

/-- The self entry of column `j` at row `i` is the row's accumulated
coefficient. -/
theorem get_colEntriesM_self (j : Nat) (m : List (Nat × Int))
    (ms : List (List (Nat × Int))) (i : Nat) :
    Kepler.LP.SparseI.get (TermB.colEntriesM j i (m :: ms)) i
      = TermB.denseCoeffM m j := by
  simp only [TermB.colEntriesM]
  by_cases ha : TermB.denseCoeffM m j = 0
  · rw [if_pos ha, get_colEntriesM_gt j ms (i + 1) i (by omega), ha.symm]
  · rw [if_neg ha, get_cons_eq i (TermB.denseCoeffM m j) i rfl,
      get_colEntriesM_gt j ms (i + 1) i (by omega), add_zero]

/-- **Synchronized shift**: dropping the head mapped row shifts the entry
index and the key together. -/
theorem get_colEntriesM_shiftIdx (j : Nat) :
    ∀ (ms : List (List (Nat × Int))) (i k : Nat),
      Kepler.LP.SparseI.get (TermB.colEntriesM j (i + 1) ms) (k + 1)
        = Kepler.LP.SparseI.get (TermB.colEntriesM j i ms) k := by
  intro ms
  induction ms with
  | nil => intro i k; rfl
  | cons m ms ih =>
    intro i k
    simp only [TermB.colEntriesM]
    by_cases ha : TermB.denseCoeffM m j = 0
    · rw [if_pos ha, if_pos ha, ih (i + 1) k]
    · rw [if_neg ha, if_neg ha]
      by_cases hik : i = k
      · rw [get_cons_eq (i + 1) (TermB.denseCoeffM m j) (k + 1) (by rw [hik]),
          get_cons_eq i (TermB.denseCoeffM m j) k hik,
          ih (i + 1) k]
      · rw [get_cons_of_ne (i + 1, TermB.denseCoeffM m j) (k + 1) (by
          intro hc
          simp at hc
          omega),
          get_cons_of_ne (i, TermB.denseCoeffM m j) k (by
          intro hc
          simp at hc
          omega),
          ih (i + 1) k]

/-- **The builder's sparse-column semantics**: column `j` of the built LP
reads, at row `k`, exactly the accumulated coefficient of the `k`-th
mapped row. -/
theorem get_colEntriesM (j : Nat) :
    ∀ (ms : List (List (Nat × Int))) (k : Nat),
      Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) k
        = TermB.denseCoeffM (ms.getD k []) j := by
  intro ms
  induction ms with
  | nil => intro k; rfl
  | cons m ms ih =>
    intro k
    cases k with
    | zero =>
      rw [get_colEntriesM_self j m ms 0]
      rfl
    | succ k =>
      rw [show Kepler.LP.SparseI.get (TermB.colEntriesM j 0 (m :: ms)) (k + 1)
          = Kepler.LP.SparseI.get (TermB.colEntriesM j 1 ms) (k + 1) by
        simp only [TermB.colEntriesM]
        split <;> rfl,
        get_colEntriesM_shiftIdx j ms 0 k, ih k]
      rfl


/-! ## §1 Row evaluation of the built LP -/

/-- The built LP's row evaluation reads each column's sparse entries —
i.e. the accumulated coefficient of the `i`-th mapped row. -/
theorem cmRowEvalR_cmOfMapped (objFn : Nat → Int) (ncols : Nat)
    (ms : List (List (Nat × Int))) (rhs : List Int) (i : Nat) (x : List ℝ) :
    cmRowEvalR (TermB.cmOfMapped objFn ncols ms rhs) i x
      = ∑ j ∈ Finset.range ncols,
          (((Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) i : Int) : ℝ)) * x.getD j 0 := by
  unfold cmRowEvalR
  have hlen : (TermB.cmOfMapped objFn ncols ms rhs).cs.length = ncols := by
    simp [TermB.cmOfMapped, List.length_map, List.length_range]
  rw [hlen]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < ncols := Finset.mem_range.mp hj
  show (((Kepler.LP.LPCM.col (TermB.cmOfMapped objFn ncols ms rhs) j).get i : Int) : ℝ)
      * x.getD j 0 = _
  have hcol : (Kepler.LP.LPCM.col (TermB.cmOfMapped objFn ncols ms rhs) j).get i
      = Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) i := by
    show Kepler.LP.SparseI.get
        (((List.range ncols).map
          (fun k => (objFn k, TermB.colEntriesM k 0 ms))).getD j default).2 i = _
    rw [getD_range_mapX ncols j _ default hj']
  rw [hcol]

/-- `denseFoldM` as a conditional Finset sum with an explicit default. -/
theorem denseFoldM_eq_sum_d (j : Nat) : ∀ (m : List (Nat × Int)) (acc : Int)
    (d : Nat × Int), (TermB.denseFoldM j m acc : ℝ) = (acc : ℝ) +
      ∑ k ∈ Finset.range m.length,
        (if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) := by
  intro m
  induction m with
  | nil => intro acc d; simp [TermB.denseFoldM]
  | cons t ts ih =>
    intro acc d
    rw [TermB.denseFoldM, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hstep : (((if t.1 == j then acc + t.2 else acc : Int)) : ℝ)
        = (acc : ℝ) + (if t.1 = j then ((t.2 : ℝ)) else 0) := by
      by_cases hc : t.1 = j
      · rw [if_pos (by simp [hc]), if_pos hc]; push_cast; ring
      · rw [if_neg (by simp [hc]), if_neg hc]; ring
    rw [hstep] <;> ring

/-- Accumulated coefficient in Finset-sum form with an explicit default. -/
theorem denseCoeffM_eq_sum_d (m : List (Nat × Int)) (j : Nat) (d : Nat × Int) :
    (TermB.denseCoeffM m j : ℝ) =
      ∑ k ∈ Finset.range m.length,
        (if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) := by
  simpa [TermB.denseCoeffM] using denseFoldM_eq_sum_d j m 0 d

/-- Scatter identity for mapped rows over `ℝ` with an explicit `getD`
default (so it can be matched with the row's own convention). -/
theorem sum_denseCoeffM_d (ncols : Nat) (m : List (Nat × Int)) (x : List ℝ)
    (d : Nat × Int)
    (hj : ∀ k < m.length, (m.getD k d).1 < ncols) :
    (∑ j ∈ Finset.range ncols, ((TermB.denseCoeffM m j : ℝ)) * x.getD j 0)
      = ∑ k ∈ Finset.range m.length,
          (((m.getD k d).2 : ℝ)) * x.getD (m.getD k d).1 0 := by
  calc ∑ j ∈ Finset.range ncols, ((TermB.denseCoeffM m j : ℝ)) * x.getD j 0
      = ∑ j ∈ Finset.range ncols,
          (∑ k ∈ Finset.range m.length,
            (if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0)) *
            x.getD j 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [denseCoeffM_eq_sum_d]
    _ = ∑ j ∈ Finset.range ncols, ∑ k ∈ Finset.range m.length,
          ((if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) *
            x.getD j 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ k ∈ Finset.range m.length, ∑ j ∈ Finset.range ncols,
          ((if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) *
            x.getD j 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range m.length,
          (((m.getD k d).2 : ℝ)) * x.getD (m.getD k d).1 0 := by
        refine Finset.sum_congr rfl fun k hkmem => ?_
        have hkl : (m.getD k d).1 < ncols := hj k (Finset.mem_range.mp hkmem)
        have hstep : ∀ j ∈ Finset.range ncols,
            ((if (m.getD k d).1 = j then (((m.getD k d).2 : ℝ)) else 0) *
              x.getD j 0)
            = if (m.getD k d).1 = j then
                (((m.getD k d).2 : ℝ)) * x.getD j 0 else 0 := by
          intro j _
          by_cases h : (m.getD k d).1 = j <;> simp [h]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq (Finset.range ncols)
          (m.getD k d).1 (fun j => (((m.getD k d).2 : ℝ)) * x.getD j 0),
          if_pos (Finset.mem_range.mpr hkl)]

/-- The built LP's row `i` at `x` is the sparse sum over the `i`-th mapped
row (explicit `getD` default). -/
theorem cmRowEvalR_eq_scatter (objFn : Nat → Int) (ncols : Nat)
    (ms : List (List (Nat × Int))) (rhs : List Int) (i : Nat) (x : List ℝ)
    (d : Nat × Int)
    (hj : ∀ k < (ms.getD i []).length, ((ms.getD i []).getD k d).1 < ncols) :
    cmRowEvalR (TermB.cmOfMapped objFn ncols ms rhs) i x
      = ∑ k ∈ Finset.range (ms.getD i []).length,
          (((ms.getD i []).getD k d).2 : ℝ) * x.getD ((ms.getD i []).getD k d).1 0 := by
  rw [cmRowEvalR_cmOfMapped]
  have hcc : (∑ j ∈ Finset.range ncols,
        (((Kepler.LP.SparseI.get (TermB.colEntriesM j 0 ms) i : Int) : ℝ)) * x.getD j 0)
      = ∑ j ∈ Finset.range ncols,
          ((TermB.denseCoeffM (ms.getD i []) j : ℝ)) * x.getD j 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [get_colEntriesM]
  rw [hcc]
  exact sum_denseCoeffM_d ncols (ms.getD i []) x d hj

/-! ## §2 The LP point of a terminal point -/

/-- The real LP point of a terminal point `P` (value at each column). -/
def pointOf (T : TermB) (P : LpVarX → ℝ) : List ℝ :=
  (List.range T.cols.length).map (fun j => P (T.cols.getD j LpVarX.dummy))

theorem pointOf_getD (T : TermB) (P : LpVarX → ℝ) (j : Nat) (hj : j < T.cols.length) :
    (pointOf T P).getD j 0 = P (T.cols.getD j LpVarX.dummy) :=
  Kepler.LP.mapRange_getD _ _ 0 j hj

theorem pointOf_getD_colOf (T : TermB) (P : LpVarX → ℝ) (v : LpVarX)
    (hv : v ∈ T.cols) : (pointOf T P).getD (T.colOf v) 0 = P v := by
  show (pointOf T P).getD (T.cols.idxOf v) 0 = P v
  rw [pointOf_getD T P _ (List.idxOf_lt_length_iff.mpr hv)]
  rw [getD_idxOf_self T.cols v LpVarX.dummy hv]

/-- `rowSatXR` in sparse Finset form (mirror of `rowSat_iff_sparseX`). -/
theorem rowSatXR_sparse (P : LpVarX → ℝ) (r : RowX) :
    rowSatXR P r ↔ (∑ k ∈ Finset.range r.terms.length,
        (((r.terms.getD k rowDefX).2 : ℝ)) * P ((r.terms.getD k rowDefX).1))
      ≤ ((r.rhs : ℝ)) := by
  unfold rowSatXR
  rw [lsumR_eq_sum_range, List.length_map]
  refine iff_of_eq' (congrArg (fun s => s ≤ ((r.rhs : ℝ))) ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (0 : ℝ) = (fun t => ((t.2 : ℝ)) * P t.1) rowDefX from by
    simp [rowDefX, LpVarX.dummy, LpVar.dummy]]
  rw [getD_mapX r.terms (fun t => ((t.2 : ℝ)) * P t.1) j rowDefX]

/-! ## §3 The objective bridge -/

/-- The objective sum over the `ln`-indicator of `cols` at a point read
through `cols` is the real sum over the `ln` columns of `cols`. -/
theorem objSum_eq_lsumR (cols : List LpVarX) (P : LpVarX → ℝ) :
    ∑ j ∈ Finset.range cols.length,
        (((TermB.lnObj cols j : Int) : ℝ)) * P (cols.getD j LpVarX.dummy)
      = lsumR ((cols.filter TermB.isLnVar).map P) := by
  induction cols with
  | nil => simp [TermB.lnObj, TermB.isLnVar, lsumR]
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    have hpre : ∀ j ∈ Finset.range cs.length,
        (((TermB.lnObj (c :: cs) (j + 1) : Int) : ℝ)) * P ((c :: cs).getD (j + 1) LpVarX.dummy)
        = (((TermB.lnObj cs j : Int) : ℝ)) * P (cs.getD j LpVarX.dummy) := fun j _ => rfl
    rw [Finset.sum_congr rfl hpre, ih]
    by_cases hc : TermB.isLnVar c = true
    · rw [List.filter_cons, if_pos hc]
      have h0 : TermB.lnObj (c :: cs) 0 = (1 : Int) := by
        show (if TermB.isLnVar c then (1 : Int) else 0) = 1
        rw [if_pos hc]
      rw [h0, Int.cast_one]
      simp only [lsumR, List.map_cons, one_mul, List.getD_cons_zero]
      ring
    · rw [List.filter_cons, if_neg hc]
      have h0 : TermB.lnObj (c :: cs) 0 = (0 : Int) := by
        show (if TermB.isLnVar c then (1 : Int) else 0) = 0
        rw [if_neg hc]
      rw [h0, Int.cast_zero]
      simp only [lsumR, List.map_cons, zero_mul, List.getD_cons_zero]
      ring

/-- The built LP's objective at the terminal point is the `ln` sum of the
terminal's columns. -/
theorem cmObjR_cmOfMapped_ln (T : TermB) (P : LpVarX → ℝ)
    (lit : FamX → GraphData → Nat → RowX) :
    cmObjR (T.coreOfLitW lit) (pointOf T P)
      = lsumR ((T.cols.filter TermB.isLnVar).map P) := by
  have hlen : (T.coreOfLitW lit).cs.length = T.cols.length := by
    simp [TermB.coreOfLitW, TermB.cmOfMapped, List.length_map, List.length_range]
  have hsum : ∀ j ∈ Finset.range T.cols.length,
      (((Kepler.LP.objCoeff (T.coreOfLitW lit) j : Int) : ℝ)) * (pointOf T P).getD j 0
      = (((TermB.lnObj T.cols j : Int) : ℝ)) * P (T.cols.getD j LpVarX.dummy) := by
    intro j hj
    have hj' : j < T.cols.length := Finset.mem_range.mp hj
    have hobjc : Kepler.LP.objCoeff (T.coreOfLitW lit) j = TermB.lnObj T.cols j := by
      show ((T.coreOfLitW lit).cs.getD j default).1 = _
      rw [show (T.coreOfLitW lit).cs
          = (List.range T.cols.length).map
              (fun k => (T.lnObjCols k, TermB.colEntriesM k 0 (T.mapRows lit)))
          from rfl,
        getD_range_mapX T.cols.length j _ default hj']
      rfl
    rw [hobjc, pointOf_getD T P j hj']
  unfold cmObjR
  rw [hlen, Finset.sum_congr rfl hsum, objSum_eq_lsumR]

/-! ## §4 The literal LP is the definitional LP -/

/-- `coreOfLit` equals `coreOfData` at every archived precision (the
dispatch lands on the landed `litRowP{p}_spec` theorems). -/
theorem coreOfLit_eq_coreOfData (T : TermB) (hp : 3 ≤ T.p ∧ T.p ≤ 7) :
    T.coreOfLit = T.coreOfData := by
  have hfun : ∀ (f : FamX) (g : GraphData) (i : Nat),
      TermB.litRowB T.p f g i = rowOfDatX g T.p f i :=
    fun f g i => TermB.litRowB_spec T.p f g i hp.1 hp.2
  have hrowseq : T.mapRows (TermB.litRowB T.p)
      = T.mapRows (fun f g i => rowOfDatX g T.p f i) := by
    show (T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms)).map (T.mapRow)
        = (T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).terms)).map (T.mapRow)
    have hin : T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms)
        = T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).terms) :=
      List.map_congr_left (fun e _ => by rw [hfun])
    rw [hin]
  have hrhseq : T.rhsOf (TermB.litRowB T.p)
      = T.rhsOf (fun f g i => rowOfDatX g T.p f i) := by
    show T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs)
        = T.insts.map (fun e => (rowOfDatX T.g T.p e.1 e.2).rhs)
    exact List.map_congr_left (fun e _ => by rw [hfun])
  show TermB.cmOfMapped T.lnObjCols T.cols.length (T.mapRows (TermB.litRowB T.p))
      (T.rhsOf (TermB.litRowB T.p))
    = TermB.cmOfMapped T.lnObjCols T.cols.length
        (T.mapRows (fun f g i => rowOfDatX g T.p f i))
        (T.rhsOf (fun f g i => rowOfDatX g T.p f i))
  rw [hrowseq, hrhseq]

/-! ## §5 `TermBound` and terminal soundness -/

/-- The bound-route certificate attached to a terminal: the landed pin's
payload plus the per-record payload binding. -/
structure TermBound (T : TermB) where
  /-- the decoded LP (`pin.lp`) -/
  lp : Kepler.LP.LPCM
  /-- dual tree depth -/
  d : Nat
  /-- integer dual vector -/
  Y : List Int
  /-- integer denominator -/
  D : Nat
  /-- bound numerator -/
  G : Int
  /-- the landed kernel dual check (`pin.dual_check`) -/
  check : checkDualCMTF lp d (ITree.ofList Y d) Y D G = true
  /-- the landed terminal bound (`pin.gamma_lt`) -/
  bound : (G : Int) < 12 * (D : Int)
  /-- the per-record payload binding (kernel decide in the data module) -/
  payload : lp = T.coreOfLit

/-- Package a landed pin with the record data and the payload binding. -/
def TermB.ofPin (id : String) (T : TermB) (pin : Kepler.Text.LP.LpTerminalPin id)
    (hpay : pin.lp = T.coreOfLit) : TermBound T :=
  { lp := pin.lp, d := pin.d, Y := pin.Y, D := pin.D, G := pin.G,
    check := pin.check, bound := pin.bound, payload := hpay }

/-- **Terminal soundness (bound route).**  If the landed certificate passes
the kernel dual check with `G < 12·D`, the payload binding pins `lp` to
the record's literal rows, and a real point is nonnegative, satisfies
every archived instance (`semOfXR`), has all its row variables inside
`cols`, and reaches the main row `12 ≤ Σ ln` — then no such point exists. -/
theorem TermBound.sound (T : TermB) (tb : TermBound T)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7)
    (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (hpre : ∀ e ∈ T.insts, semOfXR T.g P e.1 e.2)
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar = T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : 12 ≤ lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))) :
    False := by
  -- column count and point length
  have hcsl : tb.lp.cs.length = T.cols.length := by
    rw [tb.payload]
    simp [TermB.coreOfLit, TermB.coreOfLitW, TermB.cmOfMapped,
      List.length_map, List.length_range]
  have hxlen : (pointOf T P).length = tb.lp.cs.length := by
    simp [pointOf, List.length_map, List.length_range, hcsl]
  -- the rhs value per row is the instance rhs
  have hbval : ∀ i < tb.lp.b.length,
      (tb.lp.b.getD i 0 : ℝ)
        = ((TermB.litRowB T.p (T.insts.getD i (FamX.main, 0)).1
            T.g (T.insts.getD i (FamX.main, 0)).2).rhs : ℝ) := by
    intro i hi
    have hb' : tb.lp.b = T.rhsOf (TermB.litRowB T.p) := by
      rw [tb.payload]; rfl
    have hilen : i < T.insts.length := by
      have hb : tb.lp.b.length = T.insts.length := by
        rw [tb.payload]
        simp [TermB.coreOfLit, TermB.coreOfLitW, TermB.cmOfMapped, TermB.rhsOf]
      rw [← hb]; exact hi
    rw [hb']
    show ((T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs)).getD i 0 : ℝ)
        = ((TermB.litRowB T.p (T.insts.getD i (FamX.main, 0)).1
            T.g (T.insts.getD i (FamX.main, 0)).2).rhs : ℝ)
    rw [getD_map_of_ltX _ _ (0 : Int) (FamX.main, 0) hilen]
  -- feasibility at every row
  have hfeas : ∀ i < tb.lp.b.length,
      cmRowEvalR tb.lp i (pointOf T P) ≤ (tb.lp.b.getD i 0 : ℝ) := by
    intro i hi
    have hilen : i < T.insts.length := by
      have hb : tb.lp.b.length = T.insts.length := by
        rw [tb.payload]
        simp [TermB.coreOfLit, TermB.coreOfLitW, TermB.cmOfMapped, TermB.rhsOf]
      rw [← hb]; exact hi
    have hm : T.insts.getD i (FamX.main, 0) ∈ T.insts := getD_memX hilen
    set e : FamX × Nat := T.insts.getD i (FamX.main, 0) with he
    have hrwsat : rowSatXR P (rowOfDatX T.g T.p e.1 e.2) :=
      rowValidOfDatXR T.g T.p _ _ P hpos (hpre _ hm)
    rw [rowSatXR_sparse] at hrwsat
    have hfun' : TermB.litRowB T.p e.1 T.g e.2 = rowOfDatX T.g T.p e.1 e.2 :=
      TermB.litRowB_spec T.p e.1 T.g e.2 hp.1 hp.2
    have hmapped : (T.mapRows (TermB.litRowB T.p)).getD i []
        = T.mapRow ((TermB.litRowB T.p e.1 T.g e.2).terms) := by
      show ((T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms))
          |>.map (T.mapRow)).getD i [] = _
      rw [getD_map_of_ltX (T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms))
        (T.mapRow) ([] : List (Nat × Int)) [] (by simpa using hilen)]
      rw [getD_map_of_ltX T.insts (fun e => (TermB.litRowB T.p e.1 T.g e.2).terms)
        ([] : List (LpVarX × Int)) (FamX.main, 0) hilen]
    -- unfold the payload into the built LP and apply the scatter identity
    rw [tb.payload]
    unfold TermB.coreOfLit TermB.coreOfLitW
    rw [cmRowEvalR_eq_scatter T.lnObjCols T.cols.length
      (T.mapRows (TermB.litRowB T.p)) (T.rhsOf (TermB.litRowB T.p)) i (pointOf T P)
      (T.colOf rowDefX.1, rowDefX.2)]
    · -- match the scatter sum with the sparse row satisfaction
      rw [hmapped, hfun']
      have hmlen : (T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).length
          = (rowOfDatX T.g T.p e.1 e.2).terms.length := by
        simp [TermB.mapRow]
      have key : ∀ k ∈ Finset.range (T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).length,
          (((T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).getD k
              (T.colOf rowDefX.1, rowDefX.2)).2 : ℝ)
            * (pointOf T P).getD ((T.mapRow (rowOfDatX T.g T.p e.1 e.2).terms).getD k
                (T.colOf rowDefX.1, rowDefX.2)).1 0
          = (((rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX).2 : ℝ)
            * P ((rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX).1 := by
        intro k hkmem
        show (((rowOfDatX T.g T.p e.1 e.2).terms.map
            (fun t => (T.colOf t.1, t.2))).getD k (T.colOf rowDefX.1, rowDefX.2)).2
          * (pointOf T P).getD (((rowOfDatX T.g T.p e.1 e.2).terms.map
            (fun t => (T.colOf t.1, t.2))).getD k (T.colOf rowDefX.1, rowDefX.2)).1 0 = _
        rw [getD_mapX (rowOfDatX T.g T.p e.1 e.2).terms
          (fun t => (T.colOf t.1, t.2)) k rowDefX]
        have hvk : (rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX
            ∈ (rowOfDatX T.g T.p e.1 e.2).terms :=
          getD_memX (by rw [hmlen] at hkmem; exact Finset.mem_range.mp hkmem)
        rw [pointOf_getD_colOf T P _ (hcols e hm _ hvk)]
      rw [Finset.sum_congr rfl key, hmlen]
      rw [show (((have rows := T.mapRows (TermB.litRowB T.p);
            have rhs := T.rhsOf (TermB.litRowB T.p);
            TermB.cmOfMapped T.lnObjCols T.cols.length rows rhs).b.getD i 0 : Int) : ℝ)
          = ((rowOfDatX T.g T.p e.1 e.2).rhs : ℝ) from by
        show ((T.rhsOf (TermB.litRowB T.p)).getD i 0 : ℝ) = _
        rw [show T.rhsOf (TermB.litRowB T.p)
            = T.insts.map (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs) from rfl]
        rw [getD_map_of_ltX T.insts (fun e => (TermB.litRowB T.p e.1 T.g e.2).rhs)
          (0 : Int) (FamX.main, 0) hilen]
        rw [hfun']]
      exact hrwsat
    · -- side goal: mapped keys stay inside `cols`
      intro k hk
      have hk' : k < (TermB.litRowB T.p e.1 T.g e.2).terms.length := by
        rw [hmapped] at hk
        simpa [TermB.mapRow] using hk
      rw [hmapped, hfun']
      show (((rowOfDatX T.g T.p e.1 e.2).terms.map
          (fun t => (T.colOf t.1, t.2))).getD k (T.colOf rowDefX.1, rowDefX.2)).1
        < T.cols.length
      rw [getD_mapX (rowOfDatX T.g T.p e.1 e.2).terms
        (fun t => (T.colOf t.1, t.2)) k rowDefX]
      have hvk : (rowOfDatX T.g T.p e.1 e.2).terms.getD k rowDefX
          ∈ (rowOfDatX T.g T.p e.1 e.2).terms :=
        getD_memX (by rw [hfun'] at hk'; exact hk')
      exact List.idxOf_lt_length_iff.mpr (hcols e hm _ hvk)
  -- weak duality over ℝ
  have hdual := checkDualCMTF_soundR tb.lp tb.d tb.Y tb.D tb.G tb.check
    (pointOf T P) hxlen
    (fun j hj => by
      rw [pointOf_getD T P j (by rw [← hcsl]; exact hj)]
      exact hpos _)
    (fun i hi => hfeas i hi)
  -- the objective is the ln sum
  have hobj : cmObjR tb.lp (pointOf T P)
      = lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x)))) := by
    rw [tb.payload]
    unfold TermB.coreOfLit
    rw [cmObjR_cmOfMapped_ln T P (TermB.litRowB T.p), hln, List.map_map]
    rfl
  rw [hobj] at hdual
  -- the bound closes the contradiction
  have hDpos : (0 : ℝ) < (tb.D : ℝ) := by
    have h1 : 0 < tb.D := by
      have h2 := tb.check
      simp only [checkDualCMTF, checkDualCMTBaseFlat, Bool.and_eq_true,
        decide_eq_true_eq] at h2
      exact (h2.1.1.1.1.1).1
    exact_mod_cast h1
  have hGD : ((tb.G : ℝ)) / ((tb.D : ℝ)) < 12 := by
    rw [div_lt_iff₀ hDpos]
    have h : ((tb.G : Int) : ℝ) < ((12 * (tb.D : Int) : Int) : ℝ) := by
      exact_mod_cast tb.bound
    push_cast at h
    linarith
  -- 12 ≤ lnSum ≤ G/D < 12 is contradictory
  linarith

/-! ## Packed Byte-Equality Lift (`LpPackedEq`) -/

/-! ## §1 The generic decode of a pin-shaped packed triple -/

/-- Column-major LP decoded from a `(packedC, packedB)` pair (the M-05
pin layout: two 16-bit header words stripped, then `PinKit`'s direct
decoders; mirrors every `Kepler.LP.M05.T<id>t<k>` module's `lp` body). -/
def pinLpOf (Wc Wr lnStart lnLen ncols nrows : Nat) (C B : Nat) :
    Kepler.LP.LPCM :=
  { cs := (Kepler.LP.M05.decCsObj Wc lnStart lnLen 0 (C / 65536 / 65536) ncols).1,
    b := (LpPackedCheck.decRhss Wr (B / 65536) nrows).1 }

/-- The decoded integer dual vector from a packed multiplier payload. -/
def pinYOf (Wm nrows : Nat) (M : Nat) : List Int :=
  (Kepler.LP.M05.decMultsI Wm (M / 65536) nrows).1

/-- Decode face, congruence form: equal packed bytes decode to equal
LPs (per-record cost ≈0 — pure congruence, no decoder re-run). -/
theorem pinLpOf_congr {Wc Wr ls ll nC nR C B C' B' : Nat}
    (hC : C = C') (hB : B = B') :
    pinLpOf Wc Wr ls ll nC nR C B = pinLpOf Wc Wr ls ll nC nR C' B' := by
  rw [hC, hB]

/-- Decode face, dual-vector form. -/
theorem pinYOf_congr {Wm nR M M' : Nat} (hM : M = M') :
    pinYOf Wm nR M = pinYOf Wm nR M' := by
  rw [hM]

/-! ## §2 The payload slot on the packed route -/

/-- **Packed-route payload decomposition** (WO-2 wiring).  The Phase A
payload slot `pin.lp = T.coreOfLit` is produced from

* `hdec` — the per-record decode face (`rfl` in the pin module),
* `hC`/`hB` — the per-record packed face (the landed batch `packedEq`
  decide),
* `hasm` — the assembly face (generator SELFCHECK per the 2026-12-07
  trust basis; explicit hypothesis, never silent),
* `hp` — the archived precision, firing the landed `litRowP{p}_spec`
  chain (`coreOfLit_eq_coreOfData`). -/
theorem payload_of_packedEq {T : TermB} {id : String}
    (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) :
    pin.lp = T.coreOfLit := by
  rw [hdec, hC, hB, hasm]
  exact (coreOfLit_eq_coreOfData T hp).symm

/-- Package a landed pin + the packed chain into the Phase A `TermBound`
(`TermB.ofPin` at the packed route), so `TermBound.sound` consumes it
unchanged.  `PC`/`PB` are the pin module's `packedC`/`packedB` defs (the
`LpTerminalPin` structure carries only the decoded payload; the packed
bytes live in the record namespace), `hasm` is the generator-carried
assembly slot (see §0 face 3). -/
def TermB.ofPinPacked (id : String) (T : TermB)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData) :
    TermBound T :=
  { lp := pin.lp, d := pin.d, Y := pin.Y, D := pin.D, G := pin.G,
    check := pin.check, bound := pin.bound,
    payload := payload_of_packedEq pin hdec hC hB hasm hp }

/-- **Terminal soundness, packed-route packaging**: `TermBound.sound`
applied to `TermB.ofPinPacked`, stated directly on the chain facts so a
WO-3 consumer needs nothing else. -/
theorem TermBound.sound_packed {T : TermB} {id : String}
    (hp : 3 ≤ T.p ∧ T.p ≤ 7) (pin : Kepler.Text.LP.LpTerminalPin id)
    {Wc Wr ls ll nC nR C B PC PB : Nat}
    (hdec : pin.lp = pinLpOf Wc Wr ls ll nC nR PC PB)
    (hC : PC = C) (hB : PB = B)
    (hasm : pinLpOf Wc Wr ls ll nC nR C B = T.coreOfData)
    (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (hpre : ∀ e ∈ T.insts, semOfXR T.g P e.1 e.2)
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar = T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : 12 ≤ lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))) :
    False :=
  TermBound.sound T (TermB.ofPinPacked id T hp pin hdec hC hB hasm) hp
    P hpos hpre hcols hln hmain

end Kepler.Text.LP.G5
