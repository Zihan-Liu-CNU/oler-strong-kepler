/-
  LpSemKit — `.dat`-convention semantic bridge kernel (lane `lp-semantic-bridge-w1`,
  2026-12-02).

  The HOL/`.dat` row emitter (`gen_farkas.instantiate` + `core_of`) rounds a model
  row `Σ aᵢ·xᵢ ≤ b` to

      coefficients  ⌊aᵢ·10^p⌋ · 10^(p·mul)
      rhs           ⌈b · 10^(p·(mul+1))⌉

  i.e. the rhs is rounded at `2p` (constraint rows, `mul = 1`) / `p` (bound and
  target rows, `mul = 0`) *before* the row is scaled, whereas the landed bridge
  `emitRow` uses `⌈b·10^p⌉·10^(p·mul)`.  Both are valid weakenings of the model
  row; the `.dat` one is the tighter (still sound) convention that the archived
  certificates were produced and checked against.  This module adds that
  convention as a **purely additive** layer:

  * `emitRowDat`         — the `.dat`-convention emitted row;
  * `emitRowDat_valid`   — one arithmetic lemma for all 79 families
                           (model row + variable nonnegativity ⇒ emitted row);
  * `rowOfDat` / `computeRowDat_sound` / `rowValidOfDat`
                         — per-family instance bridge, mirroring the landed
                           `rowOf` / `computeRow_sound` / `rowValidOf`;
  * `mainRowDatLit`      — the literal `lnsum` main row (`-Σln ≤ -12` at `10^(3p)`)
                           and its validity from the contravening hypothesis.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; definitions and proofs
  only.  The landed definitions (`emitRow`, `modelOf`, `semOf`, `mulOf`, `mainRow`)
  are untouched — this is a second rounding convention, not a statement change.
-/
module

public import Kepler.LP.LPRecipeG5Bridge

@[expose] public section

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 `.dat`-convention emitted row and its validity -/

/-- The emitted row in the `.dat`/HOL convention: coefficient `⌊aᵢ·10^p⌋`,
whole row times `10^(p·mul)`; rhs `⌈b·10^(p·(mul+1))⌉` (the rhs is rounded at
`p·(mul+1)` *before* the `10^(p·mul)` scaling).  `mul = 0` for bound/target
rows (then this is exactly `emitRow`), `mul = 1` for constraint rows, where it
is the tighter `.dat` rounding. -/
def emitRowDat (mul p : Nat) (m : ModelRow) : Row :=
  { terms := m.lc.map (fun t => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))),
    rhs := Int.ceil (m.rhs * q10 p * q10 (p * mul)) }

/-- `.dat`-convention outward-rounding bridge: a model row `Σ aᵢ·Pᵢ ≤ b` at a
nonnegative point `P` implies its `.dat` emitted row at every precision `p` and
scale class `mul`.  Same proof skeleton as `emitRow_valid`, with the rhs
rounded once at `p·(mul+1)` instead of twice. -/
theorem emitRowDat_valid (P : LpVar → ℚ) (m : ModelRow) (mul p : Nat)
    (hP : ∀ v ∈ m.lc.map (fun t => t.1), 0 ≤ P v) (h : mSat P m) :
    rowSat P (emitRowDat mul p m) := by
  set s : ℚ := q10 p with hs
  set s' : ℚ := q10 (p * mul) with hs'
  have hs0 : (0 : ℚ) ≤ s := by rw [hs]; unfold q10; positivity
  have hs'0 : (0 : ℚ) ≤ s' := by rw [hs']; unfold q10; positivity
  have hb : lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ m.rhs := h
  -- coefficient-wise: floor(a·s)·s'·P ≤ (a·s)·s'·P  (P ≥ 0)
  have key : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc) := by
    refine lsum_map_le_map m.lc _ _ ?_
    intro t ht
    have hPv : 0 ≤ P t.1 := hP t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hfloor : ((Int.floor (t.2 * s) : Int) : ℚ) ≤ t.2 * s := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfloor (mul_nonneg hs'0 hPv)
    calc ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1
        = (((Int.floor (t.2 * s) : Int) : ℚ) * (s' * P t.1)) := by ring
      _ ≤ (t.2 * s) * (s' * P t.1) := this
      _ = t.2 * s * s' * P t.1 := by ring
  -- factor the scales out of the semantic sum
  have hsum : lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc)
      = s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) := by
    induction m.lc with
    | nil => simp [lsum]
    | cons u t ih =>
      simp only [List.map_cons, lsum]
      rw [ih]; ring
  -- rhs: b·s·s' ≤ ⌈b·s·s'⌉
  have hceil : m.rhs * s * s' ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := Int.le_ceil _
  have hbound : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := by
    have h1 : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ s * s' * m.rhs := by
      have := mul_le_mul_of_nonneg_left hb (mul_nonneg hs0 hs'0)
      linarith [this]
    have h2 : s * s' * m.rhs = m.rhs * s * s' := by ring
    linarith [hceil, h1, h2]
  have hgoal : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := by
    rw [hsum] at key
    exact key.trans hbound
  -- restate into the emitted row
  rw [rowSat, emitRowDat]
  rw [List.map_map]
  have hpt : ∀ t ∈ m.lc,
      ((fun t : LpVar × Int => (t.2 : ℚ) * P t.1) ∘
        fun t : LpVar × ℚ => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) t
        = ((Int.floor (t.2 * q10 p) : Int) : ℚ) * ((10 : ℚ) ^ (p * mul)) * P t.1 := by
    intro t ht
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [List.map_congr_left hpt]
  rw [← hs, ← hs']
  exact hgoal

/-! ## §2 Per-family instance bridge (`.dat` convention) -/

/-- The `.dat`-convention emitted row of a family instance at precision `p`. -/
def rowOfDat (g : GraphData) (p : Nat) (f : Fam) (i : Nat) : Row :=
  emitRowDat (mulOf f) p (modelOf g f i)

/-- The `.dat` instance bridge is a definitional unfolding (same as
`computeRow_sound` for the landed convention). -/
theorem computeRowDat_sound (g : GraphData) (p : Nat) (f : Fam) (i : Nat) :
    rowOfDat g p f i = emitRowDat (mulOf f) p (modelOf g f i) := rfl

/-- **Instance validity, `.dat` convention.**  At any nonnegative rational point
satisfying the family's true linear expression instance, the `.dat` emitted
integer row is satisfied.  One proof for all 79 families (the family dispatch
reduces to linear arithmetic over ℚ via `emitRowDat_valid`). -/
theorem rowValidOfDat (g : GraphData) (p : Nat) (f : Fam) (i : Nat)
    (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v) (h : semOf g P f i) :
    rowSat P (rowOfDat g p f i) := by
  rw [computeRowDat_sound]
  refine emitRowDat_valid P (modelOf g f i) (mulOf f) p (fun v _ => hP v) ?_
  cases f <;>
    simp only [modelOf, mSat, semOf, lsum, ls_map_comp, lsum_mapMk_mul,
      lsum_map_neg, List.map_cons, List.map_nil, List.map_append,
      List.cons_append, List.nil_append, List.append_nil, one_mul, mul_one,
      neg_one_mul, neg_mul, neg_neg, zero_add, add_zero, mul_neg, mul_zero,
      neg_zero, sub_zero] at h ⊢ <;>
    try linarith

/-- The emitted row of the `.dat` convention equals the landed `emitRow` at
scale class `0` (bound/target rows: the two rounding conventions coincide). -/
theorem emitRowDat_zero (p : Nat) (m : ModelRow) : emitRowDat 0 p m = emitRow 0 p m := by
  unfold emitRowDat emitRow
  simp only [Nat.mul_zero, q10, pow_zero, Rat.mul_one, Int.mul_one]

/-- `rowOfDat` = `rowOf` for every scale-class-`0` family. -/
theorem rowOfDat_eq_rowOf_of_mul0 (g : GraphData) (p : Nat) (f : Fam) (i : Nat)
    (h : mulOf f = 0) : rowOfDat g p f i = rowOf g p f i := by
  unfold rowOfDat rowOf
  rw [h, emitRowDat_zero]

/-- List-level row validity for a `.dat`-convention family instance list. -/
theorem rowsSat_map_rowOfDat (g : GraphData) (p : Nat) (f : Fam) (idxs : List Nat)
    (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v) (h : ∀ i ∈ idxs, semOf g P f i) :
    RowsSat P (idxs.map (fun i => rowOfDat g p f i)) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact rowValidOfDat g p f i P hP (h i hi)

/-! ## §3 Literal `lnsum` main row (`.dat` / `row3Main` shape, any graph) -/

/-- The literal main row: `-Σ ln ≤ -12` at `10^(3p)` (p = 3 literals). -/
def mainRowDatLit (g : GraphData) : Row :=
  { terms := (g.elements).map (fun x => (LpVar.ln x, -1000000000)),
    rhs := -12000000000 }

/-- The literal main row is the landed model main row at `p = 3`. -/
theorem mainRowDatLit_eq (g : GraphData) : mainRowDatLit g = mainRow g 3 := by
  unfold mainRowDatLit mainRow emitRow q10
  simp only [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro x _
    norm_num
  · norm_num

/-- Main-row validity from the contravening condition `12 ≤ Σ ln`. -/
theorem mainRowDatLit_valid (g : GraphData) (P : LpVar → ℚ) (hP : ∀ v, 0 ≤ P v)
    (h : 12 ≤ ls P ((g.elements).map LpVar.ln)) : rowSat P (mainRowDatLit g) := by
  rw [mainRowDatLit_eq]
  exact mainRow_valid g 3 P hP h

/-! ## Extended Variable Space (`LpSemKitX`) -/

/-! ## §1 The extended variable space -/

/-- LP variables of a `.dat` terminal: the 15 landed quantities plus the six
`.dat`-only ones (all indexed by dart pairs, as in the archived column keys). -/
inductive LpVarX where
  | inl (v : LpVar)
  | azim2 (d : Nat × Nat)
  | azim3 (d : Nat × Nat)
  | rhazim2 (d : Nat × Nat)
  | rhazim3 (d : Nat × Nat)
  | y8 (d : Nat × Nat)
  | y9 (d : Nat × Nat)
  deriving DecidableEq, Repr

namespace LpVarX

/-- Dummy variable for `List.getD` defaults. -/
def dummy : LpVarX := .inl LpVar.dummy

end LpVarX

/-- A model row over the extended quantities (`Σ aᵢ·xᵢ ≤ b`, rational). -/
structure ModelRowX where
  /-- rational coefficients -/
  lc : List (LpVarX × ℚ)
  /-- rational right-hand side -/
  rhs : ℚ
  deriving DecidableEq, Repr

/-- An emitted integer row over the extended quantities. -/
structure RowX where
  /-- sparse integer coefficients -/
  terms : List (LpVarX × Int)
  /-- integer right-hand side -/
  rhs : Int
  deriving DecidableEq, Repr

/-- Variable-sum over a list of extended variables. -/
def lsX (P : LpVarX → ℚ) (vs : List LpVarX) : ℚ := lsum (vs.map P)

/-- Model-row satisfaction over the extended quantities. -/
def mSatX (P : LpVarX → ℚ) (m : ModelRowX) : Prop :=
  lsum (m.lc.map (fun t => t.2 * P t.1)) ≤ m.rhs

/-- Row satisfaction over the extended quantities. -/
def rowSatX (P : LpVarX → ℚ) (r : RowX) : Prop :=
  lsum (r.terms.map (fun t => (t.2 : ℚ) * P t.1)) ≤ (r.rhs : ℚ)

/-- `RowsSat` for extended rows. -/
def RowsSatX (P : LpVarX → ℚ) (rows : List RowX) : Prop := ∀ r ∈ rows, rowSatX P r

/-! ## §2 `.dat`-convention emission over `LpVarX` -/

/-- The emitted row in the `.dat`/HOL convention: coefficient `⌊aᵢ·10^p⌋`,
whole row times `10^(p·mul)`; rhs `⌈b·10^(p·(mul+1))⌉`. -/
def emitRowDatX (mul p : Nat) (m : ModelRowX) : RowX :=
  { terms := m.lc.map (fun t => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))),
    rhs := Int.ceil (m.rhs * q10 p * q10 (p * mul)) }

/-- **Outward-rounding bridge (extended space).**  A model row `Σ aᵢ·Pᵢ ≤ b`
at a nonnegative point implies its `.dat` emitted row, at every precision and
scale class.  Same skeleton as `emitRowDat_valid`. -/
theorem emitRowDatX_valid (P : LpVarX → ℚ) (m : ModelRowX) (mul p : Nat)
    (hP : ∀ v ∈ m.lc.map (fun t => t.1), 0 ≤ P v) (h : mSatX P m) :
    rowSatX P (emitRowDatX mul p m) := by
  set s : ℚ := q10 p with hs
  set s' : ℚ := q10 (p * mul) with hs'
  have hs0 : (0 : ℚ) ≤ s := by rw [hs]; unfold q10; positivity
  have hs'0 : (0 : ℚ) ≤ s' := by rw [hs']; unfold q10; positivity
  have hb : lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ m.rhs := h
  have key : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc) := by
    refine lsum_map_le_map m.lc _ _ ?_
    intro t ht
    have hPv : 0 ≤ P t.1 := hP t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hfloor : ((Int.floor (t.2 * s) : Int) : ℚ) ≤ t.2 * s := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfloor (mul_nonneg hs'0 hPv)
    calc ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1
        = (((Int.floor (t.2 * s) : Int) : ℚ) * (s' * P t.1)) := by ring
      _ ≤ (t.2 * s) * (s' * P t.1) := this
      _ = t.2 * s * s' * P t.1 := by ring
  have hsum : lsum (List.map (fun t => t.2 * s * s' * P t.1) m.lc)
      = s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) := by
    induction m.lc with
    | nil => simp [lsum]
    | cons u t ih =>
      simp only [List.map_cons, lsum]
      rw [ih]; ring
  have hceil : m.rhs * s * s' ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := Int.le_ceil _
  have hbound : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := by
    have h1 : s * s' * lsum (List.map (fun t => t.2 * P t.1) m.lc) ≤ s * s' * m.rhs := by
      have := mul_le_mul_of_nonneg_left hb (mul_nonneg hs0 hs'0)
      linarith [this]
    have h2 : s * s' * m.rhs = m.rhs * s * s' := by ring
    linarith [hceil, h1, h2]
  have hgoal : lsum (List.map (fun t =>
        ((Int.floor (t.2 * s) : Int) : ℚ) * s' * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℚ) := by
    rw [hsum] at key
    exact key.trans hbound
  rw [rowSatX, emitRowDatX, List.map_map]
  have hpt : ∀ t ∈ m.lc,
      ((fun t : LpVarX × Int => (t.2 : ℚ) * P t.1) ∘
        fun t : LpVarX × ℚ => (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) t
        = ((Int.floor (t.2 * q10 p) : Int) : ℚ) * ((10 : ℚ) ^ (p * mul)) * P t.1 := by
    intro t ht
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [List.map_congr_left hpt]
  rw [← hs, ← hs']
  exact hgoal

/-! ## §3 Embedding of the landed 79 families -/

/-- Embed a landed model row into the extended space. -/
def liftModel (m : ModelRow) : ModelRowX :=
  { lc := m.lc.map (fun t => (LpVarX.inl t.1, t.2)), rhs := m.rhs }

/-- Embed a landed emitted row into the extended space. -/
def liftRow (r : Row) : RowX :=
  { terms := r.terms.map (fun t => (LpVarX.inl t.1, t.2)), rhs := r.rhs }

/-- `emitRowDatX` of a lifted model row is the lifted emitted row. -/
theorem emitRowDatX_liftModel (mul p : Nat) (m : ModelRow) :
    emitRowDatX mul p (liftModel m) = liftRow (emitRowDat mul p m) := by
  unfold emitRowDatX liftModel liftRow emitRowDat
  simp only [List.map_map]
  rfl

/-- Landed row satisfaction lifts to the extended space. -/
theorem rowSatX_liftRow (P : LpVarX → ℚ) (r : Row)
    (h : rowSat (fun v => P (LpVarX.inl v)) r) : rowSatX P (liftRow r) := by
  rw [rowSat] at h
  rw [rowSatX, liftRow, List.map_map]
  have hpt : ∀ t ∈ r.terms,
      ((fun t : LpVarX × Int => (t.2 : ℚ) * P t.1) ∘
        fun t : LpVar × Int => (LpVarX.inl t.1, t.2)) t
        = (fun t : LpVar × Int => (t.2 : ℚ) * P (LpVarX.inl t.1)) t := by
    intro t ht
    rfl
  rw [List.map_congr_left hpt]
  exact h

/-! ## §4 Helper lemmas mirroring the landed simp set -/

/-- `lsX` of a mapped list is the `lsum` of the pointwise values. -/
@[simp] theorem lsX_map_comp {α : Type} (P : LpVarX → ℚ) (B : List α)
    (f : α → LpVarX) : lsX P (B.map f) = lsum (B.map (fun d => P (f d))) := by
  unfold lsX
  rw [List.map_map]
  rfl

/-- Model-row sum over a coefficient-annotated variable map (extended). -/
@[simp] theorem lsum_mapMk_mulX {α : Type} (P : LpVarX → ℚ) (a : ℚ) (B : List α)
    (f : α → LpVarX) :
    lsum ((B.map (fun d => (f d, a))).map (fun t => t.2 * P t.1))
      = lsum (B.map (fun d => a * P (f d))) := by
  rw [List.map_map]
  rfl

/-- `RowsSatX` of an appended list. -/
theorem RowsSatX.append {P : LpVarX → ℚ} {l₁ l₂ : List RowX}
    (h₁ : RowsSatX P l₁) (h₂ : RowsSatX P l₂) : RowsSatX P (l₁ ++ l₂) := by
  intro r hr
  rw [List.mem_append] at hr
  exact hr.elim (h₁ r) (h₂ r)

/-- `RowsSatX` of a singleton. -/
theorem RowsSatX.singleton {P : LpVarX → ℚ} {r : RowX} (h : rowSatX P r) :
    RowsSatX P [r] := by
  intro r' hr
  rw [List.mem_singleton] at hr
  rwa [hr]

/-- `RowsSatX` of a mapped instance list from per-instance validity. -/
theorem RowsSatX.map_of {α : Type} {P : LpVarX → ℚ} {l : List α} {f : α → RowX}
    (h : ∀ a ∈ l, rowSatX P (f a)) : RowsSatX P (l.map f) := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact h a ha

end Kepler.Text.LP.G5
