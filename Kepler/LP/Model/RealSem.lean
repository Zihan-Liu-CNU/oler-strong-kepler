/-
  LpSemR — the ℝ (real-point) semantic layer over the extended family space,
  lane `lp-archivecert-phaseA-w1` (2026-12-07).

  ℝ mirror of the landed ℚ bridge (`LpSemKitX` / `LpSemFamX`), for the
  consumers of Phase A/C (`TermB.sound`'s `hpre`, `ModelSatX`):

  * `ModelRowXR` — the exact model row with `ℝ` coefficients;
  * `castModelXR` — the canonical cast of a landed `ModelRowX` (ℚ) to `ℝ`;
  * `lsumR` / `mSatRX` / `rowSatXR` — real variable sums and satisfactions;
  * `q10R` / `emitRowDatXR` — the `.dat` rounding over `ℝ`
    (`⌊a·10^p⌋·10^(p·mul)`, `⌈b·10^(p(mul+1))⌉`; on `ℝ` the floors/ceils
    compute the same integers as the ℚ version);
  * `emitRowDatX_validR` — the outward-rounding bridge over `ℝ`;
  * `modelOfXR` / `semOfXR` — the per-instance model row and its
    satisfaction at a real point.  `semOfXR g P f i := mSatRX P
    (modelOfXR g f i)` is *defined* as the ≤-normal-form satisfaction:
    this is the interface `TermB.sound`'s `hpre` consumes and exactly the
    shape the global `ModelSatX` (mSat of modelOf, scope §1.4) projects
    to — so the landed 148-family `semOfX` dispatch is NOT duplicated;
    the family content lives in `modelOfX` as before;
  * `rowValidOfDatXR` — one proof for all 147 extended families: a real
    point satisfying the family's model row satisfies the `.dat`-emitted
    integer row (mirror of `rowValidOfDatX`, `LpSemFamX.lean:559`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; landed ℚ
  definitions untouched (pure addition).
-/
module

public import Kepler.LP.Model.SemKit
public import Kepler.LP.Model.Families
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 Real sums and satisfactions -/

/-- Left sum of a real list (mirror of `lsum`). -/
noncomputable def lsumR : List ℝ → ℝ
  | [] => 0
  | x :: t => x + lsumR t

/-- `lsumR` in `Finset.range` form (mirror of `lsum_eq_sum_range`). -/
theorem lsumR_eq_sum_range (l : List ℝ) :
    lsumR l = ∑ j ∈ Finset.range l.length, l.getD j 0 := by
  induction l with
  | nil => simp [lsumR]
  | cons x t ih =>
    rw [lsumR, ih, List.length_cons, Finset.sum_range_succ']
    rw [List.getD_cons_zero]
    simp only [List.getD_cons_succ]
    ring

/-- Pointwise list-sum inequality over `ℝ` (mirror of `lsum_map_le_map`). -/
theorem lsumR_map_le_map {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : lsumR (l.map f) ≤ lsumR (l.map g) := by
  induction l with
  | nil => simp [lsumR]
  | cons a t ih =>
    simp only [List.map_cons, lsumR]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- `lsumR` of a mapped list at a pointwise-equal function. -/
theorem lsumR_map_congr {α : Type} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a = g a) : lsumR (l.map f) = lsumR (l.map g) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, lsumR]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Model row over the extended quantities at a real point. -/
structure ModelRowXR where
  /-- real coefficients -/
  lc : List (LpVarX × ℝ)
  /-- real right-hand side -/
  rhs : ℝ

/-- The canonical cast of a landed (ℚ) model row to `ℝ`. -/
def castModelXR (m : ModelRowX) : ModelRowXR :=
  { lc := m.lc.map (fun t => (t.1, ((t.2 : ℚ) : ℝ))), rhs := ((m.rhs : ℚ) : ℝ) }

/-- The per-instance model row over `ℝ`: the cast of the landed
`modelOfX` (whose 147-family dispatch is untouched). -/
def modelOfXR (g : GraphData) (f : FamX) (i : Nat) : ModelRowXR :=
  castModelXR (modelOfX g f i)

/-- Model-row satisfaction over `ℝ` (mirror of `mSatX`). -/
def mSatRX (P : LpVarX → ℝ) (m : ModelRowXR) : Prop :=
  lsumR (m.lc.map (fun t => t.2 * P t.1)) ≤ m.rhs

/-- Row satisfaction over `ℝ` (mirror of `rowSatX`; the emitted row keeps
its landed `RowX` type). -/
def rowSatXR (P : LpVarX → ℝ) (r : RowX) : Prop :=
  lsumR (r.terms.map (fun t => ((t.2 : ℝ)) * P t.1)) ≤ ((r.rhs : ℝ))

/-- **The family's semantic statement at a real point**: the satisfaction
of its (casted) model row.  Defined — not dispatched — so `TermB.sound`'s
`hpre` and the global `ModelSatX` share one interface. -/
def semOfXR (g : GraphData) (P : LpVarX → ℝ) (f : FamX) (i : Nat) : Prop :=
  mSatRX P (modelOfXR g f i)

/-! ## §2 The `.dat` rounding over `ℝ` -/

/-- `10^p` as a real (mirror of `q10`). -/
def q10R (p : Nat) : ℝ := (10 : ℝ) ^ p

/-- The emitted row in the `.dat`/HOL convention over `ℝ`: coefficient
`⌊aᵢ·10^p⌋`, whole row times `10^(p·mul)`; rhs `⌈b·10^(p·(mul+1))⌉`.
Mirrors `emitRowDatX` (same integers: the floor/ceil happen at the ℚ
values cast to `ℝ`). -/
noncomputable def emitRowDatXR (mul p : Nat) (m : ModelRowXR) : RowX :=
  { terms := m.lc.map (fun t => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))),
    rhs := Int.ceil (m.rhs * q10R p * q10R (p * mul)) }

/-- The emitted row of the cast model row equals the landed emission of
the ℚ model row (the rounding is the same integer row). -/
theorem emitRowDatXR_cast (mul p : Nat) (m : ModelRowX) :
    emitRowDatXR mul p (castModelXR m) = emitRowDatX mul p m := by
  have hqR : ∀ n : Nat, q10R n = ((q10 n : ℚ) : ℝ) := by
    intro n
    simp [q10R, q10, Rat.cast_pow, Rat.cast_ofNat]
  have hpt : ∀ t : LpVarX × ℚ,
      ((fun t : LpVarX × ℝ =>
        (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) ∘
        fun t : LpVarX × ℚ => (t.1, ((t.2 : ℚ) : ℝ))) t =
        (fun t : LpVarX × ℚ =>
          (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) t := by
    intro t
    show (t.1, Int.floor (((t.2 : ℚ) : ℝ) * q10R p) * (10 : Int) ^ (p * mul)) =
         (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))
    rw [hqR p, ← Rat.cast_mul, Rat.floor_cast]
  have hmap : List.map
      ((fun t : LpVarX × ℝ =>
        (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) ∘
        fun t : LpVarX × ℚ => (t.1, ((t.2 : ℚ) : ℝ))) m.lc
      = List.map (fun t : LpVarX × ℚ =>
          (t.1, Int.floor (t.2 * q10 p) * (10 : Int) ^ (p * mul))) m.lc :=
    List.map_congr_left (fun t _ => hpt t)
  unfold emitRowDatXR emitRowDatX castModelXR
  dsimp only
  rw [List.map_map, hmap, hqR p, hqR (p * mul), ← Rat.cast_mul, ← Rat.cast_mul,
    Rat.ceil_cast]

/-- **Outward-rounding bridge over `ℝ`** (mirror of `emitRowDatX_valid`,
`LpSemKitX.lean:94`): a model row satisfied at a nonnegative real point
implies its `.dat` emitted integer row. -/
theorem emitRowDatXR_valid (P : LpVarX → ℝ) (m : ModelRowXR) (mul p : Nat)
    (hP : ∀ v ∈ m.lc.map (fun t => t.1), 0 ≤ P v) (h : mSatRX P m) :
    rowSatXR P (emitRowDatXR mul p m) := by
  set s : ℝ := q10R p with hs
  set s' : ℝ := q10R (p * mul) with hs'
  have hs0 : (0 : ℝ) ≤ s := by rw [hs]; unfold q10R; positivity
  have hs'0 : (0 : ℝ) ≤ s' := by rw [hs']; unfold q10R; positivity
  have hb : lsumR (List.map (fun t => t.2 * P t.1) m.lc) ≤ m.rhs := h
  have key : lsumR (List.map (fun t =>
        (((Int.floor (t.2 * s) : Int) : ℝ)) * s' * P t.1) m.lc)
      ≤ lsumR (List.map (fun t => t.2 * s * s' * P t.1) m.lc) := by
    refine lsumR_map_le_map m.lc _ _ ?_
    intro t ht
    have hPv : 0 ≤ P t.1 := hP t.1 (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hfloor : (((Int.floor (t.2 * s) : Int) : ℝ)) ≤ t.2 * s := Int.floor_le _
    have := mul_le_mul_of_nonneg_right hfloor (mul_nonneg hs'0 hPv)
    calc (((Int.floor (t.2 * s) : Int) : ℝ)) * s' * P t.1
        = (((Int.floor (t.2 * s) : Int) : ℝ)) * (s' * P t.1) := by ring
      _ ≤ (t.2 * s) * (s' * P t.1) := this
      _ = t.2 * s * s' * P t.1 := by ring
  have hsum : lsumR (List.map (fun t => t.2 * s * s' * P t.1) m.lc)
      = s * s' * lsumR (List.map (fun t => t.2 * P t.1) m.lc) := by
    induction m.lc with
    | nil => simp [lsumR]
    | cons u t ih =>
      simp only [List.map_cons, lsumR]
      rw [ih]; ring
  have hceil : m.rhs * s * s' ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℝ) := Int.le_ceil _
  have hbound : s * s' * lsumR (List.map (fun t => t.2 * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℝ) := by
    have h1 : s * s' * lsumR (List.map (fun t => t.2 * P t.1) m.lc) ≤ s * s' * m.rhs := by
      have := mul_le_mul_of_nonneg_left hb (mul_nonneg hs0 hs'0)
      linarith [this]
    have h2 : s * s' * m.rhs = m.rhs * s * s' := by ring
    linarith [hceil, h1, h2]
  have hgoal : lsumR (List.map (fun t =>
        (((Int.floor (t.2 * s) : Int) : ℝ)) * s' * P t.1) m.lc)
      ≤ ((Int.ceil (m.rhs * s * s') : Int) : ℝ) := by
    rw [hsum] at key
    exact key.trans hbound
  rw [rowSatXR, emitRowDatXR, List.map_map]
  have hpt : ∀ t ∈ m.lc,
      ((fun t : LpVarX × Int => ((t.2 : ℝ)) * P t.1) ∘
        fun t : LpVarX × ℝ => (t.1, Int.floor (t.2 * q10R p) * (10 : Int) ^ (p * mul))) t
        = (((Int.floor (t.2 * q10R p) : Int) : ℝ)) * (((10 : ℝ) ^ (p * mul))) * P t.1 := by
    intro t ht
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [List.map_congr_left hpt]
  rw [← hs, ← hs']
  exact hgoal

/-! ## §3 The `.dat`-emitted row and its validity (all 147 families) -/

/-- **Instance validity over `ℝ`** (mirror of `rowValidOfDatX`,
`LpSemFamX.lean:559`): at any nonnegative real point satisfying the
family's model row (`semOfXR`), the `.dat`-emitted integer row is
satisfied.  One proof for all 147 extended families — the per-family
content is `modelOfX`'s landed dispatch. -/
theorem rowValidOfDatXR (g : GraphData) (p : Nat) (f : FamX) (i : Nat)
    (P : LpVarX → ℝ) (hP : ∀ v, 0 ≤ P v) (h : semOfXR g P f i) :
    rowSatXR P (rowOfDatX g p f i) := by
  simp only [rowOfDatX]
  rw [← emitRowDatXR_cast]
  exact emitRowDatXR_valid P (modelOfXR g f i) (mulOfX f) p (fun v _ => hP v) h

end Kepler.Text.LP.G5
