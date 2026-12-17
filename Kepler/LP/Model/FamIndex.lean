/-
  LpFamIdx — the global model layer of the X bridge (WO-4), lane
  `lp-modelsatx-w1` (2026-12-08).

  Object: `famIndicesX` (the instance universe of every `FamX` family, 148
  constructor classes / 226 expanded families), `ModelSatX` (the 225
  non-`main` expanded families at a nonnegative-free real point) and
  `ModelSatX.toSem` (the bridge from the global model to the per-instance
  semantic assumption `TermB.sound` consumes).

  ## S0 reconciliation (226 / 216 / 225; measured)

  * `FamX` has **148 constructor names** (`LpSemFamX.lean:47-196`):
    `inl` (79 `Fam` values), `main` (the `lnsum` row) and **146**
    `.dat`-only names.
  * Expanded values = **226** = 79 `inl` + `main` + 146; non-`main` = **225**.
  * Archived corpus union = **216** names = 212 bound families
    (`lp-code-scope-w1/gen/bound_fams.tsv`) + 4 infeasible-only
    (`gen/infeas_only_fams.txt`: ineq116, y9_def_neg, y9_hi, yy7)
    = **70** in-`Fam` names + **146** `.dat`-only names.  The 9 in-`Fam`
    names absent from the corpus are tau_sum3, tau_sum5, tau_sum6,
    sol_sum4, sol_sum4_neg, sol_sum5, sol_sum5_neg, sol_sum6, sol_sum6_neg.
  * Per-constructor instance rules below are machine-derived from the
    `semOfX` index use points (`dr g i` / `dk g k i` / `el g i` /
    `LpVar.sol i`), cross-checked against `modelOfX` (0 mismatches over
    all 147 `semOfX` arms).  The `inl` rule is the landed `famIndices`
    rule (`Kepler/Text/LP/LPCoverBridge.lean:112-125`) transcribed
    explicitly (79 names, no catch-all).

  ## Instance classes of the 146 `.dat`-only names (measured)

  * `nodeIdx`   (6): rho_def_neg yy3 yy4 yy5 yy6 yy7
  * `faceIdx`   (2): sol_hi sol_lo
  * `dartIdx`  (20): RHBHI RHBLO azim2_hi azim2_lo azim2c azim2c_neg
    azim3_hi azim3_lo azim3c azim3c_neg rhazim2c rhazim3c y8_def_neg
    y8_hi y9_def_neg y9_hi yy8 yy9 yy10 ineq105
  * `dartKIdx 3` (110): crossdiag yapex_sup_flat yy1 yy2 yy11..yy15,
    ineq0..ineq70, ineq75..ineq86, ineq88..ineq103, ineq116, ineq117
  * `dartKIdx 4` (6): perimZ tauB4h ineq73 ineq74 ineq104 ineq118
  * `dartKIdx 5` (1): tau5h
  * `dartKIdx 6` (1): tau6

  `main` gets the empty universe: the `lnsum` row is the root path
  condition (`MainSatX`), not a model row, so `ModelSatX` never demands it
  (see `modelSatX_iff`: the definition is exactly the 225-family form).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; landed
  `Fam`/`semOf`/`modelOf`/`ModelSat` untouched (pure addition).  The
  X-version tree/geo layer (`TreeOKX`, `LpGeoCoreX`, `lpCoverBridgeX`,
  Assembly wiring) is WO-3 (`LpBridgeFix.lean`).
-/
module

public import Kepler.LP.Model.RealSem
public import Kepler.LP.LPCoverBridge

@[expose] public section

set_option maxHeartbeats 0

namespace Kepler.Text.LP.G5

open Kepler.Text.LP

/-! ## §1 The X point type and instance index sets -/

/-- The real point of the X bridge (all 20 quantities; WO-3 consumes it). -/
abbrev LpPointX := LpVarX → ℝ

/-- Nonnegativity on the X point (mirror of `LPCoverBridge.Nonneg`). -/
def NonnegX (P : LpPointX) : Prop := ∀ v, 0 ≤ P v

/-- Node family instance set (`nodeIdx`, mirror of
`LPCoverBridge.lean:94`; HOL `list_of_elements` keep-last order). -/
def nodeIdx (g : GraphData) : List Nat := List.range g.elements.length

/-- Face family instance set (mirror of `LPCoverBridge.lean:97`). -/
def faceIdx (g : GraphData) : List Nat := List.range g.faces.length

/-- `k`-edge face family instance set (mirror of `LPCoverBridge.lean:100`;
`tau_sumk`/`sol_sumk` only on `k`-edge faces). -/
def faceKIdx (g : GraphData) (k : Nat) : List Nat :=
  (List.range g.faces.length).filter (fun i => (g.faces.getD i []).length == k)

/-- Dart family instance set (mirror of `LPCoverBridge.lean:104`). -/
def dartIdx (g : GraphData) : List Nat := List.range g.darts.length

/-- `k`-dart face family instance set (mirror of `LPCoverBridge.lean:108`). -/
def dartKIdx (g : GraphData) (k : Nat) : List Nat := List.range (g.dartsK k).length

/-! ## §2 The landed 79-family rule, transcribed explicitly -/

/-- The instance universe of the landed 79 `Fam` families: the exact rule of
`Kepler.Text.LP.Cover.famIndices` (`Kepler/Text/LP/LPCoverBridge.lean:112-125`),
transcribed with all 79 names listed (no catch-all, so any inventory drift is
a compile error rather than a silent empty set). -/
def famIdxInl (g : GraphData) : Fam → List Nat
  | .azim_sum | .azim_sum_neg | .rhazim_sum | .rhazim_sum_neg
  | .rho_def | .ln_def | .ln_def_neg | .ln_hi | .ln_lo
  | .rho_hi | .rho_lo | .yn_lo | .yn_hi => nodeIdx g
  | .tau_sum3 | .tau_sum3_neg | .sol_sum3 | .sol_sum3_neg => faceKIdx g 3
  | .tau_sum4 | .tau_sum4_neg | .sol_sum4 | .sol_sum4_neg => faceKIdx g 4
  | .tau_sum5 | .tau_sum5_neg | .sol_sum5 | .sol_sum5_neg => faceKIdx g 5
  | .tau_sum6 | .tau_sum6_neg | .sol_sum6 | .sol_sum6_neg => faceKIdx g 6
  | .tau_hi | .tau_lo => faceIdx g
  | .tau4 | .ineq119 | .ineq120 => dartKIdx g 4
  | .tau5 => dartKIdx g 5
  | .ineq107 | .ineq108 | .ineq109 | .ineq110 | .ineq111 | .ineq112
  | .ineq113 | .ineq114 | .ineq115 => dartKIdx g 3
  | .ineq106 | .azim_hi | .azim_lo | .rhazim_hi | .rhazim_lo
  | .ye_lo | .ye_hi
  | .y1_def | .y1_def_neg | .y2_def | .y2_def_neg | .y3_def | .y3_def_neg
  | .y4_def | .y4_def_neg | .y5_def | .y5_def_neg | .y6_def | .y6_def_neg
  | .y1_lo | .y1_hi | .y2_lo | .y2_hi | .y3_lo | .y3_hi
  | .y4_lo | .y4_hi | .y5_lo | .y5_hi | .y6_lo | .y6_hi
  | .RHA | .RHB | .edge_sym | .edge_sym_neg => dartIdx g

/-! ## §3 The full `FamX` instance universe -/

/-- **The instance universe of every `FamX` family** (148 constructor
classes; 226 expanded values).  Rules are the `semOfX` index use points
(`LpSemFamX.lean:214-362`), with the `inl` arm deferred to the landed
79-family rule.  `main` has the empty universe (the `lnsum` row is the root
path condition `MainSatX`, not a model row). -/
def famIndicesX (g : GraphData) : FamX → List Nat
  | .inl f => famIdxInl g f
  | .main => []
  -- nodeIdx (6)
  | .rho_def_neg | .yy3 | .yy4 | .yy5 | .yy6 | .yy7 => nodeIdx g
  -- faceIdx (2)
  | .sol_hi | .sol_lo => faceIdx g
  -- dartIdx (20)
  | .RHBHI | .RHBLO | .azim2_hi | .azim2_lo | .azim2c | .azim2c_neg
  | .azim3_hi | .azim3_lo | .azim3c | .azim3c_neg | .rhazim2c | .rhazim3c
  | .y8_def_neg | .y8_hi | .y9_def_neg | .y9_hi | .yy8 | .yy9 | .yy10
  | .ineq105 => dartIdx g
  -- dartKIdx 4 (6)
  | .perimZ | .tauB4h | .ineq73 | .ineq74 | .ineq104 | .ineq118 => dartKIdx g 4
  -- dartKIdx 5 (1)
  | .tau5h => dartKIdx g 5
  -- dartKIdx 6 (1)
  | .tau6 => dartKIdx g 6
  -- dartKIdx 3 (110)
  | .crossdiag | .yapex_sup_flat
  | .yy1 | .yy2 | .yy11 | .yy12 | .yy13 | .yy14 | .yy15
  | .ineq0 | .ineq1 | .ineq2 | .ineq3 | .ineq4 | .ineq5 | .ineq6 | .ineq7
  | .ineq8 | .ineq9 | .ineq10 | .ineq11 | .ineq12 | .ineq13 | .ineq14
  | .ineq15 | .ineq16 | .ineq17 | .ineq18 | .ineq19 | .ineq20 | .ineq21
  | .ineq22 | .ineq23 | .ineq24 | .ineq25 | .ineq26 | .ineq27 | .ineq28
  | .ineq29 | .ineq30 | .ineq31 | .ineq32 | .ineq33 | .ineq34 | .ineq35
  | .ineq36 | .ineq37 | .ineq38 | .ineq39 | .ineq40 | .ineq41 | .ineq42
  | .ineq43 | .ineq44 | .ineq45 | .ineq46 | .ineq47 | .ineq48 | .ineq49
  | .ineq50 | .ineq51 | .ineq52 | .ineq53 | .ineq54 | .ineq55 | .ineq56
  | .ineq57 | .ineq58 | .ineq59 | .ineq60 | .ineq61 | .ineq62 | .ineq63
  | .ineq64 | .ineq65 | .ineq66 | .ineq67 | .ineq68 | .ineq69 | .ineq70
  | .ineq75 | .ineq76 | .ineq77 | .ineq78 | .ineq79 | .ineq80 | .ineq81
  | .ineq82 | .ineq83 | .ineq84 | .ineq85 | .ineq86
  | .ineq88 | .ineq89 | .ineq90 | .ineq91 | .ineq92 | .ineq93 | .ineq94
  | .ineq95 | .ineq96 | .ineq97 | .ineq98 | .ineq99 | .ineq100 | .ineq101
  | .ineq102 | .ineq103
  | .ineq116 | .ineq117 => dartKIdx g 3

/-- `main` has no model instances. -/
theorem famIndicesX_main (g : GraphData) : famIndicesX g .main = [] := rfl

/-- The `inl` arm is the landed 79-family rule. -/
theorem famIndicesX_inl (g : GraphData) (f : Fam) :
    famIndicesX g (.inl f) = famIdxInl g f := rfl

/-! ## §4 The global model predicate and its terminal bridge -/

/-- Sum of `ln` over the elements (mirror of `LPCoverBridge.LnSum`). -/
noncomputable def LnSumX (g : GraphData) (P : LpPointX) : ℝ :=
  lsumR (g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))

/-- The `lnsum` main row at a real point (mirror of `LPCoverBridge.MainSat`;
the tree root path condition, not a model row). -/
def MainSatX (g : GraphData) (P : LpPointX) : Prop := 12 ≤ LnSumX g P

/-- **Global model satisfaction over the X family space**: every family
instance in its legal universe satisfies its model row.  The `main` arm is
vacuous (`famIndicesX g .main = []`), so this is exactly the 225 non-`main`
expanded families — the 79 landed `Fam` values (deferred to the landed rule)
plus all 146 `.dat`-only families. -/
def ModelSatX (g : GraphData) (P : LpPointX) : Prop :=
  ∀ f : FamX, ∀ i ∈ famIndicesX g f, semOfXR g P f i

/-- `ModelSatX` in the "225 expanded families, `main` excluded" form
(the scope/charter statement form). -/
theorem modelSatX_iff (g : GraphData) (P : LpPointX) :
    ModelSatX g P ↔
      ∀ f : FamX, f ≠ .main → ∀ i ∈ famIndicesX g f, semOfXR g P f i := by
  constructor
  · intro h f _ i hi
    exact h f i hi
  · intro h f i hi
    by_cases hf : f = .main
    · subst hf
      rw [famIndicesX_main] at hi
      simp at hi
    · exact h f hf i hi

/-- **The global-to-terminal bridge**: an archived instance whose index lies
in the family's `famIndicesX` universe satisfies its semantic statement
(`semOfXR`, the `hpre` assumption shape of `TermB.sound`,
`LpTermBBound.lean:427`).  `_he` keeps the `hpre` membership shape. -/
theorem ModelSatX.toSem {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    {insts : List (FamX × Nat)} {e : FamX × Nat} (_he : e ∈ insts)
    (hi : e.2 ∈ famIndicesX g e.1) : semOfXR g P e.1 e.2 :=
  h e.1 e.2 hi

/-- **`hpre` production**: if every archived instance's index is in the
family's legal universe, the global model supplies the whole terminal-level
`hpre`. -/
theorem ModelSatX.hpre {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (insts : List (FamX × Nat))
    (hi : ∀ e ∈ insts, e.2 ∈ famIndicesX g e.1) :
    ∀ e ∈ insts, semOfXR g P e.1 e.2 :=
  fun e he => h.toSem he (hi e he)

/-! ## §5 The 79-family projection (WO-3 interface) -/

/-- Real satisfaction of a landed (rational) `ModelRow` at a real point on
the landed 14 quantities.  This is definitionally the landed
`LPCoverBridge.mSatR` (same body, same `lsumR` recursion), so WO-3 can use
it as the `ModelSat` row without importing `LPCoverBridge` here. -/
def mSatRXModel (P : LpVar → ℝ) (m : ModelRow) : Prop :=
  lsumR (m.lc.map (fun t => ((t.2 : ℚ) : ℝ) * P t.1)) ≤ ((m.rhs : ℚ) : ℝ)

/-- Real satisfaction of the lifted model row is the projected real
satisfaction of the landed row (cast bridge for `ModelSatX.inl`). -/
theorem mSatRX_castModelXR_liftModel (P : LpPointX) (m : ModelRow) :
    mSatRX P (castModelXR (liftModel m)) ↔
      mSatRXModel (fun v => P (LpVarX.inl v)) m := by
  unfold mSatRX mSatRXModel castModelXR liftModel
  simp only [List.map_map, Function.comp_def]

/-- **The 79-family projection of `ModelSatX`**: at any landed-family
instance in the legal universe, the projected real point satisfies the
landed rational model row `modelOf` (in the `mSatRXModel` form, definitionally
`LPCoverBridge.mSatR`).  WO-3 uses `famIndicesX g (.inl f) = famIdxInl g f =
Cover.famIndices g f` to assemble `LPCoverBridge.ModelSat` from `ModelSatX`. -/
theorem ModelSatX.inl {g : GraphData} {P : LpPointX} (h : ModelSatX g P)
    (f : Fam) (i : Nat) (hi : i ∈ famIdxInl g f) :
    mSatRXModel (fun v => P (LpVarX.inl v)) (modelOf g f i) := by
  have h1 : semOfXR g P (.inl f) i :=
    h (.inl f) i (by simpa only [famIndicesX_inl] using hi)
  have h2 : mSatRX P (castModelXR (liftModel (modelOf g f i))) := h1
  exact (mSatRX_castModelXR_liftModel P (modelOf g f i)).mp h2

/-! ## Reconciliation with `LPCoverBridge` (`LpFamIdxRecon`) -/

/-- The transcribed 79-family rule equals the landed one (all 79 names,
kernel `rfl`; the two `nodeIdx`/`faceIdx`/... helper families are
definitionally equal). -/
theorem famIdxInl_eq_cover (g : GraphData) (f : Fam) :
    famIdxInl g f = Kepler.Text.LP.Cover.famIndices g f := by
  cases f <;> rfl

/-- Corollary at the `FamX` interface (the form WO-3 consumes). -/
theorem famIndicesX_inl_eq_cover (g : GraphData) (f : Fam) :
    famIndicesX g (.inl f) = Kepler.Text.LP.Cover.famIndices g f :=
  famIdxInl_eq_cover g f

/-- The two `lsumR` recursions (g5 bridge / landed cover bridge) are the
same function. -/
theorem lsumR_eq_cover_lsumR (l : List ℝ) :
    lsumR l = Kepler.Text.LP.Cover.lsumR l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [lsumR, Kepler.Text.LP.Cover.lsumR, ih]

/-- The WO-4 real row satisfaction is the landed `LPCoverBridge.mSatR`
(same body after the `lsumR` identification). -/
theorem mSatRXModel_iff_cover (P : LpVar → ℝ) (m : ModelRow) :
    mSatRXModel P m ↔ Kepler.Text.LP.Cover.mSatR P m := by
  unfold mSatRXModel Kepler.Text.LP.Cover.mSatR
  rw [lsumR_eq_cover_lsumR]

/-- **The 79-family projection end-to-end**: `ModelSatX` at a real X point
implies the landed `LPCoverBridge.ModelSat` at the projected point.  This is
the WO-3 strengthening component (`LpGeoCoreX ⇒ LpGeoCore`). -/
theorem modelSatX_to_coverModelSat (g : GraphData) (P : LpPointX)
    (h : ModelSatX g P) :
    Kepler.Text.LP.Cover.ModelSat g (fun v => P (LpVarX.inl v)) := by
  intro f i hi
  have hi' : i ∈ famIdxInl g f := by
    rwa [famIdxInl_eq_cover]
  exact (mSatRXModel_iff_cover _ _).mp (h.inl f i hi')

end Kepler.Text.LP.G5
