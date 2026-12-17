/-
  Kepler.Text.LP.GeoCore.LpGeoG8Box — Unconditional closure of G8
  (`dartStd4Box`, including the `y5/y6 ≤ 2.52` half) on BOTH the certificate
  side (`ModelSatR2`) and the geometric side (`LpGeoCtx`), lane
  `hlp-h1a-g8-geocorex-w1`, 2026-12-10 (PURE ADDITION, zero edits to frozen
  files).

  ## Why G8 closes unconditionally on `ModelSatR2` (zero `hbox119`/`hbox120`!)

  The earlier M1/M3 lanes observed that the root bound rows `y5_hi`/`y6_hi`
  have rhs `3` (not `2.52`).  However, `isClosedRootFam97` ALREADY contains:
  * `.yy10` (`isStdExactHeadFam`, `LpSemFamX.lean:398`):
    `P (ye (dr g k)) ≤ 63/25 = 2.52` for every dart `k ∈ dartIdx g`;
  * `.inl .y5_def` (`isUncondHeadFam`, `LPRecipeG5Bridge.lean:618`):
    `P (y5 (dr g j)) - P (ye (g.prevDart (dr g j))) ≤ 0`;
  * `.inl .y6_def` (`isUncondHeadFam`, `LPRecipeG5Bridge.lean:622`):
    `P (y6 (dr g j)) - P (ye (dr g j)) ≤ 0`;
  * `.y8_hi`, `.y9_hi` (`isStdExactHeadFam`, `LpModelSatR2.lean:320-373`):
    `P (y8 (dr g j)) ≤ 2.52` and `P (y9 (dr g j)) ≤ 2.52`.

  For ANY `g : GraphData` (no `GoodList` needed!) and ANY `i ∈ dartKIdx g 4`:
  1. `dk g 4 i ∈ g.darts`, giving `j ∈ dartIdx g` with `dr g j = dk g 4 i`;
  2. `g.prevDart (dk g 4 i) ∈ g.darts`, giving `jp ∈ dartIdx g` with
     `dr g jp = g.prevDart (dk g 4 i)`.
  Combining `y5_def` + `yy10` at `jp` yields `P (y5 (dk g 4 i)) ≤ 2.52`,
  and `y6_def` + `yy10` at `j` yields `P (y6 (dk g 4 i)) ≤ 2.52`.

  This completely eliminates `hbox119`/`hbox120` from all 19,237 M3 leaves
  (imports only lightweight `LpModelSatR2`, ~383 KB olean).

  ## Main results

  * `dk_mem_darts`, `prevDart_mem_darts` — pure `GraphData` membership.
  * `dartStd4Box_hi56_of_modelSatR2` — the `y5/y6 ≤ 2.52` half from `ModelSatR2`.
  * `dartStd4Box_of_modelSatR2` — full 4-bound `dartStd4Box` from `ModelSatR2`
    + `i ∈ dartKIdx g 4` (ZERO side conditions).
  * `famGuard2_ineq119_of_modelSatR2` / `famGuard2_ineq120_of_modelSatR2` —
    direct guard discharge for M3 leaves.
  * `mSatRX_ineq119_of_modelSatR2` / `mSatRX_ineq120_of_modelSatR2` —
    direct row extraction from `ModelSatR2`.
  * `dartStd4Box_of_ctx` — direct geometric proof on `LpGeoCtx` (`E = ESTD V`)
    from `y5_hi_std2`/`y6_hi_std2`/`y8_hi_std`/`y9_hi_std` (HOL
    `lp_ineqs_quads.vhl:63-67`, `lp_ineqs_proofs2.vhl:970`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpModelSatR2

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.G8Box

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp Kepler.Text.LP
open Kepler.Text.LP.G5
open Kepler.Graphs
open Kepler.Text.LP.GeoCore.Point Kepler.Text.LP.GeoCore.RealEmit
open Kepler.Text.LP.GeoCore.Bridge Kepler.Text.LP.GeoCore.HeadSupply
open Kepler.Text.LP.GeoCore.YBridge
open Kepler.Text.LP.GeoCore.ModelR Kepler.Text.LP.GeoCore.ModelR2

/-! ## §1 Pure `GraphData` dart-index membership (any `g : GraphData`) -/

/-- Every `k`-face dart `dk g k i` (for `i ∈ dartKIdx g k`) belongs to `g.darts`. -/
theorem dk_mem_darts {g : GraphData} {k i : Nat} (hi : i ∈ dartKIdx g k) :
    dk g k i ∈ g.darts := by
  have hlt : i < (g.dartsK k).length := List.mem_range.mp hi
  have hmemK : dk g k i ∈ g.dartsK k := by
    unfold dk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  unfold GraphData.dartsK at hmemK
  rw [List.mem_flatten] at hmemK
  obtain ⟨l, hl_fm, hdl⟩ := hmemK
  rw [List.mem_filterMap] at hl_fm
  obtain ⟨p, hp_zip, hp_eq⟩ := hl_fm
  have hl_p2 : p.2 = l := by
    by_cases hc : (p.1.length == k) = true
    · rw [if_pos hc] at hp_eq
      exact Option.some.inj hp_eq
    · rw [if_neg hc] at hp_eq
      cases hp_eq
  have hl_mem : l ∈ g.pairLists := by
    rw [← hl_p2]
    exact (List.of_mem_zip hp_zip).2
  unfold GraphData.darts
  exact List.mem_flatten.mpr ⟨l, hl_mem, hdl⟩

/-- Any dart `d ∈ g.darts` has a `dartIdx g` witness `j` with `dr g j = d`. -/
theorem exists_dartIdx_eq_of_mem_darts {g : GraphData} {d : Nat × Nat}
    (hd : d ∈ g.darts) :
    ∃ j ∈ dartIdx g, dr g j = d := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  unfold dr
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]

/-- For ANY `g : GraphData` and ANY dart `d ∈ g.darts`, `g.prevDart d ∈ g.darts`. -/
theorem prevDart_mem_darts {g : GraphData} {d : Nat × Nat} (hd : d ∈ g.darts) :
    g.prevDart d ∈ g.darts := by
  unfold GraphData.darts at hd ⊢
  obtain ⟨f0, hf0_mem, hdf0⟩ := List.mem_flatten.mp hd
  cases hfind : g.pairLists.findIdx? (fun f => f.contains d) with
  | none =>
    exfalso
    have hnone := List.findIdx?_eq_none_iff.mp hfind f0 hf0_mem
    have hcont : f0.contains d = true := List.contains_iff_mem.mpr hdf0
    rw [hcont] at hnone
    exact absurd hnone (by decide)
  | some idx =>
    have hspec := List.findIdx?_eq_some_iff_getElem.mp hfind
    obtain ⟨hidx_lt, hcont, _⟩ := hspec
    have hfaceOf : g.faceOf d = idx := by
      unfold GraphData.faceOf
      rw [hfind]
      rfl
    have hd_in_f : d ∈ g.pairLists[idx] := List.contains_iff_mem.mp hcont
    have hf_pos : 0 < (g.pairLists[idx]).length :=
      List.length_pos_of_mem hd_in_f
    have hgetD : g.pairLists.getD (g.faceOf d) [] = g.pairLists[idx] := by
      rw [hfaceOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt,
        Option.getD_some]
    unfold GraphData.prevDart
    dsimp only
    rw [hgetD]
    have hmod_lt : (g.posInFace d + (g.pairLists[idx]).length - 1) %
        (g.pairLists[idx]).length < (g.pairLists[idx]).length :=
      Nat.mod_lt _ hf_pos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt, Option.getD_some]
    exact List.mem_flatten.mpr
      ⟨g.pairLists[idx], List.getElem_mem hidx_lt, List.getElem_mem hmod_lt⟩

/-! ## §2 Row extraction for `yy10`, `y6_def`, `y5_def` -/

/-- The root97 row `yy10` is `P (ye (dr g j)) ≤ 63/25 = 2.52`. -/
theorem mSatRX_yy10_bound (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g .yy10 j)) :
    P (LpVarX.inl (LpVar.ye (dr g j))) ≤ (2.52 : ℝ) := by
  have h0 : P (LpVarX.inl (LpVar.ye (dr g j))) ≤ ((63 / 25 : ℚ) : ℝ) := by
    simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, lsumR,
      List.map_cons, List.map_nil, Rat.cast_one, one_mul, add_zero] using h
  have h25 : ((63 / 25 : ℚ) : ℝ) ≤ (2.52 : ℝ) := by norm_num
  exact h0.trans h25

/-- The root97 row `y6_def` gives `P (y6 (dr g j)) ≤ P (ye (dr g j))`. -/
theorem mSatRX_y6_def_le (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g (.inl .y6_def) j)) :
    P (LpVarX.inl (LpVar.y6 (dr g j))) ≤ P (LpVarX.inl (LpVar.ye (dr g j))) := by
  have h0 : (1 : ℝ) * P (LpVarX.inl (LpVar.y6 (dr g j))) +
      ((-1 : ℝ) * P (LpVarX.inl (LpVar.ye (dr g j))) + 0) ≤ 0 := by
    simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel,
      modelOf, lsumR, List.map_cons, List.map_nil, Rat.cast_one, Rat.cast_neg,
      Rat.cast_zero] using h
  linarith

/-- The root97 row `y5_def` gives `P (y5 (dr g j)) ≤ P (ye (g.prevDart (dr g j)))`. -/
theorem mSatRX_y5_def_le (g : GraphData) (P : LpPointX) (j : Nat)
    (h : mSatRX P (modelOfReal g (.inl .y5_def) j)) :
    P (LpVarX.inl (LpVar.y5 (dr g j))) ≤
      P (LpVarX.inl (LpVar.ye (g.prevDart (dr g j)))) := by
  have h0 : (1 : ℝ) * P (LpVarX.inl (LpVar.y5 (dr g j))) +
      ((-1 : ℝ) * P (LpVarX.inl (LpVar.ye (g.prevDart (dr g j)))) + 0) ≤ 0 := by
    simpa only [mSatRX, modelOfReal, modelOfXR, castModelXR, modelOfX, liftModel,
      modelOf, lsumR, List.map_cons, List.map_nil, Rat.cast_one, Rat.cast_neg,
      Rat.cast_zero] using h
  linarith

/-! ## §3 Unconditional G8 closure on `ModelSatR2` (certificate side) -/

/-- **G8 (`y5/y6 ≤ 2.52` half) from `ModelSatR2` alone**: for ANY `g : GraphData`,
ANY `P : LpPointX` satisfying `ModelSatR2 g true P`, and ANY `i ∈ dartKIdx g 4`,
both `P (y5 (dk g 4 i)) ≤ 2.52` and `P (y6 (dk g 4 i)) ≤ 2.52` hold via the
root97 rows `y5_def`, `y6_def`, and `yy10`. -/
theorem dartStd4Box_hi56_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat} (hi : i ∈ dartKIdx g 4) :
    P (LpVarX.inl (LpVar.y5 (dk g 4 i))) ≤ (2.52 : ℝ) ∧
      P (LpVarX.inl (LpVar.y6 (dk g 4 i))) ≤ (2.52 : ℝ) := by
  have hd : dk g 4 i ∈ g.darts := dk_mem_darts hi
  obtain ⟨j, hj, hjd⟩ := exists_dartIdx_eq_of_mem_darts hd
  obtain ⟨jp, hjp, hjpd⟩ := exists_dartIdx_eq_of_mem_darts (prevDart_mem_darts hd)
  have hg5 : famGuard2 g true (.inl .y5_def) P j :=
    famGuard2Var_root_true false g P j (.inl .y5_def) (by decide)
  have hg6 : famGuard2 g true (.inl .y6_def) P j :=
    famGuard2Var_root_true false g P j (.inl .y6_def) (by decide)
  have hg10_j : famGuard2 g true .yy10 P j :=
    famGuard2Var_root_true false g P j .yy10 (by decide)
  have hg10_jp : famGuard2 g true .yy10 P jp :=
    famGuard2Var_root_true false g P jp .yy10 (by decide)
  have hy5 : P (LpVarX.inl (LpVar.y5 (dk g 4 i))) ≤ (2.52 : ℝ) := by
    have hle := mSatRX_y5_def_le g P j (hM (.inl .y5_def) j hj hg5)
    have hye := mSatRX_yy10_bound g P jp (hM .yy10 jp hjp hg10_jp)
    rw [hjd] at hle
    rw [hjpd] at hye
    exact hle.trans hye
  have hy6 : P (LpVarX.inl (LpVar.y6 (dk g 4 i))) ≤ (2.52 : ℝ) := by
    have hle := mSatRX_y6_def_le g P j (hM (.inl .y6_def) j hj hg6)
    have hye := mSatRX_yy10_bound g P j (hM .yy10 j hj hg10_j)
    rw [hjd] at hle hye
    exact hle.trans hye
  exact ⟨hy5, hy6⟩

/-- **Full G8 closure (`dartStd4Box`) from `ModelSatR2` alone**: ZERO extra
hypotheses, ZERO `hbox119`/`hbox120`, ZERO per-graph `decide` witnesses! -/
theorem dartStd4Box_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat} (hi : i ∈ dartKIdx g 4) :
    dartStd4Box g P i := by
  have hd : dk g 4 i ∈ g.darts := dk_mem_darts hi
  obtain ⟨j, hj, hjd⟩ := exists_dartIdx_eq_of_mem_darts hd
  obtain ⟨h5, h6⟩ := dartStd4Box_hi56_of_modelSatR2 hM hi
  obtain ⟨h8, h9⟩ := dartStd4Box_hi89_of_modelSatR2 hM i ⟨j, hj, hjd⟩ ⟨j, hj, hjd⟩
  exact ⟨h5, h6, h8, h9⟩

/-- Direct V1 guard discharge for `ineq119` from `ModelSatR2` + index legality. -/
theorem famGuard2_ineq119_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq119)) :
    famGuard2 g true (.inl .ineq119) P i :=
  famGuard2Var_ineq119_box (dartStd4Box_of_modelSatR2 hM hi)

/-- Direct V1 guard discharge for `ineq120` from `ModelSatR2` + index legality. -/
theorem famGuard2_ineq120_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq120)) :
    famGuard2 g true (.inl .ineq120) P i :=
  famGuard2Var_ineq120_box (dartStd4Box_of_modelSatR2 hM hi)

/-- Direct unconditional row extraction for `ineq119` from `ModelSatR2`. -/
theorem mSatRX_ineq119_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq119)) :
    mSatRX P (modelOfReal g (.inl .ineq119) i) :=
  hM (.inl .ineq119) i hi (famGuard2_ineq119_of_modelSatR2 hM hi)

/-- Direct unconditional row extraction for `ineq120` from `ModelSatR2`. -/
theorem mSatRX_ineq120_of_modelSatR2 {g : GraphData} {P : LpPointX}
    (hM : ModelSatR2 g true P) {i : Nat}
    (hi : i ∈ famIndicesX g (.inl .ineq120)) :
    mSatRX P (modelOfReal g (.inl .ineq120) i) :=
  hM (.inl .ineq120) i hi (famGuard2_ineq120_of_modelSatR2 hM hi)

/-! ## §4 Direct geometric G8 closure on `LpGeoCtx` (`E = ESTD V`) -/

/-- **Direct geometric closure of `dartStd4Box`** at `ctx.P = lpGeoPoint` when
`ctx.E = ESTD ctx.V` (HOL `y5_hi_std2`/`y6_hi_std2`/`y8_hi_std`/`y9_hi_std`,
no `hlpineq` or `hmain` needed). -/
theorem dartStd4Box_of_ctx (ctx : LpGeoCtx) (hE : ctx.E = ESTD ctx.V)
    {i : Nat} (hi : i ∈ dartKIdx ctx.gdata 4) :
    dartStd4Box ctx.gdata ctx.P i := by
  have hd1 : ctx.g (dk ctx.gdata 4 i) ∈ dart1OfFan ctx.V ctx.E :=
    ctx.g_mem_dart1 (ctx.dk_mem_darts hi)
  have hh0 : (2 : ℝ) * h0 = 2.52 := by show (2 : ℝ) * 1.26 = 2.52; norm_num
  have h5 : y5Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y5_hi_std2 ctx.hfan hE hd1; linarith
  have h6 : y6Fan (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y6_hi_std2 hE hd1; linarith
  have h8 : y8Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y8_hi_std ctx.hfan hE hd1; linarith
  have h9 : y9Fan ctx.V ctx.E (ctx.g (dk ctx.gdata 4 i)) ≤ (2.52 : ℝ) := by
    have := y9_hi_std ctx.hfan hE hd1; linarith
  exact ⟨h5, h6, h8, h9⟩


end Kepler.Text.LP.GeoCore.G8Box
