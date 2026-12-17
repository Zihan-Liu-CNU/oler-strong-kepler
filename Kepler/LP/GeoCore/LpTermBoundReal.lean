/-
  Kepler.Text.LP.GeoCore.LpTermBoundReal — Real-constant terminal soundness
  (`TermBound.sound_real`, DEF-FIX `lp-modelsatr`, lane
  `lp-hlp-modelsatr-deffix-w1`, 2026-12-08).

  Additive twin of `LpTermBBound.TermBound.sound` (`LpTermBBound.lean:424`):
  consumes `mSatRX P (modelOfReal T.g e.1 e.2)` via `RealEmit.rowValidOfReal`
  (instead of `rowValidOfDatXR`), dissolving U1 finding D1 (`piM`/`sol0M`
  truncation mismatch) at the exact unperturbed geometric point `lpGeoPoint`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.Farkas.TermBound
public import Kepler.LP.GeoCore.LpRealEmitBridge

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace Kepler.Text.LP.GeoCore.TermReal

open Kepler.Text.LP Kepler.Text.LP.G5 Kepler.LP
open Kepler.Text.LP.GeoCore.RealEmit

/-- **Terminal soundness from emitted-row satisfaction**: if a nonnegative real
point `P` satisfies `rowSatXR P (rowOfDatX T.g T.p e.1 e.2)` for every archived
instance `e ∈ T.insts` and reaches `12 ≤ Σ ln`, then the certified LP bound
`G < 12·D` yields `False`. -/
theorem TermBound.sound_of_rowSat (T : TermB) (tb : TermBound T)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7)
    (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (hpre : ∀ e ∈ T.insts, rowSatXR P (rowOfDatX T.g T.p e.1 e.2))
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar = T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : 12 ≤ lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))) :
    False := by
  have hcsl : tb.lp.cs.length = T.cols.length := by
    rw [tb.payload]
    simp [TermB.coreOfLit, TermB.coreOfLitW, TermB.cmOfMapped,
      List.length_map, List.length_range]
  have hxlen : (pointOf T P).length = tb.lp.cs.length := by
    simp [pointOf, List.length_map, List.length_range, hcsl]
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
    have hrwsat : rowSatXR P (rowOfDatX T.g T.p e.1 e.2) := hpre _ hm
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
    rw [tb.payload]
    unfold TermB.coreOfLit TermB.coreOfLitW
    rw [cmRowEvalR_eq_scatter T.lnObjCols T.cols.length
      (T.mapRows (TermB.litRowB T.p)) (T.rhsOf (TermB.litRowB T.p)) i (pointOf T P)
      (T.colOf rowDefX.1, rowDefX.2)]
    · rw [hmapped, hfun']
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
    · intro k hk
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
  have hdual := checkDualCMTF_soundR tb.lp tb.d tb.Y tb.D tb.G tb.check
    (pointOf T P) hxlen
    (fun j hj => by
      rw [pointOf_getD T P j (by rw [← hcsl]; exact hj)]
      exact hpos _)
    (fun i hi => hfeas i hi)
  have hobj : cmObjR tb.lp (pointOf T P)
      = lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x)))) := by
    rw [tb.payload]
    unfold TermB.coreOfLit
    rw [cmObjR_cmOfMapped_ln T P (TermB.litRowB T.p), hln, List.map_map]
    rfl
  rw [hobj] at hdual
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
  linarith

/-- **Real-constant terminal soundness (`TermBound.sound_real`)**:
Additive twin of `TermBound.sound` consuming exact true-real-constant model rows
`mSatRX P (modelOfReal T.g e.1 e.2)` via `RealEmit.rowValidOfReal` (0 rounding
mismatches for all `3 ≤ p ≤ 7` and all 226 `FamX` families). -/
theorem TermBound.sound_real (T : TermB) (tb : TermBound T)
    (hp : 3 ≤ T.p ∧ T.p ≤ 7)
    (P : LpVarX → ℝ) (hpos : ∀ v, 0 ≤ P v)
    (hpre : ∀ e ∈ T.insts, mSatRX P (modelOfReal T.g e.1 e.2))
    (hcols : ∀ e ∈ T.insts,
      ∀ t ∈ (rowOfDatX T.g T.p e.1 e.2).terms, t.1 ∈ T.cols)
    (hln : T.cols.filter TermB.isLnVar = T.g.elements.map (fun x => LpVarX.inl (LpVar.ln x)))
    (hmain : 12 ≤ lsumR (T.g.elements.map (fun x => P (LpVarX.inl (LpVar.ln x))))) :
    False :=
  TermBound.sound_of_rowSat T tb hp P hpos
    (fun e he => rowValidOfReal T.g T.p hp e.1 e.2 P hpos (hpre e he))
    hcols hln hmain


end Kepler.Text.LP.GeoCore.TermReal
