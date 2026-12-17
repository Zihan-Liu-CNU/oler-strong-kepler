/-
Cohesive submodule `Kepler.Text.Packing.PA21.Mcell2Split` (split from `PackingAuto21`).
-/
module

public import Kepler.Text.Packing.PA21.ConvexBisector
public import Kepler.Geom.WedgeVolume
public import Kepler.Geom.LuneVolume
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Matrix

/-! ## cell_params_d uniqueness kit → moved to PackingAuto20 (suite-move A′, 2026-10-09) -/

/-- HOL `INITIAL_SUBLIST_2` (TSKAJXY3.hl:868). -/
theorem INITIAL_SUBLIST_2 (ul : List V3) (h : ul.length = 4) :
    initialSublist [elV ul 0, elV ul 1] ul := by
  rcases ul with _ | ⟨a, t⟩
  · simp at h
  rcases t with _ | ⟨b, t⟩
  · simp at h
  rcases t with _ | ⟨c, t⟩
  · simp at h
  rcases t with _ | ⟨d, t⟩
  · simp at h
  · simp [initialSublist, elV]

/-- HOL `MCELL2_CELL_PARAMETERS_EXIST` (TSKAJXY3.hl:884; proved 2026-09-29
wave B1: `MCELL_CELL_PARAMETERS_D_EXIST` at `k = 2` with the pair as the
initial sublist, via `INITIAL_SUBLIST_2`). -/
theorem MCELL2_CELL_PARAMETERS_EXIST (V : Set V3) (ul : List V3) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hX : X = mcell2 V ul) (hb : barV V 3 ul)
    (hn : ¬nullSet X) : (cellParamsD V X [elV ul 0, elV ul 1]).1 = 2 := by
  refine MCELL_CELL_PARAMETERS_D_EXIST V ul [elV ul 0, elV ul 1] 2 X (by norm_num) hp hs
    ?_ hb (INITIAL_SUBLIST_2 ul (by simpa using hb.1)) hn
  rw [hX, BumpP4.MCELL2]

/-- HOL `MCELL2_PARAM_D_UL` (TSKAJXY3.hl:923; proved 2026-09-29 wave B1:
`MCELL_PARAM_D_UL` at `k = 2`). -/
theorem MCELL2_PARAM_D_UL (V : Set V3) (ul ul' vl : List V3) (X : Set V3)
    (hp : Packing V) (hs : saturated V) (hX : X = mcell2 V ul) (hb : barV V 3 ul)
    (hn : ¬nullSet X) (his : initialSublist ul' ul)
    (hvl : vl = (cellParamsD V X ul').2) :
    X = mcell2 V vl ∧ barV V 3 vl ∧ initialSublist ul' vl := by
  have hres := MCELL_PARAM_D_UL V ul ul' vl X 2 (by norm_num) hp hs hX hb hn his hvl
  rw [BumpP4.MCELL2]
  exact hres

/-- HOL `MCELL2_DIHX` (TSKAJXY3.hl:936; proved 2026-09-29 wave B1: the
`cellParamsD` witness at `k = 2` has the same first two entries and, by the
cell-rigidity kit (`MCELL_ID_MXI_2` / `MCELL_ID_OMEGA_LIST_N`, PA15), the
same `mxi` and `omega_list_n 3`, so `dihX` folds back to `dihu2 V ul`). -/
theorem MCELL2_DIHX (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    dihX V X (elV ul 0, elV ul 1) =
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) := by
  have hq1 : (cellParamsD V X [elV ul 0, elV ul 1]).1 = 2 :=
    MCELL2_CELL_PARAMETERS_EXIST V ul X hp hs hX hb hn
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [elV ul 0, elV ul 1] p.2 := ⟨(2, ul), by norm_num, hb,
    by rw [hX, BumpP4.MCELL2], INITIAL_SUBLIST_2 ul (by simpa using hb.1)⟩
  have heps := Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [elV ul 0, elV ul 1] p.2) hex
  have hb1 : barV V 3 (cellParamsD V X [elV ul 0, elV ul 1]).2 := heps.2.1
  have heq1 : (cellParamsD V X [elV ul 0, elV ul 1]).1 = 2 := hq1
  have hinit : initialSublist [elV ul 0, elV ul 1]
      (cellParamsD V X [elV ul 0, elV ul 1]).2 := heps.2.2.2
  -- the witness list starts with the same two points
  have hpre : elV (cellParamsD V X [elV ul 0, elV ul 1]).2 0 = elV ul 0 ∧
      elV (cellParamsD V X [elV ul 0, elV ul 1]).2 1 = elV ul 1 := by
    obtain ⟨yl, hy⟩ := hinit
    rw [hy]
    exact ⟨by simp [elV, List.getD_append], by simp [elV, List.getD_append]⟩
  have hXw : X = mcell (cellParamsD V X [elV ul 0, elV ul 1]).1
      V (cellParamsD V X [elV ul 0, elV ul 1]).2 := heps.2.2.1
  have hXe : mcell 2 V (cellParamsD V X [elV ul 0, elV ul 1]).2 = mcell 2 V ul := by
    have h5 : mcell (cellParamsD V X [elV ul 0, elV ul 1]).1
        V (cellParamsD V X [elV ul 0, elV ul 1]).2
        = mcell 2 V (cellParamsD V X [elV ul 0, elV ul 1]).2 :=
      congrArg (fun i : ℕ => mcell i V (cellParamsD V X [elV ul 0, elV ul 1]).2) heq1
    exact Eq.trans h5.symm (Eq.trans hXw.symm (Eq.trans hX (BumpP4.MCELL2 V ul)))
  have hd : ¬nullSet (mcell 2 V (cellParamsD V X [elV ul 0, elV ul 1]).2) := by
    rw [hXe]
    intro hc
    exact hn (by rw [hX]; exact hc)
  have hI := (MCELL_ID_OMEGA_LIST_N V 2 2 (cellParamsD V X [elV ul 0, elV ul 1]).2 ul hp hs
    hb1 hb hXe hd (by simp) (by simp)).2 3 (by omega)
  have hM := MCELL_ID_MXI_2 V 2 2 (cellParamsD V X [elV ul 0, elV ul 1]).2 ul hp hs
    hb1 hb hXe hd (by simp) (by simp)
  rw [dihX, if_neg hn]
  simp only [hq1, if_true, dihu2]
  have final : dihV (elV (cellParamsD V X [elV ul 0, elV ul 1]).2 0)
        (elV (cellParamsD V X [elV ul 0, elV ul 1]).2 1)
        (mxi V (cellParamsD V X [elV ul 0, elV ul 1]).2)
        (omegaListN V (cellParamsD V X [elV ul 0, elV ul 1]).2 3)
      = dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) := by
    rw [hpre.1, hpre.2, hM, hI]
  exact final

/-- HOL `BIS_LE_INTER` (TSKAJXY3.hl:978). -/
theorem BIS_LE_INTER (u0 u1 : V3) : bisLe u0 u1 ∩ bisLe u1 u0 = bis u0 u1 := by
  ext x
  simp only [Set.mem_inter_iff, bisLe, bis, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 h2
  · intro h
    exact ⟨le_of_eq h, le_of_eq h.symm⟩

/-- HOL `BIS_LE_UNION` (TSKAJXY3.hl:987). -/
theorem BIS_LE_UNION (u0 u1 : V3) : bisLe u0 u1 ∪ bisLe u1 u0 = Set.univ := by
  ext x
  cases le_total (dist x u0) (dist x u1) with
  | inl h => simp [bisLe, h]
  | inr h => simp [bisLe, h]

/-- squares agree iff values agree, for nonneg reals. -/
private theorem p21_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b ↔ a ^ 2 = b ^ 2 := by
  constructor
  · intro h; rw [h]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [h, hlt, ha]
    · nlinarith [h, hgt, hb]

/-- HOL `BIS_HYPERPLANE` (TSKAJXY3.hl:996; proved: the bisector is the
level set of the doubled axis functional — pure inner-product algebra,
PA5's `bis_mem_eq` pivoted into the hyperplane form). -/
theorem BIS_HYPERPLANE (u0 u1 : V3) :
    bis u0 u1 = {p : V3 | ((2:ℝ) • (u0 - u1)) ⬝ᵥ p = (u0 - u1) ⬝ᵥ (u0 + u1)} := by
  have hnorm : ∀ w : V3, ‖w‖ ^ 2 = w ⬝ᵥ w := by
    intro w; rw [← inner_eq_dot w w, real_inner_self_eq_norm_sq]
  have key : ∀ p : V3, ‖p - u0‖ ^ 2 = ‖p - u1‖ ^ 2 ↔
      2 * ((u0 - u1) ⬝ᵥ p) = u0 ⬝ᵥ u0 - u1 ⬝ᵥ u1 := by
    intro p
    have hA := norm_sub_sq_real (x := p) (y := u0)
    have hB := norm_sub_sq_real (x := p) (y := u1)
    rw [← real_inner_comm p u0, inner_eq_dot u0 p, hnorm u0] at hA
    rw [← real_inner_comm p u1, inner_eq_dot u1 p, hnorm u1] at hB
    rw [p21_sub_dot_whole u0 u1 p]
    constructor <;> intro h <;> linarith
  have hsplit : (u0 - u1) ⬝ᵥ (u0 + u1) = u0 ⬝ᵥ u0 - u1 ⬝ᵥ u1 := by
    rw [p21_dot_add_whole, p21_sub_dot_whole, p21_sub_dot_whole,
      p21_dot_comm u1 u0, p21_dot_comm u0 u1]
    ring
  ext p
  show dist p u0 = dist p u1 ↔ ((2:ℝ) • (u0 - u1)) ⬝ᵥ p = (u0 - u1) ⬝ᵥ (u0 + u1)
  rw [p21_smul_dot 2 (u0 - u1) p, hsplit, dist_eq_norm, dist_eq_norm,
    p21_sq_eq (norm_nonneg (p - u0)) (norm_nonneg (p - u1))]
  exact key p

/-- HOL `MCELL2_INTER_BIS_LE_MEASURABLE` (TSKAJXY3.hl:1007; proved: an
`mcell` is measurable (MEASURABLE_MCELL) and `bis_le` is a closed
half-space, hence Borel). -/
theorem MCELL2_INTER_BIS_LE_MEASURABLE (u0 u1 : V3) (V : Set V3) (X : Set V3)
    (ul : List V3) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hX : X = mcell2 V ul) : MeasurableSet (X ∩ bisLe u0 u1) := by
  have hXm : MeasurableSet X := by
    rw [hX]
    exact MEASURABLE_MCELL V ul 2 hs hp hb
  refine hXm.inter ?_
  show MeasurableSet {x : V3 | dist x u0 ≤ dist x u1}
  exact (isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)).measurableSet

/-- pushed-coercion form of `p21_smul_dot` against a subtracted right
argument (elaborated `⬝ᵥ` on `V3` reduces `ofLp` through `-`). -/
private theorem p21_smul_dotP (t : ℝ) (a b c : V3) :
    (t • a).ofLp ⬝ᵥ (b.ofLp - c.ofLp)
      = t * ((a.ofLp ⬝ᵥ b.ofLp) - (a.ofLp ⬝ᵥ c.ofLp)) := by
  rw [show WithLp.ofLp b - WithLp.ofLp c = WithLp.ofLp (b - c) from
    (WithLp.ofLp_sub 2 b c).symm, p21_smul_dot t a (b - c), WithLp.ofLp_sub 2 b c,
    p21_dot_sub_whole a b c]

/-- HOL `RCONE_GT_SCALE` (TSKAJXY3.hl:597; proved: strict-cone membership is
positively homogeneous along rays from the apex). -/
theorem RCONE_GT_SCALE (u0 u1 u : V3) (a t : ℝ) (ht : 0 < t)
    (h : u0 + u ∈ rconeGt u0 u1 a) : u0 + t • u ∈ rconeGt u0 u1 a := by
  have hmem := h
  unfold rconeGt at hmem
  rw [Set.mem_setOf_eq] at hmem
  rw [show u0 + u - u0 = u from by abel, dist_eq_norm,
    show u0 + u - u0 = u from by abel] at hmem
  unfold rconeGt
  rw [Set.mem_setOf_eq]
  rw [show u0 + t • u - u0 = t • u from by abel, p21_smul_dotP t u u1 u0,
    dist_eq_norm, show u0 + t • u - u0 = t • u from by abel, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht]
  have hdot := p21_dot_sub_whole u u1 u0
  rw [← hdot, gt_iff_lt]
  have h2 : t * ‖u‖ * dist u1 u0 * a < t * (u.ofLp ⬝ᵥ (u1.ofLp - u0.ofLp)) := by
    have h := mul_lt_mul_of_pos_left hmem ht
    have hEq : t * (‖u‖ * dist u1 u0 * a) = t * ‖u‖ * dist u1 u0 * a := by ring
    linarith
  exact h2

/-- `cos ∘ arcV` as the normalized dot product (Cauchy-Schwarz via
`abs_real_inner_le_norm` + `inner_eq_dot`).  The degenerate denominator is
harmless: both dot and fraction vanish there. -/
private theorem p21_cos_arcV (u v x : V3) :
    Real.cos (arcV u v x) = ((v - u) ⬝ᵥ (x - u)) / (dist v u * dist x u) := by
  have hcs : |((v - u) ⬝ᵥ (x - u) : ℝ)| ≤ dist v u * dist x u := by
    have h1 := abs_real_inner_le_norm (x := v - u) (y := x - u)
    rw [inner_eq_dot, ← dist_eq_norm, ← dist_eq_norm] at h1
    exact h1
  have hnum0 : dist v u * dist x u = 0 → ((v - u) ⬝ᵥ (x - u) : ℝ) = 0 := by
    intro h0
    rw [← inner_eq_dot]
    rcases mul_eq_zero.1 h0 with h | h
    · simp [show v = u from dist_eq_zero.1 h]
    · simp [show x = u from dist_eq_zero.1 h]
  unfold arcV
  rcases eq_or_ne (dist v u * dist x u) 0 with h0 | h0
  · rw [h0, hnum0 h0, div_zero]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  · have hpos : 0 < dist v u * dist x u :=
      lt_of_le_of_ne (mul_nonneg dist_nonneg dist_nonneg) (Ne.symm h0)
    have hbound : |(v - u) ⬝ᵥ (x - u) / (dist v u * dist x u)| ≤ 1 := by
      rw [abs_div, abs_of_pos hpos]
      exact (div_le_one hpos).2 hcs
    exact Real.cos_arccos (abs_le.1 hbound).1 (abs_le.1 hbound).2

/-- HOL `RCONE_GE_COS` (TSKAJXY3.hl:1067; proved: the closed cone is the apex
plus the `cos ≥ a` region of `arcV` — `p21_cos_arcV` + sign bookkeeping on
the positive denominator). -/
theorem RCONE_GE_COS (u v : V3) (a : ℝ) (huv : u ≠ v) :
    rconeGe u v a = {u} ∪ {x : V3 | a ≤ Real.cos (arcV u v x)} := by
  have hduv : 0 < dist u v := dist_pos.2 huv
  ext x
  by_cases hx : x = u
  · rw [hx]
    refine ⟨fun _ => Set.mem_union_left _ rfl, fun _ => ?_⟩
    show (u - u) ⬝ᵥ (v - u) ≥ dist u u * dist v u * a
    rw [sub_self, dist_self, ← inner_eq_dot, inner_zero_left, zero_mul, zero_mul]
  · have hden : 0 < dist u v * dist x u :=
      mul_pos hduv (dist_pos.2 (fun hh => hx hh))
    have hden2 : 0 < dist v u * dist x u := by
      rw [dist_comm]
      exact hden
    constructor
    · intro hmem
      unfold rconeGe at hmem
      rw [Set.mem_setOf_eq] at hmem
      try rw [← WithLp.ofLp_sub 2 v u] at hmem
      rw [p21_dot_comm (x - u) (v - u), WithLp.ofLp_sub 2 x u, dist_comm v u] at hmem
      refine Set.mem_union_right _ ?_
      rw [Set.mem_setOf_eq, p21_cos_arcV u v x, le_div_iff₀ hden2]
      have hEq : a * (dist v u * dist x u) = dist x u * dist u v * a := by
        rw [dist_comm v u]; ring
      linarith [hEq, hmem]
    · intro hmem
      rcases (Set.mem_union _ _ _).1 hmem with heq | hle
      · exact absurd heq hx
      · unfold rconeGe
        rw [Set.mem_setOf_eq]
        try rw [← WithLp.ofLp_sub 2 v u]
        rw [p21_dot_comm (x - u) (v - u), WithLp.ofLp_sub 2 x u, dist_comm v u]
        rw [Set.mem_setOf_eq] at hle
        rw [p21_cos_arcV u v x, le_div_iff₀ hden2] at hle
        have hEq : a * (dist v u * dist x u) = dist x u * dist u v * a := by
          rw [dist_comm v u]; ring
        linarith [hEq, hle]

/-- Multiplied form of `p21_cos_arcV` (denominator-safe). -/
private theorem p21_cos_arcV_mul (u v x : V3) :
    dist v u * dist x u * Real.cos (arcV u v x) = ((v - u) ⬝ᵥ (x - u) : ℝ) := by
  rcases eq_or_ne (dist v u * dist x u) 0 with h0 | h0
  · rw [h0, zero_mul, ← inner_eq_dot]
    rcases mul_eq_zero.1 h0 with h | h
    · simp [show v = u from dist_eq_zero.1 h]
    · simp [show x = u from dist_eq_zero.1 h]
  · rw [p21_cos_arcV u v x, mul_comm]
    exact div_mul_cancel₀ _ h0

/-- Inner-product form of `p21_cos_arcV_mul`. -/
private theorem p21_cos_arcV_inner (u v x : V3) :
    dist v u * dist x u * Real.cos (arcV u v x) = inner ℝ (v - u) (x - u) := by
  rw [inner_eq_dot]
  exact p21_cos_arcV_mul u v x

/-- HOL `DIST_LAW_OF_COS_ALT` (TSKAJXY3.hl:1093; proved: `norm_sub_sq_real`
+ `p21_cos_arcV_inner` — holds verbatim including the degenerate junk cases,
since `cos (arcV)` vanishes there together with the dot). -/
theorem DIST_LAW_OF_COS_ALT (u v w : V3) :
    dist v w ^ 2 =
      dist u v ^ 2 + dist u w ^ 2 - 2 * dist u v * dist u w * Real.cos (arcV u v w) := by
  have hsplit : ‖v - w‖ ^ 2 = ‖v - u‖ ^ 2 + ‖w - u‖ ^ 2 - 2 * inner ℝ (v - u) (w - u) := by
    have h1 := norm_sub_sq_real (x := v - u) (y := w - u)
    rw [show (v - u) - (w - u) = v - w from by abel] at h1
    linarith
  have hkey : (2:ℝ) * dist u v * dist u w * Real.cos (arcV u v w) =
      2 * inner ℝ (v - u) (w - u) := by
    rw [dist_comm u v, dist_comm u w, ← p21_cos_arcV_inner]
    ring
  have e1 : ‖v - w‖ = dist v w := dist_eq_norm v w
  have e2 : ‖u - v‖ = dist u v := dist_eq_norm u v
  have e3 : ‖u - w‖ = dist u w := dist_eq_norm u w
  rw [hkey, ← e1, ← e2, ← e3, norm_sub_rev u v, norm_sub_rev u w]
  linarith [hsplit]

/-- HOL `ATN_DIV` (TSKAJXY3.hl:1103). -/
theorem ATN_DIV (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.arctan (x / y) = Real.pi / 2 - Real.arctan (y / x) := by
  have hyx : 0 < y / x := div_pos hy hx
  have h := Real.arctan_inv_of_pos hyx
  rw [← h]
  congr 1
  field_simp

/-- HOL `REAL_DIV_NEG` (TSKAJXY3.hl:1119). -/
theorem REAL_DIV_NEG (x y : ℝ) : x / -y = -(x / y) := by
  field_simp

/-- HOL `ATN2_Y_NEG` (TSKAJXY3.hl:1128), for the `atn2` of
PackingAuto20.lean:66. -/
theorem ATN2_Y_NEG (x y : ℝ) (hy : y < 0) :
    atn2 x y = -(Real.pi / 2) - Real.arctan (x / y) := by
  have hynonneg : 0 ≤ |y| := abs_nonneg y
  by_cases habs : |y| < x
  · rw [atn2, if_pos habs]
    have hx : 0 < x := by linarith
    have hyn : y / x < 0 := div_neg_of_neg_of_pos hy hx
    have hinv := Real.arctan_inv_of_neg hyn
    have hinv' : (y / x)⁻¹ = x / y := by
      field_simp
    rw [hinv'] at hinv
    linarith
  · rw [atn2, if_neg habs, if_neg (by linarith), if_pos hy]

/-- A hyperplane `{p | c ⬝ᵥ p = d}` with `c ≠ 0` is Lebesgue-null: it is the
strict affine subspace `p₀ + ker(p ↦ c ⬝ᵥ p)` (Measure.addHaar_affineSubspace). -/
private theorem p21_hyperplane_null (c : V3) (hc : c ≠ 0) (d : ℝ) :
    volume {p : V3 | c ⬝ᵥ p = d} = 0 := by
  have hcc : (0:ℝ) < c ⬝ᵥ c := by
    rw [← inner_eq_dot c c, real_inner_self_eq_norm_sq]
    nlinarith [norm_pos_iff.2 hc]
  have hK : (c ⬝ᵥ c : ℝ) ≠ 0 := ne_of_gt hcc
  have hp0 : c ⬝ᵥ ((d / (c ⬝ᵥ c)) • c) = d := by
    rw [p21_dot_smul]
    exact div_mul_cancel₀ _ hK
  set K : Submodule ℝ V3 :=
    { carrier := {p : V3 | c ⬝ᵥ p = 0}
      add_mem' := by
        intro a b ha hb
        have ha' : (c ⬝ᵥ a : ℝ) = 0 := ha
        have hb' : (c ⬝ᵥ b : ℝ) = 0 := hb
        show (c ⬝ᵥ (a + b) : ℝ) = 0
        rw [p21_dot_add_whole]
        linarith
      zero_mem' := by
        show (c ⬝ᵥ (0 : V3) : ℝ) = 0
        rw [← inner_eq_dot, inner_zero_right]
      smul_mem' := by
        intro t a ha
        have ha' : (c ⬝ᵥ a : ℝ) = 0 := ha
        show (c ⬝ᵥ (t • a) : ℝ) = 0
        rw [p21_dot_smul, ha', mul_zero] } with hKdef
  have hKne : K ≠ ⊤ := by
    intro hKtop
    apply hcc.ne'
    have hcin : c ∈ K := by rw [hKtop]; exact Submodule.mem_top
    exact hcin
  have hAffNe : (AffineSubspace.mk' ((d / (c ⬝ᵥ c)) • c) K) ≠ ⊤ := by
    intro h
    exact hKne (by rw [← AffineSubspace.direction_mk' ((d / (c ⬝ᵥ c)) • c) K, h,
      AffineSubspace.direction_top])
  have hset : {p : V3 | c ⬝ᵥ p = d} =
      ((AffineSubspace.mk' ((d / (c ⬝ᵥ c)) • c) K : AffineSubspace ℝ V3) : Set V3) := by
    ext p
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    constructor
    · intro hmem
      show (p - (d / (c ⬝ᵥ c)) • c : V3) ∈ K
      have h2 : (c ⬝ᵥ (p - (d / (c ⬝ᵥ c)) • c) : ℝ) = 0 := by
        rw [p21_dot_sub_whole, p21_dot_smul, div_mul_cancel₀ _ hK]
        have h1 : (c ⬝ᵥ p : ℝ) = d := hmem
        linarith
      exact h2
    · intro h2
      have h3 : (c ⬝ᵥ (p - (d / (c ⬝ᵥ c)) • c) : ℝ) = 0 := h2
      rw [p21_dot_sub_whole, p21_dot_smul, div_mul_cancel₀ _ hK] at h3
      have h1 : (c ⬝ᵥ p : ℝ) = d := by linarith
      exact h1
  rw [hset]
  exact MeasureTheory.Measure.addHaar_affineSubspace volume _ hAffNe

/-- HOL `RCONE_PAIR` (TSKAJXY3.hl:1153; proved: coordinate-free quadratic
algebra — the bisector half gives `2A ≤ ‖v-u‖²`, the cone half
`A ≥ t·‖v-u‖·‖x-u‖`, and `t ≤ 1` closes the squared comparison). -/
theorem RCONE_PAIR (u v : V3) (t : ℝ) (huv : u ≠ v) (ht : 0 < t) (ht1 : t ≤ 1) :
    rconeGe u v t ∩ bisLe u v ⊆ rconeGe v u t := by
  intro x hx
  obtain ⟨hcone, hbis⟩ := hx
  have hcone0 := hcone
  unfold rconeGe at hcone0
  rw [Set.mem_setOf_eq, dist_comm v u] at hcone0
  have hbis' : dist x u ≤ dist x v := hbis
  have hdpos : 0 < dist u v := dist_pos.2 huv
  -- atoms: A := (x-u)·(v-u), B := (x-v)·(u-v), D := ‖v-u‖²
  set A := (x - u) ⬝ᵥ (v - u) with hAdef
  set B := (x - v) ⬝ᵥ (u - v) with hBdef
  set D := (v - u) ⬝ᵥ (v - u) with hDdef
  have hconeA : dist x u * dist u v * t ≤ A := by
    rw [hAdef]
    exact hcone0
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ dist x u * dist u v * t :=
      mul_nonneg (mul_nonneg dist_nonneg (le_of_lt hdpos)) (le_of_lt ht)
    linarith [hconeA, h1]
  have hBexp : B = v ⬝ᵥ v - (u ⬝ᵥ v) - (x ⬝ᵥ v) + (x ⬝ᵥ u) := by
    rw [hBdef, p21_sub_dot_whole, p21_dot_sub_whole, p21_dot_sub_whole, p21_dot_comm v u]
    ring
  have hAexp : A = u ⬝ᵥ u - (u ⬝ᵥ v) - (x ⬝ᵥ u) + (x ⬝ᵥ v) := by
    rw [hAdef, p21_sub_dot_whole, p21_dot_sub_whole, p21_dot_sub_whole]
    ring
  have hDexp : D = v ⬝ᵥ v - 2 * (u ⬝ᵥ v) + u ⬝ᵥ u := by
    rw [hDdef, p21_sub_dot_whole, p21_dot_sub_whole, p21_dot_sub_whole, p21_dot_comm v u]
    ring
  have hBD : B = D - A := by
    rw [hBexp, hAexp, hDexp]
    ring
  -- norm-squared dictionary
  have hd2 : dist u v * dist u v = D := by
    have h1 : dist u v = ‖u - v‖ := dist_eq_norm u v
    have h2 := norm_sub_sq_real u v
    have h3 : ‖u‖ ^ 2 = u ⬝ᵥ u := by rw [← inner_eq_dot u u, real_inner_self_eq_norm_sq]
    have h4 : ‖v‖ ^ 2 = v ⬝ᵥ v := by rw [← inner_eq_dot v v, real_inner_self_eq_norm_sq]
    have h5 : inner ℝ u v = (u ⬝ᵥ v : ℝ) := inner_eq_dot u v
    rw [← sq, h1, h2, h3, h4, h5, hDexp]
    ring
  have hL2 : dist x u * dist x u = x ⬝ᵥ x - 2 * (x ⬝ᵥ u) + u ⬝ᵥ u := by
    have h1 : dist x u = ‖x - u‖ := dist_eq_norm x u
    have h2 := norm_sub_sq_real x u
    have h3 : ‖x‖ ^ 2 = x ⬝ᵥ x := by rw [← inner_eq_dot x x, real_inner_self_eq_norm_sq]
    have h4 : ‖u‖ ^ 2 = u ⬝ᵥ u := by rw [← inner_eq_dot u u, real_inner_self_eq_norm_sq]
    have h5 : inner ℝ x u = (x ⬝ᵥ u : ℝ) := inner_eq_dot x u
    rw [← sq, h1, h2, h3, h4, h5]
  have hM2 : dist x v * dist x v = x ⬝ᵥ x - 2 * (x ⬝ᵥ v) + v ⬝ᵥ v := by
    have h1 : dist x v = ‖x - v‖ := dist_eq_norm x v
    have h2 := norm_sub_sq_real x v
    have h3 : ‖x‖ ^ 2 = x ⬝ᵥ x := by rw [← inner_eq_dot x x, real_inner_self_eq_norm_sq]
    have h4 : ‖v‖ ^ 2 = v ⬝ᵥ v := by rw [← inner_eq_dot v v, real_inner_self_eq_norm_sq]
    have h5 : inner ℝ x v = (x ⬝ᵥ v : ℝ) := inner_eq_dot x v
    rw [← sq, h1, h2, h3, h4, h5]
  -- bisector half: 2A ≤ D
  have h2lin : 2 * A ≤ D := by
    rw [hAexp, hDexp]
    have hLL : dist x u * dist x u ≤ dist x v * dist x v :=
      mul_self_le_mul_self dist_nonneg hbis'
    linarith [hM2, hL2, hLL]
  have hDAA : 0 ≤ D - A := by linarith
  have hBDA : D - A ≤ B := by rw [hBD]
  have hB0 : 0 ≤ B := by linarith
  have hBDsq : (D - A) * (D - A) ≤ B * B := mul_self_le_mul_self hDAA hBDA
  -- quadratic close
  have ht2 : t * t ≤ 1 := by
    have h : t * t ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 (le_of_lt ht)
    linarith
  have htuv : (t * dist u v) * (t * dist u v) ≤ D := by
    have h1 : (t * dist u v) * (t * dist u v) = (t * t) * (dist u v * dist u v) := by
      ring
    have h2 : (t * t) * (dist u v * dist u v) ≤ dist u v * dist u v := by
      have h3 : 0 ≤ dist u v * dist u v := by positivity
      have h4 := mul_le_mul_of_nonneg_right ht2 h3
      rwa [one_mul] at h4
    rw [h1]
    linarith [h2, hd2]
  have hM2le : dist x v * dist x v ≤ dist x u * dist x u + (D - 2 * A) := by
    have hdiff : dist x v * dist x v - dist x u * dist x u = D - 2 * A := by
      rw [hM2, hL2, hDexp, hAexp]
      ring
    linarith
  have hLscale : dist x u * dist x u * ((t * dist u v) * (t * dist u v)) ≤ A * A := by
    have hmono : dist x u * (t * dist u v) = dist x u * dist u v * t := by ring
    have hnn : 0 ≤ dist x u * (t * dist u v) :=
      mul_nonneg dist_nonneg (mul_nonneg (le_of_lt ht) (le_of_lt hdpos))
    have h1 : dist x u * (t * dist u v) * (dist x u * (t * dist u v)) ≤ A * A := by
      have h2 : dist x u * (t * dist u v) ≤ A := by rw [hmono]; exact hconeA
      exact mul_le_mul h2 h2 hnn hA0
    have h2eq : dist x u * dist x u * ((t * dist u v) * (t * dist u v)) =
        dist x u * (t * dist u v) * (dist x u * (t * dist u v)) := by ring
    rw [h2eq]
    exact h1
  have hP2 : (D - 2 * A) * ((t * dist u v) * (t * dist u v)) ≤
      (D - A) * (D - A) - A * A := by
    have hD2A0 : 0 ≤ D - 2 * A := by linarith
    have e1 : (D - 2 * A) * ((t * dist u v) * (t * dist u v)) ≤ (D - 2 * A) * D :=
      mul_le_mul_of_nonneg_left htuv hD2A0
    have e2 : (D - 2 * A) * D ≤ (D - A) * (D - A) - A * A := by
      have h4 : (D - A) * (D - A) = D * D - 2 * A * D + A * A := by ring
      have h5 : (D - 2 * A) * D = D * D - 2 * A * D := by ring
      rw [h4, h5]
      linarith
    exact le_trans e1 e2
  have hM2scale : dist x v * dist x v * ((t * dist u v) * (t * dist u v)) ≤
      dist x u * dist x u * ((t * dist u v) * (t * dist u v)) +
        (D - 2 * A) * ((t * dist u v) * (t * dist u v)) := by
    have him := mul_le_mul_of_nonneg_right hM2le
      (mul_nonneg (mul_nonneg (le_of_lt ht) (le_of_lt hdpos))
        (mul_nonneg (le_of_lt ht) (le_of_lt hdpos)))
    rw [add_mul] at him
    exact him
  have hchain : (dist x v * dist u v * t) * (dist x v * dist u v * t) ≤ B * B := by
    have hsqeq : (dist x v * dist u v * t) * (dist x v * dist u v * t) =
        dist x v * dist x v * ((t * dist u v) * (t * dist u v)) := by ring
    rw [hsqeq]
    linarith [hM2scale, hLscale, hP2, hBDsq]
  have hnonneg : 0 ≤ dist x v * dist u v * t :=
    mul_nonneg (mul_nonneg dist_nonneg (le_of_lt hdpos)) (le_of_lt ht)
  have hfinal : dist x v * dist u v * t ≤ B :=
    (mul_self_le_mul_self_iff hnonneg hB0).2 hchain
  unfold rconeGe
  rw [Set.mem_setOf_eq]
  exact hfinal

/-- HOL `MCELL2_HL_LT_SQRT2` (TSKAJXY3.hl:1678; ported 2026-09-29 wave B1 —
was missing from the skeleton AND the NEEDS list (scout §5.1); one-line
by-contradiction from the `mcell2` definition: a failed side condition makes
the cell empty, hence null). -/
theorem MCELL2_HL_LT_SQRT2 (V : Set V3) (ul : List V3) (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    hl (truncateSimplex 1 ul) < Real.sqrt 2 := by
  by_contra hge
  refine hn (by rw [mcell2, if_neg (fun hc => hge hc.1)]; exact measure_empty)

theorem MCELL2_SPLIT (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    X ∩ bisLe (elV ul 0) (elV ul 1) =
      rconeGe (elV ul 0) (elV ul 1) (hl (truncateSimplex 1 ul) / Real.sqrt 2) ∩
        affGe {elV ul 0, elV ul 1} {mxi V ul, omegaListN V ul 3} ∩
          bisLe (elV ul 0) (elV ul 1) := by
  have huv : elV ul 0 ≠ elV ul 1 := fun heq =>
    hn (by rw [hX]; exact p21_mcell2_uv_null V ul heq)
  have hlt := MCELL2_HL_LT_SQRT2 V ul hs hp hb (by rw [← hX]; exact hn)
  have hpos := BARV_IMP_HL_1_POS_LT V ul hs hp hb
  have hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
    refine ⟨hlt, ?_⟩
    by_contra hge
    refine hn ?_
    rw [hX, mcell2, if_neg (fun hc => hge hc.2)]
    exact measure_empty
  have h1 : 0 < hl (truncateSimplex 1 ul) / Real.sqrt 2 :=
    div_pos hpos (Real.sqrt_pos.mpr (by norm_num))
  have h2 : hl (truncateSimplex 1 ul) / Real.sqrt 2 ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (le_trans (le_of_lt hlt) (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2)))
  have hcent : hdV ul = elV ul 0 ∧ hdV ul.tail = elV ul 1 := by
    cases ul with
    | nil => exact absurd hb.1 (by simp)
    | cons a t =>
      cases t with
      | nil => exact absurd hb.1 (by simp)
      | cons b t => exact ⟨rfl, rfl⟩
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [Set.mem_inter_iff] at hx
    obtain ⟨hxX, hxb⟩ := hx
    rw [hX, mcell2, if_pos hcond, hcent.1, hcent.2, Set.mem_inter_iff,
      Set.mem_inter_iff] at hxX
    obtain ⟨hcc, f2, hfin2, hxw, hxb'⟩ := hxX
    obtain ⟨hc1, hc2⟩ := hcc
    refine And.intro (And.intro hc1 ⟨f2, hfin2, hxw, hxb'⟩) hxb
  · intro x hx
    rw [Set.mem_inter_iff] at hx
    obtain ⟨hxAB, hxb⟩ := hx
    rw [Set.mem_inter_iff] at hxAB
    obtain ⟨hc1, hxw⟩ := hxAB
    rw [hX, mcell2, if_pos hcond, hcent.1, hcent.2]
    refine And.intro (And.intro (And.intro hc1 ?_) hxw) hxb
    exact RCONE_PAIR (elV ul 0) (elV ul 1) (hl (truncateSimplex 1 ul) / Real.sqrt 2)
      huv h1 h2 ⟨hc1, hxb⟩

theorem MCELL2_VOL_SPLIT (V X : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hb : barV V 3 ul) (hX : X = mcell2 V ul) (hn : ¬nullSet X) :
    volume.real X = volume.real (X ∩ bisLe (elV ul 0) (elV ul 1)) +
      volume.real (X ∩ bisLe (elV ul 1) (elV ul 0)) := by
  have huv : elV ul 0 ≠ elV ul 1 := fun heq =>
    hn (by rw [hX]; exact p21_mcell2_uv_null V ul heq)
  have hXm : MeasurableSet X := by rw [hX]; exact MEASURABLE_MCELL V ul 2 hs hp hb
  have hA : MeasurableSet (X ∩ bisLe (elV ul 0) (elV ul 1)) :=
    MCELL2_INTER_BIS_LE_MEASURABLE (elV ul 0) (elV ul 1) V X ul hp hs hb hX
  have hB : MeasurableSet (X ∩ bisLe (elV ul 1) (elV ul 0)) :=
    MCELL2_INTER_BIS_LE_MEASURABLE (elV ul 1) (elV ul 0) V X ul hp hs hb hX
  have hc : (2:ℝ) • ((elV ul 0 : V3) - elV ul 1) ≠ 0 := by
    intro hz
    apply huv
    apply sub_eq_zero.mp
    have h5 : ‖(2:ℝ) • ((elV ul 0 : V3) - elV ul 1)‖ = 2 * ‖(elV ul 0 : V3) - elV ul 1‖ := by
      rw [norm_smul]; simp
    rw [hz, norm_zero] at h5
    exact norm_eq_zero.mp (by linarith)
  have hnullbis : volume (bis (elV ul 0) (elV ul 1)) = 0 := by
    rw [BIS_HYPERPLANE]
    exact p21_hyperplane_null ((2:ℝ) • ((elV ul 0 : V3) - elV ul 1)) hc _
  have hDm : MeasurableSet (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) :=
    hXm.inter (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet
  have hdis : Disjoint (X ∩ bisLe (elV ul 0) (elV ul 1))
      (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) := by
    refine Set.disjoint_left.mpr fun x hx => ?_
    rw [Set.mem_inter_iff] at hx
    obtain ⟨haX, hble⟩ := hx
    intro hx2
    rw [Set.mem_inter_iff] at hx2
    obtain ⟨_, hdst⟩ := hx2
    simp only [bisLe, Set.mem_setOf_eq] at hble
    simp only [Set.mem_setOf_eq] at hdst
    exfalso
    linarith
  have hcover : X ⊆ (X ∩ bisLe (elV ul 0) (elV ul 1)) ∪
      (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) := by
    intro x hx
    by_cases hlt : dist x (elV ul 1) < dist x (elV ul 0)
    · exact Or.inr
        ((Set.mem_inter_iff (x := x) (a := X)
            (b := {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)})).mpr ⟨hx, hlt⟩)
    · exact Or.inl
        ((Set.mem_inter_iff (x := x) (a := X) (b := bisLe (elV ul 0) (elV ul 1))).mpr
          ⟨hx, le_of_not_gt hlt⟩)
  have hDsubB : X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}
      ⊆ X ∩ bisLe (elV ul 1) (elV ul 0) := by
    intro x hx
    rw [Set.mem_inter_iff] at hx
    obtain ⟨hxX, hxd⟩ := hx
    have hle : dist x (elV ul 1) ≤ dist x (elV ul 0) := le_of_lt hxd
    exact (Set.mem_inter_iff (x := x) (a := X) (b := bisLe (elV ul 1) (elV ul 0))).mpr
      ⟨hxX, hle⟩
  have hBsplit : X ∩ bisLe (elV ul 1) (elV ul 0) ⊆
      (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) ∪ (X ∩ bis (elV ul 0) (elV ul 1)) := by
    intro x hx
    rw [Set.mem_inter_iff] at hx
    obtain ⟨hxX, hxd⟩ := hx
    by_cases heq : dist x (elV ul 1) = dist x (elV ul 0)
    · refine Or.inr ⟨hxX, ?_⟩
      simp only [bis, Set.mem_setOf_eq]
      exact heq.symm
    · refine Or.inl ⟨hxX, lt_of_le_of_ne hxd heq⟩
  have hbnd : Bornology.IsBounded X := by rw [hX]; exact BOUNDED_MCELL V ul 2 hs hp hb
  have hXlt : volume X < ⊤ := hbnd.measure_lt_top
  have hXne : volume X ≠ ⊤ := ne_of_lt hXlt
  have hAne : volume (X ∩ bisLe (elV ul 0) (elV ul 1)) ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hXlt)
  have hBne : volume (X ∩ bisLe (elV ul 1) (elV ul 0)) ≠ ⊤ :=
    ne_top_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hXlt)
  have hE1 : volume X = volume (X ∩ bisLe (elV ul 0) (elV ul 1)) +
      volume (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) := by
    refine le_antisymm ?_ ?_
    · refine le_trans (measure_mono hcover) ?_
      rw [measure_union hdis hDm]
    · refine le_trans (le_of_eq (Eq.symm (measure_union hdis hDm))) ?_
      refine measure_mono ?_
      exact Set.union_subset
        (Set.inter_subset_left : X ∩ bisLe (elV ul 0) (elV ul 1) ⊆ X)
        (Set.inter_subset_left : X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)} ⊆ X)
  have hDB : volume (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)})
      = volume (X ∩ bisLe (elV ul 1) (elV ul 0)) := by
    refine le_antisymm (measure_mono hDsubB) ?_
    calc volume (X ∩ bisLe (elV ul 1) (elV ul 0))
        ≤ volume ((X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) ∪
            (X ∩ bis (elV ul 0) (elV ul 1))) := measure_mono hBsplit
      _ ≤ volume (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) +
            volume (X ∩ bis (elV ul 0) (elV ul 1)) :=
          measure_union_le (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)})
            (X ∩ bis (elV ul 0) (elV ul 1))
      _ = volume (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) + 0 := by
          rw [measure_mono_null
            (Set.inter_subset_right : (X ∩ bis (elV ul 0) (elV ul 1)) ⊆ bis (elV ul 0) (elV ul 1))
            hnullbis]
      _ = volume (X ∩ {y : V3 | dist y (elV ul 1) < dist y (elV ul 0)}) := add_zero _
  rw [Measure.real_def, Measure.real_def, Measure.real_def, hE1, hDB]
  exact ENNReal.toReal_add hAne hBne

/-- A single point is Lebesgue-null in `V3` (it is the affine subspace
`u + ⊥`). -/
private theorem p21_point_null (u : V3) : volume ({u} : Set V3) = 0 := by
  have h0 : volume ((AffineSubspace.mk' u (⊥ : Submodule ℝ V3) : AffineSubspace ℝ V3) : Set V3) = 0 :=
    MeasureTheory.Measure.addHaar_affineSubspace volume _ (by
      intro h
      have h4 : ((AffineSubspace.mk' u (⊥ : Submodule ℝ V3) : AffineSubspace ℝ V3)).direction
          = (⊥ : Submodule ℝ V3) := AffineSubspace.direction_mk' _ _
      rw [h, AffineSubspace.direction_top] at h4
      exact bot_ne_top h4.symm)
  refine measure_mono_null (Set.singleton_subset_iff.2 ?_) h0
  exact SetLike.mem_coe.2 (AffineSubspace.mem_mk'.mpr (by simp))

/-- A translate of the line `u + ℝ • w` is Lebesgue-null in `V3`. -/
private theorem p21_ray_null (u w : V3) (hw : w ≠ 0) :
    volume {x : V3 | x - u ∈ Submodule.span ℝ ({w} : Set V3)} = 0 := by
  have h0 : volume ((AffineSubspace.mk' u (Submodule.span ℝ ({w} : Set V3)) :
      AffineSubspace ℝ V3) : Set V3) = 0 :=
    MeasureTheory.Measure.addHaar_affineSubspace volume _ (by
      intro h
      have h4 : ((AffineSubspace.mk' u (Submodule.span ℝ ({w} : Set V3)) :
          AffineSubspace ℝ V3)).direction = Submodule.span ℝ ({w} : Set V3) :=
        AffineSubspace.direction_mk' _ _
      rw [h, AffineSubspace.direction_top] at h4
      have h5 : Module.finrank ℝ (Submodule.span ℝ ({w} : Set V3)) = 1 :=
        finrank_span_singleton hw
      have h6 : Module.finrank ℝ (⊤ : Submodule ℝ V3) = 3 := by simp
      rw [← h4] at h5
      omega)
  refine measure_mono_null ?_ h0
  intro x hx
  exact SetLike.mem_coe.2 (AffineSubspace.mem_mk'.mpr hx)

/-- HOL `SDIFF_SUBSET` (TSKAJXY3.hl:1339). -/
theorem SDIFF_SUBSET (X Y Z : Set V3) :
    symmDiff (X ∩ Z) (Y ∩ Z) ⊆ symmDiff X Y := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢
  tauto

/-- HOL `SDIFF_TRANS` (TSKAJXY3.hl:1348). -/
theorem SDIFF_TRANS (X Y Z : Set V3) : symmDiff X Z ⊆ symmDiff X Y ∪ symmDiff Y Z := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
  tauto

/-- HOL `NULL_SDIFF_TRANS` (TSKAJXY3.hl:1357). -/
theorem NULL_SDIFF_TRANS (X Y Z : Set V3) (h1 : nullSet (symmDiff X Y))
    (h2 : nullSet (symmDiff Y Z)) : nullSet (symmDiff X Z) := by
  have hsub : symmDiff X Z ⊆ symmDiff X Y ∪ symmDiff Y Z := SDIFF_TRANS X Y Z
  have hle : volume (symmDiff X Z) ≤ volume (symmDiff X Y) + volume (symmDiff Y Z) := by
    calc volume (symmDiff X Z) ≤ volume (symmDiff X Y ∪ symmDiff Y Z) := measure_mono hsub
      _ ≤ volume (symmDiff X Y) + volume (symmDiff Y Z) := measure_union_le _ _
  unfold nullSet at h1 h2 ⊢
  rw [h1, h2, add_zero] at hle
  exact le_antisymm hle (by simp)

/-! ## FRUSTT_RCONE_GE: the circular-cone-surface null engine (TSKAJXY3.hl:1275)

The HOL proof reduces `FRUSTT_RCONE_GE` to the null-ness of the
`circular_cone` surface (its `NULLSET_RULES` step).  In Lean that surface is
handled by slicing with the `Kepler.Geom.WedgeVolume` frame projection
(`measurePreserving_proj`): the `t`-sections of the surface are circles in
`ℂ`, so `measure_prod_null_of_ae_null` closes it.  WedgeVolume was not in the
import closure (scout §3.4 flagged PA4/PA18; this wave adds the acyclic
`Kepler.Geom.WedgeVolume` import — it imports only Mathlib + Kepler.Geom
modules).  The two frame identities below are copies of the PRIVATE
`Kepler.Geom.WedgeVolume` helpers `zOf_norm_sq`/`on3_norm_sq`. -/

/-- Frame identity: `‖zOf e1 e2 x‖² = (x⬝e1)² + (x⬝e2)²` (copy of the private
`Kepler.Geom.WedgeVolume.zOf_norm_sq`). -/
private theorem p21_zOf_norm_sq (e1 e2 : V3) (x : V3) :
    ‖zOf e1 e2 x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [zOf, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    add_zero, zero_add, mul_one, sub_self]
  ring

/-- Frame identity: `‖x‖² = (x⬝e1)² + (x⬝e2)² + (x⬝e3)²` for an ON frame (copy
of the private `Kepler.Geom.WedgeVolume.on3_norm_sq`). -/
private theorem p21_on3_norm_sq (e1 e2 e3 : V3) (he : Orthonormal3 e1 e2 e3) (x : V3) :
    ‖x‖ ^ 2 = (x ⬝ᵥ e1) ^ 2 + (x ⬝ᵥ e2) ^ 2 + (x ⬝ᵥ e3) ^ 2 := by
  have h12 : e1 ⬝ᵥ e2 = 0 := he.2.2.2.1
  have h21 : e2 ⬝ᵥ e1 = 0 := by rw [p21_dot_comm]; exact he.2.2.2.1
  have h13 : e1 ⬝ᵥ e3 = 0 := he.2.2.2.2.1
  have h31 : e3 ⬝ᵥ e1 = 0 := by rw [p21_dot_comm]; exact he.2.2.2.2.1
  have h23 : e2 ⬝ᵥ e3 = 0 := he.2.2.2.2.2.1
  have h32 : e3 ⬝ᵥ e2 = 0 := by rw [p21_dot_comm]; exact he.2.2.2.2.2.1
  rw [norm_sq_eq_dot, on3_expand he x]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [he.1, he.2.1, he.2.2.1, h12, h21, h13, h31, h23, h32]
  ring

/-- The surface of the circular cone `{x | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a}` about the
`w`-axis is Lebesgue-null (`w ≠ 0`, `0 < a`).  In a right-hand ON frame with
axis `e3 ∥ w` the measure-preserving projection `x ↦ (x ⬝ᵥ e3, zOf e1 e2 x)`
carries it into a set whose `t`-sections are the circles
`{ζ | ‖ζ‖ = t·√(1−a²)/a}` (degenerate to `{0}` when `a ≥ 1`), so Fubini
(`measure_prod_null_of_ae_null`) applies.  This is the `circular_cone` step
of HOL `FRUSTT_RCONE_GE` (TSKAJXY3.hl:1275). -/
private theorem p21_cone_surf_null (w : V3) (hw : w ≠ 0) (a : ℝ) (ha : 0 < a) :
    volume {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a} = 0 := by
  obtain ⟨e1, e2, e3, he, hax⟩ := exists_on3_eq_smul w hw
  have hw0 : (0:ℝ) < ‖w‖ := norm_pos_iff.2 hw
  have hzOf := p21_zOf_norm_sq e1 e2
  have hNx := p21_on3_norm_sq e1 e2 e3 he
  -- the surface is carried into T' by the measure-preserving frame projection
  have hsub : {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a}
      ⊆ (fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹'
          {p : ℝ × ℂ | p.1 * ‖w‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_preimage] at hx ⊢
    have h1 : x ⬝ᵥ w = ‖w‖ * (x ⬝ᵥ e3) := by
      have h0 : x ⬝ᵥ w = x ⬝ᵥ (‖w‖ • e3) :=
        congrArg (fun z : V3 => x ⬝ᵥ z) hax
      rw [h0, p21_dot_smul]
    have hsq : Real.sqrt ((x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2) = ‖x‖ := by
      have h5 : (x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hzOf x, hNx x]; ring
      rw [h5, Real.sqrt_sq (norm_nonneg x)]
    show (x ⬝ᵥ e3) * ‖w‖
        = Real.sqrt ((x ⬝ᵥ e3) ^ 2 + ‖zOf e1 e2 x‖ ^ 2) * ‖w‖ * a
    rw [h1] at hx
    rw [hsq, mul_comm (x ⬝ᵥ e3) ‖w‖]
    exact hx
  have hmeas : MeasurableSet {p : ℝ × ℂ | p.1 * ‖w‖
      = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a} := by
    have hf : Measurable (fun p : ℝ × ℂ => p.1 * ‖w‖) :=
      measurable_fst.mul measurable_const
    have hsq2 : Measurable (fun p : ℝ × ℂ => p.1 ^ 2 + ‖p.2‖ ^ 2) :=
      (measurable_fst.pow_const 2).add (measurable_snd.norm.pow_const 2)
    have hg : Measurable (fun p : ℝ × ℂ =>
        Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a) :=
      (((Real.continuous_sqrt.measurable).comp hsq2).mul
        measurable_const).mul measurable_const
    have hsub0 : {p : ℝ × ℂ | p.1 * ‖w‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a}
        = (fun p : ℝ × ℂ => p.1 * ‖w‖
            - Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a) ⁻¹' ({0} : Set ℝ) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff,
        sub_eq_zero]
    rw [hsub0]
    exact (hf.sub hg) (measurableSet_singleton 0)
  -- the per-section claim: the ζ-slice is the circle of radius `t·√(1−a²)/a`
  have hchar : ∀ (t : ℝ) (ζ : ℂ),
      t * ‖w‖ = Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) * ‖w‖ * a →
      ‖ζ‖ = t * Real.sqrt (1 - a ^ 2) / a := by
    intro t ζ hζ
    obtain ⟨s, hs, hts⟩ : ∃ s : ℝ, s = Real.sqrt (t ^ 2 + ‖ζ‖ ^ 2) ∧ t = a * s :=
      ⟨_, rfl, mul_right_cancel₀ hw0.ne' (by rw [hζ]; ring)⟩
    have htnn : (0:ℝ) ≤ t := by
      rw [hts]; exact mul_nonneg ha.le (by rw [hs]; exact Real.sqrt_nonneg _)
    have hsqeq : t ^ 2 = a ^ 2 * s ^ 2 := by rw [hts]; ring
    have hs2 : s ^ 2 = t ^ 2 + ‖ζ‖ ^ 2 := by
      rw [hs]; exact Real.sq_sqrt (add_nonneg (sq_nonneg t) (sq_nonneg ‖ζ‖))
    have hzsq' : a ^ 2 * ‖ζ‖ ^ 2 = t ^ 2 * (1 - a ^ 2) := by
      rw [hs2] at hsqeq
      nlinarith [hsqeq]
    by_cases ha1 : a < 1
    · have hpos1 : (0:ℝ) < 1 - a ^ 2 := by nlinarith [ha1, ha]
      have hrhs : (t * Real.sqrt (1 - a ^ 2) / a) ^ 2
          = t ^ 2 * (1 - a ^ 2) / a ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hpos1.le]
      have ha2 : (0:ℝ) < a ^ 2 := by positivity
      have h4 : ‖ζ‖ ^ 2 = (t * Real.sqrt (1 - a ^ 2) / a) ^ 2 := by
        rw [hrhs, eq_div_iff ha2.ne', mul_comm]
        exact hzsq'
      have hrnn : (0:ℝ) ≤ t * Real.sqrt (1 - a ^ 2) / a :=
        div_nonneg (mul_nonneg htnn (Real.sqrt_nonneg _)) ha.le
      have h6 := congrArg Real.sqrt h4
      rw [Real.sqrt_sq (norm_nonneg ζ), Real.sqrt_sq_eq_abs, abs_of_nonneg hrnn] at h6
      exact h6
    · have ha1 : (1:ℝ) ≤ a := le_of_not_gt ha1
      have h2 : (1:ℝ) ≤ a ^ 2 := by nlinarith [sq_nonneg a, ha1]
      have h3 : t ^ 2 ≤ t ^ 2 * a ^ 2 := le_mul_of_one_le_right (sq_nonneg t) h2
      have hzle : a ^ 2 * ‖ζ‖ ^ 2 ≤ 0 := by
        rw [hs2] at hsqeq
        nlinarith [sq_nonneg t]
      have hz0 : ‖ζ‖ = 0 := by
        have hzero : a ^ 2 * ‖ζ‖ ^ 2 = 0 := le_antisymm hzle (by positivity)
        rcases mul_eq_zero.1 hzero with h | h
        · exact absurd h (by positivity)
        · exact sq_eq_zero_iff.1 h
      rw [hz0, Real.sqrt_eq_zero_of_nonpos (by linarith)]
      ring
  have hsec : ∀ t : ℝ, volume (Prod.mk t ⁻¹'
      {p : ℝ × ℂ | p.1 * ‖w‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a}) = 0 := by
    intro t
    refine measure_mono_null ?_ (Measure.addHaar_sphere volume (0:ℂ)
      (t * Real.sqrt (1 - a ^ 2) / a))
    intro ζ hζ
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hζ
    rw [Metric.mem_sphere, dist_zero_right]
    exact hchar t ζ hζ
  have hv2 : (volume.prod volume) {p : ℝ × ℂ | p.1 * ‖w‖
      = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a} = 0 := by
    refine Measure.measure_prod_null_of_ae_null hmeas ?_
    filter_upwards with t
    exact hsec t
  have hle : volume {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a}
      ≤ (volume.prod volume) {p : ℝ × ℂ | p.1 * ‖w‖
          = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a} := by
    calc volume {x : V3 | x ⬝ᵥ w = ‖x‖ * ‖w‖ * a}
        ≤ volume ((fun x : V3 => (x ⬝ᵥ e3, zOf e1 e2 x)) ⁻¹'
            {p : ℝ × ℂ | p.1 * ‖w‖ = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a}) :=
          measure_mono hsub
      _ = (volume.prod volume) {p : ℝ × ℂ | p.1 * ‖w‖
            = Real.sqrt (p.1 ^ 2 + ‖p.2‖ ^ 2) * ‖w‖ * a} :=
          (measurePreserving_proj e1 e2 e3 he).measure_preimage hmeas.nullMeasurableSet
  exact le_antisymm (le_trans hle hv2.le) zero_le

/-- HOL `FRUSTT_RCONE_GE` (TSKAJXY3.hl:1275; proved 2026-09-29 wave B1:
the symmetric difference dies because `frustt ⊆ rconeGe ∩ H` makes one side
empty, and the other side lands in the circular-cone surface
`{x | (x-u)·(v-u) = dist x u * dist v u * a}`, which is null by
`p21_cone_surf_null`). -/
theorem FRUSTT_RCONE_GE (u v : V3) (h a : ℝ) (ha : 0 < a) (huv : u ≠ v) :
    nullSet (symmDiff (frustt u v h a)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})) := by
  -- the circular-cone surface is null (translate the apex to 0)
  have hB : volume {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a} = 0 := by
    have hT : volume {y : V3 | y ⬝ᵥ (v - u) = ‖y‖ * ‖v - u‖ * a} = 0 :=
      p21_cone_surf_null (v - u) (sub_ne_zero.2 (Ne.symm huv)) a ha
    have hsub : {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a}
        ⊆ (fun y : V3 => u + y) '' {y : V3 | y ⬝ᵥ (v - u) = ‖y‖ * ‖v - u‖ * a} := by
      rintro x hx
      refine ⟨x - u, ?_, by abel⟩
      simp only [Set.mem_setOf_eq, dist_eq_norm] at hx ⊢
      exact hx
    have hle : volume {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a}
        ≤ volume ((fun y : V3 => u + y) '' {y : V3 | y ⬝ᵥ (v - u) = ‖y‖ * ‖v - u‖ * a}) :=
      measure_mono hsub
    rw [volume_image_add_left, hT] at hle
    exact le_antisymm hle zero_le
  -- the symmetric difference lands inside the surface
  have hsub : symmDiff (frustt u v h a)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})
      ⊆ {x : V3 | (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a} := by
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨hxA, hxB⟩ | ⟨hxA, hxB⟩
    · exfalso
      simp only [frustt, frustum, rconeGt, Set.mem_inter_iff, Set.mem_setOf_eq] at hxA
      obtain ⟨⟨hf1, hf2⟩, hgt⟩ := hxA
      have hge : (x - u) ⬝ᵥ (v - u) ≥ dist x u * dist v u * a := le_of_lt hgt
      exact hxB ⟨hge, hf2⟩
    · obtain ⟨hge, hH⟩ := hxA
      simp only [frustt, frustum, rconeGt, Set.mem_inter_iff, Set.mem_setOf_eq] at hxB
      show (x - u) ⬝ᵥ (v - u) = dist x u * dist v u * a
      by_cases hgt : (x - u) ⬝ᵥ (v - u) > dist x u * dist v u * a
      · exfalso
        refine hxB ⟨⟨?_, hH⟩, hgt⟩
        have hnn : (0:ℝ) ≤ dist x u * dist v u * a :=
          mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) ha.le
        exact le_of_lt (lt_of_le_of_lt hnn hgt)
      · exact le_antisymm (not_lt.1 hgt) hge
  show volume (symmDiff (frustt u v h a)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})) = 0
  exact le_antisymm (le_trans (measure_mono hsub) hB.le) zero_le


/-! ## B2-wave private kit: null planes & the `dihV = π` antiparallel engine (2026-09-30)

Consumed by `FRUSTT_WEDGE_RCONE_GE` / `NOT_COPLANAR_EXTREME_MCELL2` /
`MCELL2_DIHV_LT_PI`: any three points span a proper affine subspace of `V3`
(hence null — the ConformingAuto2 `affineSpan_three_ne_top` mechanism, copied
here as private kit), affine combinations of points of an affine subspace stay
in it, and `dihV = π` forces the first projected difference to be antiparallel
to the second (the equality case of Cauchy–Schwarz), putting the four points
into one plane. -/

/-- A 2-vector span has rank at most 2 (copy of the private ConformingAuto2
`finrank_span_pair_le_two_auto2`). -/
private theorem p21_finrank_span_pair_le_two (a b : V3) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set V3)) ≤ 2 := by
  have h := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset V3)
  unfold Set.finrank at h
  rw [show (({a, b} : Finset V3) : Set V3) = ({a, b} : Set V3) from by simp] at h
  have h2 : ({a, b} : Finset V3).card ≤ 2 := by
    calc ({a, b} : Finset V3).card ≤ ({b} : Finset V3).card + 1 := Finset.card_insert_le a {b}
      _ = 2 := by simp
  omega

/-- The affine span of three points of `V3` is a proper affine subspace. -/
private theorem p21_affSpan3_ne_top (a b c : V3) :
    (affineSpan ℝ ({a, b, c} : Set V3)) ≠ ⊤ := by
  intro htop
  have hdir : (affineSpan ℝ ({a, b, c} : Set V3)).direction = ⊤ := by
    rw [htop]; exact AffineSubspace.direction_top ℝ V3 V3
  have hvs : vectorSpan ℝ ({a, b, c} : Set V3)
      = Submodule.span ℝ ({b - a, c - a} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, b, c} : Set V3) from by simp)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro p ⟨q, hq, rfl⟩
      rcases hq with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by left; rfl)
      · exact Submodule.subset_span (by right; rfl)
    · rw [Submodule.span_le]
      rintro p (rfl | rfl)
      · exact Submodule.subset_span ⟨b, by simp, rfl⟩
      · exact Submodule.subset_span ⟨c, by simp, rfl⟩
  have hle : Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan, hvs]
    exact p21_finrank_span_pair_le_two (b - a) (c - a)
  rw [hdir, finrank_top] at hle
  have h3 : Module.finrank ℝ V3 = 3 := by simp [V3]
  omega

/-- The affine span of three points of `V3` is Lebesgue-null. -/
private theorem p21_affSpan3_null (a b c : V3) :
    volume ((affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) = 0 :=
  Measure.addHaar_affineSubspace volume _ (p21_affSpan3_ne_top a b c)

/-- An affine combination (weights summing to 1) of points of an affine
subspace stays in the subspace. -/
private theorem p21_affineCombo_mem_of_mem {S : AffineSubspace ℝ V3} {F : Finset V3}
    {f : V3 → ℝ} {b : V3} (hS : ∀ z ∈ F, (z : V3) ∈ (S : Set V3)) (hb : b ∈ S)
    (hsum : ∑ z ∈ F, f z = 1) {x : V3} (hx : x = ∑ z ∈ F, f z • z) :
    x ∈ (S : Set V3) := by
  have hdir : ∑ z ∈ F, f z • (z - b) ∈ S.direction := by
    refine Submodule.sum_mem _ (fun z hz => ?_)
    exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction (hS z hz) hb)
  have hsplit : ∑ z ∈ F, f z • z
      = ∑ z ∈ F, f z • (z - b) + (∑ z ∈ F, f z) • b := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _ => by rw [← smul_add, sub_add_cancel])
  have hx' : x = ∑ z ∈ F, f z • (z - b) + b := by
    rw [hx, hsplit, hsum, one_smul]
  rw [hx']
  exact AffineSubspace.vadd_mem_of_mem_direction hdir hb

/-- The half-plane `affGe {u,v} {w}` is null (it lives in the plane spanned by
`u, v, w`, a proper affine subspace of `V3`). -/
private theorem p21_affGe_null (u v w : V3) :
    volume (affGe ({u, v} : Set V3) ({w} : Set V3)) = 0 := by
  refine measure_mono_null (fun x hx => ?_) (p21_affSpan3_null u v w)
  obtain ⟨f, hfin, hx, -, hsum⟩ := hx
  refine p21_affineCombo_mem_of_mem (S := affineSpan ℝ ({u, v, w} : Set V3))
    (F := hfin.toFinset) (f := f) (b := w) (x := x) ?_ ?_ hsum hx
  · intro z hz
    have hz' : z ∈ ({u, v} : Set V3) ∪ ({w} : Set V3) := by
      simpa [Set.Finite.mem_toFinset] using hz
    rcases hz' with hz' | hz'
    · rcases hz' with rfl | rfl
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
    · rw [hz']
      exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)

/-- Membership of a four-point set, in a deterministic disjunction order. -/
private theorem p21_mem_quad {α : Type*} {z a b c d : α}
    (hz : z ∈ ({a, b, c, d} : Set α)) : z = a ∨ z = b ∨ z = c ∨ z = d := by
  rcases Set.mem_insert_iff.1 hz with rfl | h2
  · exact Or.inl rfl
  · rcases Set.mem_insert_iff.1 h2 with rfl | h3
    · exact Or.inr (Or.inl rfl)
    · rcases Set.mem_insert_iff.1 h3 with rfl | h4
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.1 h4)))

/-- A coplanar quadruple forces the `affGe` slab spanned by one diagonal pair
against the other to be null (both diagonal pairs sit in one plane). -/
private theorem p21_coplanar_affGe_null {a b c d : V3}
    (hcp : Coplanar ({a, b, c, d} : Set V3)) :
    volume (affGe ({a, b} : Set V3) ({c, d} : Set V3)) = 0 := by
  obtain ⟨p, q, r, hsub⟩ := hcp
  refine measure_mono_null (fun x hx => ?_) (p21_affSpan3_null p q r)
  obtain ⟨f, hfin, hx, -, hsum⟩ := hx
  refine p21_affineCombo_mem_of_mem (S := affineSpan ℝ ({p, q, r} : Set V3))
    (F := hfin.toFinset) (f := f) (b := r) (x := x) ?_ ?_ hsum hx
  · intro z hz
    rcases (Set.Finite.mem_toFinset hfin).mp hz with ((rfl | rfl) | (rfl | rfl))
    · exact hsub (by simp)
    · exact hsub (by simp)
    · exact hsub (by simp)
    · exact hsub (by simp)
  · exact subset_affineSpan ℝ _ (by simp)

/-- Three collinear points plus any fourth are coplanar. -/
theorem p21_collinear3_coplanar4 (a b c d : V3) (h : Collinear3 a b c) :
    Coplanar ({a, b, c, d} : Set V3) := by
  by_cases hab : a = b
  · refine ⟨a, c, d, fun z hz => ?_⟩
    rcases p21_mem_quad hz with h1 | h2 | h3 | h4
    · rw [h1]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h2, ← hab]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h3]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h4]; exact subset_affineSpan ℝ _ (by simp)
  · refine ⟨a, b, d, fun z hz => ?_⟩
    have hsub2 : ({a, b} : Set V3) ⊆ ({a, b, d} : Set V3) := by
      intro x hx
      rcases Set.mem_insert_iff.1 hx with rfl | hx2
      · exact Set.mem_insert_iff.2 (Or.inl rfl)
      · rcases Set.mem_singleton_iff.1 hx2 with rfl
        exact Set.mem_insert_iff.2 (Or.inr (Set.mem_insert_iff.2 (Or.inl rfl)))
    rcases p21_mem_quad hz with h1 | h2 | h3 | h4
    · rw [h1]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h2]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h3]; exact affineSpan_mono ℝ hsub2
        (Collinear.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := c)
          h (by simp) (by simp) (by simp) hab)
    · rw [h4]; exact subset_affineSpan ℝ _ (by simp)

/-- Variant of `p21_collinear3_coplanar4` with the collinear point in the last
slot. -/
theorem p21_collinear3_coplanar4_last (a b c d : V3) (h : Collinear3 a b d) :
    Coplanar ({a, b, c, d} : Set V3) := by
  by_cases hab : a = b
  · refine ⟨a, c, d, fun z hz => ?_⟩
    rcases p21_mem_quad hz with h1 | h2 | h3 | h4
    · rw [h1]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h2, ← hab]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h3]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h4]; exact subset_affineSpan ℝ _ (by simp)
  · refine ⟨a, b, c, fun z hz => ?_⟩
    have hsub2 : ({a, b} : Set V3) ⊆ ({a, b, c} : Set V3) := by
      intro x hx
      rcases Set.mem_insert_iff.1 hx with rfl | hx2
      · exact Set.mem_insert_iff.2 (Or.inl rfl)
      · rcases Set.mem_singleton_iff.1 hx2 with rfl
        exact Set.mem_insert_iff.2 (Or.inr (Set.mem_insert_iff.2 (Or.inl rfl)))
    rcases p21_mem_quad hz with h1 | h2 | h3 | h4
    · rw [h1]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h2]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h3]; exact subset_affineSpan ℝ _ (by simp)
    · rw [h4]; exact affineSpan_mono ℝ hsub2
        (Collinear.mem_affineSpan_of_mem_of_ne (p₁ := a) (p₂ := b) (p₃ := d)
          h (by simp) (by simp) (by simp) hab)

/-- `dihV = π` forces the first projected difference to be antiparallel to the
second: `w2 - w0` lands in the span of `w3 - w0` and `w1 - w0` (Gram
antiparallelism — the equality case of Cauchy–Schwarz on the projected
vectors `vap`, `vbp`). -/
private theorem p21_dihV_eq_pi_span {w0 w1 w2 w3 : V3} (hvc : w1 - w0 ≠ 0)
    (hpi : dihV w0 w1 w2 w3 = Real.pi) :
    ∃ s t : ℝ, (w2 - w0 : V3) = s • (w3 - w0) + t • (w1 - w0) := by
  have hA : (0:ℝ) < (w1 - w0) ⬝ᵥ (w1 - w0) := by
    have hp : (0:ℝ) < ‖(w1 - w0 : V3)‖ ^ 2 := by
      have h := norm_pos_iff.2 hvc; nlinarith
    rwa [p21_norm_sq] at hp
  -- unpack `dihV` as the arccos of the normalized projected dot
  have hdih : dihV w0 w1 w2 w3
      = Real.arccos ((((w1 - w0) ⬝ᵥ (w1 - w0)) • (w2 - w0)
            - ((w2 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0)) ⬝ᵥ
          (((w1 - w0) ⬝ᵥ (w1 - w0)) • (w3 - w0)
            - ((w3 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0))
        / (‖(((w1 - w0) ⬝ᵥ (w1 - w0)) • (w2 - w0)
            - ((w2 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0) : V3)‖
          * ‖(((w1 - w0) ⬝ᵥ (w1 - w0)) • (w3 - w0)
            - ((w3 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0) : V3)‖)) := by
    show arcV 0 ((((w1 - w0) ⬝ᵥ (w1 - w0)) • (w2 - w0)
          - ((w2 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0) : V3))
      ((((w1 - w0) ⬝ᵥ (w1 - w0)) • (w3 - w0)
          - ((w3 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0) : V3)) = _
    rw [arcV]
    simp [sub_zero, dist_zero_right]
  set vap := ((w1 - w0) ⬝ᵥ (w1 - w0)) • (w2 - w0)
    - ((w2 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0) with hvap
  set vbp := ((w1 - w0) ⬝ᵥ (w1 - w0)) • (w3 - w0)
    - ((w3 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0) with hvbp
  rw [hdih, ← Real.arccos_neg_one] at hpi
  -- the normalized projected dot lies in [-1, 1] (Cauchy–Schwarz)
  have hrange : |(vap ⬝ᵥ vbp : ℝ)| ≤ ‖vap‖ * ‖vbp‖ := by
    have h1 := abs_real_inner_le_norm (x := vap) (y := vbp)
    rwa [inner_eq_dot] at h1
  have hRabs : |(vap ⬝ᵥ vbp : ℝ) / (‖vap‖ * ‖vbp‖)| ≤ 1 := by
    rcases eq_or_ne (‖vap‖ * ‖vbp‖) 0 with h0 | h0
    · rw [h0, div_zero]; norm_num
    · rw [abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (div_le_one
        (lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm h0))).2 hrange
  have hrat : ((vap ⬝ᵥ vbp : ℝ) / (‖vap‖ * ‖vbp‖)) = -1 :=
    (Real.arccos_inj (abs_le.1 hRabs).1 (abs_le.1 hRabs).2
      (by norm_num) (by norm_num)).1 hpi
  have hden : ‖vap‖ * ‖vbp‖ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hrat
    norm_num at hrat
  have hbpne : ‖vbp‖ ≠ 0 := fun hh => hden (by rw [hh, mul_zero])
  have hbppos : 0 < ‖vbp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hbpne)
  -- the equality case of Cauchy–Schwarz: `vap` is antiparallel to `vbp`
  have hdot : inner ℝ vap vbp = -‖vap‖ * ‖vbp‖ := by
    have h := congrArg (fun r : ℝ => r * (‖vap‖ * ‖vbp‖)) hrat
    rw [← inner_eq_dot, div_mul_cancel₀ _ hden] at h
    linarith
  have hzero : vap + (‖vap‖ / ‖vbp‖) • vbp = 0 := by
    have hsq : ‖vap + (‖vap‖ / ‖vbp‖) • vbp‖ ^ 2 = 0 := by
      have hform := norm_add_sq_real (x := vap) (y := (‖vap‖ / ‖vbp‖) • vbp)
      rw [real_inner_smul_right, hdot, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖vap‖ / ‖vbp‖)] at hform
      have hR0 : ‖vap‖ ^ 2 + 2 * (‖vap‖ / ‖vbp‖ * (-‖vap‖ * ‖vbp‖))
          + (‖vap‖ / ‖vbp‖ * ‖vbp‖) ^ 2 = 0 := by
        have e1 : (‖vap‖ : ℝ) / ‖vbp‖ * ‖vbp‖ = ‖vap‖ := div_mul_cancel₀ _ hbpne
        have e2 : (‖vap‖ : ℝ) / ‖vbp‖ * (‖vap‖ * ‖vbp‖) = ‖vap‖ ^ 2 := by
          rw [mul_comm ‖vap‖ ‖vbp‖, ← mul_assoc, div_mul_cancel₀ _ hbpne, sq]
        calc ‖vap‖ ^ 2 + 2 * (‖vap‖ / ‖vbp‖ * (-‖vap‖ * ‖vbp‖))
            + (‖vap‖ / ‖vbp‖ * ‖vbp‖) ^ 2
          = ‖vap‖ ^ 2 - 2 * ((‖vap‖ / ‖vbp‖) * (‖vap‖ * ‖vbp‖))
            + ((‖vap‖ / ‖vbp‖) * ‖vbp‖) ^ 2 := by ring
        _ = ‖vap‖ ^ 2 - 2 * ‖vap‖ ^ 2 + ‖vap‖ ^ 2 := by rw [e2, e1]
        _ = 0 := by ring
      rw [hform, hR0]
    have h0 : ‖vap + (‖vap‖ / ‖vbp‖) • vbp‖ = 0 := sq_eq_zero_iff.1 hsq
    exact norm_eq_zero.1 h0
  rw [hvap, hvbp] at hzero
  have hvapneg : ((w1 - w0) ⬝ᵥ (w1 - w0)) • (w2 - w0)
      - ((w2 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0)
      = -((‖vap‖ / ‖vbp‖) • (((w1 - w0) ⬝ᵥ (w1 - w0)) • (w3 - w0)
          - ((w3 - w0) ⬝ᵥ (w1 - w0)) • (w1 - w0))) :=
    eq_neg_of_add_eq_zero_left hzero
  -- solve for `w2 - w0`
  refine ⟨-(‖vap‖ / ‖vbp‖),
    (((w2 - w0) ⬝ᵥ (w1 - w0)) + (‖vap‖ / ‖vbp‖) * ((w3 - w0) ⬝ᵥ (w1 - w0)))
      / ((w1 - w0) ⬝ᵥ (w1 - w0)), ?_⟩
  have hAne : ((w1 - w0) ⬝ᵥ (w1 - w0) : ℝ) ≠ 0 := ne_of_gt hA
  have hstep : ((w1 - w0) ⬝ᵥ (w1 - w0)) • (w2 - w0)
      = (((w2 - w0) ⬝ᵥ (w1 - w0)) + (‖vap‖ / ‖vbp‖) * ((w3 - w0) ⬝ᵥ (w1 - w0))) • (w1 - w0)
        + (-(‖vap‖ / ‖vbp‖) * ((w1 - w0) ⬝ᵥ (w1 - w0))) • (w3 - w0) := by
    linear_combination (norm := module) hvapneg
  calc w2 - w0
      = (1 / ((w1 - w0) ⬝ᵥ (w1 - w0))) •
          (((w1 - w0) ⬝ᵥ (w1 - w0)) • (w2 - w0)) := by
        rw [one_div, inv_smul_smul₀ hAne]
    _ = (1 / ((w1 - w0) ⬝ᵥ (w1 - w0))) •
          ((((w2 - w0) ⬝ᵥ (w1 - w0)) + (‖vap‖ / ‖vbp‖) * ((w3 - w0) ⬝ᵥ (w1 - w0))) • (w1 - w0)
        + (-(‖vap‖ / ‖vbp‖) * ((w1 - w0) ⬝ᵥ (w1 - w0))) • (w3 - w0)) := by rw [hstep]
    _ = (-(‖vap‖ / ‖vbp‖)) • (w3 - w0)
        + ((((w2 - w0) ⬝ᵥ (w1 - w0)) + (‖vap‖ / ‖vbp‖) * ((w3 - w0) ⬝ᵥ (w1 - w0)))
          / ((w1 - w0) ⬝ᵥ (w1 - w0))) • (w1 - w0) := by
        rw [smul_add, smul_smul, smul_smul]
        have h1 : ((1 / ((w1 - w0) ⬝ᵥ (w1 - w0)) : ℝ) *
              (((w2 - w0) ⬝ᵥ (w1 - w0)) + (‖vap‖ / ‖vbp‖) * ((w3 - w0) ⬝ᵥ (w1 - w0))))
            = (((w2 - w0) ⬝ᵥ (w1 - w0)) + (‖vap‖ / ‖vbp‖) * ((w3 - w0) ⬝ᵥ (w1 - w0)))
              / ((w1 - w0) ⬝ᵥ (w1 - w0)) := by ring
        have h2 : ((1 / ((w1 - w0) ⬝ᵥ (w1 - w0)) : ℝ) *
              (-(‖vap‖ / ‖vbp‖) * ((w1 - w0) ⬝ᵥ (w1 - w0))))
            = -(‖vap‖ / ‖vbp‖) := by field_simp
        rw [h1, h2, add_comm]

/-- HOL `FRUSTT_WEDGE_RCONE_GE` (TSKAJXY3.hl:1368; proved 2026-09-30 wave B2:
the symmetric difference dies inside `symmDiff (frustt) (rconeGe ∩ H)` — null
by `FRUSTT_RCONE_GE` — together with the two bounding half-planes of the
closed wedge, which stick out of the open wedge by `WEDGE_WEDGE_GE`
(PA18:873) and are null planes by `p21_affGe_null`; `WEDGE_SUBSET_WEDGE_GE`
(PA18:2457) kills the first branch outright). -/
theorem FRUSTT_WEDGE_RCONE_GE (u v w1 w2 : V3) (h a : ℝ) (ha : 0 < a) (huv : u ≠ v)
    (ha1 : a ≤ 1) (hnn : 0 ≤ h)
    (hc1 : ¬Collinear3 u v w1) (hc2 : ¬Collinear3 u v w2) :
    nullSet (symmDiff (frustt u v h a ∩ wedge u v w1 w2)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖} ∩
        wedgeGe u v w1 w2)) := by
  classical
  have hsub : symmDiff (frustt u v h a ∩ wedge u v w1 w2)
      (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖} ∩
        wedgeGe u v w1 w2)
      ⊆ symmDiff (frustt u v h a)
          (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})
        ∪ affGe ({u, v} : Set V3) ({w1} : Set V3)
        ∪ affGe ({u, v} : Set V3) ({w2} : Set V3) := by
    intro x hx
    rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨⟨hxA, hxW⟩, hxN⟩ | ⟨⟨⟨hxB, hxH⟩, hxWg⟩, hxN⟩
    · by_cases hxB2 : x ∈ rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}
      · exact (hxN ⟨hxB2, WEDGE_SUBSET_WEDGE_GE u v w1 w2 hxW⟩).elim
      · exact Or.inl (Or.inl (Set.mem_symmDiff.2 (Or.inl ⟨hxA, hxB2⟩)))
    · by_cases hxA : x ∈ frustt u v h a
      · have hxW : x ∉ wedge u v w1 w2 := fun hw =>
          hxN ⟨hxA, hw⟩
        rcases WEDGE_WEDGE_GE u v w1 w2 hc1 hc2 hxWg with (hy | hy) | hy
        · exact absurd hy hxW
        · exact Or.inl (Or.inr hy)
        · exact Or.inr hy
      · exact Or.inl (Or.inl (Set.mem_symmDiff.2 (Or.inr ⟨⟨hxB, hxH⟩, hxA⟩)))
  have hA := FRUSTT_RCONE_GE u v h a ha huv
  have hB := p21_affGe_null u v w1
  have hC := p21_affGe_null u v w2
  unfold nullSet at hA ⊢
  refine le_antisymm ?_ (by simp)
  calc volume (symmDiff (frustt u v h a ∩ wedge u v w1 w2)
        (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖} ∩
          wedgeGe u v w1 w2))
      ≤ volume (symmDiff (frustt u v h a)
          (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})
        ∪ affGe ({u, v} : Set V3) ({w1} : Set V3)
        ∪ affGe ({u, v} : Set V3) ({w2} : Set V3)) := measure_mono hsub
    _ ≤ volume (symmDiff (frustt u v h a)
          (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}))
        + volume (affGe ({u, v} : Set V3) ({w1} : Set V3))
        + volume (affGe ({u, v} : Set V3) ({w2} : Set V3)) := by
        have hstep2 : volume ((symmDiff (frustt u v h a)
              (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖})) ∪
            affGe ({u, v} : Set V3) ({w1} : Set V3))
            ≤ volume (symmDiff (frustt u v h a)
                (rconeGe u v a ∩ {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ h * ‖v - u‖}))
              + volume (affGe ({u, v} : Set V3) ({w1} : Set V3)) := measure_union_le _ _
        exact le_trans (measure_union_le _ _) (add_le_add_left hstep2 _)
    _ = 0 := by rw [hA, hB, hC]; ring

/-- HOL `MCELL2_SUBSET_AFF_GE` (TSKAJXY3.hl:1419).  Suffixed `_p21` at the
atn2-merge: PackingAuto18.lean hosts a same-named `MCELL2_SUBSET_AFF_GE`
with a DIFFERENT statement (hypothesis-free, `hdV`/`tail` form) — the two
are NOT twins and must not be deduped (plan §6). -/
theorem MCELL2_SUBSET_AFF_GE_p21 (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) :
    mcell2 V ul ⊆
      affGe {elV ul 0, elV ul 1} ({mxi V ul, omegaListN V ul 3} : Set V3) := by
  intro x hx
  rw [mcell2] at hx
  have hcent : hdV ul = elV ul 0 ∧ hdV ul.tail = elV ul 1 := by
    cases ul with
    | nil => exact absurd hb.1 (by simp)
    | cons a t =>
      cases t with
      | nil => exact absurd hb.1 (by simp)
      | cons b t => exact ⟨rfl, rfl⟩
  by_cases hcond : hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul
  · rw [if_pos hcond, hcent.1, hcent.2] at hx
    exact hx.2
  · rw [if_neg hcond] at hx
    exact absurd hx (by simp)

/-- HOL `NOT_COPLANAR_EXTREME_MCELL2` (TSKAJXY3.hl:1434; proved 2026-09-30
wave B2: `mcell2` lives in the half-plane `affGe {e0,e1} {mxi, ω3}` (its
defining slab), which is a null plane once the four extreme points are
coplanar — so coplanarity would force `mcell2` null, against `hn`). -/
theorem NOT_COPLANAR_EXTREME_MCELL2 (V : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hn : ¬nullSet (mcell2 V ul)) :
    ¬Coplanar ({elV ul 0, elV ul 1, mxi V ul, omegaListN V ul 3} : Set V3) := by
  intro hcp
  refine hn (measure_mono_null (MCELL2_SUBSET_AFF_GE_p21 V ul hp hs hb) ?_)
  exact p21_coplanar_affGe_null hcp

/-- HOL `MCELL2_DIHV_LT_PI` (TSKAJXY3.hl:1456; proved 2026-09-30 wave B2:
`dihV = π` forces the Gram antiparallelism of the projected differences
(`p21_dihV_eq_pi_span`, the Cauchy–Schwarz equality case), which puts the
four extreme points into the plane `affineSpan {e0, e1, ω3}` — contradicting
`NOT_COPLANAR_EXTREME_MCELL2`). -/
theorem MCELL2_DIHV_LT_PI (V X : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hn : ¬nullSet X) :
    dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) < Real.pi := by
  by_cases hlt : dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) < Real.pi
  · exact hlt
  · exfalso
    have hn2 : ¬nullSet (mcell2 V ul) := by rw [← hX]; exact hn
    have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb hn2
    have h1 : ¬Collinear3 (elV ul 0) (elV ul 1) (mxi V ul) := fun hc =>
      hncp (p21_collinear3_coplanar4 _ _ _ _ hc)
    have he1 : (elV ul 1 - elV ul 0 : V3) ≠ 0 := by
      intro h0
      exact h1 (collinear3_of_eq (sub_eq_zero.1 h0))
    have hpi : dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) = Real.pi :=
      le_antisymm (Real.arccos_le_pi _) (not_lt.1 hlt)
    obtain ⟨s, t, hspan⟩ := p21_dihV_eq_pi_span he1 hpi
    refine hncp ⟨elV ul 0, elV ul 1, omegaListN V ul 3, fun z hz => ?_⟩
    rcases p21_mem_quad hz with rfl | rfl | rfl | rfl
    · exact subset_affineSpan ℝ _ (by simp)
    · exact subset_affineSpan ℝ _ (by simp)
    · have hmx : mxi V ul
          = (1 - s - t) • elV ul 0 + t • elV ul 1 + s • omegaListN V ul 3 := by
        linear_combination (norm := module) hspan
      exact p21_mem_affineSpan_of_sum (by ring) hmx
    · exact subset_affineSpan ℝ _ (by simp)

/-- HOL `MCELL2_DIHV_AZIM` (TSKAJXY3.hl:1477; proved 2026-09-30 wave B2: the
two extreme points are individually non-collinear with the axis (three
collinear of the four would be coplanar), so `azim_dihv_same` below `π` and
`azim_dihv_compl` + `azim_compl` above `π` give `dihV = azim` with the pair
taken in the matching order). -/
theorem MCELL2_DIHV_AZIM (V X : Set V3) (ul : List V3) (hp : Packing V)
    (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell2 V ul)
    (hn : ¬nullSet X) :
    ∃ w1 w2 : V3, {w1, w2} = ({mxi V ul, omegaListN V ul 3} : Set V3) ∧
      dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) =
        azim (elV ul 0) (elV ul 1) w1 w2 := by
  have hn2 : ¬nullSet (mcell2 V ul) := by rw [← hX]; exact hn
  have hncp := NOT_COPLANAR_EXTREME_MCELL2 V ul hp hs hb hn2
  have h1 : ¬Collinear3 (elV ul 0) (elV ul 1) (mxi V ul) := fun hc =>
    hncp (p21_collinear3_coplanar4 _ _ _ _ hc)
  have h2 : ¬Collinear3 (elV ul 0) (elV ul 1) (omegaListN V ul 3) := fun hc =>
    hncp (p21_collinear3_coplanar4_last (elV ul 0) (elV ul 1) (mxi V ul)
      (omegaListN V ul 3) hc)
  by_cases hlt : azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) < Real.pi
  · refine ⟨mxi V ul, omegaListN V ul 3, rfl, (azim_dihv_same h1 h2 hlt).symm⟩
  · have hge : Real.pi ≤ azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) :=
      not_lt.1 hlt
    have hne0 : azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) ≠ 0 := by
      intro hh
      rw [hh] at hge
      linarith [Real.pi_pos]
    have hdihv : dihV (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3)
        = 2 * Real.pi - azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) := by
      linarith [azim_dihv_compl h1 h2 hge]
    have hswap : azim (elV ul 0) (elV ul 1) (omegaListN V ul 3) (mxi V ul)
        = 2 * Real.pi - azim (elV ul 0) (elV ul 1) (mxi V ul) (omegaListN V ul 3) := by
      rw [azim_compl h1 h2, if_neg hne0]
    refine ⟨omegaListN V ul 3, mxi V ul, Set.pair_comm _ _, ?_⟩
    rw [hswap]; linarith

/-- HOL `BIS_LE_NORM` (TSKAJXY3.hl:1510; proved by coordinate expansion of
the half-space form `BIS_LE_EQ_HALFSPACE`). -/
theorem BIS_LE_NORM (u v : V3) :
    bisLe u v = {y : V3 | (y - u) ⬝ᵥ (v - u) ≤ ‖v - u‖ ^ 2 / 2} := by
  have hbase := BIS_LE_EQ_HALFSPACE u v
  have eL : ∀ y : V3, ((y - u) ⬝ᵥ (v - u) : ℝ) =
      (y - u) 0 * (v - u) 0 + (y - u) 1 * (v - u) 1 + (y - u) 2 * (v - u) 2 := by
    intro y
    show dotProduct (WithLp.ofLp (y - u)) (WithLp.ofLp v - WithLp.ofLp u)
        = (y - u) 0 * (v - u) 0 + (y - u) 1 * (v - u) 1 + (y - u) 2 * (v - u) 2
    rw [WithLp.ofLp_sub 2 y u, WithLp.ofLp_sub 2 v u,
      p21_dotPi_sub_l, p21_dotPi_sub_r, p21_dotPi_sub_r]
    simp only [p21_dot_apply, Pi.sub_apply]
    ring
  have eR : ∀ y : V3, ((v - u) ⬝ᵥ y : ℝ) =
      (v - u) 0 * y 0 + (v - u) 1 * y 1 + (v - u) 2 * y 2 := by
    intro y
    show dotProduct (WithLp.ofLp (v - u)) (WithLp.ofLp y)
        = (v - u) 0 * y 0 + (v - u) 1 * y 1 + (v - u) 2 * y 2
    rw [p21_dotPi_comm (WithLp.ofLp (v - u)) (WithLp.ofLp y),
      WithLp.ofLp_sub 2 v u, p21_dotPi_sub_r]
    simp only [p21_dot_apply, Pi.sub_apply]
    ring
  have eN : ‖v - u‖ ^ 2 =
      (v - u) 0 * (v - u) 0 + (v - u) 1 * (v - u) 1 + (v - u) 2 * (v - u) 2 := by
    rw [p21_norm_sq]
    show dotProduct (WithLp.ofLp v - WithLp.ofLp u) (WithLp.ofLp v - WithLp.ofLp u) = _
    rw [WithLp.ofLp_sub 2 v u, p21_dotPi_sub_l, p21_dotPi_sub_r, p21_dotPi_sub_r]
    simp only [p21_dot_apply, Pi.sub_apply]
    ring
  have eV2 : ((v ⬝ᵥ v : ℝ)) = (v 0)^2 + (v 1)^2 + (v 2)^2 := by
    show dotProduct (WithLp.ofLp v) (WithLp.ofLp v) = _
    rw [dotProduct, Fin.sum_univ_three]
    ring
  have eU2 : ((u ⬝ᵥ u : ℝ)) = (u 0)^2 + (u 1)^2 + (u 2)^2 := by
    show dotProduct (WithLp.ofLp u) (WithLp.ofLp u) = _
    rw [dotProduct, Fin.sum_univ_three]
    ring
  have hpivot : ∀ y : V3, ((y - u) ⬝ᵥ (v - u) : ℝ) ≤ ‖v - u‖ ^ 2 / 2 ↔
      2 * ((v - u) ⬝ᵥ y) ≤ v ⬝ᵥ v - u ⬝ᵥ u := by
    intro y
    rw [eL y, eR y, eN, eV2, eU2]
    have hs1 : ∀ i : Fin 3, (y - u) i = y i - u i := p21_apply_sub y u
    have hs2 : ∀ i : Fin 3, (v - u) i = v i - u i := p21_apply_sub v u
    simp only [hs1, hs2]
    constructor <;> intro h <;>
      simp only [mul_sub, sub_mul] at h ⊢ <;>
      ring_nf at h ⊢ <;> linarith
  ext y
  rw [hbase, Set.mem_setOf_eq, Set.mem_setOf_eq]
  exact (hpivot y).symm

/-- helper: `¬(A ≤ N/2) ↔ B < N/2` given `A + B = N`. -/
private theorem p21_pivot_lt_aux (x u v : V3) (hsum : ((x - v) ⬝ᵥ (u - v) : ℝ) +
    ((x - u) ⬝ᵥ (v - u) : ℝ) = ‖v - u‖ ^ 2) :
    ¬((x - v) ⬝ᵥ (u - v) ≤ ‖v - u‖ ^ 2 / 2) ↔
      (x - u) ⬝ᵥ (v - u) < ‖v - u‖ ^ 2 / 2 := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    linarith
  · intro h hcon
    linarith

/-- HOL `BIS_LT_NORM` (TSKAJXY3.hl:1528; proved from the closed half-plane
form via the identity `(x-v)·(u-v) + (x-u)·(v-u) = ‖v-u‖²`). -/
theorem BIS_LT_NORM (u v x : V3) :
    dist x u < dist x v ↔ (x - u) ⬝ᵥ (v - u) < ‖v - u‖ ^ 2 / 2 := by
  have hA : ((x - v) ⬝ᵥ (u - v) : ℝ) + ((x - u) ⬝ᵥ (v - u) : ℝ) = ‖v - u‖ ^ 2 := by
    have eA : ((x - v) ⬝ᵥ (u - v) : ℝ) =
        (x - v) 0 * (u - v) 0 + (x - v) 1 * (u - v) 1 + (x - v) 2 * (u - v) 2 := by
      show dotProduct (WithLp.ofLp (x - v)) (WithLp.ofLp u - WithLp.ofLp v)
          = (x - v) 0 * (u - v) 0 + (x - v) 1 * (u - v) 1 + (x - v) 2 * (u - v) 2
      rw [WithLp.ofLp_sub 2 x v, WithLp.ofLp_sub 2 u v,
        p21_dotPi_sub_l, p21_dotPi_sub_r, p21_dotPi_sub_r]
      simp only [p21_dot_apply, Pi.sub_apply]
      ring
    have eB : ((x - u) ⬝ᵥ (v - u) : ℝ) =
        (x - u) 0 * (v - u) 0 + (x - u) 1 * (v - u) 1 + (x - u) 2 * (v - u) 2 := by
      show dotProduct (WithLp.ofLp (x - u)) (WithLp.ofLp v - WithLp.ofLp u)
          = (x - u) 0 * (v - u) 0 + (x - u) 1 * (v - u) 1 + (x - u) 2 * (v - u) 2
      rw [WithLp.ofLp_sub 2 x u, WithLp.ofLp_sub 2 v u,
        p21_dotPi_sub_l, p21_dotPi_sub_r, p21_dotPi_sub_r]
      simp only [p21_dot_apply, Pi.sub_apply]
      ring
    have eN : ‖v - u‖ ^ 2 =
        (v - u) 0 * (v - u) 0 + (v - u) 1 * (v - u) 1 + (v - u) 2 * (v - u) 2 := by
      rw [p21_norm_sq]
      show dotProduct (WithLp.ofLp v - WithLp.ofLp u) (WithLp.ofLp v - WithLp.ofLp u)
          = (v - u) 0 * (v - u) 0 + (v - u) 1 * (v - u) 1 + (v - u) 2 * (v - u) 2
      rw [WithLp.ofLp_sub 2 v u,
        p21_dotPi_sub_l, p21_dotPi_sub_r, p21_dotPi_sub_r]
      simp only [p21_dot_apply, Pi.sub_apply]
      ring
    rw [eA, eB, eN]
    simp only [p21_apply_sub x v, p21_apply_sub x u, p21_apply_sub v u,
      p21_apply_sub u v]
    ring
  rw [lt_iff_not_ge, p21_dist_le_half2 x v u, norm_sub_rev u v]
  exact p21_pivot_lt_aux x u v hA

/-- HOL `SDIFF_SYM` (TSKAJXY3.hl:1546). -/
theorem SDIFF_SYM (X Y : Set V3) : symmDiff X Y = symmDiff Y X := by
  ext x
  simp only [Set.mem_symmDiff]
  tauto

end Kepler.Text
