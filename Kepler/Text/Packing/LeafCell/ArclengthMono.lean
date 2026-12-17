module

public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.CellRigidity
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.DihedralSymmetry
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.BetaBump
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.TopologyFan
public import Kepler.Text.Fan.PolytopeEdges
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Text.Packing.LeafCell.Defs

@[expose] public section

/-!
# Leaf Cells: Spherical Arclength Monotonicity and Planar Geometry

Flyspeck source: `packing/YSSKQOY.hl` and `packing/leaf_cell.hl` (generic lemmas).

Proves `selectd` properties, complex dot and argument identities, spherical arclength
symmetry and monotonicity (`arc_sym`, `TRI_UPS_X_STRICT_POS`, `GBEWYFX`), positive
scalar equivalence (`RE_EQVL_*`), and affine-dimension / coplanarity characterizations
(`AFF_DIM_3`, `Plane`, `coplanar_eq_coplanar_alt`, `NOT_COLLINEAR_AFF_DIM2`, `YBZFUPO`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical ComplexConjugate

noncomputable section

/-! ## Private azimuth–affine bridge kit (for the leaf-cell wedge lemmas) -/

theorem pa18_toFinset3 {v0 v1 w : V3} (h01 : v0 ≠ v1) (h0w : v0 ≠ w) (h1w : v1 ≠ w)
    (hfin : ({v0, v1} ∪ {w} : Set V3).Finite) :
    hfin.toFinset = insert v0 (insert v1 ({w} : Finset V3)) := by
  ext z
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem pa18_collinear3_line_affGe {v0 v1 w x : V3} (hcolx : Collinear3 v0 v1 x)
    (hw : ¬Collinear3 v0 v1 w) : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 : v0 ≠ v1 := ne₁₂_of_not_collinear hw
  have h0w : v0 ≠ w := ne₁₃_of_not_collinear hw
  have h1w : v1 ≠ w := ne₂₃_of_not_collinear hw
  have hfin : ({v0, v1} ∪ {w} : Set V3).Finite :=
    Set.Finite.union (Set.Finite.insert v0 (Set.finite_singleton v1)) (Set.finite_singleton w)
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := v0) (w := v1) h01.symm).1 hcolx
  have hv0 : v0 ∉ insert v1 ({w} : Finset V3) := by
    intro hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
    rcases hcon with h | h
    · exact h01 h
    · exact h0w h
  have hv1 : v1 ∉ ({w} : Finset V3) := by
    intro hcon
    simp only [Finset.mem_singleton] at hcon
    exact h1w hcon
  rw [affGe, Set.mem_setOf_eq, Affsign]
  refine ⟨fun z => if z = v0 then 1 - c else if z = v1 then c else 0, hfin, ?_, ?_, ?_⟩
  · rw [pa18_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp only [h01, h0w, h1w, h0w.symm, h1w.symm, if_neg (Ne.symm h01), if_neg (Ne.symm h0w),
      if_neg (Ne.symm h1w), if_pos rfl, reduceIte]
    linear_combination (norm := module) hc
  · intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    simp only [h0w.symm, h1w.symm, if_neg, reduceIte]
    norm_num
  · rw [pa18_toFinset3 h01 h0w h1w hfin, Finset.sum_insert hv0, Finset.sum_insert hv1,
      Finset.sum_singleton]
    simp only [h01, h0w, h1w, h0w.symm, h1w.symm, if_neg (Ne.symm h01), if_neg (Ne.symm h0w),
      if_neg (Ne.symm h1w), if_pos rfl, reduceIte]
    norm_num

/-- A point of `affGe {v0,v1} {w}` off the base line lies in `affGt`: expand
the combination and split on the coefficient of `w`. -/
theorem pa18_affGe_affGt_of_ncol {v0 v1 w x : V3} (hw : ¬Collinear3 v0 v1 w)
    (hx : ¬Collinear3 v0 v1 x) (hmem : x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3)) :
    x ∈ affGt ({v0, v1} : Set V3) ({w} : Set V3) := by
  have h01 : v0 ≠ v1 := ne₁₂_of_not_collinear hw
  have h0w : v0 ≠ w := ne₁₃_of_not_collinear hw
  have h1w : v1 ≠ w := ne₂₃_of_not_collinear hw
  have hfin : ({v0, v1} ∪ {w} : Set V3).Finite :=
    Set.Finite.union (Set.Finite.insert v0 (Set.finite_singleton v1)) (Set.finite_singleton w)
  have hv0 : v0 ∉ insert v1 ({w} : Finset V3) := by
    intro hcon
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcon
    rcases hcon with h | h
    · exact h01 h
    · exact h0w h
  have hv1 : v1 ∉ ({w} : Finset V3) := by
    intro hcon
    simp only [Finset.mem_singleton] at hcon
    exact h1w hcon
  rw [affGe, Set.mem_setOf_eq, Affsign] at hmem
  obtain ⟨f, hf, hvec, hpos, hone⟩ := hmem
  have hvec3 := hvec
  have hone3 := hone
  rw [pa18_toFinset3 h01 h0w h1w hf] at hvec3 hone3
  simp only [Finset.sum_insert hv0, Finset.sum_insert hv1, Finset.sum_singleton] at hvec3 hone3
  rw [affGt, Set.mem_setOf_eq, Affsign]
  refine ⟨f, hf, hvec, ?_, hone⟩
  intro z hz
  have hzw : z = w := Set.mem_singleton_iff.1 hz
  have hle := hpos z hz
  rw [hzw] at hle ⊢
  by_cases hfw : f w = 0
  · exfalso
    apply hx
    simp only [hfw, zero_smul, add_zero] at hvec3
    have hsum1 : f v0 + f v1 = 1 := by rw [← hone3, hfw, add_zero]
    rw [collinear3_iff_smul (Ne.symm h01)]
    refine ⟨f v1, ?_⟩
    show x - v0 = f v1 • (v1 - v0)
    have h2 : ((f v0 + f v1 - 1 : ℝ)) • v0 = 0 := by rw [hsum1]; norm_num
    linear_combination (norm := module) hvec3 + h2
  · exact lt_of_le_of_ne hle (Ne.symm hfw)

theorem pa18_azim_zero_affGe {v0 v1 w x : V3} (hw : ¬Collinear3 v0 v1 w) :
    azim v0 v1 w x = 0 ↔ x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  constructor
  · intro h0
    by_cases hcolx : Collinear3 v0 v1 x
    · exact pa18_collinear3_line_affGe hcolx hw
    · have hgt : x ∈ affGt ({v0, v1} : Set V3) ({w} : Set V3) :=
        (azim_eq_zero_iff_alt hw hcolx).1 h0
      rcases hgt with ⟨f, hf, hvec, hpos, hone⟩
      rw [affGe, Set.mem_setOf_eq, Affsign]
      exact ⟨f, hf, hvec, fun z hz => le_of_lt (hpos z hz), hone⟩
  · intro hmem
    by_cases hcolx : Collinear3 v0 v1 x
    · rw [azim, if_pos (Or.inr hcolx)]
    · exact (azim_eq_zero_iff_alt hw hcolx).2 (pa18_affGe_affGt_of_ncol hw hcolx hmem)

/-! ## YSSKQOY.hl: general lemmas -/

/-- HOL `selectd_cases` (YSSKQOY.hl:42-53). -/
theorem selectd_cases {α : Type*} [Nonempty α] (P : α → Prop) (d : α) :
    P (selectd P d) ∨ selectd P d = d := by
  by_cases h : ∃ r, P r
  · left
    simp only [selectd, if_pos h]
    exact Classical.epsilon_spec h
  · right; simp [selectd, h]

/-- HOL `selectd_exists` (YSSKQOY.hl:55-63). -/
theorem selectd_exists {α : Type*} [Nonempty α] {P : α → Prop} {d : α}
    (h : ∃ r, P r) : P (selectd P d) := by
  simp only [selectd, if_pos h]
  exact Classical.epsilon_spec h

/-- HOL `DOT_COMPLEX` (YSSKQOY.hl:66-72). -/
theorem DOT_COMPLEX (x y x' y' : ℝ) :
    complexDot (x + y * Complex.I) (x' + y' * Complex.I) = x * x' + y * y' := by
  simp [complexDot, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]

/-- HOL `DOT_RE` (YSSKQOY.hl:74-81). -/
theorem DOT_RE (z1 z2 : ℂ) : complexDot z1 z2 = (z1 * conj z2).re := by
  simp only [complexDot, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- HOL `ARG_0_DIV` (YSSKQOY.hl:99-105). -/
theorem ARG_0_DIV (u v : ℂ) : u / v = 0 ↔ u = 0 ∨ v = 0 := by
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  · exact div_eq_zero_iff

/-- HOL `RE_CEXP_CX` (YSSKQOY.hl:198-204). -/
theorem RE_CEXP_CX (x : ℝ) : (Complex.exp (Complex.I * x)).re = Real.cos x := by
  rw [show Complex.I * x = x * Complex.I from mul_comm _ _]
  exact Complex.exp_ofReal_mul_I_re x

/-- HOL `ARG_CNJ` (YSSKQOY.hl:83-97). -/
theorem ARG_CNJ (z w : ℂ) (hw : w ≠ 0) :
    Complex.arg (z / w) = Complex.arg (z * conj w) := by
  have hr : (0:ℝ) < ‖w‖ ^ 2 := by positivity
  have h2 : (‖w‖ ^ 2 : ℝ) ≠ 0 := hr.ne'
  have h3 : (w * conj w : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hwinv : (w⁻¹ : ℂ) = (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * conj w := by
    refine mul_left_cancel₀ hw ?_
    rw [mul_inv_cancel₀ hw, mul_comm (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) (conj w), ← mul_assoc,
      h3, ← Complex.ofReal_mul, mul_comm, inv_mul_cancel₀ h2, Complex.ofReal_one]
  rw [div_eq_inv_mul, mul_comm (w⁻¹ : ℂ) z, hwinv,
    mul_left_comm z (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) (conj w), Complex.arg_real_mul _ (inv_pos.2 hr)]

/-- HOL `RE_NORM_1` (YSSKQOY.hl:216-224). -/
theorem RE_NORM_1 (z : ℂ) (h : ‖z‖ = 1) : z.re = Real.cos (Complex.arg z) := by
  have hz : z ≠ 0 := by
    intro hc; rw [hc] at h; simpa using h.symm
  have := Complex.cos_arg hz
  rw [h] at this
  simp at this
  linarith

/-- HOL `COS_ARG_VECTOR_ANGLE` (YSSKQOY.hl:226-261), stated with the real^2
`vector_angle` under the complex identification. -/
theorem COS_ARG_VECTOR_ANGLE (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (Complex.arg (u / v)) =
      Real.cos (Real.arccos (complexDot u v / (‖u‖ * ‖v‖))) := by
  have huv : u / v ≠ 0 := by
    rw [ne_eq, div_eq_zero_iff]
    simp [hv, hu]
  have h1 : Real.cos (Complex.arg (u / v)) = (u / v).re / ‖u / v‖ :=
    Complex.cos_arg huv
  have hnorm : ‖u / v‖ = ‖u‖ / ‖v‖ := by
    rw [show u / v = u * v⁻¹ from by ring, norm_mul, norm_inv]; ring
  have hre : (u / v).re = complexDot u v / ‖v‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [complexDot]
    ring
  have hcs : |complexDot u v| ≤ ‖u‖ * ‖v‖ := by
    rw [DOT_RE]
    refine le_trans (Complex.abs_re_le_norm (u * conj v)) ?_
    refine le_trans (norm_mul_le u (conj v)) ?_
    rw [Complex.norm_conj]
  have hdiv : |complexDot u v / (‖u‖ * ‖v‖)| ≤ 1 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < ‖u‖ * ‖v‖ by positivity),
      div_le_iff₀ (show (0:ℝ) < ‖u‖ * ‖v‖ by positivity)]
    linarith
  have hbound := abs_le.1 hdiv
  rw [h1, hnorm, hre]
  have h2 : complexDot u v / ‖v‖ ^ 2 / (‖u‖ / ‖v‖) = complexDot u v / (‖u‖ * ‖v‖) := by
    have hu' : ‖u‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hu)
    have hv' : ‖v‖ ≠ 0 := ne_of_gt (norm_pos_iff.mpr hv)
    field_simp
  rw [h2, Real.cos_arccos hbound.1 hbound.2]

/-- HOL `norm_normalize` (YSSKQOY.hl:189-196; the HL file carries it twice). -/
theorem norm_normalize (v : V3) (h : v ≠ 0) : ‖normalize v‖ = 1 := by
  simp only [normalize, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (fun hc => h (by rw [← norm_eq_zero]; exact hc))

/-- HOL `CARD_UNION_EQ` (YSSKQOY.hl:107-110). -/
theorem CARD_UNION_EQ {α : Type*} {s t u : Set α} (hu : u.Finite)
    (hst : s ∩ t = ∅) (huni : s ∪ t = u) :
    Nat.card s + Nat.card t = Nat.card u := by
  have hs : s.Finite := hu.subset (by rw [← huni]; exact subset_union_left)
  have ht : t.Finite := hu.subset (by rw [← huni]; exact subset_union_right)
  have key : (s ∪ t).ncard = s.ncard + t.ncard :=
    Set.ncard_union_eq (by rw [Set.disjoint_iff_inter_eq_empty]; exact hst) hs ht
  rw [_root_.Nat.card_coe_set_eq, _root_.Nat.card_coe_set_eq,
    _root_.Nat.card_coe_set_eq, ← huni]
  exact key.symm

/-- HOL `INJ_SURJ` (YSSKQOY.hl:112-155). The HOL `INJ f a b` splits into
`Set.InjOn f a` plus the codomain membership of `f` on `a`, which is stated
explicitly here. -/
theorem INJ_SURJ {α β : Type*} {a : Set α} {b : Set β} {f : α → β}
    (ha : a.Finite) (hb : b.Finite) (hcard : Nat.card a = Nat.card b)
    (hi : Set.InjOn f a) (hmem : ∀ x ∈ a, f x ∈ b) :
    ∀ y ∈ b, ∃ x, x ∈ a ∧ f x = y := by
  have him : (f '' a).Finite := ha.image f
  have hcardimg : (f '' a).ncard = a.ncard := by
    have he := hi.encard_image
    rw [← him.cast_ncard_eq, ← ha.cast_ncard_eq] at he
    simpa using he
  have himsub : f '' a ⊆ b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hmem x hx
  have hsub2 : b ∩ f '' a = f '' a := Set.inter_eq_right.2 himsub
  have hun : b ∩ f '' a ∪ (b \ f '' a) = b := Set.inter_union_sdiff b (f '' a)
  rw [hsub2, Set.union_comm] at hun
  have hdiff : (b \ f '' a).Finite := hb.subset Set.sdiff_subset
  have hdisj : Disjoint (b \ f '' a) (f '' a) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    exact h1.2 h2
  have key := Set.ncard_union_eq hdisj hdiff him
  rw [hun] at key
  rw [_root_.Nat.card_coe_set_eq] at hcard
  have hcard' : a.ncard = b.ncard := hcard
  have hzero : (b \ f '' a).ncard = 0 := by
    have h1 := key
    have h2 := hcardimg
    omega
  have hempty : b \ f '' a = ∅ := (Set.ncard_eq_zero hdiff).1 hzero
  intro y hy
  have hmem2 : y ∈ f '' a := by
    by_contra hc
    exact absurd (Set.mem_sdiff y |>.2 ⟨hy, hc⟩) (by rw [hempty]; simp)
  obtain ⟨x, hx, hfx⟩ := (Set.mem_image f a y).1 hmem2
  exact ⟨x, hx, hfx⟩


/-- HOL `INJ_IFF_SURJ` (YSSKQOY.hl:157-185); same explicit codomain-membership
splitting of `INJ` as `INJ_SURJ`. -/
theorem INJ_IFF_SURJ {α β : Type*} {a : Set α} {b : Set β} {f : α → β}
    (ha : a.Finite) (hb : b.Finite) (hcard : Nat.card a = Nat.card b)
    (hmem : ∀ x ∈ a, f x ∈ b) :
    Set.InjOn f a ↔ ∀ y ∈ b, ∃ x, x ∈ a ∧ f x = y := by
  constructor
  · intro hi
    exact INJ_SURJ ha hb hcard hi hmem
  · intro hsurj
    have himg : f '' a = b := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨x, hx, rfl⟩
        exact hmem x hx
      · intro y hy
        obtain ⟨x, hx, hfx⟩ := hsurj y hy
        exact ⟨x, hx, hfx⟩
    have hcardimg : (f '' a).ncard = a.ncard := by
      rw [himg]
      exact hcard.symm
    exact Set.injOn_of_ncard_image_eq hcardimg ha

private theorem upsX_sq_factor (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c)
      = (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  simp only [upsX]
  ring

/-- HOL `TRI_UPS_X_STRICT_POS` (YSSKQOY.hl:340-346). -/
theorem TRI_UPS_X_STRICT_POS (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h1 : c < a + b) (h2 : a < b + c) (h3 : b < c + a) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_sq_factor]
  refine mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    (by linarith)

/-- HOL `ups_x_pos` (YSSKQOY.hl:348-357). -/
theorem ups_x_pos (a b : ℝ) (h1 : 2 ≤ a) (h2 : a ≤ 2.52) (h3 : 2 ≤ b)
    (h4 : b ≤ 2.52) : 0 < upsX (a ^ 2) (b ^ 2) 4 := by
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  rw [sq a, sq b, show (4:ℝ) = 2 * 2 from by norm_num]
  exact TRI_UPS_X_STRICT_POS a b 2 ha hb (by norm_num) (by linarith) (by linarith)
    (by linarith)

/-- HOL `SEC_DOT` (YSSKQOY.hl:263-285), over `V3` with Kepler.Text's
`vector_angle`. -/
theorem SEC_DOT (u v : V3) (r ψ : ℝ) (hr : 0 < r) (hψ1 : 0 ≤ ψ)
    (hψ2 : ψ < Real.pi / 2) (hv : ‖v‖ = r / Real.cos ψ) (hu : ‖u‖ = r)
    (hcos : Real.cos (vectorAngle u v) = Real.cos ψ) :
    u ⬝ᵥ (v - u) = 0 := by
  have hcosψ : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)
  have hv0 : v ≠ 0 := by
    intro hc
    rw [hc, norm_zero, eq_comm, div_eq_zero_iff] at hv
    exact hcosψ.ne' (hv.resolve_left hr.ne')
  have hu0 : u ≠ 0 := by
    intro hc
    rw [hc, norm_zero] at hu
    exact hr.ne' hu.symm
  have hsplit : vectorAngle u v =
      Real.arccos ((u ⬝ᵥ v) / (‖u‖ * ‖v‖)) := by
    rw [vectorAngle, if_neg (by simp [hu0, hv0])]
  have hcs : |(u ⬝ᵥ v : ℝ)| ≤ ‖u‖ * ‖v‖ := by
    have := abs_real_inner_le_norm (x := u) (y := v)
    rwa [Kepler.Geom.inner_eq_dot] at this
  have hcs1 : -1 ≤ (u ⬝ᵥ v) / (‖u‖ * ‖v‖) ∧ (u ⬝ᵥ v) / (‖u‖ * ‖v‖) ≤ 1 := by
    obtain ⟨hn1, hn2⟩ := abs_le.1 hcs
    constructor
    · rw [le_div_iff₀ (show (0:ℝ) < ‖u‖ * ‖v‖ by positivity)]
      linarith
    · rw [div_le_iff₀ (show (0:ℝ) < ‖u‖ * ‖v‖ by positivity)]
      linarith
  have hval : Real.cos (Real.arccos ((u ⬝ᵥ v) / (‖u‖ * ‖v‖))) =
      (u ⬝ᵥ v) / (‖u‖ * ‖v‖) := Real.cos_arccos hcs1.1 hcs1.2
  have hkey : (u ⬝ᵥ v : ℝ) = r ^ 2 := by
    have h1 : Real.cos ψ = (u ⬝ᵥ v) / (‖u‖ * ‖v‖) := by
      rw [← Real.cos_arccos hcs1.1 hcs1.2, ← hsplit, eq_comm]
      exact hcos
    rw [hu, hv] at h1
    have ht0 : (u ⬝ᵥ v : ℝ) ≠ 0 := by
      intro hc
      rw [hc, zero_div] at h1
      exact hcosψ.ne' h1
    have hden : r * (r / Real.cos ψ) ≠ 0 :=
      mul_ne_zero hr.ne' (div_ne_zero hr.ne' hcosψ.ne')
    have h3 : Real.cos ψ * (r * (r / Real.cos ψ))
        = (u ⬝ᵥ v) / (r * (r / Real.cos ψ)) * (r * (r / Real.cos ψ)) :=
      congrArg (fun x : ℝ => x * (r * (r / Real.cos ψ))) h1
    have h2 : Real.cos ψ * (r * (r / Real.cos ψ)) = u ⬝ᵥ v := by
      rw [h3]
      exact div_mul_cancel₀ _ hden
    rw [← h2]
    field_simp
  rw [dotProduct_sub, hkey]
  rw [← Kepler.Geom.norm_sq_eq_dot, hu]
  ring

/-- HOL `Arc_properties.arc_sym` (the `arclength` symmetry in its first two
arguments; used by `yssk_reduction`). -/
theorem arc_sym (a b c : ℝ) : arcLength a b c = arcLength b a c := by
  have hu : upsX (a * a) (b * b) (c * c) = upsX (b * b) (a * a) (c * c) := by
    simp only [upsX]; ring
  have hy : c * c - a * a - b * b = c * c - b * b - a * a := by ring
  rw [arcLength, arcLength, hu, hy]

/-- HOL `arclength2` (YSSKQOY.hl:297-313): `arclength 2 (2 h) 2 = acs (h/2)`
on the flyspeck range `1 ≤ h ≤ h0`. -/
theorem arclength2 {h : ℝ} (h1 : 1 ≤ h) (h2 : h ≤ h0) :
    arcLength 2 (2 * h) 2 = Real.arccos (h / 2) := by
  have hv : h0 = 1.26 := rfl
  have hh : (0:ℝ) < h := by linarith
  have h126 : h ≤ 1.26 := by linarith
  have hp : (0:ℝ) < 4 - h * h := by nlinarith
  have hx : Real.sqrt (upsX (2 * 2) ((2 * h) * (2 * h)) (2 * 2))
      = 4 * h * Real.sqrt (4 - h * h) := by
    have hup : upsX (2 * 2) ((2 * h) * (2 * h)) (2 * 2) = (4 * h) ^ 2 * (4 - h * h) := by
      simp only [upsX]; ring
    have h4 : (0:ℝ) ≤ 4 * h := by nlinarith
    rw [hup, Real.sqrt_mul (sq_nonneg (4 * h)), Real.sqrt_sq h4]
  have hneg : (2 * 2 - 2 * 2 - (2 * h) * (2 * h) : ℝ) < 0 := by nlinarith
  have hyx : |2 * 2 - 2 * 2 - (2 * h) * (2 * h)| < 4 * h * Real.sqrt (4 - h * h) := by
    rw [abs_of_neg hneg]
    have hsqrt : h < Real.sqrt (4 - h * h) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hstep : h * h < h * Real.sqrt (4 - h * h) :=
      mul_lt_mul_of_pos_left hsqrt hh
    nlinarith
  have hatn : atn2 (Real.sqrt (upsX (2 * 2) ((2 * h) * (2 * h)) (2 * 2)))
      (2 * 2 - 2 * 2 - (2 * h) * (2 * h))
      = Real.arctan (-(h / Real.sqrt (4 - h * h))) := by
    rw [atn2, hx, if_pos hyx, show (2 * 2 - 2 * 2 - (2 * h) * (2 * h) : ℝ) = -(4 * h * h) from
      by ring]
    congr 1
    field_simp
  have hten : (1:ℝ) + (h / Real.sqrt (4 - h * h)) ^ 2 = 4 / (4 - h * h) := by
    rw [div_pow, Real.sq_sqrt hp.le, one_add_div hp.ne']
    congr 1
    ring
  have htsqrt : Real.sqrt (1 + (h / Real.sqrt (4 - h * h)) ^ 2)
      = 2 / Real.sqrt (4 - h * h) := by
    rw [hten, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
  calc arcLength 2 (2 * h) 2
      = Real.pi / 2 + atn2 (Real.sqrt (upsX (2 * 2) ((2 * h) * (2 * h)) (2 * 2)))
          (2 * 2 - 2 * 2 - (2 * h) * (2 * h)) := rfl
    _ = Real.pi / 2 + Real.arctan (-(h / Real.sqrt (4 - h * h))) := by rw [hatn]
    _ = Real.pi / 2 - Real.arcsin (h / 2) := by
        rw [show Real.pi / 2 + Real.arctan (-(h / Real.sqrt (4 - h * h)))
            = Real.pi / 2 - Real.arctan (h / Real.sqrt (4 - h * h)) from by
              rw [Real.arctan_neg]; ring,
          Real.arctan_eq_arcsin, htsqrt, div_div_div_comm]
        have hd0 : Real.sqrt (4 - h * h) ≠ 0 := (Real.sqrt_ne_zero hp.le).2 hp.ne'
        rw [div_self hd0, div_one]
    _ = Real.arccos (h / 2) := by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin]

/-- HOL `yssk_reduction` (YSSKQOY.hl:316-338): `YSSKQOY` reduces to the
four-point monotonicity of `arclength`. -/
theorem yssk_reduction
    (hmono : ∀ a1 a2 b1 b2 : ℝ, 2 ≤ a1 → a1 ≤ a2 → a2 ≤ 2 * h0 →
      2 ≤ b1 → b1 ≤ b2 → b2 ≤ 2 * h0 →
      0 ≤ arcLength a2 b2 2 - arcLength a1 b2 2 - arcLength a2 b1 2 +
        arcLength a1 b1 2)
    {h h' : ℝ} (hh1 : 1 ≤ h) (hh2 : h ≤ h0) (hh1' : 1 ≤ h') (hh2' : h' ≤ h0) :
    Real.arccos (h / 2) + Real.arccos (h' / 2) - Real.pi / 3 ≤
      arcLength (2 * h) (2 * h') 2 := by
  have h2h : 2 ≤ 2 * h := by linarith
  have h2h0 : 2 * h ≤ 2 * h0 := by linarith
  have h2h' : 2 ≤ 2 * h' := by linarith
  have h2h0' : 2 * h' ≤ 2 * h0 := by linarith
  have hstep := hmono 2 (2 * h) 2 (2 * h') le_rfl h2h h2h0 le_rfl h2h' h2h0'
  have e1 : arcLength 2 (2 * h') 2 = Real.arccos (h' / 2) := arclength2 hh1' hh2'
  have e2 : arcLength (2 * h) 2 2 = arcLength 2 (2 * h) 2 := arc_sym _ _ _
  have e3 : arcLength 2 (2 * h) 2 = Real.arccos (h / 2) := arclength2 hh1 hh2
  have e4 : arcLength 2 2 2 = Real.pi / 3 := by
    have h1' : arcLength 2 (2 * 1) 2 = Real.arccos (1 / 2) :=
      arclength2 (by norm_num)
        (by have hv : h0 = 1.26 := rfl; linarith)
    rw [show 2 * 1 = (2:ℝ) from by ring] at h1'
    rw [h1', Real.arccos_eq_pi_div_two_sub_arcsin, ← Real.sin_pi_div_six,
      Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [e1, e2, e3, e4] at hstep
  linarith

/-! ## leaf_cell.hl: generic lemmas -/

/-- HOL `plane` (collect_geom.hl:217-218). -/
def Plane (x : Set V3) : Prop :=
  ∃ u v w : V3, ¬Collinear3 u v w ∧ x = affineSpan ℝ {u, v, w}

/-- HOL `coplanar_alt` (collect_geom.hl:222). -/
def CoplanarAlt (S : Set V3) : Prop := ∃ x : Set V3, Plane x ∧ S ⊆ x

/-- `finrank` of the span of a single vector in `V3` is at most 1, so the span
is a proper subspace and some vector lies outside (helper for
`coplanar_eq_coplanar_alt`). -/
private theorem pa18_exists_notMem_span_single (d : V3) :
    ∃ e : V3, e ∉ Submodule.span ℝ ({d} : Set V3) := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({d} : Set V3)) ≤ 1 := by
    refine le_trans (finrank_span_le_card (R := ℝ) (M := V3) (s := ({d} : Set V3))) ?_
    simp
  have hne : Submodule.span ℝ ({d} : Set V3) ≠ ⊤ := by
    intro htop
    have h3 : Module.finrank ℝ (⊤ : Submodule ℝ V3) = 3 := by
      rw [finrank_top]
      exact finrank_euclideanSpace_fin
    rw [htop] at h1
    omega
  exact SetLike.exists_not_mem_of_ne_top _ hne

/-- HOL `coplanar_eq_coplanar_alt` (leaf_cell.hl:23-27); the → direction
needs a non-collinear triple spanning the hull of a collinear one: a common
line `p₀ + ℝ·d` is completed to the plane `affineSpan {p₀, p₀+d, p₀+e}` with
`e ∉ span {d}` (degenerate case `d = 0` uses two independent offsets). -/
theorem coplanar_eq_coplanar_alt {s : Set V3} : Coplanar s ↔ CoplanarAlt s := by
  constructor
  · rintro ⟨u, v, w, hsub⟩
    by_cases hnc : Collinear3 u v w
    · obtain ⟨p₀, d, hd⟩ :=
        (collinear_iff_exists_forall_eq_smul_vadd ({u, v, w} : Set V3)).mp hnc
      rcases eq_or_ne d 0 with hd0 | hdne
      · -- all three points coincide with p₀; any plane through p₀ works
        obtain ⟨e, he⟩ := pa18_exists_notMem_span_single d
        have he0 : e ≠ 0 := by
          intro h0
          apply he
          rw [h0, hd0, Submodule.span_singleton_eq_bot.mpr rfl]
          exact Submodule.zero_mem _
        obtain ⟨f, hf⟩ := pa18_exists_notMem_span_single e
        refine ⟨affineSpan ℝ ({p₀, p₀ + e, p₀ + f} : Set V3),
          ⟨p₀, p₀ + e, p₀ + f, ?_, rfl⟩, ?_⟩
        · intro hcol
          have hpe : p₀ + e ≠ p₀ := by
            intro h0
            rw [add_eq_left] at h0
            exact he0 h0
          obtain ⟨c₀, hc₀⟩ := (collinear3_iff_smul hpe).mp hcol
          apply hf
          rw [Submodule.mem_span_singleton]
          refine ⟨c₀, ?_⟩
          rw [show ((p₀ + e : V3) - p₀) = e from by simp,
            show ((p₀ + f : V3) - p₀) = f from by simp] at hc₀
          exact hc₀.symm
        · have h3 : ({u, v, w} : Set V3) ⊆ {p₀} := by
            intro q hq
            obtain ⟨c, hc⟩ := hd q hq
            rw [hd0] at hc
            simpa using hc
          have hle : affineSpan ℝ ({u, v, w} : Set V3) ≤
              affineSpan ℝ ({p₀, p₀ + e, p₀ + f} : Set V3) := by
            refine affineSpan_mono ℝ (Set.Subset.trans h3 ?_)
            intro q hq
            rw [Set.mem_singleton_iff.1 hq]
            exact Set.mem_insert p₀ ({p₀ + e, p₀ + f} : Set V3)
          intro q hq
          exact hle (hsub hq)
      · -- the three points sit on the line p₀ + ℝ·d; complete it to a plane
        obtain ⟨e, he⟩ := pa18_exists_notMem_span_single d
        refine ⟨affineSpan ℝ ({p₀, p₀ + d, p₀ + e} : Set V3),
          ⟨p₀, p₀ + d, p₀ + e, ?_, rfl⟩, ?_⟩
        · intro hcol
          have hpd : p₀ + d ≠ p₀ := by
            intro h0
            rw [add_eq_left] at h0
            exact hdne h0
          obtain ⟨c₀, hc₀⟩ := (collinear3_iff_smul hpd).mp hcol
          apply he
          rw [Submodule.mem_span_singleton]
          refine ⟨c₀, ?_⟩
          rw [show ((p₀ + e : V3) - p₀) = e from by simp,
            show ((p₀ + d : V3) - p₀) = d from by simp] at hc₀
          exact hc₀.symm
        · have hpair : affineSpan ℝ ({p₀, p₀ + d} : Set V3) ≤
            affineSpan ℝ ({p₀, p₀ + d, p₀ + e} : Set V3) :=
            affineSpan_mono ℝ (by
              intro x hx
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl
              · exact Set.mem_insert _ _
              · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          have hle : affineSpan ℝ ({u, v, w} : Set V3) ≤
              affineSpan ℝ ({p₀, p₀ + d, p₀ + e} : Set V3) := by
            refine affineSpan_le_of_subset_coe ?_
            intro q hq
            obtain ⟨c, hc⟩ := hd q hq
            have h1 : q ∈ (affineSpan ℝ ({p₀, p₀ + d} : Set V3) : Set V3) := by
              refine SetLike.mem_coe.2 ?_
              rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
              refine ⟨c, ?_⟩
              rw [hc, AffineMap.lineMap_apply, vsub_eq_sub,
                show ((p₀ + d : V3) - p₀) = d from by simp]
            exact SetLike.mem_coe.mp (hpair h1)
          intro q hq
          exact hle (hsub hq)
    · exact ⟨affineSpan ℝ ({u, v, w} : Set V3), ⟨u, v, w, hnc, rfl⟩, hsub⟩
  · rintro ⟨x, ⟨u, v, w, -, rfl⟩, hsub⟩
    exact ⟨u, v, w, hsub⟩

/-- HOL `RE_EQVL_IMP_SYM` (leaf_cell.hl:28-41). -/
theorem RE_EQVL_IMP_SYM {a b : ℝ} (h : reEqvl a b) : reEqvl b a := by
  obtain ⟨t, ht, hab⟩ := h
  exact ⟨t⁻¹, inv_pos.2 ht, by rw [hab]; field_simp⟩

/-- HOL `RE_EQVL_SYM` (leaf_cell.hl:42-49). -/
theorem RE_EQVL_SYM (a b : ℝ) : reEqvl a b ↔ reEqvl b a :=
  ⟨RE_EQVL_IMP_SYM, RE_EQVL_IMP_SYM⟩

/-- HOL `RE_EQVL_SCALE1` (leaf_cell.hl:50-71). -/
theorem RE_EQVL_SCALE1 (a b t : ℝ) (ht : 0 < t) :
    reEqvl (t * a) b ↔ reEqvl a b := by
  constructor
  · rintro ⟨s, hs, hsa⟩
    exact ⟨s / t, div_pos hs ht, by
      rw [show s / t * b = s * b / t from by field_simp, eq_div_iff ht.ne', mul_comm]
      exact hsa⟩
  · rintro ⟨u, hu, hua⟩
    exact ⟨t * u, mul_pos ht hu, by rw [hua]; ring⟩

/-- HOL `RE_EQVL_SCALE2` (leaf_cell.hl:72-79). -/
theorem RE_EQVL_SCALE2 (a b t : ℝ) (ht : 0 < t) :
    reEqvl a (t * b) ↔ reEqvl a b := by
  constructor
  · rintro ⟨s, hs, hsa⟩
    exact ⟨s * t, mul_pos hs ht, by rw [hsa]; ring⟩
  · rintro ⟨u, hu, hua⟩
    exact ⟨u / t, div_pos hu ht, by
      rw [show u / t * (t * b) = u * b from by field_simp]
      exact hua⟩

/-- HOL `RE_EQVL_REFL` (leaf_cell.hl:80-90). -/
theorem RE_EQVL_REFL (a : ℝ) : reEqvl a a := ⟨1, one_pos, by ring⟩

/-- HOL `AFF_DIM_3` (leaf_cell.hl:209-226 intermediate). -/
theorem AFF_DIM_3 (a b c : V3) : affDim {a, b, c} ≤ 2 := by
  rw [affDim]
  split
  · norm_num
  · have hsub : vectorSpan ℝ {a, b, c} ≤ Submodule.span ℝ ({a - b, a - c} : Set V3) := by
      rw [vectorSpan_eq_span_vsub_set_left (k := ℝ) (Set.mem_insert a ({b, c} : Set V3)),
        Submodule.span_le]
      rintro d ⟨x, hx, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · show x -ᵥ x ∈ Submodule.span ℝ ({x - b, x - c} : Set V3)
        rw [vsub_self]
        exact Submodule.zero_mem _
      · show a - x ∈ Submodule.span ℝ ({a - x, a - c} : Set V3)
        exact Submodule.subset_span (Set.mem_insert (a - x) {a - c})
      · show a - x ∈ Submodule.span ℝ ({a - b, a - x} : Set V3)
        exact Submodule.subset_span (by
          rw [Set.mem_insert_iff]
          exact Or.inr (Set.mem_singleton _))
    have hcard : (Module.finrank ℝ
        (Submodule.span ℝ ({a - b, a - c} : Set V3))) ≤ 2 := by
      refine le_trans (finrank_span_le_card (R := ℝ) (M := V3)
        (s := ({a - b, a - c} : Set V3))) ?_
      have hncard : ({a - b, a - c} : Set V3).toFinset.card
          ≤ ({a - c} : Set V3).ncard + 1 := by
        have h1 : ({a - b, a - c} : Set V3).ncard ≤ ({a - c} : Set V3).ncard + 1 :=
          Set.ncard_insert_le (a - b) ({a - c} : Set V3)
        have h2 : ({a - b, a - c} : Set V3).ncard = ({a - b, a - c} : Set V3).toFinset.card :=
          Set.ncard_eq_toFinset_card' _
        omega
      have h3 : ({a - c} : Set V3).ncard = 1 := Set.ncard_singleton _
      omega
    have h1 : Module.finrank ℝ (vectorSpan ℝ {a, b, c})
        ≤ Module.finrank ℝ (Submodule.span ℝ ({a - b, a - c} : Set V3)) :=
      Submodule.finrank_mono hsub
    linarith

/-- HOL `COPLANAR_IMP_AFF_DIM` (leaf_cell.hl:209-226): a coplanar set lives in
a three-point affine span, whose direction has dimension at most 2. -/
theorem COPLANAR_IMP_AFF_DIM {s : Set V3} (h : Coplanar s) : affDim s ≤ 2 := by
  obtain ⟨u, v, w, hsub⟩ := h
  by_cases hse : s = ∅
  · rw [hse, affDim_empty]
    norm_num
  · have h3 : ({u, v, w} : Set V3) ≠ ∅ := fun hc =>
      absurd (Set.mem_insert u ({v, w} : Set V3))
        (by rw [hc]; simp)
    have h2 := AFF_DIM_3 u v w
    rw [affDim, if_neg h3] at h2
    have hspanne : ((affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) ≠ ∅ := fun hc =>
      absurd (SetLike.mem_coe.2
        (mem_affineSpan ℝ (Set.mem_insert u ({v, w} : Set V3))))
        (by rw [hc]; simp)
    have hveq : vectorSpan ℝ ((affineSpan ℝ ({u, v, w} : Set V3) : Set V3))
        = vectorSpan ℝ ({u, v, w} : Set V3) := by
      rw [← AffineSubspace.direction_eq_vectorSpan, direction_affineSpan]
    have hmono : affDim s ≤ affDim ((affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) :=
      affDim_mono hsub (Set.nonempty_iff_ne_empty.2 hse)
    rw [affDim, if_neg hse] at hmono
    have hspaneq : affDim ((affineSpan ℝ ({u, v, w} : Set V3) : Set V3))
        = (Module.finrank ℝ (vectorSpan ℝ ({u, v, w} : Set V3)) : ℤ) := by
      rw [affDim, if_neg hspanne]
      congr 1
      rw [hveq]
    rw [affDim, if_neg hse]
    rw [hspaneq] at hmono
    exact hmono.trans h2

/-- HOL `NOT_COLLINEAR_AFF_DIM2` (leaf_cell.hl:3913-3926). -/
theorem NOT_COLLINEAR_AFF_DIM2 (a b c : V3) (h : ¬Collinear3 a b c) :
    affDim {a, b, c} = 2 := by
  have hne : ({a, b, c} : Set V3) ≠ ∅ := by
    intro hc
    have hm : a ∈ ({a, b, c} : Set V3) := Set.mem_insert a ({b, c} : Set V3)
    rw [hc] at hm
    exact hm
  have hle := AFF_DIM_3 a b c
  have hge : ¬(Module.finrank ℝ (vectorSpan ℝ {a, b, c}) ≤ 1) := by
    intro h1
    exact h (show Collinear ℝ ({a, b, c} : Set V3) from
      (collinear_iff_finrank_le_one (s := ({a, b, c} : Set V3))).2 h1)
  rw [affDim, if_neg hne] at hle ⊢
  have h2 := hge
  push_neg at h2
  have hcast : (1:ℤ) < (Module.finrank ℝ (vectorSpan ℝ {a, b, c}) : ℤ) :=
    by exact_mod_cast h2
  omega

/-- Re-splice of PackingAuto6's private `p6_affDim_insert` (HOL
`AFF_DIM_INSERT` content): inserting a point outside the affine span raises
the affine dimension by one. -/
theorem pa18_affDim_insert (S : Set V3) (y : V3) (hne : S.Nonempty)
    (hy : y ∉ (affineSpan ℝ S : Set V3)) :
    affDim (insert y S) = affDim S + 1 := by
  obtain ⟨y0, hy0⟩ := hne
  have hy0S : y0 ∈ (affineSpan ℝ S : Set V3) := subset_affineSpan ℝ S hy0
  set D := vectorSpan ℝ S with hD
  have mD : ∀ a ∈ S, ∀ b ∈ S, (a - b) ∈ D := by
    intro a ha b hb
    rw [hD, vectorSpan_def]
    exact Submodule.subset_span (Set.mem_vsub.2 ⟨a, ha, b, hb, rfl⟩)
  have hvec : vectorSpan ℝ (insert y S) = D ⊔ Submodule.span ℝ {y - y0} := by
    have hgen : (y - y0) ∈ vectorSpan ℝ (insert y S) := by
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨y, Set.mem_insert _ _,
        y0, Set.mem_insert_of_mem _ hy0, rfl⟩)
    have hmono : vectorSpan ℝ S ≤ vectorSpan ℝ (insert y S) :=
      vectorSpan_mono (k := ℝ) (Set.subset_insert y S)
    have hsb : ∀ r ∈ Submodule.span ℝ {y - y0}, r ∈ vectorSpan ℝ (insert y S) := by
      intro r hm
      rw [Submodule.mem_span_singleton] at hm
      obtain ⟨s, rfl⟩ := hm
      exact Submodule.smul_mem _ s hgen
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      intro g hg
      obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_vsub.1 hg
      rw [SetLike.mem_coe]
      rcases Set.mem_insert_iff.1 hx with hxe | hx
      · rcases Set.mem_insert_iff.1 hx' with hxe' | hx'
        · rw [hxe, hxe', vsub_self]
          exact Submodule.zero_mem _
        · rw [hxe, vsub_eq_sub]
          have hv : (y - x' : V3) = (y - y0) + -(x' - y0) := by abel
          have hA : (x' - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_left (mD x' hx' y0 hy0)
          have hC : (y - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_right (Submodule.subset_span
              (Set.mem_singleton (y - y0)))
          rw [hv]
          exact Submodule.add_mem (D ⊔ Submodule.span ℝ {y - y0}) hC
            (Submodule.neg_mem (D ⊔ Submodule.span ℝ {y - y0}) hA)
      · rcases Set.mem_insert_iff.1 hx' with hxe' | hx'
        · rw [hxe', vsub_eq_sub]
          have hv : (x - y : V3) = (x - y0) + -(y - y0) := by abel
          have hA : (x - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_left (mD x hx y0 hy0)
          have hC : (y - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_right (Submodule.subset_span
              (Set.mem_singleton (y - y0)))
          rw [hv]
          exact Submodule.add_mem (D ⊔ Submodule.span ℝ {y - y0}) hA
            (Submodule.neg_mem (D ⊔ Submodule.span ℝ {y - y0}) hC)
        · exact Submodule.mem_sup_left (mD x hx x' hx')
    · intro w hw
      rcases Submodule.mem_sup.1 hw with ⟨a, ha, b, hb, hab⟩
      have haD : a ∈ vectorSpan ℝ (insert y S) := hmono ha
      have hbD : b ∈ vectorSpan ℝ (insert y S) := hsb b hb
      rw [← hab]
      exact add_mem haD hbD
  have hvD : y - y0 ∉ D := by
    intro h
    apply hy
    have hmem : (y - y0) +ᵥ y0 ∈ (affineSpan ℝ S : Set V3) :=
      AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact h) hy0S
    have h2 : (y - y0 : V3) +ᵥ y0 = y := by rw [vadd_eq_add]; abel
    rw [h2] at hmem
    exact hmem
  have hinf : D ⊓ Submodule.span ℝ {y - y0} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hwK : w ∈ D := (Submodule.mem_inf.1 hw).1
    have hwS := (Submodule.mem_inf.1 hw).2
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    have hs0 : s = 0 := by
      by_contra hs0
      have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0
      have h2 : (s⁻¹ • (s • (y - y0)) : V3) ∈ D := Submodule.smul_mem _ _ hwK
      rw [smul_smul, hinv, one_smul] at h2
      exact hvD h2
    rw [hs0, zero_smul]
  have hvyne : (y - y0 : V3) ≠ 0 := by
    intro h0
    rw [h0] at hvD
    exact hvD (Submodule.zero_mem D)
  have hfr : Module.finrank ℝ (vectorSpan ℝ (insert y S))
      = Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span ℝ {y - y0})
    rw [hinf, finrank_bot] at h2
    have h3 : Module.finrank ℝ (Submodule.span ℝ {y - y0}) = 1 :=
      finrank_span_singleton hvyne
    rw [h3] at h2
    rw [hvec]
    omega
  have hneI : (insert y S).Nonempty := ⟨y0, Set.mem_insert_of_mem _ hy0⟩
  have hneI' : insert y S ≠ ∅ := Set.nonempty_iff_ne_empty.mp hneI
  simp only [affDim, if_neg hneI', if_neg (Set.nonempty_iff_ne_empty.mp ⟨y0, hy0⟩)]
  rw [hfr]
  omega

/-- HOL `COPLANAR_INSERT` (leaf_cell.hl:227-240): a point whose insertion
stays coplanar already sits in the affine span (contrapositive of the
`+1` dimension jump of `pa18_affDim_insert`). -/
theorem COPLANAR_INSERT {s : Set V3} (p : V3) (h : affDim s = 2)
    (hc : Coplanar (insert p s)) : p ∈ affineSpan ℝ s := by
  by_contra hcon
  have hne : s.Nonempty := by
    by_contra h0
    by_cases h0' : s = ∅
    · rw [affDim, h0'] at h
      norm_num at h
    · exact absurd (Set.nonempty_iff_ne_empty.2 h0') h0
  have hins := pa18_affDim_insert s p hne hcon
  have hle := COPLANAR_IMP_AFF_DIM hc
  rw [hins, h] at hle
  norm_num at hle

/-- HOL `COPLANAR_UNION` (leaf_cell.hl:241-303). -/
theorem COPLANAR_UNION {P Q : Set V3} {a b : V3} (hP : P ≠ ∅) (hQ : Q ≠ ∅)
    (h1 : ∀ p ∈ P, ¬Collinear3 p a b) (h2 : ∀ q ∈ Q, ¬Collinear3 q a b)
    (h3 : ∀ p ∈ P, ∀ q ∈ Q, Coplanar ({p, q, a, b} : Set V3)) :
    Coplanar (P ∪ Q ∪ {a, b} : Set V3) := by
  obtain ⟨x, hxP⟩ := Set.nonempty_iff_ne_empty.2 hP
  obtain ⟨y, hyQ⟩ := Set.nonempty_iff_ne_empty.2 hQ
  -- The stem point `x ∈ P` (with `y ∈ Q` as auxiliary) absorbs both sides:
  -- `y ∈ affineSpan ℝ {x, a, b}` by COPLANAR_INSERT, hence the `{y,a,b}`-span
  -- (which absorbs P) sits inside the `{x,a,b}`-span (which absorbs Q).
  have hdim : affDim ({x, a, b} : Set V3) = 2 :=
    NOT_COLLINEAR_AFF_DIM2 x a b (h1 x hxP)
  have hdim' : affDim ({y, a, b} : Set V3) = 2 :=
    NOT_COLLINEAR_AFF_DIM2 y a b (h2 y hyQ)
  have hyMem0 : Coplanar ({y, x, a, b} : Set V3) := by
    have h0 := h3 x hxP y hyQ
    have heqy : ({x, y, a, b} : Set V3) = ({y, x, a, b} : Set V3) := by
      ext w
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [heqy] at h0
  have hyMem : y ∈ (affineSpan ℝ ({x, a, b} : Set V3) : Set V3) :=
    COPLANAR_INSERT y hdim hyMem0
  have hspanle : (affineSpan ℝ ({y, a, b} : Set V3) : Set V3)
      ⊆ (affineSpan ℝ ({x, a, b} : Set V3) : Set V3) := by
    intro w hw
    have hle : affineSpan ℝ ({y, a, b} : Set V3)
        ≤ affineSpan ℝ ({x, a, b} : Set V3) :=
      affineSpan_le_of_subset_coe (by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with hw | hw | hw
        · rw [hw]
          exact hyMem
        · rw [hw]
          exact subset_affineSpan ℝ ({x, a, b} : Set V3)
            (Set.mem_insert_of_mem x (Set.mem_insert a ({b} : Set V3)))
        · rw [hw]
          exact subset_affineSpan ℝ ({x, a, b} : Set V3)
            (Set.mem_insert_of_mem x (Set.mem_insert_of_mem a (Set.mem_singleton b))))
    exact SetLike.mem_coe.mp (hle (SetLike.mem_coe.mpr hw))
  refine ⟨x, a, b, ?_⟩
  intro z hz
  rcases (Set.mem_union z (P ∪ Q) ({a, b} : Set V3)).1 hz with hz | hz
  · rcases (Set.mem_union z P Q).1 hz with hz | hz
    · -- z ∈ P: absorbed into the {y, a, b}-span
      exact hspanle (COPLANAR_INSERT z hdim' (h3 z hz y hyQ))
    · -- z ∈ Q: swap {x, z, a, b} into insert-z shape first
      have hxz := h3 x hxP z hz
      have heq : ({x, z, a, b} : Set V3) = ({z, x, a, b} : Set V3) := by
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [heq] at hxz
      exact COPLANAR_INSERT z hdim hxz
  · -- z ∈ {a, b}
    exact subset_affineSpan ℝ ({x, a, b} : Set V3) (Set.mem_insert_of_mem x hz)

/-- HOL `CONNECTED_SEGMENT_NOT_COVERED` (leaf_cell.hl:304-327): a segment is
preconnected, so two disjoint open sets cannot separate its endpoints. -/
theorem CONNECTED_SEGMENT_NOT_COVERED {A B : Set V3} {a b : V3}
    (hA : IsOpen A) (hB : IsOpen B) (ha : a ∈ A) (hb : b ∈ B) (hd : A ∩ B = ∅) :
    ∃ x, x ∈ segment ℝ a b ∧ x ∉ A ∧ x ∉ B := by
  by_contra hcon
  push_neg at hcon
  have hconn := (convex_segment a b).isPreconnected
  have hsub : (segment ℝ a b) ⊆ A ∪ B := fun y hy => by
    by_cases hyA : y ∈ A
    · exact Set.mem_union_left _ hyA
    · exact Set.mem_union_right _ (hcon y hy hyA)
  obtain ⟨x, hxmem, hxAB⟩ := hconn A B hA hB hsub
    ⟨a, left_mem_segment ℝ a b, ha⟩ ⟨b, right_mem_segment ℝ a b, hb⟩
  rw [hd, Set.mem_empty_iff_false] at hxAB
  exact hxAB

/-- HOL `WEDGE_GE_NULL` (leaf_cell.hl:91-106): when the second ray coincides
with the first in azimuth, the closed wedge is the half-plane `aff_ge`. -/
theorem WEDGE_GE_NULL (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) (haz : azim u0 u1 v1 v2 = 0) :
    wedgeGe u0 u1 v1 v2 = affGe {u0, u1} {v1} := by
  refine Set.ext (fun z => ?_)
  constructor
  · intro hz
    rw [wedgeGe, Set.mem_setOf_eq, haz] at hz
    exact (pa18_azim_zero_affGe h1).1 (le_antisymm hz.2 hz.1)
  · intro hz
    rw [wedgeGe, Set.mem_setOf_eq]
    have h0 : azim u0 u1 v1 z = 0 := (pa18_azim_zero_affGe h1).2 hz
    refine ⟨azim_nonneg u0 u1 v1 z, ?_⟩
    rw [h0, haz]

/-- HOL `WEDGE_WEDGE_GE` (leaf_cell.hl:107-153): the closed wedge splits into
the open wedge and the two bounding half-planes. -/
theorem WEDGE_WEDGE_GE (u0 u1 v1 v2 : V3) (h1 : ¬Collinear3 u0 u1 v1)
    (h2 : ¬Collinear3 u0 u1 v2) :
    wedgeGe u0 u1 v1 v2 ⊆ wedge u0 u1 v1 v2 ∪ affGe {u0, u1} {v1} ∪
      affGe {u0, u1} {v2} := by
  intro z hz
  rw [wedgeGe, Set.mem_setOf_eq] at hz
  by_cases h0 : azim u0 u1 v1 z = 0
  · exact Set.mem_union_left _ (Or.inr ((pa18_azim_zero_affGe h1).1 h0))
  · by_cases hcol : Collinear3 u0 u1 z
    · exact absurd (by rw [azim, if_pos (Or.inr hcol)] : azim u0 u1 v1 z = 0) h0
    · rcases lt_or_eq_of_le hz.2 with hlt | heq
      · refine Set.mem_union_left _ (Or.inl ⟨hcol, ?_, hlt⟩)
        exact lt_of_le_of_ne (azim_nonneg u0 u1 v1 z) (Ne.symm h0)
      · have hiff := azim_eq_azim_iff h1 h2 hcol
        have hgt : z ∈ affGt ({u0, u1} : Set V3) ({v2} : Set V3) := hiff.1 heq.symm
        rcases hgt with ⟨f, hf, hvec, hpos, hone⟩
        exact Set.mem_union_right _ (by
          rw [affGe, Set.mem_setOf_eq, Affsign]
          exact ⟨f, hf, hvec, fun w2 hw2 => le_of_lt (hpos w2 hw2), hone⟩)

/-- HOL `GBEWYFX` (leaf_cell.hl:328-341), via `MHFTTZN1` (affine dimension of
a `barV` list) and Mathlib's `collinear_iff_finrank_le_one`. -/
theorem GBEWYFX {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) : ¬Collinear3 ul[0]! ul[1]! ul[2]! := by
  have h3 : ul.length = 3 := hl'.1.1
  have hbar : barV V 2 ul := hl'.1
  have hdim0 : affDim (setOfList ul) = 2 := MHFTTZN1 V ul 2 hp hbar
  obtain ⟨a, b, c, hlist⟩ : ∃ a b c, ul = [a, b, c] := by
    cases ul with
    | nil => exact absurd h3 (by simp)
    | cons x t =>
      cases t with
      | nil => exact absurd h3 (by simp)
      | cons y t2 =>
        cases t2 with
        | nil => exact absurd h3 (by simp)
        | cons z t3 =>
          cases t3 with
          | nil => exact ⟨x, y, z, rfl⟩
          | cons _ _ => exact absurd h3 (by simp)
  rw [hlist] at hdim0
  have hset : setOfList [a, b, c] = ({a, b, c} : Set V3) := by
    ext t
    simp [setOfList]
  rw [hset] at hdim0
  have hget : [a, b, c][0]! = a ∧ [a, b, c][1]! = b ∧ [a, b, c][2]! = c := by simp
  obtain ⟨e0, e1, e2⟩ := hget
  have hne : ({a, b, c} : Set V3) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.1 ⟨a, by simp⟩
  rw [affDim, if_neg hne] at hdim0
  intro hcol
  rw [hlist, e0, e1, e2] at hcol
  have h1 : Module.finrank ℝ (vectorSpan ℝ ({a, b, c} : Set V3)) ≤ 1 :=
    (collinear_iff_finrank_le_one (s := ({a, b, c} : Set V3))).1 hcol
  omega

/-- HOL `AFF_DIM_EQ_0`: a set of affine dimension 0 is a singleton.
Reproved here because PA12's `p12_affDim_eq_zero` is private. -/
private theorem pa18_affDim_zero_sing {S : Set V3} (h : affDim S = 0) :
    ∃ a : V3, S = {a} := by
  have hne : S ≠ ∅ := by
    intro he
    rw [he, affDim_empty] at h
    norm_num at h
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne
  refine ⟨a, ?_⟩
  have hd : affDim S = ((Module.finrank ℝ (vectorSpan ℝ S) : ℕ) : ℤ) := if_neg hne
  have hfr : (Module.finrank ℝ (vectorSpan ℝ S) : ℕ) = 0 := by omega
  have hbot : vectorSpan ℝ S = ⊥ := (Submodule.finrank_eq_zero).mp hfr
  ext b
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hb
    have hdir : (b - a : V3) ∈ vectorSpan ℝ S := by
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨b, hb, a, ha, rfl⟩)
    rw [hbot] at hdir
    have h0 : (b - a : V3) = 0 := Submodule.mem_bot ℝ |>.mp hdir
    exact sub_eq_zero.mp h0
  · intro hb
    rw [hb]
    exact ha

/-- Facets of a nondegenerate closed segment are exactly its endpoints. -/
private theorem pa18_facet_segment {a b : V3} (hne : a ≠ b) {f : Set V3}
    (hf : FacetOf f (segment ℝ a b)) : f = {a} ∨ f = {b} := by
  have hdimseg : affDim (segment ℝ a b) = 1 := (affDim_segment a b).2 hne
  have hfdim : affDim f = 0 := by
    have h := hf.2.2
    rw [hdimseg] at h
    norm_num at h
    exact h
  obtain ⟨x, hx⟩ := pa18_affDim_zero_sing hfdim
  have hface : FaceOf {x} (segment ℝ a b) := by
    rw [hx] at hf
    exact hf.1
  have hxext : x ∈ Set.extremePoints ℝ (segment ℝ a b) := faceOf_sing.1 hface
  have hxab : x = a ∨ x = b := (EXTREME_POINT_OF_SEGMENT a b x).1 hxext
  rcases hxab with h | h
  · left; rw [hx, h]
  · right; rw [hx, h]

/-- HOL `YBZFUPO` (leaf_cell.hl:360-423). Discharged 2026-10-23: a leaf
Voronoi list is a 1-dimensional polytope (`AFF_DIM_VORONOI_LIST` +
`POLYTOPE_VORONOI_LIST_BARV` + `CONVEX_VORONOI_LIST`), hence a segment by
`EXPAND_EDGE_POLYTOPE` (`PolytopeEdges`, proved); facets of a nondegenerate segment
are its endpoints (`pa18_facet_segment`). -/
theorem YBZFUPO {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) :
    ∃ p1 p2 : V3, voronoiList V ul = convexHull ℝ ({p1, p2} : Set V3) ∧ p1 ≠ p2 ∧
      ∀ f, FacetOf f (voronoiList V ul) → f = {p1} ∨ f = {p2} := by
  have hbar : barV V 2 ul := hl'.1
  have hdim : affDim (voronoiList V ul) = 1 := by
    have h := AFF_DIM_VORONOI_LIST V ul 2 hbar
    norm_num at h ⊢
    exact h
  -- `polytope` in the exact shape EXPAND_EDGE_POLYTOPE expects
  obtain ⟨F, hFfin, hFconv⟩ := POLYTOPE_VORONOI_LIST_BARV V ul 2 hp hs hbar
  have hp7 : ∃ t : Set V3, t.Finite ∧ voronoiList V ul = convexHull ℝ t :=
    ⟨F, hFfin, hFconv.symm⟩
  -- `FaceOf` (public) and `FaceOf_p7` (`PolytopeEdges` alias) have identical bodies
  have hface : FaceOf (voronoiList V ul) (voronoiList V ul) :=
    FaceOf.refl (CONVEX_VORONOI_LIST V ul)
  have hf7 : FaceOf_p7 (voronoiList V ul) (voronoiList V ul) :=
    ⟨hface.1, hface.2.1, hface.2.2⟩
  have hdim7 : affDim_p7 (voronoiList V ul) = 1 := by
    simpa only [affDim_p7, affDim] using hdim
  obtain ⟨a, b, hab⟩ := EXPAND_EDGE_POLYTOPE hp7 hf7 hdim7
  have hne : a ≠ b := by
    intro heq
    subst heq
    have h0 : affDim (segment ℝ a a) = 0 := by rw [segment_same, affDim_singleton]
    rw [hab, h0] at hdim
    norm_num at hdim
  refine ⟨a, b, ?_, hne, ?_⟩
  · rw [hab, convexHull_pair]
  · intro f hf
    rw [hab] at hf
    exact pa18_facet_segment hne hf


end

end Kepler.Text
