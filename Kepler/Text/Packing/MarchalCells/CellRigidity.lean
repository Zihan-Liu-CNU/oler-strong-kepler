module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.Symmetry
public import Kepler.Text.Packing.MarchalCells.Measurability
public import Kepler.Text.Packing.MarchalCells.VertexIntersection
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.EventuallyRadial
public import Kepler.Text.Packing.MarchalCells.NullBoundary
public import Kepler.Text.Packing.MarchalCells.QzksykgCover
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Fan.Polytope
public import Kepler.Geom.LuneVolume
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Function.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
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
public import Mathlib.Data.List.GetD
public import Kepler.Text.Packing.MarchalCells.AnnulusBoundary

@[expose] public section

/-!
# Marchal Cells: Permutation Rigidity of `omegaListN` and `mxi`

Flyspeck source: `packing/marchal3.hl` (lines 1264–2170 and 4172).

Proves that two non-null Marchal cells sharing the same set must agree on their
prefix circumcenters (`MCELL_ID_OMEGA_LIST_N`) and on their truncation apexes
`mxi` (`MCELL_ID_MXI` and `MCELL_ID_MXI_2`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## marchal3.hl:1264-2300: cell rigidity (`omegaListN` and `mxi` invariance) -/

/-! ## Private helpers: finite index permutations (copied from PA14 private kit) -/

noncomputable def p15_natEquiv (n : ℕ) : Fin n ⊕ ℕ ≃ ℕ :=
  Equiv.ofBijective
    (Sum.elim (fun i : Fin n => (i : ℕ)) (fun k : ℕ => n + k)) <| by
    constructor
    · intro a b h
      cases a with
      | inl i =>
        cases b with
        | inl j =>
          simp only [Sum.elim_inl, Fin.val_eq_val] at h
          exact congrArg Sum.inl h
        | inr j =>
          simp only [Sum.elim_inl, Sum.elim_inr] at h
          have hi : (i : ℕ) < n := i.isLt
          omega
      | inr i =>
        cases b with
        | inl j =>
          simp only [Sum.elim_inl, Sum.elim_inr] at h
          have hj : (j : ℕ) < n := j.isLt
          omega
        | inr j =>
          simp only [Sum.elim_inr] at h
          exact congrArg Sum.inr (Nat.add_left_cancel h)
    · intro m
      by_cases hm : m < n
      · exact ⟨Sum.inl ⟨m, hm⟩, by simp [Sum.elim]⟩
      · exact ⟨Sum.inr (m - n), by simp [Sum.elim]; omega⟩

private theorem p15_natEquiv_apply_inl (n : ℕ) (i : Fin n) :
    p15_natEquiv n (Sum.inl i) = (i : ℕ) := rfl

private theorem p15_natEquiv_apply_inr (n : ℕ) (k : ℕ) :
    p15_natEquiv n (Sum.inr k) = n + k := rfl

private theorem p15_natEquiv_symm_apply_lt (n : ℕ) (i : Fin n) :
    (p15_natEquiv n).symm (i : ℕ) = Sum.inl i := by
  rw [← p15_natEquiv_apply_inl n i, Equiv.symm_apply_apply]

private theorem p15_natEquiv_symm_apply_ge (n : ℕ) {j : ℕ} (hj : n ≤ j) :
    (p15_natEquiv n).symm j = Sum.inr (j - n) := by
  have h : p15_natEquiv n (Sum.inr (j - n)) = j := by
    rw [p15_natEquiv_apply_inr, Nat.add_sub_cancel' hj]
  calc (p15_natEquiv n).symm j
      = (p15_natEquiv n).symm (p15_natEquiv n (Sum.inr (j - n))) := by rw [h]
    _ = Sum.inr (j - n) := Equiv.symm_apply_apply _ _

noncomputable def p15_natPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ :=
  ((p15_natEquiv n).symm.trans (σ.sumCongr (Equiv.refl ℕ))).trans (p15_natEquiv n)

theorem p15_natPerm_apply_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    p15_natPerm σ (i : ℕ) = (σ i : ℕ) := by
  rw [p15_natPerm, Equiv.trans_apply, Equiv.trans_apply, p15_natEquiv_symm_apply_lt,
    Equiv.sumCongr_apply, Sum.map_inl, p15_natEquiv_apply_inl]

theorem p15_natPerm_apply_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) {j : ℕ}
    (hj : n ≤ j) : p15_natPerm σ j = j := by
  rw [p15_natPerm, Equiv.trans_apply, Equiv.trans_apply, p15_natEquiv_symm_apply_ge n hj,
    Equiv.sumCongr_apply, Sum.map_inr, p15_natEquiv_apply_inr]
  simp only [Equiv.refl_apply]
  omega

theorem p15_natPerm_permutes {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutes (p15_natPerm σ) {j : ℕ | j < n} := by
  intro j
  constructor
  · intro hj
    have := p15_natPerm_apply_lt σ ⟨j, hj⟩
    rw [this]
    exact (σ ⟨j, hj⟩).isLt
  · intro hj
    by_contra hcon
    have hge : n ≤ j := Nat.le_of_not_lt hcon
    rw [p15_natPerm_apply_ge σ hge] at hj
    exact absurd hj (Nat.not_lt.mpr hge)

theorem p15_Icc_eq_Iio (n : ℕ) (hn : 1 ≤ n) :
    Set.Icc 0 (n - 1) = {j : ℕ | j < n} := by
  ext j
  simp only [Set.mem_Icc, Set.mem_setOf_eq]
  omega

/-- Finitely many tail-fixing permutations of `0..n-1`. -/
private theorem p15_finite_tailfix_perms (n : ℕ) (hn : 1 ≤ n) :
    {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (n - 1)) ∧ ∀ j : ℕ, n ≤ j → p j = j}.Finite := by
  have hIcc : Set.Icc 0 (n - 1) = {j : ℕ | j < n} := p15_Icc_eq_Iio n hn
  have hsub : {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (n - 1)) ∧
      ∀ j : ℕ, n ≤ j → p j = j} ⊆
      Set.range (fun σ : Equiv.Perm (Fin n) => p15_natPerm σ) := by
    rintro p ⟨hp, hfix⟩
    have hp' : permutes p {j : ℕ | j < n} := by rw [← hIcc]; exact hp
    -- the induced permutation of Fin n
    let f : Fin n → Fin n := fun i => ⟨p i, (hp' i).1 i.isLt⟩
    have hinj : Function.Injective f := by
      intro a b h
      apply Fin.ext
      have := congrArg Fin.val h
      simpa [f] using p.injective (Fin.ext_iff.mp h)
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    have hσ : ∀ i : Fin n, (σ i : ℕ) = p i := fun i => rfl
    refine ⟨σ, ?_⟩
    apply Equiv.ext
    intro j
    by_cases hj : j < n
    · have h1 : p15_natPerm σ j = (σ ⟨j, hj⟩ : ℕ) := p15_natPerm_apply_lt σ ⟨j, hj⟩
      rw [h1]
      exact hσ ⟨j, hj⟩
    · have hge : n ≤ j := Nat.le_of_not_lt hj
      rw [p15_natPerm_apply_ge σ hge, hfix j hge]
  exact Set.Finite.subset (Set.finite_range _) hsub




private theorem p15_finrank_span_pair_le_two (a b : V3) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set V3)) ≤ 2 := by
  have h2 := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset V3)
  unfold Set.finrank at h2
  rw [show (({a, b} : Finset V3) : Set V3) = ({a, b} : Set V3) from by simp] at h2
  refine h2.trans ?_
  calc ({a, b} : Finset V3).card ≤ ({b} : Finset V3).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private theorem p15_coplanar_null {s t : Set V3} (hcop : Coplanar s) (hsub : t ⊆ s) :
    volume t = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hvs : vectorSpan ℝ ({u, v, w} : Set V3)
      = Submodule.span ℝ ({v - u, w - u} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show u ∈ ({u, v, w} : Set V3) from by simp)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro z ⟨q, hq, rfl⟩
      rcases hq with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by left; rfl)
      · exact Submodule.subset_span (by right; rfl)
    · rw [Submodule.span_le]
      rintro z (rfl | rfl)
      · exact Submodule.subset_span ⟨v, by simp, rfl⟩
      · exact Submodule.subset_span ⟨w, by simp, rfl⟩
  have hne : (affineSpan ℝ ({u, v, w} : Set V3) : AffineSubspace ℝ V3) ≠ ⊤ := by
    intro htop
    have hdir : (affineSpan ℝ ({u, v, w} : Set V3)).direction = ⊤ := by
      rw [htop]; exact AffineSubspace.direction_top ℝ V3 V3
    have hle : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
      rw [direction_affineSpan, hvs]
      exact p15_finrank_span_pair_le_two (v - u) (w - u)
    rw [hdir, finrank_top] at hle
    exact absurd hle (by norm_num)
  exact measure_mono_null (hsub.trans hsp)
    (Measure.addHaar_affineSubspace volume _ hne)

private theorem p15_sUnion_null {fam : Set (Set V3)} (hfin : fam.Finite)
    (h : ∀ T ∈ fam, volume T = 0) : volume (⋃₀ fam) = 0 := by
  have hle : volume (⋃₀ fam) ≤ ∑ T ∈ Set.Finite.toFinset hfin, volume T := by
    refine le_trans (measure_mono ?_) (measure_biUnion_finset_le _ _)
    intro x hx
    obtain ⟨T, hT, hxT⟩ := Set.mem_sUnion.1 hx
    exact Set.mem_biUnion (by simpa using hT) hxT
  rw [Finset.sum_eq_zero (fun T hT => h T (by simpa using hT))] at hle
  simpa using le_antisymm hle zero_le

private theorem p15_pick_pos {X : Set V3} {fam : Set (Set V3)}
    (hcover : X ⊆ ⋃₀ fam) (hfin : fam.Finite) (hpos : 0 < volume X) :
    ∃ T ∈ fam, 0 < volume T := by
  by_contra hcon
  push_neg at hcon
  have hzero : ∀ T ∈ fam, volume T = 0 := fun T hT =>
    le_antisymm (hcon T hT) zero_le
  have h1 : volume X ≤ 0 := (measure_mono hcover).trans_eq (p15_sUnion_null hfin hzero)
  have h2 : volume X = 0 := le_antisymm h1 zero_le
  exact absurd h2 (ne_of_gt hpos)

private theorem p15_volPosLtAffDim3 (S : Set V3) (hs : MeasurableSet S)
    (hv : 0 < volume S) : affDim S = 3 := by
  rcases Set.eq_empty_or_nonempty S with rfl | hne
  · rw [measure_empty] at hv
    exact absurd hv (by norm_num)
  · by_contra hcon
    have hne' : S ≠ ∅ := (Set.nonempty_iff_ne_empty).mp hne
    have hfr : (Module.finrank ℝ (vectorSpan ℝ S) : ℤ) = affDim S := by
      rw [affDim, if_neg hne']
    have hV3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    have hle : Module.finrank ℝ (vectorSpan ℝ S) ≤ 3 := by
      simpa [hV3] using Submodule.finrank_le (vectorSpan ℝ S)
    rcases Nat.lt_or_ge (Module.finrank ℝ (vectorSpan ℝ S)) 3 with hlt' | h3
    · have htop : (vectorSpan ℝ S : Submodule ℝ V3) ≠ ⊤ := by
        intro htop
        rw [htop] at hlt'
        simp [finrank_top, hV3] at hlt'
      have htop_aff : (affineSpan ℝ S : AffineSubspace ℝ V3) ≠ ⊤ := by
        intro hE
        exact htop (AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE)
      have h0 : volume ((affineSpan ℝ S : AffineSubspace ℝ V3) : Set V3) = 0 :=
        MeasureTheory.Measure.addHaar_affineSubspace volume (affineSpan ℝ S) htop_aff
      have hmono : volume S ≤ volume ((affineSpan ℝ S : AffineSubspace ℝ V3) : Set V3) :=
        measure_mono (subset_affineSpan ℝ S)
      rw [h0] at hmono
      exact absurd hmono (not_le.mpr hv)
    · exact hcon (by rw [← hfr]; exact_mod_cast le_antisymm hle h3)

/-- Common-permutation Rogers simplex extracted from a non-null cell. -/
theorem p15_rogers_common (V : Set V3) (i : ℕ) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell i V ul = mcell i V vl) (hnull : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3, 4} : Set ℕ)) :
    ∃ p q : Equiv.Perm ℕ,
      permutes p (Set.Icc 0 (i - 1)) ∧ (∀ n : ℕ, i ≤ n → p n = n) ∧
      permutes q (Set.Icc 0 (i - 1)) ∧ (∀ n : ℕ, i ≤ n → q n = n) ∧
      barV V 3 (leftActionList p ul) ∧ barV V 3 (leftActionList q vl) ∧
      rogers V (leftActionList p ul) = rogers V (leftActionList q vl) ∧
      affDim (rogers V (leftActionList p ul)) = 3 := by
  have hi4 : i ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    omega
  have hpos : 0 < volume (mcell i V ul) :=
    lt_of_le_of_ne zero_le (Ne.symm hnull)
  have hne : mcell i V ul ≠ ∅ := by
    intro hc; exact hnull (by rw [hc]; exact measure_empty)
  have hne' : mcell i V vl ≠ ∅ := by
    intro hc; exact hne (by rw [hcell]; exact hc)
  -- finiteness of the two tail-fixing permutation families
  have hPfinu : {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (i - 1)) ∧
      ∀ j : ℕ, i ≤ j → p j = j}.Finite :=
    p15_finite_tailfix_perms i (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi; omega)
  have hfamu : ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p ul)) ''
      {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (i - 1)) ∧
        ∀ j : ℕ, i ≤ j → p j = j}).Finite := hPfinu.image _
  have hfamv : ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p vl)) ''
      {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (i - 1)) ∧
        ∀ j : ℕ, i ≤ j → p j = j}).Finite := hPfinu.image _
  -- coverage on the ul side
  have hcovu := QZKSYKG2 (V := V) (ul := ul) (k := i) hs hp hul hi4
  have hcovu' : mcell i V ul ⊆
      ⋃₀ ((fun R : Set V3 => mcell i V ul ∩ R) ''
        ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p ul)) ''
          {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (i - 1)) ∧
            ∀ j : ℕ, i ≤ j → p j = j})) := by
    intro x hx
    obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hcovu hx)
    exact Set.mem_sUnion.2 ⟨mcell i V ul ∩ R, Set.mem_image_of_mem _ hR, ⟨hx, hxR⟩⟩
  have hfamu' : ((fun R : Set V3 => mcell i V ul ∩ R) ''
      ((fun p : Equiv.Perm ℕ => rogers V (leftActionList p ul)) ''
        {p : Equiv.Perm ℕ | permutes p (Set.Icc 0 (i - 1)) ∧
          ∀ j : ℕ, i ≤ j → p j = j})).Finite := hfamu.image _
  obtain ⟨S1, ⟨R_u, ⟨p, hpu, rfl⟩, hS1eq⟩, hS1pos⟩ :=
    p15_pick_pos hcovu' hfamu' hpos
  -- S1 = X ∩ R_u, positive measure
  have hS1subX : S1 ⊆ mcell i V ul := by rw [← hS1eq]; exact Set.inter_subset_left
  have hS1subR : S1 ⊆ rogers V (leftActionList p ul) := by rw [← hS1eq]; exact Set.inter_subset_right
  -- coverage on the vl side, restricted to S1
  have hcovv := QZKSYKG2 (V := V) (ul := vl) (k := i) hs hp hvl hi4
  have hcovv' : S1 ⊆
      ⋃₀ ((fun R : Set V3 => S1 ∩ R) ''
        ((fun q : Equiv.Perm ℕ => rogers V (leftActionList q vl)) ''
          {q : Equiv.Perm ℕ | permutes q (Set.Icc 0 (i - 1)) ∧
            ∀ j : ℕ, i ≤ j → q j = j})) := by
    intro x hx
    have hxX : x ∈ mcell i V vl := by rw [← hcell]; exact hS1subX hx
    obtain ⟨R, hR, hxR⟩ := Set.mem_sUnion.1 (hcovv hxX)
    exact Set.mem_sUnion.2 ⟨S1 ∩ R, Set.mem_image_of_mem _ hR, ⟨hx, hxR⟩⟩
  have hfamv' : ((fun R : Set V3 => S1 ∩ R) ''
      ((fun q : Equiv.Perm ℕ => rogers V (leftActionList q vl)) ''
        {q : Equiv.Perm ℕ | permutes q (Set.Icc 0 (i - 1)) ∧
          ∀ j : ℕ, i ≤ j → q j = j})).Finite := hfamv.image _
  obtain ⟨S2, ⟨R_v, ⟨q, hqv, rfl⟩, hS2eq⟩, hS2pos⟩ :=
    p15_pick_pos hcovv' hfamv' hS1pos
  -- barV persistence of the two permuted lists
  have hbaru : barV V 3 (leftActionList p ul) :=
    QZKSYKG1 hs hp hul hi4 hne hpu.1 hpu.2 rfl
  have hbarv : barV V 3 (leftActionList q vl) :=
    QZKSYKG1 hs hp hvl hi4 hne' hqv.1 hqv.2 rfl
  -- the two Rogers simplices must agree
  have hReq : rogers V (leftActionList p ul) = rogers V (leftActionList q vl) := by
    by_contra hneR
    have hcop : Coplanar (rogers V (leftActionList p ul) ∩
        rogers V (leftActionList q vl)) :=
      DUUNHOR V _ _ hp hs hbaru hbarv hneR
    have hsub2 : S2 ⊆ rogers V (leftActionList p ul) ∩ rogers V (leftActionList q vl) := by
      rw [← hS2eq]
      refine Set.subset_inter ?_ Set.inter_subset_right
      exact (Set.inter_subset_left).trans hS1subR
    have hzero : volume S2 = 0 := p15_coplanar_null hcop hsub2
    rw [hzero] at hS2pos
    exact absurd hS2pos (lt_irrefl 0)
  -- positive measure and dimension of the common Rogers simplex
  have hRpos : 0 < volume (rogers V (leftActionList p ul)) :=
    lt_of_lt_of_le hS1pos (measure_mono hS1subR)
  have hdim : affDim (rogers V (leftActionList p ul)) = 3 :=
    p15_volPosLtAffDim3 _ (MEASURABLE_ROGERS V _ hs hp hbaru) hRpos
  exact ⟨p, q, hpu.1, hpu.2, hqv.1, hqv.2, hbaru, hbarv, hReq, hdim⟩



/-- Main proof body for `MCELL_ID_OMEGA_LIST_N`. -/
private theorem p15_mcell_omega_main
    (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3, 4} : Set ℕ)) (hj : j ∈ ({2, 3, 4} : Set ℕ)) :
    i = j ∧ ∀ k : ℕ, i - 1 ≤ k ∧ k ≤ 3 → omegaListN V ul k = omegaListN V vl k := by
  have hi4 : i ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    omega
  have hj4 : j ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢
    omega
  have hvol : ¬nullSet (mcell i V ul ∩ mcell j V vl) := by
    simpa [heq] using hnel
  obtain ⟨hij, hcell⟩ :=
    AJRIPQN V ul vl i j hs hp hul hvl hi4 hj4 hvol
  subst j
  refine ⟨rfl, ?_⟩
  have hne : mcell i V ul ≠ ∅ := by
    intro hc
    exact hnel (by rw [hc]; exact measure_empty)
  have hne' : mcell i V vl ≠ ∅ := by
    intro hc
    exact hne (by rw [hcell]; exact hc)
  -- branch conditions forced by non-nullness of the cell
  have hbr2u : i = 2 → hl (truncateSimplex 1 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
    intro h2
    subst i
    by_contra hc
    have hE : mcell 2 V ul = ∅ := by
      rw [(MCELL_EXPLICIT 2 V ul).2.2.1]
      simp only [mcell2]
      rw [if_neg hc]
    exact hne hE
  have hbr3u : i = 3 → hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
    intro h3
    subst i
    by_contra hc
    have hE : mcell 3 V ul = ∅ := by
      rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1]
      simp only [mcell3]
      rw [if_neg hc]
    exact hne hE
  have hbr4u : i = 4 → hl ul < Real.sqrt 2 := by
    intro h4
    subst i
    by_contra hc
    have hE : mcell 4 V ul = ∅ := by
      rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 (le_refl 4)]
      simp only [mcell4]
      rw [if_neg hc]
    exact hne hE
  have hbr2v : i = 2 → hl (truncateSimplex 1 vl) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl vl := by
    intro h2
    subst i
    by_contra hc
    have hE : mcell 2 V vl = ∅ := by
      rw [(MCELL_EXPLICIT 2 V vl).2.2.1]
      simp only [mcell2]
      rw [if_neg hc]
    exact hne' hE
  have hbr3v : i = 3 → hl (truncateSimplex 2 vl) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl vl := by
    intro h3
    subst i
    by_contra hc
    have hE : mcell 3 V vl = ∅ := by
      rw [(MCELL_EXPLICIT 3 V vl).2.2.2.1]
      simp only [mcell3]
      rw [if_neg hc]
    exact hne' hE
  have hbr4v : i = 4 → hl vl < Real.sqrt 2 := by
    intro h4
    subst i
    by_contra hc
    have hE : mcell 4 V vl = ∅ := by
      rw [(MCELL_EXPLICIT 4 V vl).2.2.2.2 (le_refl 4)]
      simp only [mcell4]
      rw [if_neg hc]
    exact hne' hE
  -- common Rogers simplex for the two lists
  obtain ⟨p, q, hperm_p, hfix_p, hperm_q, hfix_q, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V i ul vl hp hs hul hvl hcell hnel hi
  have homegpq : ∀ k : ℕ, k ≤ 3 →
      omegaListN V (leftActionList p ul) k = omegaListN V (leftActionList q vl) k :=
    NJIUTIU V (leftActionList p ul) (leftActionList q vl) hs hp hbar_p hbar_q hrog hdim
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with rfl | rfl | rfl
  · -- ===================== i = 2 =====================
    have hbru := hbr2u rfl
    have hbrv := hbr2v rfl
    have hperm_p' : permutes p ({0, 1} : Set ℕ) := by
      have hI : Set.Icc 0 (2 - 1) = ({0, 1} : Set ℕ) := by
        ext x
        simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      rwa [hI] at hperm_p
    have hperm_q' : permutes q ({0, 1} : Set ℕ) := by
      have hI : Set.Icc 0 (2 - 1) = ({0, 1} : Set ℕ) := by
        ext x
        simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      rwa [hI] at hperm_q
    have hPu := LEFT_ACTION_LIST_1_PROPERTIES_ALT V ul (leftActionList p ul) p hp hs hul
      hperm_p' hfix_p hbru.1 hbru.2 rfl
    have hQv := LEFT_ACTION_LIST_1_PROPERTIES_ALT V vl (leftActionList q vl) q hp hs hvl
      hperm_q' hfix_q hbrv.1 hbrv.2 rfl
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hk3 : k ≤ 3 := hk.2
    interval_cases k
    · exact hPu.2.1.symm.trans ((homegpq 1 (by norm_num)).trans hQv.2.1)
    · exact hPu.2.2.1.symm.trans ((homegpq 2 (by norm_num)).trans hQv.2.2.1)
    · exact hPu.2.2.2.1.symm.trans ((homegpq 3 (by norm_num)).trans hQv.2.2.2.1)
  · -- ===================== i = 3 =====================
    have hbru := hbr3u rfl
    have hbrv := hbr3v rfl
    have hPu := ynhyjit_i3_p14 (V := V) (ul := ul) (vl := leftActionList p ul) (p := p)
      hs hp hul hbru.1 hbru.2 hperm_p hfix_p rfl
    have hQv := ynhyjit_i3_p14 (V := V) (ul := vl) (vl := leftActionList q vl) (p := q)
      hs hp hvl hbrv.1 hbrv.2 hperm_q hfix_q rfl
    intro k hk
    have hk2 : 2 ≤ k := by omega
    have hk3 : k ≤ 3 := hk.2
    interval_cases k
    · exact hPu.2 2 (by norm_num) (by norm_num) |>.symm.trans
        ((homegpq 2 (by norm_num)).trans (hQv.2 2 (by norm_num) (by norm_num)))
    · exact hPu.2 3 (by norm_num) (by norm_num) |>.symm.trans
        ((homegpq 3 (by norm_num)).trans (hQv.2 3 (by norm_num) (by norm_num)))
  · -- ===================== i = 4 =====================
    have hbru := hbr4u rfl
    have hbrv := hbr4v rfl
    have hlen_p : (leftActionList p ul).length = 4 := by
      simp [leftActionList, hul.1]
    have hlen_q : (leftActionList q vl).length = 4 := by
      simp [leftActionList, hvl.1]
    have hpermLen_p : permutes p {n : ℕ | n < ul.length} := by
      rw [hul.1]
      have hI : Set.Icc 0 (4 - 1) = {n : ℕ | n < 4} := by
        ext x
        simp only [Set.mem_Icc, Set.mem_setOf_eq]
        omega
      rwa [hI] at hperm_p
    have hpermLen_q : permutes q {n : ℕ | n < vl.length} := by
      rw [hvl.1]
      have hI : Set.Icc 0 (4 - 1) = {n : ℕ | n < 4} := by
        ext x
        simp only [Set.mem_Icc, Set.mem_setOf_eq]
        omega
      rwa [hI] at hperm_q
    have hset_p : setOfList (leftActionList p ul) = setOfList ul :=
      SET_OF_LIST_LEFT_ACTION_LIST ul p hpermLen_p
    have hset_q : setOfList (leftActionList q vl) = setOfList vl :=
      SET_OF_LIST_LEFT_ACTION_LIST vl q hpermLen_q
    have hhl_p : hl (leftActionList p ul) = hl ul := by
      show radV (setOfList (leftActionList p ul)) = radV (setOfList ul)
      rw [hset_p]
    have htr_p : truncateSimplex 3 (leftActionList p ul) = leftActionList p ul :=
      TRUNCATE_SIMPLEX_REFL 3 _ (by rw [hlen_p])
    have htr_q : truncateSimplex 3 (leftActionList q vl) = leftActionList q vl :=
      TRUNCATE_SIMPLEX_REFL 3 _ (by rw [hlen_q])
    have hltp : hl (truncateSimplex 3 (leftActionList p ul)) < Real.sqrt 2 := by
      rw [htr_p, hhl_p]
      exact hbru
    have htr := TEZFFSK V (leftActionList p ul) (leftActionList q vl) 3 hs hp
      hbar_p hbar_q hrog hdim (by norm_num) hltp
    have hlist : leftActionList p ul = leftActionList q vl := by
      rw [← htr_p, ← htr_q]
      exact htr
    have hset_eq : setOfList ul = setOfList vl := by
      rw [← hset_p, ← hset_q, hlist]
    have homega3 : omegaListN V ul 3 = omegaListN V vl 3 := by
      have hu : omegaList V ul = circumcenter (setOfList ul) :=
        XNHPWAB1 V ul 3 hp hul hbru
      have hv : omegaList V vl = circumcenter (setOfList vl) :=
        XNHPWAB1 V vl 3 hp hvl hbrv
      rw [show omegaListN V ul 3 = omegaList V ul from by
            show omegaListN V ul 3 = omegaListN V ul (ul.length - 1)
            rw [hul.1],
          show omegaListN V vl 3 = omegaList V vl from by
            show omegaListN V vl 3 = omegaListN V vl (vl.length - 1)
            rw [hvl.1],
          hu, hv, hset_eq]
    intro k hk
    have hk3 : k = 3 := by omega
    subst k
    exact homega3


/-- marchal3.hl:1264 `MCELL_ID_OMEGA_LIST_N`. -/
theorem MCELL_ID_OMEGA_LIST_N (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3, 4} : Set ℕ)) (hj : j ∈ ({2, 3, 4} : Set ℕ)) :
    i = j ∧ ∀ k : ℕ, i - 1 ≤ k ∧ k ≤ 3 → omegaListN V ul k = omegaListN V vl k := by
  exact p15_mcell_omega_main V i j ul vl hp hs hul hvl heq hnel hi hj

/-! ### pa15-residual-w1 kit A: mxi rigidity chain (order-priority copy)

Closes `MCELL_ID_MXI`: its body is `p15w1_mxi_2_main` (= `MCELL_ID_MXI_2`'s
existing proof at PA15:4685-4766; the extra `HD ul = HD vl` hypothesis is
unused, exactly as in `MCELL_ID_MXI_2`). The helper chain is copied verbatim
from below (:4336-:4766, `p15_` -> `p15w1_`) because the original declarations
sit after this point in the file; `p15_rogers_common` (:1780) predates the
insertion point and is reused, not copied.
-/

private theorem p15w1_leftActionList_four_explicit (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3) :
    leftActionList p [u0, u1, u2, u3] =
      [[u0, u1, u2, u3].getD (p.symm 0) default, [u0, u1, u2, u3].getD (p.symm 1) default,
       [u0, u1, u2, u3].getD (p.symm 2) default, [u0, u1, u2, u3].getD (p.symm 3) default] :=
  rfl

private theorem p15w1_symm_mem_lt {p : Equiv.Perm ℕ} {n j : ℕ}
    (hperm : permutes p (Set.Icc 0 (n - 1))) (hj : j < n) : p.symm j < n := by
  have hjI : j ∈ Set.Icc 0 (n - 1) := by
    simp only [Set.mem_Icc]
    omega
  have hmem : p.symm j ∈ Set.Icc 0 (n - 1) := by
    have := (hperm (p.symm j)).2 (by simpa using hjI)
    simpa using this
  simp only [Set.mem_Icc] at hmem
  omega

private theorem p15w1_getD_mem_lt (u0 u1 u2 u3 : V3) {j : ℕ} (hj : j < 4) :
    [u0, u1, u2, u3].getD j default ∈ ({u0, u1, u2, u3} : Set V3) := by
  interval_cases j <;> simp

private theorem p15w1_trunc1_leftAction (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 (2 - 1))) (hfix : ∀ j : ℕ, 2 ≤ j → p j = j) :
    setOfList (truncateSimplex 1 (leftActionList p [u0, u1, u2, u3])) = ({u0, u1} : Set V3) := by
  rw [p15w1_leftActionList_four_explicit,
    (TRUNCATE_SIMPLEX_EXPLICIT_1
      ([u0, u1, u2, u3].getD (p.symm 0) default) ([u0, u1, u2, u3].getD (p.symm 1) default)
      ([u0, u1, u2, u3].getD (p.symm 2) default)
      ([u0, u1, u2, u3].getD (p.symm 3) default)).2.2]
  have hmem : ∀ j, j < 2 → [u0, u1, u2, u3].getD (p.symm j) default ∈ ({u0, u1} : Set V3) := by
    intro j hj
    have hlt : p.symm j < 2 := p15w1_symm_mem_lt hperm hj
    have hc : p.symm j = 0 ∨ p.symm j = 1 := by omega
    rcases hc with h | h <;> simp [h]
  have heach : ∀ i, i < 2 → ∃ j, j < 2 ∧ p.symm j = i := by
    intro i hi
    have hiI : i ∈ Set.Icc 0 (2 - 1) := by
      simp only [Set.mem_Icc]; omega
    have hpi : p i < 2 := by
      have := (hperm i).1 hiI
      simp only [Set.mem_Icc] at this
      omega
    exact ⟨p i, hpi, by simp⟩
  ext x
  simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq]
  constructor
  · intro hx
    rcases hx with hx | hx
    · rw [hx]; exact hmem 0 (by norm_num)
    · rw [hx]; exact hmem 1 (by norm_num)
  · intro hx
    rcases hx with hx | hx
    · have hA0 : p.symm 0 < 2 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA1 : p.symm 1 < 2 := p15w1_symm_mem_lt hperm (by norm_num)
      have hne : p.symm 0 ≠ p.symm 1 := by
        intro h
        have := p.symm.injective h
        norm_num at this
      rcases (show p.symm 0 = 0 ∨ p.symm 1 = 0 by omega) with h | h
      · left; rw [hx, h]; rfl
      · right; rw [hx, h]; rfl
    · have hA0 : p.symm 0 < 2 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA1 : p.symm 1 < 2 := p15w1_symm_mem_lt hperm (by norm_num)
      have hne : p.symm 0 ≠ p.symm 1 := by
        intro h
        have := p.symm.injective h
        norm_num at this
      rcases (show p.symm 0 = 1 ∨ p.symm 1 = 1 by omega) with h | h
      · left; rw [hx, h]; rfl
      · right; rw [hx, h]; rfl

private theorem p15w1_trunc2_leftAction (p : Equiv.Perm ℕ) (u0 u1 u2 u3 : V3)
    (hperm : permutes p (Set.Icc 0 (3 - 1))) (hfix : ∀ j : ℕ, 3 ≤ j → p j = j) :
    setOfList (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) = ({u0, u1, u2} : Set V3) := by
  rw [p15w1_leftActionList_four_explicit,
    (TRUNCATE_SIMPLEX_EXPLICIT_2
      ([u0, u1, u2, u3].getD (p.symm 0) default) ([u0, u1, u2, u3].getD (p.symm 1) default)
      ([u0, u1, u2, u3].getD (p.symm 2) default)
      ([u0, u1, u2, u3].getD (p.symm 3) default)).2]
  have hmem : ∀ j, j < 3 → [u0, u1, u2, u3].getD (p.symm j) default ∈ ({u0, u1, u2} : Set V3) := by
    intro j hj
    have hlt : p.symm j < 3 := p15w1_symm_mem_lt hperm hj
    have hc : p.symm j = 0 ∨ p.symm j = 1 ∨ p.symm j = 2 := by omega
    rcases hc with h | h | h <;> simp [h]
  have heach : ∀ i, i < 3 → ∃ j, j < 3 ∧ p.symm j = i := by
    intro i hi
    have hiI : i ∈ Set.Icc 0 (3 - 1) := by
      simp only [Set.mem_Icc]; omega
    have hpi : p i < 3 := by
      have := (hperm i).1 hiI
      simp only [Set.mem_Icc] at this
      omega
    exact ⟨p i, hpi, by simp⟩
  ext x
  simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq]
  constructor
  · intro hx
    rcases hx with hx | hx | hx
    · rw [hx]; exact hmem 0 (by norm_num)
    · rw [hx]; exact hmem 1 (by norm_num)
    · rw [hx]; exact hmem 2 (by norm_num)
  · intro hx
    rcases hx with hx | hx | hx
    · have hA0 : p.symm 0 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA1 : p.symm 1 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA2 : p.symm 2 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have h01 : p.symm 0 ≠ p.symm 1 := by
        intro h; have := p.symm.injective h; norm_num at this
      have h02 : p.symm 0 ≠ p.symm 2 := by
        intro h; have := p.symm.injective h; norm_num at this
      have h12 : p.symm 1 ≠ p.symm 2 := by
        intro h; have := p.symm.injective h; norm_num at this
      rcases (show p.symm 0 = 0 ∨ p.symm 1 = 0 ∨ p.symm 2 = 0 by omega) with h | h | h
      · left; rw [hx, h]; rfl
      · right; left; rw [hx, h]; rfl
      · right; right; rw [hx, h]; rfl
    · have hA0 : p.symm 0 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA1 : p.symm 1 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA2 : p.symm 2 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have h01 : p.symm 0 ≠ p.symm 1 := by
        intro h; have := p.symm.injective h; norm_num at this
      have h02 : p.symm 0 ≠ p.symm 2 := by
        intro h; have := p.symm.injective h; norm_num at this
      have h12 : p.symm 1 ≠ p.symm 2 := by
        intro h; have := p.symm.injective h; norm_num at this
      rcases (show p.symm 0 = 1 ∨ p.symm 1 = 1 ∨ p.symm 2 = 1 by omega) with h | h | h
      · left; rw [hx, h]; rfl
      · right; left; rw [hx, h]; rfl
      · right; right; rw [hx, h]; rfl
    · have hA0 : p.symm 0 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA1 : p.symm 1 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have hA2 : p.symm 2 < 3 := p15w1_symm_mem_lt hperm (by norm_num)
      have h01 : p.symm 0 ≠ p.symm 1 := by
        intro h; have := p.symm.injective h; norm_num at this
      have h02 : p.symm 0 ≠ p.symm 2 := by
        intro h; have := p.symm.injective h; norm_num at this
      have h12 : p.symm 1 ≠ p.symm 2 := by
        intro h; have := p.symm.injective h; norm_num at this
      rcases (show p.symm 0 = 2 ∨ p.symm 1 = 2 ∨ p.symm 2 = 2 by omega) with h | h | h
      · left; rw [hx, h]; rfl
      · right; left; rw [hx, h]; rfl
      · right; right; rw [hx, h]; rfl



theorem p15w1_trunc_set_eq (V : Set V3) (i : ℕ) (ul vl : List V3)
    (hp : Packing V) (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hcell : mcell i V ul = mcell i V vl) (hnull : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) :
    setOfList (truncateSimplex (i - 1) ul) = setOfList (truncateSimplex (i - 1) vl) := by
  have hi234 : i ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    omega
  obtain ⟨p, q, hperm_p, hfix_p, hperm_q, hfix_q, hbar_p, hbar_q, hrog, hdim⟩ :=
    p15_rogers_common V i ul vl hp hs hul hvl hcell hnull hi234
  obtain ⟨u0, u1, u2, u3, hul4⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, hvl4⟩ := BARV_3_EXPLICIT V vl hvl
  subst hul4
  subst hvl4
  have hne : mcell i V [u0, u1, u2, u3] ≠ ∅ := by
    intro hc
    exact hnull (by rw [hc]; exact measure_empty)
  have hi23 : i = 2 ∨ i = 3 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    exact hi
  rcases hi23 with rfl | rfl
  · -- i = 2
    have hltu : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 := by
      by_contra hc
      have hE : mcell 2 V [u0, u1, u2, u3] = ∅ := by
        rw [(MCELL_EXPLICIT 2 V [u0, u1, u2, u3]).2.2.1]
        simp only [mcell2]
        rw [if_neg (fun h => hc h.1)]
      exact hne hE
    have hsetu : setOfList (truncateSimplex 1 [u0, u1, u2, u3]) = ({u0, u1} : Set V3) := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
      ext x
      simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hsetp : setOfList (truncateSimplex 1 (leftActionList p [u0, u1, u2, u3])) =
        ({u0, u1} : Set V3) :=
      p15w1_trunc1_leftAction p u0 u1 u2 u3 hperm_p hfix_p
    have hsetv : setOfList (truncateSimplex 1 [v0, v1, v2, v3]) = ({v0, v1} : Set V3) := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2]
      ext x
      simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hsetq : setOfList (truncateSimplex 1 (leftActionList q [v0, v1, v2, v3])) =
        ({v0, v1} : Set V3) :=
      p15w1_trunc1_leftAction q v0 v1 v2 v3 hperm_q hfix_q
    have hhlp : hl (truncateSimplex 1 (leftActionList p [u0, u1, u2, u3])) =
        hl (truncateSimplex 1 [u0, u1, u2, u3]) := by
      show radV (setOfList _) = radV (setOfList _)
      rw [hsetp, hsetu]
    have htr := TEZFFSK V (leftActionList p [u0, u1, u2, u3])
      (leftActionList q [v0, v1, v2, v3]) 1 hs hp hbar_p hbar_q hrog hdim
      (by norm_num) (by rwa [hhlp])
    have hpair : ({u0, u1} : Set V3) = ({v0, v1} : Set V3) := by
      have := congrArg setOfList htr
      rwa [hsetp, hsetq] at this
    rw [hsetu, hsetv, hpair]
  · -- i = 3
    have hltu : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 := by
      by_contra hc
      have hE : mcell 3 V [u0, u1, u2, u3] = ∅ := by
        rw [(MCELL_EXPLICIT 3 V [u0, u1, u2, u3]).2.2.2.1]
        simp only [mcell3]
        rw [if_neg (fun h => hc h.1)]
      exact hne hE
    have hsetu : setOfList (truncateSimplex 2 [u0, u1, u2, u3]) = ({u0, u1, u2} : Set V3) := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
      ext x
      simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hsetp : setOfList (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) =
        ({u0, u1, u2} : Set V3) :=
      p15w1_trunc2_leftAction p u0 u1 u2 u3 hperm_p hfix_p
    have hsetv : setOfList (truncateSimplex 2 [v0, v1, v2, v3]) = ({v0, v1, v2} : Set V3) := by
      rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2]
      ext x
      simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    have hsetq : setOfList (truncateSimplex 2 (leftActionList q [v0, v1, v2, v3])) =
        ({v0, v1, v2} : Set V3) :=
      p15w1_trunc2_leftAction q v0 v1 v2 v3 hperm_q hfix_q
    have hhlp : hl (truncateSimplex 2 (leftActionList p [u0, u1, u2, u3])) =
        hl (truncateSimplex 2 [u0, u1, u2, u3]) := by
      show radV (setOfList _) = radV (setOfList _)
      rw [hsetp, hsetu]
    have htr := TEZFFSK V (leftActionList p [u0, u1, u2, u3])
      (leftActionList q [v0, v1, v2, v3]) 2 hs hp hbar_p hbar_q hrog hdim
      (by norm_num) (by rwa [hhlp])
    have hpair : ({u0, u1, u2} : Set V3) = ({v0, v1, v2} : Set V3) := by
      have := congrArg setOfList htr
      rwa [hsetp, hsetq] at this
    rw [hsetu, hsetv, hpair]


private theorem p15w1_voronoiList_subset {V : Set V3} {ul vl : List V3}
    (h : setOfList ul ⊆ setOfList vl) : voronoiList V vl ⊆ voronoiList V ul := by
  intro x hx
  rw [voronoiList, voronoiSet] at hx ⊢
  intro T hT
  obtain ⟨v, hv, rfl⟩ := hT
  exact hx _ ⟨v, h hv, rfl⟩

private theorem p15w1_equidist_of_set {V : Set V3} {s : Set V3} {a b q : V3}
    (ha : a ∈ s) (hb : b ∈ s) (haV : a ∈ V) (hbV : b ∈ V)
    (hq : q ∈ voronoiSet V s) : dist q b = dist q a := by
  have h1 : q ∈ voronoiClosed V a := Set.mem_sInter.1 hq _ ⟨a, ha, rfl⟩
  have h2 : q ∈ voronoiClosed V b := Set.mem_sInter.1 hq _ ⟨b, hb, rfl⟩
  simp only [voronoiClosed, Set.mem_setOf_eq] at h1 h2
  exact le_antisymm (h2 a haV) (h1 b hbV)

private theorem p15w1_mxi_eq_of_lt (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hω2 : omegaListN V ul 2 = omegaListN V vl 2)
    (hω3 : omegaListN V ul 3 = omegaListN V vl 3)
    (hbu : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2)
    (humem : hdV ul ∈ setOfList (truncateSimplex 2 vl)) :
    mxi V ul = mxi V vl := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hul
  obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hvl
  rw [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at humem
  have hdu : hdV [u0, u1, u2, u3] = u0 := rfl
  have hdv : hdV [v0, v1, v2, v3] = v0 := rfl
  rw [hdu] at humem
  have huV : u0 ∈ V := BARV_SUBSET V 3 [u0, u1, u2, u3]
    (by simpa using hul) (by simp [setOfList])
  have hvV : v0 ∈ V := BARV_SUBSET V 3 [v0, v1, v2, v3]
    (by simpa using hvl) (by simp [setOfList])
  have hcellmem : convexHull ℝ
      ({omegaListN V [v0, v1, v2, v3] 2, omegaListN V [v0, v1, v2, v3] 3} : Set V3) ⊆
      voronoiList V [v0, v1, v2] := by
    refine convexHull_min ?_ (CONVEX_VORONOI_LIST V [v0, v1, v2])
    intro x hx
    rcases hx with rfl | rfl
    · have h2 := OMEGA_LIST_N_IN_VORONOI_LIST V [v0, v1, v2, v3] 3 2 hvl (by norm_num)
      rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 v0 v1 v2 v3).2] at h2
    · have h3 := OMEGA_LIST_N_IN_VORONOI_LIST V [v0, v1, v2, v3] 3 3 hvl (by norm_num)
      rw [TRUNCATE_SIMPLEX_EXPLICIT_3 v0 v1 v2 v3] at h3
      exact p15w1_voronoiList_subset (by
        intro x hx
        simp only [setOfList, List.mem_cons, List.not_mem_nil, or_false, Set.mem_setOf_eq]
          at hx ⊢
        tauto) h3
  have hpred : (fun q : V3 => q ∈ convexHull ℝ
        ({omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3} : Set V3) ∧
        dist q (hdV [u0, u1, u2, u3]) = Real.sqrt 2) =
      (fun q : V3 => q ∈ convexHull ℝ
        ({omegaListN V [v0, v1, v2, v3] 2, omegaListN V [v0, v1, v2, v3] 3} : Set V3) ∧
        dist q (hdV [v0, v1, v2, v3]) = Real.sqrt 2) := by
    funext q
    simp only [hω2, hω3, hdu, hdv]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨hq, hd⟩
      have hqcell : q ∈ voronoiList V [v0, v1, v2] := hcellmem hq
      have heq : dist q u0 = dist q v0 :=
        p15w1_equidist_of_set (a := v0) (b := u0) (s := setOfList [v0, v1, v2])
          (by simp [setOfList]) humem hvV huV hqcell
      exact ⟨hq, by rw [← heq]; exact hd⟩
    · rintro ⟨hq, hd⟩
      have hqcell : q ∈ voronoiList V [v0, v1, v2] := hcellmem hq
      have heq : dist q u0 = dist q v0 :=
        p15w1_equidist_of_set (a := v0) (b := u0) (s := setOfList [v0, v1, v2])
          (by simp [setOfList]) humem hvV huV hqcell
      exact ⟨hq, by rw [heq]; exact hd⟩
  simp only [mxi, if_neg (not_le.mpr hbu), if_neg (not_le.mpr hbv)]
  exact congrArg Classical.epsilon hpred


/-- A mixed small/large `sqrt 2` regime is impossible: the level-2 omega point
is shared, and the `sqrt 2`-Voronoi equidistance makes the large side's
circumradius no larger than the small side's. -/
private theorem p15w1_mxi_mixed_contra (V : Set V3) (ul vl : List V3) (hp : Packing V)
    (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (hω2 : omegaListN V ul 2 = omegaListN V vl 2)
    (hhdmem : hdV vl ∈ setOfList (truncateSimplex 2 ul))
    (hlt : hl (truncateSimplex 2 ul) < Real.sqrt 2)
    (hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 vl)) : False := by
  have hbaru2 : barV V 2 (truncateSimplex 2 ul) :=
    TRUNCATE_SIMPLEX_BARV V 2 3 ul hul (by norm_num)
  have hbarl2 : barV V 2 (truncateSimplex 2 vl) :=
    TRUNCATE_SIMPLEX_BARV V 2 3 vl hvl (by norm_num)
  have hxl_circ : omegaList V (truncateSimplex 2 ul) =
      circumcenter (setOfList (truncateSimplex 2 ul)) :=
    XNHPWAB1 V (truncateSimplex 2 ul) 2 hp hbaru2 hlt
  have hprop := HL_PROPERTIES V (truncateSimplex 2 ul) 2 hp hbaru2
  rw [← hxl_circ] at hprop
  have hxl_eq : hl (truncateSimplex 2 ul) =
      dist (omegaListN V vl 2) (hdV vl) := by
    calc hl (truncateSimplex 2 ul)
        = dist (omegaList V (truncateSimplex 2 ul)) (hdV vl) := (hprop _ hhdmem).symm
      _ = dist (omegaListN V ul 2) (hdV vl) := by
          rw [OMEGA_LIST_LEMMA V ul 2 (by rw [hul.1]; omega)]
      _ = dist (omegaListN V vl 2) (hdV vl) := by rw [hω2]
  have homegyl : omegaList V (truncateSimplex 2 vl) = omegaListN V vl 2 :=
    OMEGA_LIST_LEMMA V vl 2 (by rw [hvl.1]; omega)
  have hhdyl : hdV (truncateSimplex 2 vl) = hdV vl :=
    HD_TRUNCATE_SIMPLEX vl 2 (by have := hvl.1; omega)
  have hle := WAUFCHE1 V (truncateSimplex 2 vl) 2 hp hbarl2
  rw [homegyl, hhdyl] at hle
  have : hl (truncateSimplex 2 vl) ≤ hl (truncateSimplex 2 ul) := by
    calc hl (truncateSimplex 2 vl) ≤ dist (omegaListN V vl 2) (hdV vl) := hle
      _ = hl (truncateSimplex 2 ul) := hxl_eq.symm
  linarith


theorem p15w1_mxi_2_main (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl := by
  have hi34 : i ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    omega
  have hj34 : j ∈ ({2, 3, 4} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj ⊢
    omega
  obtain ⟨hij, homega⟩ :=
    MCELL_ID_OMEGA_LIST_N V i j ul vl hp hs hul hvl heq hnel hi34 hj34
  subst j
  have hcell : mcell i V ul = mcell i V vl := heq
  have htrunc := p15w1_trunc_set_eq V i ul vl hp hs hul hvl hcell hnel hi
  have hi23 : i = 2 ∨ i = 3 := by simpa using hi
  rcases hi23 with rfl | rfl
  · -- ===================== i = 2 =====================
    have hω2 : omegaListN V ul 2 = omegaListN V vl 2 :=
      homega 2 (by norm_num)
    have hω3 : omegaListN V ul 3 = omegaListN V vl 3 :=
      homega 3 (by norm_num)
    have hdul_mem1 : hdV ul ∈ setOfList (truncateSimplex 1 ul) := by
      rw [← HD_TRUNCATE_SIMPLEX ul 1 (by have := hul.1; omega)]
      exact HD_IN_SET_OF_LIST _ (by
        rw [LENGTH_TRUNCATE_SIMPLEX 1 ul (by have := hul.1; omega)]; norm_num)
    have hdvl_mem1 : hdV vl ∈ setOfList (truncateSimplex 1 vl) := by
      rw [← HD_TRUNCATE_SIMPLEX vl 1 (by have := hvl.1; omega)]
      exact HD_IN_SET_OF_LIST _ (by
        rw [LENGTH_TRUNCATE_SIMPLEX 1 vl (by have := hvl.1; omega)]; norm_num)
    have humem : hdV ul ∈ setOfList (truncateSimplex 2 vl) := by
      have h1 : hdV ul ∈ setOfList (truncateSimplex 1 vl) := by
        rw [← htrunc]
        exact hdul_mem1
      exact TRUNCATE_SIMPLEX_SUBSET vl 2 1 (by norm_num)
        (by have := hvl.1; omega) h1
    have hvdmem : hdV vl ∈ setOfList (truncateSimplex 2 ul) := by
      have h1 : hdV vl ∈ setOfList (truncateSimplex 1 ul) := by
        rw [htrunc]
        exact hdvl_mem1
      exact TRUNCATE_SIMPLEX_SUBSET ul 2 1 (by norm_num)
        (by have := hul.1; omega) h1
    by_cases hbu : hl (truncateSimplex 2 ul) < Real.sqrt 2
    · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
      · exact p15w1_mxi_eq_of_lt V ul vl hp hul hvl hω2 hω3 hbu hbv humem
      · exact (p15w1_mxi_mixed_contra V ul vl hp hul hvl hω2 hvdmem hbu
          (le_of_not_gt hbv)).elim
    · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
      · exact (p15w1_mxi_mixed_contra V vl ul hp hvl hul hω2.symm humem hbv
          (le_of_not_gt hbu)).elim
      · simp only [mxi, if_pos (le_of_not_gt hbu), if_pos (le_of_not_gt hbv), hω2]
  · -- ===================== i = 3 =====================
    have hω2 : omegaListN V ul 2 = omegaListN V vl 2 :=
      homega 2 (by norm_num)
    have hω3 : omegaListN V ul 3 = omegaListN V vl 3 :=
      homega 3 (by norm_num)
    have hhl : hl (truncateSimplex 2 ul) = hl (truncateSimplex 2 vl) := by
      show radV (setOfList (truncateSimplex 2 ul)) = radV (setOfList (truncateSimplex 2 vl))
      rw [htrunc]
    have hdul_mem2 : hdV ul ∈ setOfList (truncateSimplex 2 ul) := by
      rw [← HD_TRUNCATE_SIMPLEX ul 2 (by have := hul.1; omega)]
      exact HD_IN_SET_OF_LIST _ (by
        rw [LENGTH_TRUNCATE_SIMPLEX 2 ul (by have := hul.1; omega)]
        norm_num)
    have humem : hdV ul ∈ setOfList (truncateSimplex 2 vl) := by
      rw [← htrunc]
      exact hdul_mem2
    by_cases hbu : hl (truncateSimplex 2 ul) < Real.sqrt 2
    · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
      · exact p15w1_mxi_eq_of_lt V ul vl hp hul hvl hω2 hω3 hbu hbv humem
      · exfalso
        rw [hhl] at hbu
        exact absurd hbu (not_lt.mpr (le_of_not_gt hbv))
    · by_cases hbv : hl (truncateSimplex 2 vl) < Real.sqrt 2
      · exfalso
        rw [← hhl] at hbv
        exact absurd hbv (not_lt.mpr (le_of_not_gt hbu))
      · simp only [mxi, if_pos (le_of_not_gt hbu), if_pos (le_of_not_gt hbv), hω2]


/-- marchal3.hl:1636 `MCELL_ID_MXI`. -/
theorem MCELL_ID_MXI (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl) (hhd : hdV ul = hdV vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl := by
  exact p15w1_mxi_2_main V i j ul vl hp hs hul hvl heq hnel hi hj


/-- Flyspeck (`marchal3.hl:4172` `MCELL_ID_MXI_2`): `mxi` rigidity without requiring `hdV ul = hdV vl`. -/
theorem MCELL_ID_MXI_2 (V : Set V3) (i j : ℕ) (ul vl : List V3) (hp : Packing V)
    (hs : saturated V) (hul : barV V 3 ul) (hvl : barV V 3 vl)
    (heq : mcell i V ul = mcell j V vl) (hnel : ¬nullSet (mcell i V ul))
    (hi : i ∈ ({2, 3} : Set ℕ)) (hj : j ∈ ({2, 3} : Set ℕ)) :
    mxi V ul = mxi V vl := by
  exact p15w1_mxi_2_main V i j ul vl hp hs hul hvl heq hnel hi hj


end Kepler.Text
