module

public import Kepler.Text.Packing.PackDefs.PolytopeGltvhum
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackingJGXZYGW
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Disjointness (`DUUNHOR_concl`) and Circumcenter Characterization (`OAPVION1..3`)

Proves that distinct Rogers simplices intersect in a coplanar set (`DUUNHOR_concl`,
`pack_concl.hl:21-22`) and characterizes the circumcenter and circumradius of a nonempty
affinely independent set (`OAPVION1_concl`, `OAPVION2_concl`, `OAPVION3_concl`).
-/

set_option maxHeartbeats 5000000

noncomputable section

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-- HOL `DUUNHOR_concl` (pack_concl.hl:21-23): distinct Rogers simplices
meet in a coplanar set. -/
theorem DUUNHOR_concl : ∀ (V : Set V3) (ul vl : List V3), Packing V → saturated V →
    barV V 3 ul → barV V 3 vl → rogers V ul ≠ rogers V vl →
    Coplanar (rogers V ul ∩ rogers V vl) := by
  rintro V ul vl hP hs hul hvl hne
  have h4u : ul.length = 4 := by simp [hul.1]
  have h4v : vl.length = 4 := by simp [hvl.1]
  have hle3 : ∀ s : Set V3, affDim s ≤ 3 := by
    intro s
    by_cases hs0 : s = ∅
    · rw [hs0, affDim_empty]; omega
    · rw [affDim, if_neg hs0]
      have h3 : Module.finrank ℝ (vectorSpan ℝ s) ≤ 3 := by
        have h := Submodule.finrank_mono (le_top : vectorSpan ℝ s ≤ ⊤)
        rw [finrank_top, finrank_euclideanSpace_fin] at h
        norm_num at h
        exact h
      exact Nat.cast_le.2 h3
  by_cases hdu : affDim (rogers V ul) = 3
  · by_cases hdv : affDim (rogers V vl) = 3
    · -- Main case: both Rogers simplices have full affine dimension.
      classical
      -- §0 Find the smallest divergence index `k`.
      have hAne : ∃ j, j < 4 ∧ ¬(omegaListN V ul j = omegaListN V vl j ∧
          voronoiList V (truncateSimplex j ul) = voronoiList V (truncateSimplex j vl)) := by
        by_contra hall
        push_neg at hall
        apply hne
        have himg : (omegaListN V ul '' {j : ℕ | j < 4})
            = (omegaListN V vl '' {j : ℕ | j < 4}) := by
          ext x
          simp only [Set.mem_image, Set.mem_setOf_eq]
          constructor
          · rintro ⟨j, hj, hjx⟩
            exact ⟨j, hj, (hall j hj).1.symm.trans hjx⟩
          · rintro ⟨j, hj, hjx⟩
            exact ⟨j, hj, (hall j hj).1.trans hjx⟩
        unfold rogers
        rw [h4u, h4v, himg]
      have hleast : ∀ n : ℕ, (∃ j < n, ¬(omegaListN V ul j = omegaListN V vl j ∧
          voronoiList V (truncateSimplex j ul) = voronoiList V (truncateSimplex j vl))) →
          ∃ k < n, ¬(omegaListN V ul k = omegaListN V vl k ∧
            voronoiList V (truncateSimplex k ul) = voronoiList V (truncateSimplex k vl)) ∧
            ∀ i < k, omegaListN V ul i = omegaListN V vl i ∧
              voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i vl) := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          rintro ⟨j, hjn, hjA⟩
          by_cases hjmin : ∀ i < j, omegaListN V ul i = omegaListN V vl i ∧
            voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i vl)
          · exact ⟨j, hjn, hjA, hjmin⟩
          · by_contra hcon
            have hexi : ∃ i, i < j ∧ ¬(omegaListN V ul i = omegaListN V vl i ∧
                voronoiList V (truncateSimplex i ul) = voronoiList V (truncateSimplex i vl)) := by
              by_contra hcon2
              exact hjmin (fun i hij => by
                by_contra hiA
                exact hcon2 ⟨i, hij, hiA⟩)
            obtain ⟨i, hij, hiA⟩ := hexi
            obtain ⟨k', hk4', hkA', hpre'⟩ := ih j hjn ⟨i, hij, hiA⟩
            exact hcon ⟨k', by omega, hkA', hpre'⟩
      obtain ⟨k, hk4, hkA, hpre⟩ := hleast 4 hAne
      have hk3 : k ≤ 3 := by omega
      have hvk : voronoiList V (truncateSimplex k ul) ≠ voronoiList V (truncateSimplex k vl) := by
        intro hveq
        refine hkA ⟨?_, hveq⟩
        rcases k with _ | m
        · show hdV ul = hdV vl
          have hu1 : truncateSimplex 0 ul = [hdV ul] := p2g_TRUNCATE_0_EQ_HEAD ul (by omega)
          have hv1 : truncateSimplex 0 vl = [hdV vl] := p2g_TRUNCATE_0_EQ_HEAD vl (by omega)
          rw [hu1, hv1, p2g_VORONOI_LIST_SING, p2g_VORONOI_LIST_SING] at hveq
          have huV : hdV ul ∈ V := p2g_BARV_SUBSET V 3 ul hul (p2g_HD_IN_SET_OF_LIST ul (by omega))
          have hvV : hdV vl ∈ V := p2g_BARV_SUBSET V 3 vl hvl (p2g_HD_IN_SET_OF_LIST vl (by omega))
          exact p2g_VORONOI_CLOSED_EQ_LEMMA V (hdV ul) (hdV vl) hP huV hvV hveq
        · show omegaListN V ul (m + 1) = omegaListN V vl (m + 1)
          show closestPoint (voronoiList V (truncateSimplex (m + 1) ul)) (omegaListN V ul m) =
            closestPoint (voronoiList V (truncateSimplex (m + 1) vl)) (omegaListN V vl m)
          rw [hveq, (hpre m (by omega)).1]
      -- §1 Index-image sets and basic inclusions.
      have hYsub : ∀ i < k, omegaListN V ul i ∈ (Finset.range k).image (omegaListN V ul) := by
        intro i hi
        exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
      have hYcard : ((Finset.range k).image (omegaListN V ul)).card ≤ k := by
        calc ((Finset.range k).image (omegaListN V ul)).card
            ≤ (Finset.range k).card := Finset.card_image_le
          _ = k := Finset.card_range _
      have hru : rogers V ul = convexHull ℝ ↑((Finset.range 4).image (omegaListN V ul)) := by
        unfold rogers
        rw [h4u]
        exact congrArg _ (by
          ext x; simp [Finset.mem_image, Finset.mem_range])
      have hrv : rogers V vl = convexHull ℝ ↑((Finset.range 4).image (omegaListN V vl)) := by
        unfold rogers
        rw [h4v]
        exact congrArg _ (by
          ext x; simp [Finset.mem_image, Finset.mem_range])
      have hinj : ∀ i < 4, ∀ j < 4, i ≠ j → omegaListN V ul i ≠ omegaListN V ul j :=
        fun i hi4 j hj4 hij => p2g_ROGERS_AFF_DIM_FULL V ul hul hdu i j hi4 hj4 hij
      have hinjv : ∀ i < 4, ∀ j < 4, i ≠ j → omegaListN V vl i ≠ omegaListN V vl j :=
        fun i hi4 j hj4 hij => p2g_ROGERS_AFF_DIM_FULL V vl hvl hdv i j hi4 hj4 hij
      have hdisjU : ∀ a b : Finset ℕ, a ⊆ Finset.range 4 → b ⊆ Finset.range 4 →
          Disjoint a b → Disjoint (a.image (omegaListN V ul)) (b.image (omegaListN V ul)) := by
        intro a b ha hb hd
        refine Finset.disjoint_left.2 ?_
        rintro x hx hx2
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hx2
        have hne : i ≠ j := by
          intro hcon
          subst hcon
          exact Finset.disjoint_left.1 hd hi hj
        exact hinj i (Finset.mem_range.1 (ha hi)) j (Finset.mem_range.1 (hb hj)) hne
          (hix.trans hjy.symm)
      have hdisjV : ∀ a b : Finset ℕ, a ⊆ Finset.range 4 → b ⊆ Finset.range 4 →
          Disjoint a b → Disjoint (a.image (omegaListN V vl)) (b.image (omegaListN V vl)) := by
        intro a b ha hb hd
        refine Finset.disjoint_left.2 ?_
        rintro x hx hx2
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
        obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hx2
        have hne : i ≠ j := by
          intro hcon
          subst hcon
          exact Finset.disjoint_left.1 hd hi hj
        exact hinjv i (Finset.mem_range.1 (ha hi)) j (Finset.mem_range.1 (hb hj)) hne
          (hix.trans hjy.symm)
      -- §2 Pointwise covering.
      have hcover : ∀ w ∈ rogers V ul, w ∈ rogers V vl →
          w ∈ convexHull ℝ (↑((Finset.range k).image (omegaListN V ul)) ∪
            (voronoiList V (truncateSimplex k ul) ∩
              voronoiList V (truncateSimplex k vl))) := by
        intro w hwu hwv
        rw [hru] at hwu
        rw [hrv] at hwv
        obtain ⟨ss, hss0, hss1, hssw⟩ := p2g_mem_convexHull_finset.1 hwu
        obtain ⟨tt, htt0, htt1, httw⟩ := p2g_mem_convexHull_finset.1 hwv
        by_cases hcov : ∃ i < k, (∑ y ∈ (Finset.range (i + 1)).image (omegaListN V ul), ss y = 1 ∨
            ∑ y ∈ (Finset.range (i + 1)).image (omegaListN V vl), tt y = 1)
        · -- Early-completion case.
          obtain ⟨i, hi, hsum⟩ := hcov
          rcases hsum with hsum | hsum
          · -- `ss` branch: `w` lies in the convex hull of the prefix image `⊆ hull Y`.
            have hLiL1 : (Finset.range (i + 1)).image (omegaListN V ul)
                ⊆ (Finset.range 4).image (omegaListN V ul) := by
              rintro y hy
              obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
              rw [← hjy]
              exact Finset.mem_image.2 ⟨j, Finset.mem_range.2
                (by have := Finset.mem_range.1 hj; omega), rfl⟩
            have hLiY : ∀ y ∈ (Finset.range (i + 1)).image (omegaListN V ul),
                y ∈ (Finset.range k).image (omegaListN V ul) := by
              rintro y hy
              obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
              rw [← hjy]
              exact hYsub j (by have := Finset.mem_range.1 hj; omega)
            have hcompl : ∀ z ∈ (Finset.range 4).image (omegaListN V ul),
                z ∉ (Finset.range (i + 1)).image (omegaListN V ul) → ss z = 0 := by
              have hsplit : ∑ y ∈ (Finset.range 4).image (omegaListN V ul) \
                  (Finset.range (i + 1)).image (omegaListN V ul), ss y
                  + ∑ y ∈ (Finset.range (i + 1)).image (omegaListN V ul), ss y
                  = ∑ y ∈ (Finset.range 4).image (omegaListN V ul), ss y :=
                Finset.sum_sdiff hLiL1
              have h0 : ∑ y ∈ (Finset.range 4).image (omegaListN V ul) \
                  (Finset.range (i + 1)).image (omegaListN V ul), ss y = 0 := by
                have hh := hsplit
                have h2 := hss1
                linarith
              intro z hz1 hz2
              refine (Finset.sum_eq_zero_iff_of_nonneg
                (fun y hy => hss0 y (Finset.mem_sdiff.1 hy).1)).1 h0 z
                (Finset.mem_sdiff.2 ⟨hz1, hz2⟩)
            refine convexHull_mono (Set.subset_union_left : ((Finset.range k).image
              (omegaListN V ul) : Set V3) ⊆ _) ?_
            refine (p2g_mem_convexHull_finset (s := (Finset.range k).image (omegaListN V ul))
              (x := w)).2 ⟨fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V ul) then ss y else 0,
              ?_, ?_, ?_⟩
            · intro y hy
              by_cases hy2 : y ∈ (Finset.range (i + 1)).image (omegaListN V ul)
              · simpa [hy2] using hss0 y (hLiL1 hy2)
              · simpa [hy2] using le_refl _
            · have h1 : ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V ul),
                  (if x ∈ (Finset.range (i + 1)).image (omegaListN V ul) then ss x else 0)
                  = ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V ul), ss x := by
                refine Finset.sum_congr rfl ?_
                intro x hx; simp [hx]
              have h2 : ∑ x ∈ (Finset.range k).image (omegaListN V ul),
                  (fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V ul) then ss y else 0) x
                  = ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V ul),
                    (fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V ul) then ss y else 0) x := by
                refine (Finset.sum_subset hLiY ?_).symm
                intro x _ hx2; simp [hx2]
              rw [h2, h1, hsum]
            · have h4a : ∑ x ∈ (Finset.range k).image (omegaListN V ul),
                (fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V ul) then ss y else 0) x • x
                = ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V ul), ss x • x := by
                refine (Finset.sum_subset hLiY ?_).symm.trans ?_
                · intro x hx hx2
                  show (if x ∈ (Finset.range (i + 1)).image (omegaListN V ul) then ss x else 0) • x = 0
                  rw [if_neg hx2]
                  simp
                · refine Finset.sum_congr rfl ?_
                  intro x hx
                  show (if x ∈ (Finset.range (i + 1)).image (omegaListN V ul) then ss x else 0) • x
                    = ss x • x
                  rw [if_pos hx]
              have h4c : ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V ul), ss x • x
                  = ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x • x := by
                refine Finset.sum_subset hLiL1 ?_
                intro x hx hx2
                rw [hcompl x hx hx2]
                simp
              rw [h4a, h4c]
              exact hssw.symm.symm
          · -- `tt` branch: `w` lies in the convex hull of the prefix image `⊆ hull Y`.
            have hLvL2 : (Finset.range (i + 1)).image (omegaListN V vl)
                ⊆ (Finset.range 4).image (omegaListN V vl) := by
              rintro y hy
              obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
              rw [← hjy]
              exact Finset.mem_image.2 ⟨j, Finset.mem_range.2
                (by have := Finset.mem_range.1 hj; omega), rfl⟩
            have hLvY : ∀ y ∈ (Finset.range (i + 1)).image (omegaListN V vl),
                y ∈ (Finset.range k).image (omegaListN V ul) := by
              rintro y hy
              obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
              rw [← hjy, ← (hpre j (by have := Finset.mem_range.1 hj; omega)).1]
              exact hYsub j (by have := Finset.mem_range.1 hj; omega)
            have hcompl : ∀ z ∈ (Finset.range 4).image (omegaListN V vl),
                z ∉ (Finset.range (i + 1)).image (omegaListN V vl) → tt z = 0 := by
              have hsplit : ∑ y ∈ (Finset.range 4).image (omegaListN V vl) \
                  (Finset.range (i + 1)).image (omegaListN V vl), tt y
                  + ∑ y ∈ (Finset.range (i + 1)).image (omegaListN V vl), tt y
                  = ∑ y ∈ (Finset.range 4).image (omegaListN V vl), tt y :=
                Finset.sum_sdiff hLvL2
              have h0 : ∑ y ∈ (Finset.range 4).image (omegaListN V vl) \
                  (Finset.range (i + 1)).image (omegaListN V vl), tt y = 0 := by
                have hh := hsplit
                have h2 := hss1
                linarith
              intro z hz1 hz2
              refine (Finset.sum_eq_zero_iff_of_nonneg
                (fun y hy => htt0 y (Finset.mem_sdiff.1 hy).1)).1 h0 z
                (Finset.mem_sdiff.2 ⟨hz1, hz2⟩)
            refine convexHull_mono (Set.subset_union_left : ((Finset.range k).image
              (omegaListN V ul) : Set V3) ⊆ _) ?_
            refine (p2g_mem_convexHull_finset (s := (Finset.range k).image (omegaListN V ul))
              (x := w)).2 ⟨fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V vl) then tt y else 0,
              ?_, ?_, ?_⟩
            · intro y hy
              by_cases hy2 : y ∈ (Finset.range (i + 1)).image (omegaListN V vl)
              · simpa [hy2] using htt0 y (hLvL2 hy2)
              · simpa [hy2] using le_refl _
            · have h1 : ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V vl),
                  (if x ∈ (Finset.range (i + 1)).image (omegaListN V vl) then tt x else 0)
                  = ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V vl), tt x := by
                refine Finset.sum_congr rfl ?_
                intro x hx; simp [hx]
              have h2 : ∑ x ∈ (Finset.range k).image (omegaListN V ul),
                  (fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V vl) then tt y else 0) x
                  = ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V vl),
                    (fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V vl) then tt y else 0) x := by
                refine (Finset.sum_subset hLvY ?_).symm
                intro x _ hx2; simp [hx2]
              rw [h2, h1, hsum]
            · have h4a : ∑ x ∈ (Finset.range k).image (omegaListN V ul),
                (fun y => if y ∈ (Finset.range (i + 1)).image (omegaListN V vl) then tt y else 0) x • x
                = ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V vl), tt x • x := by
                refine (Finset.sum_subset hLvY ?_).symm.trans ?_
                · intro x hx hx2
                  show (if x ∈ (Finset.range (i + 1)).image (omegaListN V vl) then tt x else 0) • x = 0
                  rw [if_neg hx2]
                  simp
                · refine Finset.sum_congr rfl ?_
                  intro x hx
                  show (if x ∈ (Finset.range (i + 1)).image (omegaListN V vl) then tt x else 0) • x
                    = tt x • x
                  rw [if_pos hx]
              have h4c : ∑ x ∈ (Finset.range (i + 1)).image (omegaListN V vl), tt x • x
                  = ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x • x := by
                refine Finset.sum_subset hLvL2 ?_
                intro x hx hx2
                rw [hcompl x hx hx2]
                simp
              rw [h4a, h4c]
              exact httw.symm.symm
        · -- Main branch: no early completion.
          have hcovneg1 : ∀ i < k,
              (∑ y ∈ (Finset.range (i + 1)).image (omegaListN V ul), ss y) ≠ 1 :=
            fun i hi hcon => hcov ⟨i, hi, Or.inl hcon⟩
          have hcovneg2 : ∀ i < k,
              (∑ y ∈ (Finset.range (i + 1)).image (omegaListN V vl), tt y) ≠ 1 :=
            fun i hi hcon => hcov ⟨i, hi, Or.inr hcon⟩
          -- Prefix weights agree (strong induction + `ODIGPXU`).
          have hss_tt : ∀ i, i < k → ss (omegaListN V ul i) = tt (omegaListN V vl i) := by
            intro i
            induction i using Nat.strongRecOn with
            | ind n ih =>
              intro hi
              have hn4 : n < 4 := by omega
              have hp0 : omegaListN V ul n = omegaListN V vl n := (hpre n hi).1
              have hp0Li : omegaListN V ul n
                  ∈ (Finset.range (n + 1)).image (omegaListN V ul) :=
                Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
              have hp0Lv : omegaListN V ul n
                  ∈ (Finset.range (n + 1)).image (omegaListN V vl) := by
                rw [hp0]
                exact Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
              -- Sums over `Lu` and `Lv2`.
              have hdisjLu : Disjoint (Finset.range (n + 1)) (Finset.Ico (n + 1) 4) := by
                refine Finset.disjoint_left.2 ?_
                rintro j hj hj2
                have h1 := Finset.mem_range.1 hj
                have h2 := Finset.mem_Ico.1 hj2
                omega
              have hsub4 : (Finset.range (n + 1)) ⊆ Finset.range 4 := by
                have h1 : (n : ℝ) < (k : ℝ) := by exact_mod_cast hi
                have h2 : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
                have h3 : (n : ℝ) + 1 ≤ 4 := by linarith
                exact Finset.range_subset.2 (fun x hx =>
                  Finset.mem_range.2 (by omega))
              have hsub4b : (Finset.Ico (n + 1) 4) ⊆ Finset.range 4 := by
                intro j hj
                exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
              have h44 : n + 1 ≤ 4 := by
                have h1 : (n : ℝ) < (k : ℝ) := by exact_mod_cast hi
                have h2 : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
                linarith
              have hsplit : ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x
                  = ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x
                    + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x := by
                have hun : ((Finset.range (n + 1)).image (omegaListN V ul) ∪
                    (Finset.Ico (n + 1) 4).image (omegaListN V ul) : Finset V3)
                    = (Finset.range 4).image (omegaListN V ul) := by
                  ext z
                  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range,
                    Finset.mem_Ico, Set.mem_setOf_eq]
                  constructor
                  · rintro (⟨j, hj, hjx⟩ | ⟨j, hj, hjx⟩)
                    · exact ⟨j, by omega, hjx⟩
                    · obtain ⟨h1, h2⟩ := hj
                      exact ⟨j, by omega, hjx⟩
                  · rintro ⟨j, hj, hjx⟩
                    have hj4 : j < 4 := hj
                    rcases lt_or_ge (j : ℕ) (n + 1) with h | h
                    · exact Or.inl ⟨j, by omega, hjx⟩
                    · exact Or.inr ⟨j, by omega, hjx⟩
                rw [← Finset.sum_union (hdisjU _ _ hsub4 hsub4b hdisjLu), hun]
              have hsplit' : ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x
                  = ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x
                    + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x := by
                have hun : ((Finset.range (n + 1)).image (omegaListN V vl) ∪
                    (Finset.Ico (n + 1) 4).image (omegaListN V vl) : Finset V3)
                    = (Finset.range 4).image (omegaListN V vl) := by
                  ext z
                  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range,
                    Finset.mem_Ico, Set.mem_setOf_eq]
                  constructor
                  · rintro (⟨j, hj, hjx⟩ | ⟨j, hj, hjx⟩)
                    · exact ⟨j, by omega, hjx⟩
                    · obtain ⟨h1, h2⟩ := hj
                      exact ⟨j, by omega, hjx⟩
                  · rintro ⟨j, hj, hjx⟩
                    have hj4 : j < 4 := hj
                    rcases lt_or_ge (j : ℕ) (n + 1) with h | h
                    · exact Or.inl ⟨j, by omega, hjx⟩
                    · exact Or.inr ⟨j, by omega, hjx⟩
                rw [← Finset.sum_union (hdisjV _ _ hsub4 hsub4b hdisjLu), hun]
              -- Bounds `a < 1` and `b < 1`.
              have hgeA : (0 : ℝ) ≤ ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x :=
                Finset.sum_nonneg (fun x hx => by
                  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hx
                  rw [← hjx]
                  exact hss0 _ (Finset.mem_image.2 ⟨j, hsub4 hj, rfl⟩))
              have hgeB : (0 : ℝ) ≤ ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x :=
                Finset.sum_nonneg (fun x hx => by
                  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hx
                  rw [← hjx]
                  exact htt0 _ (Finset.mem_image.2 ⟨j, hsub4 hj, rfl⟩))
              have himgA : (Finset.range (n + 1)).image (omegaListN V ul)
                  ⊆ (Finset.range 4).image (omegaListN V ul) := by
                rintro y hy
                obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
                rw [← hjy]
                exact Finset.mem_image.2 ⟨j, hsub4 hj, rfl⟩
              have hlt1 : (∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x) < 1 := by
                have hle : ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x
                    ≤ ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x :=
                  Finset.sum_le_sum_of_subset_of_nonneg himgA
                    (fun x hx _ => hss0 x hx)
                rw [hss1] at hle
                exact lt_of_le_of_ne hle (hcovneg1 n hi)
              have himgB : (Finset.range (n + 1)).image (omegaListN V vl)
                  ⊆ (Finset.range 4).image (omegaListN V vl) := by
                rintro y hy
                obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
                rw [← hjy]
                exact Finset.mem_image.2 ⟨j, hsub4 hj, rfl⟩
              have hlt1' : (∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x) < 1 := by
                have hle : ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x
                    ≤ ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x :=
                  Finset.sum_le_sum_of_subset_of_nonneg himgB
                    (fun x hx _ => htt0 x hx)
                rw [htt1] at hle
                exact lt_of_le_of_ne hle (hcovneg2 n hi)
              -- Equality `ss p0 = tt p0` via `ODIGPXU`.
              have hkey' : ss (omegaListN V ul n) = tt (omegaListN V vl n) := by
                have hsumLu : ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x
                    = 1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x := by
                  have hh := hsplit
                  rw [hss1] at hh
                  linarith
                have hsumLv2 : ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x
                    = 1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x := by
                  have hh := hsplit'
                  rw [htt1] at hh
                  linarith
                -- Face / polyhedron setup.
                obtain ⟨Fu, hFuFac, hFuEq, -⟩ :=
                  p2g_OMEGA_LIST_N_IN_FACET V ul 3 n hP hs hul (by omega)
                obtain ⟨Fv, hFvFac, hFvEq, -⟩ :=
                  p2g_OMEGA_LIST_N_IN_FACET V vl 3 n hP hs hvl (by omega)
                have hPsub : setOfList (truncateSimplex n ul) ⊆ V := by
                  refine (p2g_SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul n (by omega)).trans ?_
                  exact p2g_BARV_SUBSET V 3 ul hul
                have hPpoly : polyhedron (voronoiList V (truncateSimplex n ul)) :=
                  p2g_POLYHEDRON_VORONOI_LIST V (truncateSimplex n ul) hP hs hPsub
                have hp0P : omegaListN V ul n ∈ voronoiList V (truncateSimplex n ul) :=
                  p2g_OMEGA_LIST_N_IN_VORONOI_LIST V ul 3 n hul (by omega)
                have hp0not : omegaListN V ul n ∉
                    voronoiList V (truncateSimplex (n + 1) ul) ∪
                    voronoiList V (truncateSimplex (n + 1) vl) := by
                  intro hcon
                  rcases (Set.mem_union _ _ _).mp hcon with hcon | hcon
                  · have hne := p2g_OMEGA_LIST_N_EQ V ul n hcon
                    exact hinj (n + 1) (by omega) n hn4 (by omega) hne
                  · rw [hp0] at hcon
                    exact hinjv (n + 1) (by omega) n hn4 (by omega)
                      (p2g_OMEGA_LIST_N_EQ V vl n hcon)
                -- Ray points lie on the respective faces.
                have hsubLu2 : ((Finset.Ico (n + 1) 4).image (omegaListN V ul) : Set V3) ⊆
                    voronoiList V (truncateSimplex (n + 1) ul) := by
                  rintro y hy
                  obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
                  obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
                  rw [← hjy]
                  exact p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN V ul 3 (n + 1) j hP hs hul hj1
                    (by omega)
                have hsubLv2 : ((Finset.Ico (n + 1) 4).image (omegaListN V vl) : Set V3) ⊆
                    voronoiList V (truncateSimplex (n + 1) vl) := by
                  rintro y hy
                  obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
                  obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
                  rw [← hjy]
                  exact p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 (n + 1) j hP hs hvl hj1
                    (by omega)
                have hLuL1 : (Finset.Ico (n + 1) 4).image (omegaListN V ul) ⊆
                    (Finset.range 4).image (omegaListN V ul) := by
                  rintro y hy
                  obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
                  rw [← hjy]
                  exact Finset.mem_image.2 ⟨j, Finset.mem_range.2
                    (Finset.mem_Ico.1 hj).2, rfl⟩
                have hLvL2b : (Finset.Ico (n + 1) 4).image (omegaListN V vl) ⊆
                    (Finset.range 4).image (omegaListN V vl) := by
                  rintro y hy
                  obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
                  rw [← hjy]
                  exact Finset.mem_image.2 ⟨j, Finset.mem_range.2
                    (Finset.mem_Ico.1 hj).2, rfl⟩
                have hneA : (1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x
                    ≠ 0 := fun hcon => hcovneg1 n hi (by linarith)
                have hneB : (1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x
                    ≠ 0 := fun hcon => hcovneg2 n hi (by linarith)
                -- Ray points `p ∈ F'` and `q ∈ F`.
                have hpIn : (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ •
                    ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x • x
                    ∈ voronoiList V (truncateSimplex (n + 1) ul) := by
                  refine convexHull_min hsubLu2
                    (p2g_CONVEX_VORONOI_LIST V (truncateSimplex (n + 1) ul)) ?_
                  refine p2g_mem_convexHull_finset.2
                    ⟨fun y => (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ * ss y,
                    ?_, ?_, ?_⟩
                  · intro y hy
                    refine mul_nonneg (inv_nonneg.2 (by linarith)) (hss0 y (hLuL1 hy))
                  · have h1 : ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul),
                        ((1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ *
                          ss x) = (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ *
                        ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x := by
                      rw [Finset.mul_sum]
                    rw [h1, hsumLu, inv_mul_cancel₀ hneA]
                  · have h1 : ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul),
                        ((1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ *
                          ss x) • x = (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ •
                        ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x • x := by
                      rw [Finset.smul_sum]
                      refine Finset.sum_congr rfl ?_
                      intro x _
                      rw [smul_smul]
                    rw [h1]
                have hqIn : (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ •
                    ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x • x
                    ∈ voronoiList V (truncateSimplex (n + 1) vl) := by
                  refine convexHull_min hsubLv2
                    (p2g_CONVEX_VORONOI_LIST V (truncateSimplex (n + 1) vl)) ?_
                  refine p2g_mem_convexHull_finset.2
                    ⟨fun y => (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ * tt y,
                    ?_, ?_, ?_⟩
                  · intro y hy
                    refine mul_nonneg (inv_nonneg.2 (by linarith)) (htt0 y (hLvL2b hy))
                  · have h1 : ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl),
                        ((1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ *
                          tt x) = (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ *
                        ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x := by
                      rw [Finset.mul_sum]
                    rw [h1, hsumLv2, inv_mul_cancel₀ hneB]
                  · have h1 : ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl),
                        ((1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ *
                          tt x) • x = (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ •
                        ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x • x := by
                      rw [Finset.smul_sum]
                      refine Finset.sum_congr rfl ?_
                      intro x _
                      rw [smul_smul]
                    rw [h1]
                -- Combine face configuration to deduce `s = t` and `ss p0 = tt p0`.
                have hFeqU : voronoiList V (truncateSimplex (n + 1) ul) = Fu := hFuEq
                have hFeqV : voronoiList V (truncateSimplex (n + 1) vl) = Fv := hFvEq
                have hFacU : FacetOf (voronoiList V (truncateSimplex (n + 1) ul))
                    (voronoiList V (truncateSimplex n ul)) := by rw [hFuEq]; exact hFuFac
                have hFacV : FacetOf (voronoiList V (truncateSimplex (n + 1) vl))
                    (voronoiList V (truncateSimplex n ul)) := by
                  rw [hFvEq, (hpre n hi).2]
                  exact hFvFac
                -- 1a. `Lu = Lv`, erased sets agree, and weights agree pointwise on the erase.
                have hLuEq : (Finset.range (n + 1)).image (omegaListN V ul)
                    = (Finset.range (n + 1)).image (omegaListN V vl) := by
                  ext z
                  simp only [Finset.mem_image, Finset.mem_range]
                  constructor
                  · rintro ⟨j, hj, hjx⟩
                    have hjk : j < k := by omega
                    exact ⟨j, hj, (hpre j hjk).1.symm.trans hjx⟩
                  · rintro ⟨j, hj, hjx⟩
                    have hjk : j < k := by omega
                    exact ⟨j, hj, (hpre j hjk).1.trans hjx⟩
                have hp0Lu : omegaListN V ul n
                    ∈ (Finset.range (n + 1)).image (omegaListN V ul) :=
                  Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
                have hp0Lv : omegaListN V vl n
                    ∈ (Finset.range (n + 1)).image (omegaListN V vl) :=
                  Finset.mem_image.2 ⟨n, Finset.mem_range.2 (by omega), rfl⟩
                have hEquiv : ∀ x ∈ (Finset.range (n + 1)).image (omegaListN V vl),
                    x ≠ omegaListN V vl n → ss x = tt x := by
                  rintro x hx hx0
                  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hx
                  have hjr : j < n + 1 := Finset.mem_range.1 hj
                  have hjn : j ≠ n := by
                    intro hcon
                    rw [hcon] at hjx
                    exact hx0 hjx.symm
                  rw [← hjx, ← (hpre j (by omega)).1, ih j (by omega) (by omega),
                    (hpre j (by omega)).1]
                have hEraseEq : ((Finset.range (n + 1)).image (omegaListN V ul)).erase
                    (omegaListN V ul n)
                  = ((Finset.range (n + 1)).image (omegaListN V vl)).erase
                    (omegaListN V vl n) := by
                  rw [hLuEq, hp0]
                have hDELv' : ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V ul)).erase
                    (omegaListN V ul n), ss x • x
                  = ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V vl)).erase
                    (omegaListN V vl n), tt x • x := by
                  rw [hEraseEq]
                  exact Finset.sum_congr rfl (fun x hx =>
                    congrArg (fun r : ℝ => r • x)
                      (hEquiv x (Finset.mem_erase.mp hx).right (Finset.mem_erase.mp hx).left))
                have hDELnum : ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V ul)).erase
                    (omegaListN V ul n), ss x
                  = ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V vl)).erase
                    (omegaListN V vl n), tt x := by
                  rw [hEraseEq]
                  exact Finset.sum_congr rfl (fun x hx =>
                    hEquiv x (Finset.mem_erase.mp hx).right (Finset.mem_erase.mp hx).left)
                -- 1b. Scalar/vector sum splits across `erase`.
                have hSAe : ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x
                    = ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V ul)).erase
                        (omegaListN V ul n), ss x + ss (omegaListN V ul n) :=
                  (Finset.sum_erase_add _ (fun x => ss x) hp0Lu).symm
                have hSBe : ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x
                    = ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V vl)).erase
                        (omegaListN V vl n), tt x + tt (omegaListN V vl n) :=
                  (Finset.sum_erase_add _ (fun x => tt x) hp0Lv).symm
                have hSAw : ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x • x
                    = ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V ul)).erase
                        (omegaListN V ul n), ss x • x
                      + ss (omegaListN V ul n) • omegaListN V ul n :=
                  (Finset.sum_erase_add _ (fun x => ss x • x) hp0Lu).symm
                have hSBw : ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x • x
                    = ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V vl)).erase
                        (omegaListN V vl n), tt x • x
                      + tt (omegaListN V vl n) • omegaListN V vl n :=
                  (Finset.sum_erase_add _ (fun x => tt x • x) hp0Lv).symm
                -- 1c. Vector decomposition of `w` into prefix + suffix.
                have hu4 : ((Finset.range (n + 1)).image (omegaListN V ul) ∪
                    (Finset.Ico (n + 1) 4).image (omegaListN V ul) : Finset V3)
                    = (Finset.range 4).image (omegaListN V ul) := by
                  ext z
                  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range,
                    Finset.mem_Ico]
                  constructor
                  · rintro (⟨j, hj, hjx⟩ | ⟨j, hj, hjx⟩)
                    · exact ⟨j, by omega, hjx⟩
                    · exact ⟨j, hj.2, hjx⟩
                  · rintro ⟨j, hj, hjx⟩
                    rcases Nat.lt_or_ge j (n + 1) with h | h
                    · exact Or.inl ⟨j, h, hjx⟩
                    · exact Or.inr ⟨j, ⟨h, hj⟩, hjx⟩
                have hv4 : ((Finset.range (n + 1)).image (omegaListN V vl) ∪
                    (Finset.Ico (n + 1) 4).image (omegaListN V vl) : Finset V3)
                    = (Finset.range 4).image (omegaListN V vl) := by
                  ext z
                  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range,
                    Finset.mem_Ico]
                  constructor
                  · rintro (⟨j, hj, hjx⟩ | ⟨j, hj, hjx⟩)
                    · exact ⟨j, by omega, hjx⟩
                    · exact ⟨j, hj.2, hjx⟩
                  · rintro ⟨j, hj, hjx⟩
                    rcases Nat.lt_or_ge j (n + 1) with h | h
                    · exact Or.inl ⟨j, h, hjx⟩
                    · exact Or.inr ⟨j, ⟨h, hj⟩, hjx⟩
                have huw : ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x • x
                    = ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x • x
                      + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x • x := by
                  rw [← Finset.sum_union (hdisjU _ _ hsub4 hsub4b hdisjLu), hu4]
                have hvw : ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x • x
                    = ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x • x
                      + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x • x := by
                  rw [← Finset.sum_union (hdisjV _ _ hsub4 hsub4b hdisjLu), hv4]
                -- 1d. Core linear identity comparing the two decompositions of `w`.
                have hcore : ss (omegaListN V ul n) • omegaListN V ul n
                    + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x • x
                  = tt (omegaListN V ul n) • omegaListN V ul n
                    + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x • x := by
                  have hw : ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x • x
                      = ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x • x :=
                    hssw.trans httw.symm
                  rw [huw, hvw, hSAw, hSBw] at hw
                  rw [show tt (omegaListN V vl n) • omegaListN V vl n =
                    tt (omegaListN V ul n) • omegaListN V ul n from by rw [hp0]] at hw
                  linear_combination (norm := module) hw - hDELv'
                -- 1e. Inverse-weight form `SA • p0 + suffix_u = SB • p0 + suffix_v`.
                have heqOD :
                    (1 - ((1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x))
                      • omegaListN V ul n
                    + ((1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x) •
                      ((1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ •
                        ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x • x)
                  = (1 - ((1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x))
                      • omegaListN V ul n
                    + ((1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x) •
                      ((1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ •
                        ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x • x) := by
                  rw [smul_smul, mul_inv_cancel₀ hneA, one_smul, smul_smul,
                    mul_inv_cancel₀ hneB, one_smul]
                  have hSA1 : (1 : ℝ) - ((1 : ℝ) -
                      ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)
                      = ss (omegaListN V ul n) + ∑ x ∈
                          ((Finset.range (n + 1)).image (omegaListN V ul)).erase
                            (omegaListN V ul n), ss x := by
                    linarith [hSAe]
                  have hSB1 : (1 : ℝ) - ((1 : ℝ) -
                      ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)
                      = tt (omegaListN V ul n) + ∑ x ∈
                          ((Finset.range (n + 1)).image (omegaListN V vl)).erase
                            (omegaListN V vl n), tt x := by
                    rw [hSBe, hp0]
                    ring
                  have key2 : (ss (omegaListN V ul n)
                        + ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V ul)).erase
                            (omegaListN V ul n), ss x) • omegaListN V ul n
                      + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x • x
                    = (tt (omegaListN V ul n)
                        + ∑ x ∈ ((Finset.range (n + 1)).image (omegaListN V vl)).erase
                            (omegaListN V vl n), tt x) • omegaListN V ul n
                      + ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x • x := by
                    rw [add_smul, add_smul, hDELnum]
                    linear_combination (norm := module) hcore
                  rw [hSA1, hSB1]
                  exact key2
                have ht1 : (0:ℝ) < 1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul),
                    ss x := by linarith
                have hs1 : (0:ℝ) < 1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl),
                    tt x := by linarith
                -- 1f. Apply `ODIGPXU` to conclude `s = t` and hence `ss p0 = tt p0'`.
                have hst := p2g_ODIGPXU (voronoiList V (truncateSimplex n ul))
                  (voronoiList V (truncateSimplex (n + 1) ul))
                  (voronoiList V (truncateSimplex (n + 1) vl))
                  (omegaListN V ul n)
                  (((1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)⁻¹ •
                    ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V ul), ss x • x)
                  (((1 : ℝ) - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)⁻¹ •
                    ∑ x ∈ (Finset.Ico (n + 1) 4).image (omegaListN V vl), tt x • x)
                  (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x)
                  (1 - ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x)
                  hPpoly hp0P hp0not hFacU hFacV hpIn hqIn ht1 hs1 heqOD
                have hSASB : ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V ul), ss x
                    = ∑ x ∈ (Finset.range (n + 1)).image (omegaListN V vl), tt x := by
                  linarith
                rw [hSAe, hSBe, hDELnum] at hSASB
                linarith
              exact hkey'
          -- §2' Cover the suffix: `p` (normalized suffix `tt`-weighted sum) lies in the `trunc-k` intersection.
          have hYeq : ((Finset.range k).image (omegaListN V ul) : Finset V3)
              = (Finset.range k).image (omegaListN V vl) := by
            ext z
            simp only [Finset.mem_image, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, hjx⟩
              exact ⟨j, hj, (hpre j hj).1.symm.trans hjx⟩
            · rintro ⟨j, hj, hjx⟩
              exact ⟨j, hj, (hpre j hj).1.trans hjx⟩
          have hptYu : ∀ x ∈ (Finset.range k).image (omegaListN V ul), ss x = tt x := by
            rintro x hx
            obtain ⟨i, hi_k, hix⟩ := Finset.mem_image.1 hx
            have hik : i < k := Finset.mem_range.1 hi_k
            rw [← hix, hss_tt i hik, (hpre i hik).1]
          have hptYv : ∀ x ∈ (Finset.range k).image (omegaListN V vl), ss x = tt x := by
            rintro x hx
            obtain ⟨i, hi_k, hix⟩ := Finset.mem_image.1 hx
            have hik : i < k := Finset.mem_range.1 hi_k
            rw [← hix, ← (hpre i hik).1, hss_tt i hik, (hpre i hik).1]
          have hsub4k : (Finset.range k) ⊆ Finset.range 4 :=
            Finset.range_subset.2 (fun x hx => Finset.mem_range.2 (by omega))
          have hsub4kb : (Finset.Ico k 4) ⊆ Finset.range 4 := fun j hj =>
            Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
          have hdisjK : Disjoint (Finset.range k) (Finset.Ico k 4) := by
            refine Finset.disjoint_left.2 ?_
            rintro j hj hj2
            have h1 := Finset.mem_range.1 hj
            have h2 := (Finset.mem_Ico.1 hj2).1
            omega
          have hv4b : ((Finset.range k).image (omegaListN V vl) ∪
              (Finset.Ico k 4).image (omegaListN V vl) : Finset V3)
              = (Finset.range 4).image (omegaListN V vl) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro (⟨j, hj, hjx⟩ | ⟨j, hj, hjx⟩)
              · exact ⟨j, by omega, hjx⟩
              · exact ⟨j, hj.2, hjx⟩
            · rintro ⟨j, hj, hjx⟩
              rcases Nat.lt_or_ge j k with h | h
              · exact Or.inl ⟨j, h, hjx⟩
              · exact Or.inr ⟨j, ⟨h, hj⟩, hjx⟩
          have hu4b : ((Finset.range k).image (omegaListN V ul) ∪
              (Finset.Ico k 4).image (omegaListN V ul) : Finset V3)
              = (Finset.range 4).image (omegaListN V ul) := by
            ext z
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
            constructor
            · rintro (⟨j, hj, hjx⟩ | ⟨j, hj, hjx⟩)
              · exact ⟨j, by omega, hjx⟩
              · exact ⟨j, hj.2, hjx⟩
            · rintro ⟨j, hj, hjx⟩
              rcases Nat.lt_or_ge j k with h | h
              · exact Or.inl ⟨j, h, hjx⟩
              · exact Or.inr ⟨j, ⟨h, hj⟩, hjx⟩
          have hvw2 : ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x • x
              = ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x • x
                + ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x := by
            rw [← Finset.sum_union (hdisjV _ _ hsub4k hsub4kb hdisjK), hv4b]
          have huw2 : ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x • x
              = ∑ x ∈ (Finset.range k).image (omegaListN V ul), ss x • x
                + ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul), ss x • x := by
            rw [← Finset.sum_union (hdisjU _ _ hsub4k hsub4kb hdisjK), hu4b]
          have hvt2 : ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x
              = ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x
                + ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x := by
            rw [← Finset.sum_union (hdisjV _ _ hsub4k hsub4kb hdisjK), hv4b]
          have hust2 : ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x
              = ∑ x ∈ (Finset.range k).image (omegaListN V ul), ss x
                + ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul), ss x := by
            rw [← Finset.sum_union (hdisjU _ _ hsub4k hsub4kb hdisjK), hu4b]
          -- Suffix weighted sums agree.
          have hEqGe : ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
              = ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul), ss x • x := by
            have hYsum : ∑ x ∈ (Finset.range k).image (omegaListN V ul), ss x • x
                = ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x • x := by
              rw [hYeq]
              exact Finset.sum_congr rfl (fun x hx =>
                congrArg (fun r : ℝ => r • x) (hptYv x hx))
            have hu3 : ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x • x
                = ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x • x
                  + ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul), ss x • x := by
              rw [huw2, hYsum]
            have hw : ∑ x ∈ (Finset.range 4).image (omegaListN V ul), ss x • x
                = ∑ x ∈ (Finset.range 4).image (omegaListN V vl), tt x • x :=
              hssw.trans httw.symm
            rw [hu3, hvw2] at hw
            linear_combination (norm := module) hw.symm
          -- Scalar bookkeeping: `A := ∑ Lvlt tt ∈ [0, 1)`, so `1 - A ≠ 0`.
          have hfullV : (Finset.range k).image (omegaListN V vl)
              ⊆ (Finset.range 4).image (omegaListN V vl) := by
            rintro x hx
            obtain ⟨i, hi_k, hix⟩ := Finset.mem_image.1 hx
            have hik : i < k := Finset.mem_range.1 hi_k
            rw [← hix]
            exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
          have hgeLvge : (0:ℝ) ≤ ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x :=
            Finset.sum_nonneg (fun x hx => htt0 x (by
              obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
              rw [← hix]
              exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Finset.mem_Ico.1 hi).2, rfl⟩))
          have hA1 : ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x ≤ 1 := by
            have hh := hvt2
            rw [htt1] at hh
            linarith
          have hApos : (0:ℝ) ≤ 1 - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x := by
            by_contra hcon
            push_neg at hcon
            linarith [hA1]
          have hAne : (1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x ≠ 0 := by
            rcases k with _ | m
            · rw [show (Finset.range 0 : Finset ℕ) = ∅ from Finset.range_zero,
                Finset.image_empty, Finset.sum_empty]
              simp
            · intro hcon
              have hcov := hcovneg2 m (by omega)
              exact hcov (by linarith)
          -- `p := (1-A)⁻¹ • ∑ Lvge (tt•x)` lies in both `trunc-k` cells.
          have hsubLvge : ((Finset.Ico k 4).image (omegaListN V vl) : Set V3)
              ⊆ voronoiList V (truncateSimplex k vl) := by
            rintro y hy
            obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
            rw [← hjy]
            exact p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN V vl 3 k j hP hs hvl hj1 (by omega)
          have hsubLuge : ((Finset.Ico k 4).image (omegaListN V ul) : Set V3)
              ⊆ voronoiList V (truncateSimplex k ul) := by
            rintro y hy
            obtain ⟨j, hj, hjy⟩ := Finset.mem_image.1 hy
            obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
            rw [← hjy]
            exact p2g_OMEGA_LIST_N_IN_VORONOI_LIST_GEN V ul 3 k j hP hs hul hj1 (by omega)
          have hpXv : ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
              ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
              ∈ voronoiList V (truncateSimplex k vl) := by
            refine convexHull_min hsubLvge
              (p2g_CONVEX_VORONOI_LIST V (truncateSimplex k vl)) ?_
            refine p2g_mem_convexHull_finset.2
              ⟨fun y => ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ * tt y,
              ?_, ?_, ?_⟩
            · intro y hy
              refine mul_nonneg (inv_nonneg.2 hApos) (htt0 y ?_)
              obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hy
              rw [← hix]
              exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Finset.mem_Ico.1 hi).2, rfl⟩
            · have h1 : ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl),
                  (((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ * tt x)
                  = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ *
                    ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x := by
                rw [Finset.mul_sum]
              have h4 : ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x
                  = (1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x := by
                have hh := hvt2
                rw [htt1] at hh
                linarith
              rw [h1, h4, inv_mul_cancel₀ hAne]
            · have h1 : ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl),
                  (((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ * tt x) • x
                  = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                    ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x := by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl (fun x _ => by rw [smul_smul])
              rw [h1]
          have hpXu : ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
              ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
              ∈ voronoiList V (truncateSimplex k ul) := by
            rw [hEqGe]
            refine convexHull_min hsubLuge
              (p2g_CONVEX_VORONOI_LIST V (truncateSimplex k ul)) ?_
            refine p2g_mem_convexHull_finset.2
              ⟨fun y => ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ * ss y,
              ?_, ?_, ?_⟩
            · intro y hy
              refine mul_nonneg (inv_nonneg.2 hApos) (hss0 y ?_)
              obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 hy
              rw [← hix]
              exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Finset.mem_Ico.1 hi).2, rfl⟩
            · have h1 : ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul),
                  (((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ * ss x)
                  = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ *
                    ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul), ss x := by
                rw [Finset.mul_sum]
              have hYsumS : ∑ x ∈ (Finset.range k).image (omegaListN V ul), ss x
                  = ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x := by
                rw [hYeq]
                exact Finset.sum_congr rfl (fun x hx => hptYv x hx)
              have h4 : ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul), ss x
                  = (1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x := by
                have hh := hust2
                rw [hss1] at hh
                linarith
              rw [h1, h4, inv_mul_cancel₀ hAne]
            · have h1 : ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul),
                  (((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ * ss x) • x
                  = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                    ∑ x ∈ (Finset.Ico k 4).image (omegaListN V ul), ss x • x := by
                rw [Finset.smul_sum]
                exact Finset.sum_congr rfl (fun x _ => by rw [smul_smul])
              rw [h1]
          have hpXX : ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
              ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
              ∈ voronoiList V (truncateSimplex k ul) ∩
                voronoiList V (truncateSimplex k vl) := ⟨hpXu, hpXv⟩
          -- p ∉ Y(OMEGA_LIST_N_EQ_GEN + hinjv)
          have hpXnotY : ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
              ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
              ∉ (Finset.range k).image (omegaListN V ul) := by
            intro hcon
            obtain ⟨i, hi_k, hix⟩ := Finset.mem_image.1 hcon
            have hik : i < k := Finset.mem_range.1 hi_k
            have hik3 : i < 4 := by omega
            have hmem0 : omegaListN V ul i ∈ voronoiList V (truncateSimplex k vl) := by
              rw [hix]; exact hpXv
            rw [(hpre i hik).1] at hmem0
            exact hinjv (i + 1) (by omega) i hik3 (by omega)
              (p2g_OMEGA_LIST_N_EQ_GEN V vl 3 i k hP hs hvl hik hk3 hmem0)
          -- `w ∈ hull (Y ∪ {p})` with weights `if y = p then 1 - A else tt y`.
          have hsubXX : Set.Subset
              (Set.union ((Finset.range k).image (omegaListN V ul) : Set V3)
                {((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                  ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x})
              (Set.union ((Finset.range k).image (omegaListN V ul) : Set V3)
                (voronoiList V (truncateSimplex k ul) ∩
                  voronoiList V (truncateSimplex k vl))) := by
            intro z hz
            rcases (Set.mem_union _ _ _).mp hz with hz | hz
            · exact Set.mem_union_left _ hz
            · rw [Set.mem_singleton_iff] at hz
              subst hz
              exact Set.mem_union_right _ hpXX
          refine convexHull_mono hsubXX ?_
          -- Rewrite `↑(Y ∪ {p})` explicitly via `Finset.coe_union`.
          have hcoeU : Set.union
              (((Finset.range k).image (omegaListN V ul) : Finset V3) : Set V3)
              {((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x}
              = ((((Finset.range k).image (omegaListN V ul) ∪
              {((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x} : Finset V3)) : Set V3) :=
            -- Bridge `Set.union` and `Finset.coe_union` explicitly.
            (congrArg (Set.union (((Finset.range k).image (omegaListN V ul) : Finset V3) : Set V3))
              (Finset.coe_singleton _).symm).trans (Finset.coe_union _ _).symm
          rw [hcoeU]
          refine (p2g_mem_convexHull_finset
            (s := ((Finset.range k).image (omegaListN V ul) ∪
              {((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x} : Finset V3))
            (x := w)).2 ⟨fun y =>
            if y = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
              ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
            then (1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x else tt y,
            ?_, ?_, ?_⟩
          · -- Split membership via `Finset.mem_union` and beta-reduce the weight function.
            intro y hy
            dsimp only
            rcases Finset.mem_union.1 hy with hy | hy
            · by_cases hy2 : y = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl),
                  tt x)⁻¹ • ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
              · rw [if_pos hy2]
                exact hApos
              · rw [if_neg hy2]
                have hy4 : y ∈ (Finset.range 4).image (omegaListN V ul) := by
                  obtain ⟨i, hi_k, hix⟩ := Finset.mem_image.1 hy
                  have hik : i < k := Finset.mem_range.1 hi_k
                  rw [← hix]
                  exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
                have h1 := hss0 y hy4
                rw [hptYu y hy] at h1
                exact h1
            · rw [Finset.mem_singleton] at hy
              rw [if_pos hy]
              exact hApos
          · -- Weights sum to `1`.
            have hdisj : Disjoint ((Finset.range k).image (omegaListN V ul))
                {((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                  ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x} :=
              (Finset.disjoint_singleton_left.2 hpXnotY).symm
            have hpt : ∀ x ∈ (Finset.range k).image (omegaListN V ul),
                (if x = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                    ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
                  then (1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x
                  else tt x) = tt x := by
              rintro x hx
              have hx0 : x ≠ ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                  ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x := by
                intro hcon2
                rw [hcon2] at hx
                exact hpXnotY hx
              rw [if_neg hx0]
            -- Reduce singleton sum before simplifying `if p = p`.
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
            rw [if_pos rfl, Finset.sum_congr rfl (fun x hx => hpt x hx), hYeq]
            linarith
          · -- Weighted sum equals `w`.
            have hdisj : Disjoint ((Finset.range k).image (omegaListN V ul))
                {((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                  ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x} :=
              (Finset.disjoint_singleton_left.2 hpXnotY).symm
            have hpt : ∀ x ∈ (Finset.range k).image (omegaListN V ul),
                (if x = ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                    ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x
                  then (1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x
                  else tt x) • x = tt x • x := by
              rintro x hx
              have hx0 : x ≠ ((1:ℝ) - ∑ x ∈ (Finset.range k).image (omegaListN V vl), tt x)⁻¹ •
                  ∑ x ∈ (Finset.Ico k 4).image (omegaListN V vl), tt x • x := by
                intro hcon2
                rw [hcon2] at hx
                exact hpXnotY hx
              rw [if_neg hx0]
            -- Reduce singleton sum and beta-reduce.
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
            dsimp only
            rw [if_pos rfl, Finset.sum_congr rfl (fun x hx => hpt x hx), hYeq,
              smul_smul, mul_inv_cancel₀ hAne, one_smul, ← hvw2]
            exact httw
      -- §3 Dimension finish: `affDim (rogers ul ∩ rogers vl) ≤ 2` implies `Coplanar`.
      rcases Set.eq_empty_or_nonempty (rogers V ul ∩ rogers V vl) with hInt0 | hIntne
      · refine p2g_AFF_DIM_LE_2_IMP_COPLANAR _ ?_
        rw [hInt0, affDim_empty]
        norm_num
      · have hdimX : affDim (voronoiList V (truncateSimplex k ul) ∩
            voronoiList V (truncateSimplex k vl)) ≤ 2 - (k : ℤ) := by
          rcases Nat.lt_or_ge k 1 with k0 | kpos
          · -- `k = 0`: `X` lies in a bisector hyperplane, so `affDim ≤ 2`.
            have hk0 : k = 0 := by omega
            have hu0 : truncateSimplex 0 ul = [hdV ul] :=
              p2g_TRUNCATE_0_EQ_HEAD ul (by omega)
            have hv0 : truncateSimplex 0 vl = [hdV vl] :=
              p2g_TRUNCATE_0_EQ_HEAD vl (by omega)
            have hduv : hdV ul ≠ hdV vl := by
              intro hcon
              apply hvk
              rw [hk0, hu0, hv0, hcon]
            have huV : hdV ul ∈ V :=
              p2g_BARV_SUBSET V 3 ul hul (p2g_HD_IN_SET_OF_LIST ul (by omega))
            have hvV : hdV vl ∈ V :=
              p2g_BARV_SUBSET V 3 vl hvl (p2g_HD_IN_SET_OF_LIST vl (by omega))
            have ha0 : ((2:ℝ) • (hdV ul - hdV vl)) ≠ 0 :=
              smul_ne_zero two_ne_zero (sub_ne_zero.2 hduv)
            have hkey0 : affDim (voronoiList V (truncateSimplex 0 ul) ∩
                voronoiList V (truncateSimplex 0 vl)) ≤ 2 := by
              rw [hu0, hv0, p2g_VORONOI_LIST_SING, p2g_VORONOI_LIST_SING]
              by_cases hX0 : (voronoiClosed V (hdV ul) ∩ voronoiClosed V (hdV vl)) = ∅
              · rw [hX0, affDim_empty]
                norm_num
              · have hsne : (voronoiClosed V (hdV ul) ∩ voronoiClosed V (hdV vl)).Nonempty :=
                  nonempty_iff_ne_empty.2 hX0
                refine le_trans (affDim_mono
                  (p2g_INTER_VORONOI_SUBSET_BISECTOR V (hdV ul) (hdV vl) huV hvV) hsne) ?_
                rw [affDim_hyperplane ha0]
            have hkey1 : affDim (voronoiList V (truncateSimplex k ul) ∩
                voronoiList V (truncateSimplex k vl)) ≤ 2 - (k:ℤ) := by
              have hk1 : voronoiList V (truncateSimplex k ul) ∩
                  voronoiList V (truncateSimplex k vl)
                = voronoiList V (truncateSimplex 0 ul) ∩
                  voronoiList V (truncateSimplex 0 vl) := by
                rw [hk0]
              simp only [hk1]
              exact le_trans hkey0 (by omega)
            exact le_trans hkey1 (by omega)
          · -- `0 < k`: the two `trunc-k` cells are distinct faces of the `trunc (k-1)` cell.
            have hbarP : barV V (k - 1) (truncateSimplex (k - 1) ul) :=
              p2g_TRUNCATE_SIMPLEX_BARV V (k - 1) 3 ul hul (by omega)
            have hFuFace : FacetOf (voronoiList V (truncateSimplex k ul))
                (voronoiList V (truncateSimplex (k - 1) ul)) := by
              rw [p2g_IDBEZAL V (truncateSimplex (k - 1) ul) (k - 1)
                (voronoiList V (truncateSimplex k ul)) hs hP
                (p2g_TRUNCATE_SIMPLEX_BARV V (k - 1) 3 ul hul (by omega)) (by omega)]
              refine ⟨truncateSimplex k ul, rfl, ?_,
                p2g_TRUNCATE_TRUNCATE_SIMPLEX ul (k - 1) k (by omega)
                  (by have := hul.1; omega)⟩
              have hk1 : k - 1 + 1 = k := by omega
              rw [hk1]
              exact p2g_TRUNCATE_SIMPLEX_BARV V k 3 ul hul (by omega)
            have hFvFace : FacetOf (voronoiList V (truncateSimplex k vl))
                (voronoiList V (truncateSimplex (k - 1) ul)) := by
              have h1 := p2g_IDBEZAL V (truncateSimplex (k - 1) vl) (k - 1)
                (voronoiList V (truncateSimplex k vl)) hs hP
                (p2g_TRUNCATE_SIMPLEX_BARV V (k - 1) 3 vl hvl (by omega)) (by omega)
              have hbarv : barV V (k - 1 + 1) (truncateSimplex k vl) := by
                have hk1 : k - 1 + 1 = k := by omega
                rw [hk1]
                exact p2g_TRUNCATE_SIMPLEX_BARV V k 3 vl hvl (by omega)
              have h2 := h1.2 ⟨truncateSimplex k vl, rfl, hbarv,
                p2g_TRUNCATE_TRUNCATE_SIMPLEX vl (k - 1) k (by omega)
                  (by have := hvl.1; omega)⟩
              rw [(hpre (k - 1) (by omega)).2]
              exact h2
            have hXface : FaceOf (voronoiList V (truncateSimplex k ul) ∩
                voronoiList V (truncateSimplex k vl))
                (voronoiList V (truncateSimplex k ul)) :=
              (faceOf_face hFuFace.1).2 ⟨faceOf_inter hFuFace.1 hFvFace.1,
                Set.inter_subset_left⟩
            have hXne : (voronoiList V (truncateSimplex k ul) ∩
                voronoiList V (truncateSimplex k vl))
                ≠ voronoiList V (truncateSimplex k ul) := by
              intro hcon
              have hsubFF : voronoiList V (truncateSimplex k ul) ⊆
                  voronoiList V (truncateSimplex k vl) := by
                rw [← hcon]
                exact Set.inter_subset_right
              have hFF : FaceOf (voronoiList V (truncateSimplex k ul))
                  (voronoiList V (truncateSimplex k vl)) :=
                faceOf_subset hFuFace.1 hsubFF hFvFace.1.1
              have h1 := FACE_OF_AFF_DIM_LT
                (FaceOf.imp_convex hFvFace.1) hFF hvk
              obtain ⟨-, -, hFudim⟩ := hFuFace
              obtain ⟨-, -, hFvdim⟩ := hFvFace
              linarith
            have hPdim : affDim (voronoiList V (truncateSimplex (k - 1) ul))
                = 3 - ((k - 1 : ℕ) : ℤ) :=
              p2g_AFF_DIM_VORONOI_LIST V (truncateSimplex (k - 1) ul) (k - 1) hbarP
            have h2 := FACE_OF_AFF_DIM_LT
              (FaceOf.imp_convex hFuFace.1) hXface hXne
            obtain ⟨-, -, hFudim⟩ := hFuFace
            rw [hPdim] at hFudim
            omega
        -- Final bound: empty intersection already handled; otherwise `affDim ≤ k + (2 - k) = 2`.
        have hYfin : (((Finset.range k).image (omegaListN V ul) : Finset V3) : Set V3).Finite :=
          Finset.finite_toSet _
        have hYcard' : ((Nat.card
              (((Finset.range k).image (omegaListN V ul) : Finset V3) : Set V3)) : ℤ)
            ≤ (k : ℤ) := by
          have h1 : Nat.card
              (((Finset.range k).image (omegaListN V ul) : Finset V3) : Set V3)
              = ((Finset.range k).image (omegaListN V ul)).card :=
            Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
          omega
        have h1 : affDim (rogers V ul ∩ rogers V vl)
            ≤ affDim (convexHull ℝ ((↑((Finset.range k).image (omegaListN V ul)) : Set V3) ∪
              (voronoiList V (truncateSimplex k ul) ∩
                voronoiList V (truncateSimplex k vl)))) := by
          refine affDim_mono ?_ hIntne
          exact fun w hw => hcover w hw.1 hw.2
        rw [p2g_affDim_convexHull] at h1
        have h2 := p2g_AFF_DIM_FINITE_UNION_LE
          (((Finset.range k).image (omegaListN V ul) : Finset V3) : Set V3)
          (voronoiList V (truncateSimplex k ul) ∩ voronoiList V (truncateSimplex k vl)) hYfin
        have h3 : affDim (rogers V ul ∩ rogers V vl) ≤ 2 := by
          linarith
        exact p2g_AFF_DIM_LE_2_IMP_COPLANAR _ h3
    · -- Low-dimensional branch for `rogers V vl`.
      exact Kepler.Geom.Coplanar.subset Set.inter_subset_right
        (p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by have := hle3 (rogers V vl); omega))
  · -- Low-dimensional branch for `rogers V ul`.
    exact Kepler.Geom.Coplanar.subset Set.inter_subset_left
      (p2g_AFF_DIM_LE_2_IMP_COPLANAR _ (by have := hle3 (rogers V ul); omega))

/-- HOL `CIRCUMCENTER_LEMMA` (`Rogers.hl:3816`): a nonempty affinely independent
set has a unique equidistant point in its affine span, selected by `circumcenter`/`radV`. -/
private theorem circumcenterRadVUnique_p2 (S : Set V3) (hne : S.Nonempty)
    (hind : ¬affineDependent S) :
    ∃ q : V3, circumcenter S = q ∧ q ∈ (affineSpan ℝ S : Set V3) ∧
      (∀ z ∈ S, radV S = dist q z) ∧
      (∀ q' : V3, q' ∈ (affineSpan ℝ S : Set V3) →
        (∃ c : ℝ, ∀ z ∈ S, dist q' z = c) → q' = q) := by
  haveI : Nonempty ↥S := hne.to_subtype
  have hai : AffineIndependent ℝ (fun x : S => (x : V3)) := by
    rw [affineDependent, not_not] at hind
    exact hind
  haveI : Finite ↥S :=
    haveI : FiniteDimensional ℝ V3 := inferInstance
    finite_of_fin_dim_affineIndependent ℝ hai
  have hrange : Set.range (fun x : S => (x : V3)) = S := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  obtain ⟨cs, ⟨hcmem, hcontains⟩, hcsuniq⟩ := hai.existsUnique_dist_eq
  rw [hrange] at hcmem hcontains
  have hdist : ∀ z ∈ S, dist z cs.center = cs.radius := fun z hz => hcontains hz
  have hdist' : ∀ z ∈ S, cs.radius = dist cs.center z := fun z hz => by
    rw [dist_comm]
    exact (hdist z hz).symm
  have hccp : circumcenter S = cs.center := by
    have hcpred : (circumcenter S) ∈ (affineSpan ℝ S : Set V3) ∧
        ∃ c : ℝ, ∀ z ∈ S, c = dist (circumcenter S) z :=
      Classical.epsilon_spec
        (p := fun v : V3 => v ∈ (affineSpan ℝ S : Set V3) ∧ ∃ c : ℝ, ∀ z ∈ S, c = dist v z)
        ⟨cs.center, hcmem, cs.radius, hdist'⟩
    obtain ⟨hcpred1, c₀, hc₀⟩ := hcpred
    have heq : EuclideanGeometry.Sphere.mk (circumcenter S) c₀ = cs := by
      refine hcsuniq _ ⟨?_, ?_⟩
      · rw [hrange]
        exact hcpred1
      · intro x hx
        obtain ⟨z, rfl⟩ := hx
        show dist (z : V3) (circumcenter S) = c₀
        rw [hc₀ z z.2, dist_comm]
    exact congrArg EuclideanGeometry.Sphere.center heq
  have hrad : radV S = cs.radius := by
    obtain ⟨z0, hz0⟩ := hne
    have hspec : ∀ z ∈ S, radV S = dist (circumcenter S) z :=
      Classical.epsilon_spec
        (p := fun c : ℝ => ∀ z ∈ S, c = dist (circumcenter S) z)
        ⟨cs.radius, fun z hz => by rw [hccp]; exact hdist' z hz⟩
    have h1 := hspec z0 hz0
    rw [hccp, dist_comm] at h1
    exact h1.trans (hdist z0 hz0)
  refine ⟨cs.center, hccp, hcmem, fun z hz => hrad.trans (hdist' z hz), ?_⟩
  rintro q' hqm' ⟨c', hc'⟩
  have heq : EuclideanGeometry.Sphere.mk q' c' = cs := by
    refine hcsuniq _ ⟨?_, ?_⟩
    · rw [hrange]
      exact hqm'
    · intro x hx
      obtain ⟨z, rfl⟩ := hx
      rw [Metric.mem_sphere]
      exact (dist_comm (z : V3) q').trans (hc' z z.2)
  exact congrArg EuclideanGeometry.Sphere.center heq

/-- HOL `OAPVION1_concl` (pack_concl.hl:35-36): the circumcenter lies on the
affine hull. -/
theorem OAPVION1_concl : ∀ S : Set V3, S ≠ ∅ → ¬affineDependent S →
    circumcenter S ∈ (affineSpan ℝ S : Set V3) := by
  intro S h1 h2
  obtain ⟨q, hccp, hqm, -, -⟩ :=
    circumcenterRadVUnique_p2 S (Set.nonempty_iff_ne_empty.mpr h1) h2
  rw [hccp]
  exact hqm

/-- HOL `OAPVION2_concl` (pack_concl.hl:38-39): all points are at
circumradius distance from the circumcenter. -/
theorem OAPVION2_concl : ∀ S : Set V3, ¬affineDependent S →
    ∀ w ∈ S, radV S = dist (circumcenter S) w := by
  intro S h2 w hw
  obtain ⟨q, hccp, -, hd, -⟩ := circumcenterRadVUnique_p2 S ⟨w, hw⟩ h2
  rw [hccp]
  exact hd w hw

/-- HOL `OAPVION3_concl` (pack_concl.hl:41-42): characterization of the
circumcenter by equidistance on the affine hull. -/
theorem OAPVION3_concl : ∀ S : Set V3, ¬affineDependent S →
    ∀ p : V3, p ∈ (affineSpan ℝ S : Set V3) → (∃ c : ℝ, ∀ w ∈ S, dist p w = c) →
      p = circumcenter S := by
  intro S h2 p hspan hc
  obtain ⟨c, hc⟩ := hc
  by_cases hse : S = ∅
  · subst hse
    have hb : (affineSpan ℝ (∅ : Set V3)) = ⊥ :=
      (affineSpan_eq_bot (k := ℝ)).2 rfl
    rw [hb] at hspan
    exact absurd hspan (AffineSubspace.notMem_bot ℝ V3 p)
  · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hse
    obtain ⟨q, hccp, -, -, hu⟩ := circumcenterRadVUnique_p2 S ⟨w, hw⟩ h2
    exact (hu p hspan ⟨c, hc⟩).trans hccp.symm


end Kepler.Text
