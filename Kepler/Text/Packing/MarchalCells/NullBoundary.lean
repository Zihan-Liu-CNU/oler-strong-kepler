module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.Rogers.PermutationInvariance
public import Kepler.Text.Packing.MarchalCells.TruncationBridge
public import Kepler.Text.Packing.MarchalCells.ClosestPointCapstones
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.BooleanAlgebra.Set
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
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Text.Packing.MarchalCells.CellCovering
public import Kepler.Text.Packing.MarchalCells.NullBoundaryKit

@[expose] public section

/-!
# Marchal Cells: Null-Boundary Overlap `SLTSTLO2` and Cell Rigidity `DDZUPHJ` (`SLTSTLO.hl`, Part 3 & `DDZUPHJ.hl`)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 3) and `packing/DDZUPHJ.hl`:
* Proof that `mcell 1 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell1_mcell3_subset_Z`) and
  cell uniqueness off the null set `sltZ` (`p13_cell_unique_off_Z`).
* `SLTSTLO2`: pairwise overlaps of distinct Marchal cells on `ul` lie in a
  single null set `Z`.
* `DDZUPHJ`: cell rigidity for `mcell k V ul` and `mcell k V vl`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

/-- (1,3): `mcell1 ∩ mcell3` off `Z` lands in `B3 ∪ B7` (HOL
SLTSTLO.hl:2437-3309).  The affine-coordinate hull-intersection lemma
`p13t_hull_ky5` rewrites `p` as a point of `hull{u0,u1,s2,s}`, and
`CONVEX_HULL_4_IMP_2_2` exhibits `p ∈ [m,n]` with `m ∈ [u0,u1]` and
`n ∈ [s2,s]`.  If `m ∈ [s1,u1]`, coefficient comparison in the omega basis
`{u0,s1,s2,s3}` puts `p` on `aff{s1,s2,s3} = B7`; if `m ∈ [u0,s1]`, the
point `q` on `[n,s1]` with `p ∈ [u0,q]` lies in the Voronoi cell of
`{u0,u1}` and inside the `√2`-ball, so its cone inequality is sharp and
cone homogeneity (the `q = u0 + t(q-u0)` scaling) puts `p` on the equality
cone `rconeEq = B3`. -/
private theorem p13t_mcell1_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hm1 : p ∈ mcell 1 V ul) (hm3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 1 V [u0, u1, u2, u3]).2.1] at hm1
  rw [(MCELL_EXPLICIT 3 V [u0, u1, u2, u3]).2.2.2.1] at hm3
  -- the two regime conditions
  have hH : Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra hc
    rw [mcell1, if_neg hc] at hm1
    exact absurd hm1 (Set.notMem_empty p)
  rw [mcell1, if_pos hH] at hm1
  have hcond3 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra h
    rw [mcell3, if_neg h] at hm3
    exact absurd hm3 (Set.notMem_empty p)
  rw [mcell3, if_pos hcond3] at hm3
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hbar2 : barV V 2 [u0, u1, u2] := by
    rw [← hTR2]
    exact TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := by
    rw [← hTR2]; exact hcond3.1
  set s1 : V3 := omegaListN V [u0, u1, u2, u3] 1 with hs1def
  set s2 : V3 := omegaListN V [u0, u1, u2, u3] 2 with hs2def
  set s3 : V3 := omegaListN V [u0, u1, u2, u3] 3 with hs3def
  set s : V3 := mxi V [u0, u1, u2, u3] with hsdef
  obtain ⟨s', hseg0, hdist0, hsm⟩ :=
    MXI_EXPLICIT_OLD V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hcond3.1 hH
  have hseq : s' = s := by rw [hsm, hsdef]
  have hseg : s ∈ segment ℝ s2 s3 := by
    rw [← hseq, hs2def, hs3def]
    exact hseg0
  have hdist : dist u0 s = Real.sqrt 2 := by
    rw [← hseq]; simpa using hdist0
  -- p ∈ hull{u0,u1,u2,s}
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    have h0h : p ∈ convexHull ℝ (setOfList [u0, u1, u2] ∪
        ({mxi V [u0, u1, u2, u3]} : Set V3)) := by
      simpa [hTR2] using hm3
    have hset : setOfList [u0, u1, u2] ∪ ({mxi V [u0, u1, u2, u3]} : Set V3)
        = ({u0, u1, u2, s} : Set V3) := by
      ext x; simp [setOfList, ← hsdef]
      try tauto
    rwa [hset] at h0h
  -- p ∈ rogers = hull{u0,s1,s2,s3}
  have hrog4 : p ∈ convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    have h := hm1.1.1
    rw [ROGERS_EXPLICIT V [u0, u1, u2, u3] hs hp hb] at h
    have hset : ({hdV [u0, u1, u2, u3], omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3}
        : Set V3) = ({u0, s1, s2, s3} : Set V3) := by
      ext x; simp [show hdV [u0, u1, u2, u3] = u0 from rfl, ← hs1def, ← hs2def,
        ← hs3def]
    rwa [hset] at h
  -- the negated strict cone of mcell1
  have hnotgt : ¬ p ∈ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
    have hh := hm1.2
    rwa [show hdV [u0, u1, u2, u3] = u0 from rfl,
      show hdV [u0, u1, u2, u3].tail = u1 from rfl,
      (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2] at hh
  -- s1 = midpoint, s2 = circumcenter of the triangle, s3 = circumcenter of ul
  have hdec : hl [u0, u1] ≤ hl [u0, u1, u2] := by
    simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u0).1] using
      (HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega))
  have hhh : hl [u0, u1] < Real.sqrt 2 := lt_of_le_of_lt hdec h2lt
  have hbar1 : barV V 1 [u0, u1] := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1]
    exact TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
  have hs1mid : s1 = midpoint ℝ u0 u1 := by
    rw [hs1def, OMEGA_LIST_TRUNCATE_1 V u0 u1 u2 u3,
      XNHPWAB1 V [u0, u1] 1 hp hbar1 hhh]
    have hset : setOfList [u0, u1] = ({u0, u1} : Set V3) := by
      ext x; simp [setOfList]; try tauto
    rw [hset, CIRCUMCENTER_2]
  have hs1' : s1 = (1/2:ℝ) • (u0 + u1) := by
    rw [hs1mid, midpoint_eq_smul_add,
      show (⅟(2:ℝ)) = (1/2:ℝ) from by norm_num]
  have hs2cc : s2 = circumcenter (setOfList [u0, u1, u2]) := by
    rw [hs2def]
    exact p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2dist : dist u0 s2 = hl [u0, u1, u2] := by
    rw [hs2def]
    exact p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2hull : s2 ∈ convexHull ℝ ({u0, u1, u2} : Set V3) := by
    rw [hs2def, OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
    have h := XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 h2lt
    have hset : setOfList [u0, u1, u2] = ({u0, u1, u2} : Set V3) := by
      ext x; simp [setOfList]; try tauto
    rwa [hset] at h
  -- distinctness / dimension
  obtain ⟨hu01, hu02, hu12⟩ := p13t_barV2_ne V u0 u1 u2 hbar2
  have hdim3 : affDim ({u0, u1, u2} : Set V3) = 2 := by
    have hset : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList]; try tauto
    rw [hset]
    exact MHFTTZN1 V [u0, u1, u2] 2 hp hbar2
  have hs2notab : s2 ∉ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
    rw [hs2cc]
    exact p13t_circ2_notMem_aff_pair V u0 u1 u2 hp hbar2 h2lt hu01
  -- voronoi memberships
  have hs2vor : s2 ∈ voronoiList V [u0, u1, u2] := by
    rw [hs2def]
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hb (by norm_num)
    rwa [hTR2] at h
  have hs3vor : s3 ∈ voronoiList V [u0, u1, u2] := by
    rw [hs3def]
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1] at h
    refine p13t_voronoiList_mono ?_ h
    intro x hx
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hx ⊢
    tauto
  have hsvor : s ∈ voronoiList V [u0, u1, u2] := by
    have hseg' := hseg
    rw [mem_segment_iff_div] at hseg'
    obtain ⟨α, β, hα, hβ, hαβ, hdiv⟩ := hseg'
    rw [← hdiv]
    exact CONVEX_VORONOI_LIST V [u0, u1, u2] hs2vor hs3vor (by positivity)
      (by positivity) (by rw [← add_div]; field_simp)
  have hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    refine p13t_notMem_aff_of_vor V u0 u1 u2 s hp hbar2 hsvor ?_
    rw [hdist]; exact h2lt
  have hu0s : u0 ≠ s := fun h => hsnot (by
    rw [← h]
    exact subset_affineSpan ℝ _ (by simp))
  have hu1s : u1 ≠ s := fun h => hsnot (by
    rw [← h]
    exact subset_affineSpan ℝ _ (by simp))
  have hs2ne : s ≠ u2 := fun h => hsnot (by
    rw [h]
    exact subset_affineSpan ℝ _ (by simp))
  have hs3cc : s3 = circumcenter (setOfList [u0, u1, u2, u3]) := by
    rw [hs3def]
    obtain ⟨a, hsing, hacc, _⟩ :=
      VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
    have htr3 : truncateSimplex 3 [u0, u1, u2, u3] = [u0, u1, u2, u3] :=
      TRUNCATE_SIMPLEX_REFL 3 _ hb.1
    have h1 : omegaListN V [u0, u1, u2, u3] 3
        = closestPoint (voronoiList V [u0, u1, u2, u3])
          (omegaListN V [u0, u1, u2, u3] 2) := by
      show closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
        (omegaListN V [u0, u1, u2, u3] 2) = _
      rw [htr3]
    rw [h1, hsing, CLOSEST_POINT_SING, hacc]
  have hd03 : dist u0 s3 = hl [u0, u1, u2, u3] := by
    rw [hs3cc]
    have h := HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb
    rw [show hdV [u0, u1, u2, u3] = u0 from rfl] at h
    calc dist u0 (circumcenter (setOfList [u0, u1, u2, u3]))
        = dist (circumcenter (setOfList [u0, u1, u2, u3])) u0 := dist_comm ..
      _ = hl [u0, u1, u2, u3] := h.symm
  have hs3not : s3 ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    refine p13t_notMem_aff_of_vor V u0 u1 u2 s3 hp hbar2 hs3vor ?_
    rw [hd03]; linarith [hcond3.2, h2lt]
  have hu0s3 : u0 ≠ s3 := fun h => hs3not (by
    rw [← h]
    exact subset_affineSpan ℝ _ (by simp))
  have hu1s3 : u1 ≠ s3 := fun h => hs3not (by
    rw [← h]
    exact subset_affineSpan ℝ _ (by simp))
  have hs3ne2 : s3 ≠ u2 := fun h => hs3not (by
    rw [h]
    exact subset_affineSpan ℝ _ (by simp))
  -- affine independence data
  have hli_ky : LinearIndependent ℝ ![u0 - s, u1 - s, u2 - s] := by
    have hbase : LinearIndependent ℝ ![u0 - u2, u1 - u2, s - u2] :=
      p13t_li_triple u0 u1 u2 s hdim3 hsnot hu02 hu12 hs2ne hu01 hu0s hu1s
    exact p13t_li_base_swap hbase
  have hli4 : LinearIndependent ℝ ![u0 - u2, u1 - u2, s3 - u2] :=
    p13t_li_triple u0 u1 u2 s3 hdim3 hs3not hu02 hu12 hs3ne2 hu01 hu0s3 hu1s3
  have hss2 : s ≠ s2 := by
    intro h
    have hh : dist u0 s2 = Real.sqrt 2 := by rw [← h]; exact hdist
    rw [hs2dist] at hh
    linarith
  -- rogers in the `u1`-basis (s1 is the midpoint of u0 u1)
  have hrog4u : p ∈ convexHull ℝ ({u0, u1, s2, s3} : Set V3) := by
    have hr := hrog4
    rw [CONVEX_HULL_4] at hr
    obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hbsum, hbeq⟩ := hr
    rw [CONVEX_HULL_4]
    refine ⟨b0 + b1 * (1/2), b1 * (1/2), b2, b3, ?_, ?_, hb2, hb3, ?_, ?_⟩
    · linarith only [hb0, hb1]
    · positivity
    · linarith
    · rw [hbeq, hs1']
      module
  -- hull-intersection lemma
  have hky := p13t_hull_ky5 u0 u1 u2 s s2 s3 p hli_ky hss2 hs2hull hs2notab
    hseg h3h hrog4u
  obtain ⟨m, n, hpmn, hmab, hncd⟩ := CONVEX_HULL_4_IMP_2_2 u0 u1 s2 s p hky
  -- segment weights
  rw [mem_segment_iff_div] at hpmn
  obtain ⟨pα, pβ, hpα, hpβ, hpαβ, hpdiv⟩ := hpmn
  set θ : ℝ := pβ / (pα + pβ) with hθdef
  have hθ0 : 0 ≤ θ := by rw [hθdef]; positivity
  have hθ1 : θ ≤ 1 := by rw [hθdef, div_le_one hpαβ]; linarith
  have hpw : p = (1 - θ) • m + θ • n := by
    have h1 : (1 - θ) = pα / (pα + pβ) := by rw [hθdef]; field_simp; ring
    rw [h1, hθdef]
    exact hpdiv.symm
  rw [mem_segment_iff_div] at hmab
  obtain ⟨mα, mβ, hmα, hmβ, hmαβ, hmdiv⟩ := hmab
  set τm : ℝ := mβ / (mα + mβ) with hτmdef
  have hτm0 : 0 ≤ τm := by rw [hτmdef]; positivity
  have hτm1 : τm ≤ 1 := by rw [hτmdef, div_le_one hmαβ]; linarith
  have hmw : m = (1 - τm) • u0 + τm • u1 := by
    have h1 : (1 - τm) = mα / (mα + mβ) := by rw [hτmdef]; field_simp; ring
    rw [h1, hτmdef]
    exact hmdiv.symm
  have hncdseg : n ∈ segment ℝ s2 s := hncd
  rw [mem_segment_iff_div] at hncd
  obtain ⟨nα, nβ, hnα, hnβ, hnαβ, hndiv⟩ := hncd
  set ν : ℝ := nβ / (nα + nβ) with hνdef
  have hν0 : 0 ≤ ν := by rw [hνdef]; positivity
  have hν1 : ν ≤ 1 := by rw [hνdef, div_le_one hnαβ]; linarith
  have hnw : n = (1 - ν) • s2 + ν • s := by
    have h1 : (1 - ν) = nα / (nα + nβ) := by rw [hνdef]; field_simp; ring
    rw [h1, hνdef]
    exact hndiv.symm
  rw [mem_segment_iff_div] at hseg
  obtain ⟨sα, sβ, hsα, hsβ, hsαβ, hsdiv⟩ := hseg
  set B : ℝ := sβ / (sα + sβ) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hB1 : B ≤ 1 := by rw [hBdef, div_le_one hsαβ]; linarith
  have hsw : s = (1 - B) • s2 + B • s3 := by
    have h1 : (1 - B) = sα / (sα + sβ) := by rw [hBdef]; field_simp; ring
    rw [h1, hBdef]
    exact hsdiv.symm
  have hnw23 : n = (1 - ν * B) • s2 + (ν * B) • s3 := by
    rw [hnw, hsw]; module
  by_cases hτhalf : (1/2 : ℝ) ≤ τm
  · -- ================= Branch A: m ∈ [s1,u1] => B7 =================
    set lam : ℝ := 2 * τm - 1 with hlamdef
    have hlam0 : 0 ≤ lam := by rw [hlamdef]; linarith
    have hlam1 : lam ≤ 1 := by rw [hlamdef]; linarith
    have hu1s1 : u1 = (2:ℝ) • s1 - u0 := by
      have h : (2:ℝ) • s1 - u0 = u1 := by rw [hs1']; module
      exact h.symm
    have hmw' : m = (1 + lam) • s1 - lam • u0 := by
      rw [hmw, hu1s1, hlamdef]
      module
    have hpsegA : p = (-(1 - θ) * lam) • u0 + ((1 - θ) * (1 + lam)) • s1
        + (θ * (1 - ν * B)) • s2 + (θ * (ν * B)) • s3 := by
      rw [hpw, hmw', hnw23]
      module
    have hsumA : (-(1 - θ) * lam) + ((1 - θ) * (1 + lam))
        + (θ * (1 - ν * B)) + (θ * (ν * B)) = 1 := by
      have h1 : (-(1 - θ) * lam) + ((1 - θ) * (1 + lam))
          + (θ * (1 - ν * B)) + (θ * (ν * B))
          = (1 - θ) * (1 - lam + lam) + θ * (1 - ν * B + ν * B) := by ring
      rw [h1]; ring
    rw [CONVEX_HULL_4] at hrog4
    obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hasum, haeq⟩ := hrog4
    -- s2 coordinates in the u2-duplicated hull
    have hs2hull4 : s2 ∈ convexHull ℝ ({u0, u1, u2, u2} : Set V3) := by
      rw [show ({u0, u1, u2, u2} : Set V3) = {u0, u1, u2} from by ext z; simp]
      exact hs2hull
    rw [CONVEX_HULL_4] at hs2hull4
    obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hksum, hkeq⟩ := hs2hull4
    have hs2repr : s2 = k0 • u0 + k1 • u1 + (k2 + k3) • u2 := by
      rw [hkeq]; module
    have hk23ne : k2 + k3 ≠ 0 := by
      intro hz
      apply hs2notab
      have hs2eq' : s2 = k0 • u0 + k1 • u1 := by
        rw [hs2repr, hz, zero_smul, add_zero]
      have hsum01 : k0 + k1 = 1 := by linarith
      have hmem : s2 ∈ convexHull ℝ ({u0, u1} : Set V3) := by
        rw [convexHull_pair]
        exact ⟨k0, k1, hk0, hk1, hsum01, hs2eq'.symm⟩
      exact convexHull_subset_affineSpan _ hmem
    have huniq := p13t_omega_coords_unique (u0 := u0) (u1 := u1) (u2 := u2)
      (s1 := s1) (s2 := s2) (s3 := s3) (p := p)
      (m0 := k0) (m1 := k1) (m2 := k2 + k3)
      (k0 := -(1 - θ) * lam) (k1 := (1 - θ) * (1 + lam))
      (k2 := θ * (1 - ν * B)) (k3 := θ * (ν * B))
      (l0 := a0) (l1 := a1) (l2 := a2) (l3 := a3)
      hli4 hs1mid hk23ne (by linarith) hs2repr hsumA hasum hpsegA haeq
    have hk0le : -(1 - θ) * lam ≤ 0 := by
      have h1 : 0 ≤ (1 - θ) * lam := mul_nonneg (by linarith) hlam0
      linarith
    have ha0z : a0 = 0 := by
      have hle : a0 ≤ 0 := by rw [← huniq.1]; exact hk0le
      exact le_antisymm hle ha0
    have hB7mem : p ∈ convexHull ℝ ({s1, s2, s3} : Set V3) := by
      rw [show ({s1, s2, s3} : Set V3) = {s1, s2, s3, s3} from by ext z; simp]
      rw [CONVEX_HULL_4]
      refine ⟨a1, a2, a3, 0, ha1, ha2, ha3, le_rfl, by linarith, ?_⟩
      rw [haeq, ha0z]
      simp
    have hB7mem' : p ∈ (affineSpan ℝ ({s1, s2, s3} : Set V3) : Set V3) :=
      convexHull_subset_affineSpan _ hB7mem
    have hB7 : p ∈ (affineSpan ℝ ({omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2,
        omegaListN V [u0, u1, u2, u3] 3} : Set V3) : Set V3) := by
      simpa [hs1def, hs2def, hs3def] using hB7mem'
    simp only [sltZ, Set.mem_union]
    tauto
  · -- ================= Branch B: m ∈ [u0,s1] => B3 =================
    have hτhalf' : τm ≤ 1/2 := le_of_lt (lt_of_not_ge hτhalf)
    set μ : ℝ := 2 * τm with hμdef
    have hμ0 : 0 ≤ μ := by rw [hμdef]; linarith
    have hμ1 : μ ≤ 1 := by rw [hμdef]; linarith
    have hmw' : m = (1 - μ) • u0 + μ • s1 := by
      rw [hmw, hμdef, hs1']
      module
    set τq : ℝ := (1 - θ) * μ + θ with hτqdef
    have hτq0 : 0 ≤ τq := by rw [hτqdef]; positivity
    have hτq1 : τq ≤ 1 := by rw [hτqdef]; nlinarith only [hθ0, hθ1, hμ0, hμ1]
    by_cases hden : τq = 0
    · -- p = m ∈ B6
      have hθz : θ = 0 := by
        have h1 : 0 ≤ (1 - θ) * μ := mul_nonneg (by linarith only [hθ1]) hμ0
        linarith only [hτqdef, hden, h1, hθ0]
      have hpm : p = m := by
        rw [hpw, hθz, sub_zero, one_smul, zero_smul, add_zero]
      have hm01 : m ∈ convexHull ℝ ({u0, u1} : Set V3) := by
        rw [convexHull_pair]
        exact ⟨1 - τm, τm, by linarith [hτm1], hτm0, by ring, hmw.symm⟩
      have hmaff : m ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) :=
        convexHull_subset_affineSpan _ hm01
      have hB6mem : p ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
        rw [hpm]
        exact affineSpan_mono (k := ℝ) (by
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
          tauto) hmaff
      have hB6 : p ∈ (affineSpan ℝ ({hdV [u0, u1, u2, u3],
          hdV [u0, u1, u2, u3].tail,
          hdV [u0, u1, u2, u3].tail.tail} : Set V3) : Set V3) := by
        simpa [hdV] using hB6mem
      simp only [sltZ, Set.mem_union]
      tauto
    · -- main case: the point q on [n,s1]
      have hτqpos : 0 < τq := lt_of_le_of_ne hτq0 (Ne.symm hden)
      set q : V3 := (θ / τq) • n + ((1 - θ) * μ / τq) • s1 with hqdef
      have hqsmul : τq • q = θ • n + ((1 - θ) * μ) • s1 := by
        rw [hqdef, smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ θ (ne_of_gt hτqpos),
          mul_div_cancel₀ ((1 - θ) * μ) (ne_of_gt hτqpos)]
      have hpq : p = (1 - τq) • u0 + τq • q := by
        have hcoef : 1 - τq = (1 - θ) * (1 - μ) := by rw [hτqdef]; ring
        rw [hpw, hmw', hnw23, hqsmul, hnw23, hcoef]
        module
      have hsegp : p ∈ segment ℝ u0 q :=
        ⟨1 - τq, τq, by linarith, hτq0, by ring, hpq.symm⟩
      have hqseg : q ∈ segment ℝ n s1 := by
        refine ⟨θ / τq, (1 - θ) * μ / τq, div_nonneg hθ0 hτq0, ?_, ?_, ?_⟩
        · exact div_nonneg (mul_nonneg (by linarith) hμ0) hτq0
        · field_simp [ne_of_gt hτqpos]; ring
        · rw [hqdef]
      -- q in the Voronoi cell of {u0,u1}
      have hs1vor : s1 ∈ voronoiList V [u0, u1] := by
        rw [hs1def, OMEGA_LIST_TRUNCATE_1 V u0 u1 u2 u3]
        have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1] 1 1 hbar1 le_rfl
        rwa [TRUNCATE_SIMPLEX_REFL 1 [u0, u1] hbar1.1] at h
      have hs2vor1 : s2 ∈ voronoiList V [u0, u1] := by
        refine p13t_voronoiList_mono ?_ hs2vor
        intro z hz
        simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hz ⊢
        tauto
      have hs3vor1 : s3 ∈ voronoiList V [u0, u1] := by
        refine p13t_voronoiList_mono ?_ hs3vor
        intro z hz
        simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hz ⊢
        tauto
      have hνB0 : 0 ≤ ν * B := mul_nonneg hν0 hB0
      have hνB1 : ν * B ≤ 1 := by nlinarith only [hν0, hν1, hB0, hB1]
      have hnvor : n ∈ voronoiList V [u0, u1] := by
        rw [hnw23]
        exact CONVEX_VORONOI_LIST V [u0, u1] hs2vor1 hs3vor1
          (by linarith [hνB1]) hνB0 (by ring)
      have hqvor : q ∈ voronoiList V [u0, u1] := by
        rw [hqdef]
        exact CONVEX_VORONOI_LIST V [u0, u1] hnvor hs1vor
          (div_nonneg hθ0 hτq0)
          (div_nonneg (mul_nonneg (by linarith) hμ0) hτq0)
          (by field_simp [ne_of_gt hτqpos]; ring)
      -- distance bound dist(q,u0) ≤ √2
      have hd01 : dist u0 s1 = hl [u0, u1] := by
        rw [hs1mid, dist_comm, dist_midpoint_left, p13_hl_pair,
          show ‖(2:ℝ)‖ = 2 from by norm_num]
        ring
      have hs1ball : dist u0 s1 ≤ Real.sqrt 2 := by
        rw [hd01]; linarith
      have hs2ball : dist u0 s2 ≤ Real.sqrt 2 := le_of_lt (by rw [hs2dist]; exact h2lt)
      have hnball : n ∈ Metric.closedBall u0 (Real.sqrt 2) := by
        rw [Metric.mem_closedBall]
        have h := (convexOn_univ_dist u0).le_on_segment
          (mem_univ s2) (mem_univ s) hncdseg
        have h2 : max (dist s2 u0) (dist s u0) ≤ Real.sqrt 2 := by
          apply max_le
          · rwa [dist_comm]
          · rw [dist_comm, hdist]
        exact h.trans h2
      have hqball : q ∈ Metric.closedBall u0 (Real.sqrt 2) := by
        rw [Metric.mem_closedBall]
        have h := (convexOn_univ_dist u0).le_on_segment
          (mem_univ n) (mem_univ s1) hqseg
        have h2 : max (dist n u0) (dist s1 u0) ≤ Real.sqrt 2 := by
          apply max_le
          · simpa [Metric.mem_closedBall] using hnball
          · simpa [dist_comm] using hs1ball
        exact h.trans h2
      have hqdist : dist q u0 ≤ Real.sqrt 2 := by
        simpa [Metric.mem_closedBall] using hqball
      -- orthogonality (q - s1) ⊥ (u1 - u0)
      have hcc1 : circumcenter (setOfList [u0, u1]) = s1 := by
        rw [show setOfList [u0, u1] = ({u0, u1} : Set V3) from by
          ext z; simp [setOfList], CIRCUMCENTER_2]
        exact hs1mid.symm
      have hqvor' : q ∈ (affineSpan ℝ (voronoiList V [u0, u1]) : Set V3) :=
        subset_affineSpan ℝ _ hqvor
      have hu1aff : u1 ∈ (affineSpan ℝ (setOfList [u0, u1]) : Set V3) :=
        subset_affineSpan ℝ _ (by simp [setOfList])
      have horth1 := MHFTTZN4 V [u0, u1] 1 q u1 hp hbar1 hqvor' hu1aff
      have horth1i : inner ℝ (q - circumcenter (setOfList [u0, u1]))
          (u1 - circumcenter (setOfList [u0, u1])) = 0 := by
        rw [inner_eq_dot]
        exact horth1
      rw [hcc1] at horth1i
      have horth2 : inner ℝ (q - s1) (u1 - u0) = 0 := by
        have h2 : (u1 - u0 : V3) = (2:ℝ) • (u1 - s1) := by
          rw [hs1']; module
        calc inner ℝ (q - s1) (u1 - u0)
            = inner ℝ (q - s1) ((2:ℝ) • (u1 - s1)) := by rw [h2]
          _ = 2 * inner ℝ (q - s1) (u1 - s1) :=
              real_inner_smul_right (q - s1) (u1 - s1) 2
          _ = 2 * 0 := by rw [horth1i]
          _ = 0 := by ring
      have hs1u0 : (s1 - u0 : V3) = (1/2:ℝ) • (u1 - u0) := by
        rw [hs1']; module
      have hinner_q : inner ℝ (q - u0) (u1 - u0) = (1/2) * ‖u1 - u0‖^2 := by
        have hde : (q - u0 : V3) = (q - s1) + (s1 - u0) := by abel
        rw [hde, inner_add_left, horth2, zero_add, hs1u0, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
      have hinner_qd : (q - u0) ⬝ᵥ (u1 - u0) = (1/2) * ‖u1 - u0‖^2 := by
        have h := hinner_q
        rwa [inner_eq_dot] at h
      -- q is in the (closed) radial cone
      have hqineq : dist q u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)
          ≤ inner ℝ (q - u0) (u1 - u0) := by
        rw [hinner_q]
        have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
        have hAs : dist q u0 * (Real.sqrt 2)⁻¹ ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_right hqdist (inv_nonneg.mpr hs2pos.le)
          rwa [mul_inv_cancel₀ (ne_of_gt hs2pos)] at h1
        have hkey : dist q u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)
            = (dist q u0 * (Real.sqrt 2)⁻¹) * ((‖u1 - u0‖^2) / 2) := by
          rw [p13_hl_pair,
            show dist u1 u0 = ‖u1 - u0‖ from dist_eq_norm u1 u0,
            show dist u0 u1 = ‖u1 - u0‖ from by rw [dist_eq_norm, norm_sub_rev]]
          field_simp
        rw [hkey]
        have h3 : (dist q u0 * (Real.sqrt 2)⁻¹) * ((‖u1 - u0‖^2) / 2)
            ≤ 1 * ((‖u1 - u0‖^2) / 2) :=
          mul_le_mul_of_nonneg_right hAs (by positivity)
        rw [one_mul] at h3
        calc dist q u0 * (Real.sqrt 2)⁻¹ * ((‖u1 - u0‖^2) / 2)
            ≤ (‖u1 - u0‖^2) / 2 := h3
          _ = (1/2) * ‖u1 - u0‖^2 := by ring
      have hqconed : (q - u0) ⬝ᵥ (u1 - u0)
          ≥ dist q u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) := by
        have h := hqineq
        rwa [inner_eq_dot] at h
      have hqcone : q ∈ rconeGe u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
        rw [rconeGe, Set.mem_setOf_eq]
        exact hqconed
      -- cone homogeneity: p = u0 + τq (q - u0)
      have hpd : (p - u0 : V3) = τq • (q - u0) := by
        rw [hpq]; module
      have hdistp : dist p u0 = τq * dist q u0 := by
        rw [dist_eq_norm, dist_eq_norm, hpd, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hτq0]
      have hpineq : dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)
          ≤ inner ℝ (p - u0) (u1 - u0) := by
        rw [hpd, real_inner_smul_left, hinner_q, hdistp]
        have hmul := mul_le_mul_of_nonneg_left hqineq hτq0
        rw [hinner_q] at hmul
        simpa only [mul_assoc] using hmul
      have hpconed : (p - u0) ⬝ᵥ (u1 - u0)
          ≥ dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) := by
        have h := hpineq
        rwa [inner_eq_dot] at h
      have hpcone : p ∈ rconeGe u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
        rw [rconeGe, Set.mem_setOf_eq]
        exact hpconed
      -- equality with the strict cone complement gives B3
      have hpge : (p - u0) ⬝ᵥ (u1 - u0)
          ≥ dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) := by
        rw [rconeGe, Set.mem_setOf_eq] at hpcone
        exact hpcone
      have hple : ¬ ((p - u0) ⬝ᵥ (u1 - u0)
          > dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2)) := by
        intro hgt
        apply hnotgt
        rw [rconeGt, Set.mem_setOf_eq]
        exact hgt
      have heq : (p - u0) ⬝ᵥ (u1 - u0)
          = dist p u0 * dist u1 u0 * (hl [u0, u1] / Real.sqrt 2) :=
        le_antisymm (le_of_not_gt hple) hpge
      have hB3 : p ∈ rconeEq (hdV [u0, u1, u2, u3])
          (hdV [u0, u1, u2, u3].tail)
          (hl (truncateSimplex 1 [u0, u1, u2, u3]) / Real.sqrt 2) := by
        show inner ℝ (p - hdV [u0, u1, u2, u3])
          (hdV [u0, u1, u2, u3].tail - hdV [u0, u1, u2, u3]) = _
        rw [show hdV [u0, u1, u2, u3] = u0 from rfl,
          show hdV [u0, u1, u2, u3].tail = u1 from rfl,
          (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2]
        rw [inner_eq_dot]
        exact heq
      simp only [sltZ, Set.mem_union]
      tauto

/-- Under `hl ul < √2` every vertex of the Rogers simplex is within `√2` of
`u0`, hence so is the whole simplex; therefore points of `mcell0` (which are
outside the open ball) lie exactly on the sphere `B2`. -/
private theorem p13t_mcell0_subset_B2 (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hlt : hl ul < Real.sqrt 2) (h0 : p ∈ mcell 0 V ul) :
    p ∈ ({w : V3 | ‖w - hdV ul‖ = Real.sqrt 2}) := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 0 V [u0, u1, u2, u3]).1, mcell0] at h0
  have hfar : Real.sqrt 2 ≤ dist p u0 := by
    have hh := h0.2
    simpa [Metric.mem_ball, not_lt, show hdV [u0, u1, u2, u3] = u0 from rfl]
      using hh
  have hbar2 : barV V 2 [u0, u1, u2] := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    exact TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
  have hdec2 : hl [u0, u1, u2] ≤ hl [u0, u1, u2, u3] := by
    have h := HL_DECREASE V [u0, u1, u2, u3] 3 2 hp hb (by omega)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2] at h
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := lt_of_le_of_lt hdec2 hlt
  have hdec1 : hl [u0, u1] ≤ hl [u0, u1, u2] := by
    have h := HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1] at h
  have hbar1 : barV V 1 [u0, u1] := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1]
    exact TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
  have hs1bound : dist u0 (omegaListN V [u0, u1, u2, u3] 1) ≤ Real.sqrt 2 := by
    have hs1mid : omegaListN V [u0, u1, u2, u3] 1 = midpoint ℝ u0 u1 := by
      rw [OMEGA_LIST_TRUNCATE_1 V u0 u1 u2 u3,
        XNHPWAB1 V [u0, u1] 1 hp hbar1 (lt_of_le_of_lt hdec1 h2lt)]
      have hset : setOfList [u0, u1] = ({u0, u1} : Set V3) := by
        ext x; simp [setOfList]; try tauto
      rw [hset, CIRCUMCENTER_2]
    have hd : dist u0 (omegaListN V [u0, u1, u2, u3] 1) = hl [u0, u1] := by
      rw [hs1mid, dist_comm, dist_midpoint_left, p13_hl_pair,
        show ‖(2:ℝ)‖ = 2 from by norm_num]
      ring
    rw [hd]; linarith
  have hs2bound : dist u0 (omegaListN V [u0, u1, u2, u3] 2) ≤ Real.sqrt 2 := by
    rw [p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt]
    linarith
  have hs3cc : omegaListN V [u0, u1, u2, u3] 3
      = circumcenter (setOfList [u0, u1, u2, u3]) := by
    obtain ⟨a, hsing, hacc, _⟩ :=
      VORONOI_LIST_3_SINGLETON_EXPLICIT V [u0, u1, u2, u3] hp hs hb
    have htr3 : truncateSimplex 3 [u0, u1, u2, u3] = [u0, u1, u2, u3] :=
      TRUNCATE_SIMPLEX_REFL 3 _ hb.1
    have h1 : omegaListN V [u0, u1, u2, u3] 3
        = closestPoint (voronoiList V [u0, u1, u2, u3])
          (omegaListN V [u0, u1, u2, u3] 2) := by
      show closestPoint (voronoiList V (truncateSimplex 3 [u0, u1, u2, u3]))
        (omegaListN V [u0, u1, u2, u3] 2) = _
      rw [htr3]
    rw [h1, hsing, CLOSEST_POINT_SING, hacc]
  have hs3bound : dist u0 (omegaListN V [u0, u1, u2, u3] 3) ≤ Real.sqrt 2 := by
    rw [hs3cc]
    have h := HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb
    rw [show hdV [u0, u1, u2, u3] = u0 from rfl] at h
    calc dist u0 (circumcenter (setOfList [u0, u1, u2, u3]))
        = dist (circumcenter (setOfList [u0, u1, u2, u3])) u0 := dist_comm ..
      _ = hl [u0, u1, u2, u3] := h.symm
      _ ≤ Real.sqrt 2 := le_of_lt hlt
  have hrog : p ∈ convexHull ℝ ({u0, omegaListN V [u0, u1, u2, u3] 1,
      omegaListN V [u0, u1, u2, u3] 2,
      omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    have h := h0.1
    rw [ROGERS_EXPLICIT V [u0, u1, u2, u3] hs hp hb] at h
    simpa [show hdV [u0, u1, u2, u3] = u0 from rfl] using h
  have hbound : dist p u0 ≤ Real.sqrt 2 := by
    have hsub : convexHull ℝ ({u0, omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2,
        omegaListN V [u0, u1, u2, u3] 3} : Set V3) ⊆
        Metric.closedBall u0 (Real.sqrt 2) := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · simp [Metric.mem_closedBall]
      · simpa [Metric.mem_closedBall, dist_comm] using hs1bound
      · simpa [Metric.mem_closedBall, dist_comm] using hs2bound
      · simpa [Metric.mem_closedBall, dist_comm] using hs3bound
    simpa [Metric.mem_closedBall] using hsub hrog
  have heq : dist p u0 = Real.sqrt 2 := le_antisymm hbound hfar
  simpa [dist_eq_norm, show hdV [u0, u1, u2, u3] = u0 from rfl] using heq

/-- Off `Z`, the covering cell index of a point is unique
(`i,j ≤ 4`, `p ∈ mcell i ∩ mcell j` implies `i = j`). -/
private theorem p13_cell_unique_off_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hpZ : p ∈ rogers V ul \ sltZ V ul)
    {i j : ℕ} (hi : i ≤ 4) (hj : j ≤ 4)
    (hpi : p ∈ mcell i V ul) (hpj : p ∈ mcell j V ul) : i = j := by
  by_cases h4 : p ∈ mcell 4 V ul
  · have hlt : hl ul < Real.sqrt 2 := by
      by_contra hc
      rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 (le_refl 4), mcell4, if_neg hc] at h4
      exact absurd h4 (Set.notMem_empty p)
    have hall : ∀ k : ℕ, k ≤ 4 → p ∈ mcell k V ul → k = 4 := by
      intro k hk hpk
      interval_cases k
      · exfalso
        apply hpZ.2
        have hB2 := p13t_mcell0_subset_B2 V ul p hs hp hb hlt hpk
        simp only [sltZ, Set.mem_union]
        tauto
      · rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1,
          if_neg (not_le.mpr hlt)] at hpk
        exact absurd hpk (Set.notMem_empty p)
      · rw [(MCELL_EXPLICIT 2 V ul).2.2.1, mcell2,
          if_neg (by intro h; exact absurd h.2 (not_le.mpr hlt))] at hpk
        exact absurd hpk (Set.notMem_empty p)
      · rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3,
          if_neg (by intro h; exact absurd h.2 (not_le.mpr hlt))] at hpk
        exact absurd hpk (Set.notMem_empty p)
      · rfl
    rw [hall i hi hpi, hall j hj hpj]
  · have hi3 : i ≤ 3 := by
      rcases Nat.lt_or_ge i 4 with h | h
      · omega
      · exfalso
        have hEq : mcell i V ul = mcell4 V ul := (MCELL_EXPLICIT i V ul).2.2.2.2 h
        rw [hEq, ← (MCELL_EXPLICIT 4 V ul).2.2.2.2 (le_refl 4)] at hpi
        exact h4 hpi
    have hj3 : j ≤ 3 := by
      rcases Nat.lt_or_ge j 4 with h | h
      · omega
      · exfalso
        have hEq : mcell j V ul = mcell4 V ul := (MCELL_EXPLICIT j V ul).2.2.2.2 h
        rw [hEq, ← (MCELL_EXPLICIT 4 V ul).2.2.2.2 (le_refl 4)] at hpj
        exact h4 hpj
    interval_cases i <;> interval_cases j
    · rfl
    · exact (p13_disjoint_mcell0_mcell1 V ul p hpZ hpi hpj).elim
    · exact (p13_disjoint_mcell0_mcell2 V ul p hs hp hb hpZ hpi hpj).elim
    · exact (hpZ.2 (p13t_mcell0_mcell3_subset_Z V ul p hs hp hb hpi hpj)).elim
    · exact (p13_disjoint_mcell0_mcell1 V ul p hpZ hpj hpi).elim
    · rfl
    · exact (p13_disjoint_mcell1_mcell2 V ul p hpZ hpi hpj).elim
    · exact (hpZ.2 (p13t_mcell1_mcell3_subset_Z V ul p hs hp hb hpi hpj)).elim
    · exact (p13_disjoint_mcell0_mcell2 V ul p hs hp hb hpZ hpj hpi).elim
    · exact (p13_disjoint_mcell1_mcell2 V ul p hpZ hpj hpi).elim
    · rfl
    · exact (hpZ.2 (p13t_mcell2_mcell3_subset_Z V ul p hs hp hb hpi hpj)).elim
    · exact (hpZ.2 (p13t_mcell0_mcell3_subset_Z V ul p hs hp hb hpj hpi)).elim
    · exact (hpZ.2 (p13t_mcell1_mcell3_subset_Z V ul p hs hp hb hpj hpi)).elim
    · exact (hpZ.2 (p13t_mcell2_mcell3_subset_Z V ul p hs hp hb hpj hpi)).elim
    · rfl

/-- GIANT — HOL `SLTSTLO2` (SLTSTLO.hl:582-3692; concl
`pack_concl.hl:138`): away from an explicit null set `Z` the covering of
the Rogers simplex by `mcell 0..4` is unique.

DISCHARGES: PackingAuto2.SLTSTLO2_concl (PackingAuto2.lean:736).

Proof architecture (HL). The witness is the union `Z = B1 ∪ … ∪ B7` of
seven boundary surfaces of `ul`'s data: `B1 = frontier (rogers V ul)`
(NEEDS `NULLSET_SPHERE`-style frontier/null arguments, `NEGLIGIBLE_UNION`
for the finite union — the sphere piece is `NULLSET_SPHERE` above),
`B2 = {w | norm (w - HD ul) = sqrt 2}` (the `mcell0`/`mcell1` interface,
null by `NULLSET_SPHERE`), `B3 = rcone_eq (HD ul) (HD (TL ul))
(hl (truncate_simplex 1 ul) / sqrt 2)` (the `mcell1`/`mcell2` cone
interface; null as a surface via NEEDS `TRANSLATE_AFFINE_KY_LEMMA1`),
`B4/B6` = affine hulls through `HD ul`-based triples (null: images of
lower-dimensional flats, NEEDS `IN_AFFINE_KY_LEMMA1`),
`B5 = convex hull {omega_list_n V ul 2, omega_list_n V ul 3}` and
`B7 = affine hull {omega_list_n V ul 1, 2, 3}` (the `mcell3`/`mcell4`
interfaces). Off `Z`, double membership `p ∈ mcell i V ul ∩ mcell j V vl`
(`i ≠ j`, `i,j ≤ 4`) is killed by RVFXZBU1 (Auto10; its proof consumes
NEEDS `XNHPWAB3/4` case algebra per index pair), giving the `∃!`. -/
theorem SLTSTLO2 (V : Set V3) (ul : List V3) :
    ∃ Z : Set V3, ∀ p : V3, saturated V → Packing V → barV V 3 ul →
      nullSet Z ∧ (p ∈ rogers V ul \ Z → ∃! i : ℕ, i ≤ 4 ∧ p ∈ mcell i V ul) := by
  refine ⟨sltZ V ul, fun p hs hp hb => ⟨p13_sltZ_null V ul hs hp hb, ?_⟩⟩
  rintro ⟨hpR, hpZ⟩
  obtain ⟨i, hi4, hpi⟩ := p13_sltstlo2_exists V ul p hs hp hb ⟨hpR, hpZ⟩
  refine ⟨i, ⟨hi4, hpi⟩, ?_⟩
  rintro j ⟨hj4, hpj⟩
  exact (p13_cell_unique_off_Z V ul p hs hp hb ⟨hpR, hpZ⟩ hi4 hj4 hpi hpj).symm

/-! ## DDZUPHJ.hl: the capstone -/

/-- B7 helper: along an equal omega chain, `sqrt 2 ≤ hl ul` transfers to
`vl`. Contrapositively, `hl vl < sqrt 2` gives
`hl vl = dist (omegaList V vl) (HD vl)` (`WAUFCHE2`), and the `ul` side
bounds the same distance from below (`WAUFCHE1`), with the two distances
identified through `OMEGA_LIST_LEMMA` and the `HD` equality at `i = 0`. -/
private theorem p13_dd_hl_ge_of_omega_eq (V : Set V3) (ul vl : List V3)
    (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i)
    (hge : Real.sqrt 2 ≤ hl ul) : Real.sqrt 2 ≤ hl vl := by
  by_contra hcon
  have hlt : hl vl < Real.sqrt 2 := lt_of_not_ge hcon
  have hw2 := WAUFCHE2 V vl 3 hp hb2 hlt
  have hw1 := WAUFCHE1 V ul 3 hp hb1
  have hLu : omegaList V ul = omegaListN V ul 3 := by simp [omegaList, hb1.1]
  have hLv : omegaList V vl = omegaListN V vl 3 := by simp [omegaList, hb2.1]
  have hd0 : hdV ul = hdV vl := homega 0 (by norm_num)
  have heq : dist (omegaList V ul) (hdV ul) = dist (omegaList V vl) (hdV vl) := by
    rw [hLu, hLv, homega 3 (by norm_num), hd0]
  have hge' : Real.sqrt 2 ≤ dist (omegaList V vl) (hdV vl) := by
    rw [← heq]
    exact le_trans hge hw1
  rw [← hw2] at hge'
  exact absurd hge' hcon

/-- B7 helper: the `mxi` regime test `sqrt 2 ≤ hl (truncateSimplex 2 ·)`
transfers along an equal omega chain. If it failed on `vl`, `WAUFCHE2` on
the `vl` truncation would exhibit `hl (truncateSimplex 2 vl)` as the
distance of the common `(omega 2, HD)` pair, while `WAUFCHE1` on the `ul`
truncation bounds that distance below by `hl (truncateSimplex 2 ul) ≥
sqrt 2`. -/
private theorem p13_dd_hl_trunc2_ge_of_omega_eq (V : Set V3) (ul vl : List V3)
    (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i)
    (hge : Real.sqrt 2 ≤ hl (truncateSimplex 2 ul)) :
    Real.sqrt 2 ≤ hl (truncateSimplex 2 vl) := by
  by_contra hcon
  have hlt : hl (truncateSimplex 2 vl) < Real.sqrt 2 := lt_of_not_ge hcon
  have hlen1 : ul.length = 4 := hb1.1
  have hlen2 : vl.length = 4 := hb2.1
  have hbaru : barV V 2 (truncateSimplex 2 ul) :=
    TRUNCATE_SIMPLEX_BARV V 2 3 ul hb1 (by omega)
  have hbarv : barV V 2 (truncateSimplex 2 vl) :=
    TRUNCATE_SIMPLEX_BARV V 2 3 vl hb2 (by omega)
  have hw2 := WAUFCHE2 V (truncateSimplex 2 vl) 2 hp hbarv hlt
  have hw1 := WAUFCHE1 V (truncateSimplex 2 ul) 2 hp hbaru
  have hLu : omegaList V (truncateSimplex 2 ul) = omegaListN V ul 2 :=
    OMEGA_LIST_LEMMA V ul 2 (by omega)
  have hLv : omegaList V (truncateSimplex 2 vl) = omegaListN V vl 2 :=
    OMEGA_LIST_LEMMA V vl 2 (by omega)
  have hDu : hdV (truncateSimplex 2 ul) = hdV ul := HD_TRUNCATE_SIMPLEX ul 2 (by omega)
  have hDv : hdV (truncateSimplex 2 vl) = hdV vl := HD_TRUNCATE_SIMPLEX vl 2 (by omega)
  have hd0 : hdV ul = hdV vl := homega 0 (by norm_num)
  have hchain : hl (truncateSimplex 2 ul) ≤ hl (truncateSimplex 2 vl) := by
    calc hl (truncateSimplex 2 ul)
        ≤ dist (omegaList V (truncateSimplex 2 ul)) (hdV (truncateSimplex 2 ul)) := hw1
      _ = dist (omegaListN V ul 2) (hdV ul) := by rw [hLu, hDu]
      _ = dist (omegaListN V vl 2) (hdV vl) := by rw [homega 2 (by norm_num), hd0]
      _ = dist (omegaList V (truncateSimplex 2 vl)) (hdV (truncateSimplex 2 vl)) := by
          rw [hLv, hDv]
      _ = hl (truncateSimplex 2 vl) := hw2.symm
  linarith

/-- B7 helper: the two `mxi` choices agree along an equal omega chain. In the
`omega 2` branch the regime test is transferred by
`p13_dd_hl_trunc2_ge_of_omega_eq`; in the `@`-branch the defining predicates
are literally the same (`omega 2`, `omega 3`, `HD` all agree). -/
private theorem p13_dd_mxi_eq_of_omega (V : Set V3) (ul vl : List V3)
    (hp : Packing V) (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i) :
    mxi V ul = mxi V vl := by
  have hd0 : hdV ul = hdV vl := homega 0 (by norm_num)
  by_cases h2 : Real.sqrt 2 ≤ hl (truncateSimplex 2 ul)
  · have h2v : Real.sqrt 2 ≤ hl (truncateSimplex 2 vl) :=
      p13_dd_hl_trunc2_ge_of_omega_eq V ul vl hp hb1 hb2 homega h2
    conv_lhs => rw [mxi, if_pos h2]
    conv_rhs => rw [mxi, if_pos h2v]
    rw [homega 2 (by norm_num)]
  · have h2v : ¬ Real.sqrt 2 ≤ hl (truncateSimplex 2 vl) := by
      intro hc
      exact h2 (p13_dd_hl_trunc2_ge_of_omega_eq V vl ul hp hb2 hb1
        (fun i hi => (homega i hi).symm) hc)
    conv_lhs => rw [mxi, if_neg h2]
    conv_rhs => rw [mxi, if_neg h2v]
    have hpred : (fun p : V3 => p ∈ convexHull ℝ
        ({omegaListN V ul 2, omegaListN V ul 3} : Set V3) ∧
        dist p (hdV ul) = Real.sqrt 2) =
        (fun p : V3 => p ∈ convexHull ℝ
        ({omegaListN V vl 2, omegaListN V vl 3} : Set V3) ∧
        dist p (hdV vl) = Real.sqrt 2) := by
      funext p
      rw [homega 2 (by norm_num), homega 3 (by norm_num), hd0]
    exact congrArg (fun f : V3 → Prop => Classical.epsilon f) hpred

/-- GIANT — HOL `DDZUPHJ` (DDZUPHJ.hl:59-608; concl DDZUPHJ.hl:29-34): two
`barV V 3` lists with the same full-dimensional Rogers simplex carry the
same Marchal cell of every index `k ∈ {0..4}` with nonempty `mcell k V ul`.
(HOL `k IN {0,1,2,3,4}` rendered as `k ≤ 4`.) No pack_concl interface
exists for this statement; it consumes Auto9's `TEZFFSK`/`NJIUTIU`.

FILLED (B7, 2026-10-22; HOL proof architecture `k = 4,3,2,1,0`). The omega
chain agrees by `NJIUTIU` throughout, so `HD ul = HD vl` comes straight from
its `i = 0` instance (no `ROGERS_INTER_V_LEMMA` needed). `k = 4`:
nonemptiness gives `hl ul < sqrt 2`; `TEZFFSK` at `k = 3` identifies the full
lists. `k = 3,2,1`: nonemptiness gives the circumradius regime
(`hl (truncateSimplex (k-1) ul) < sqrt 2`, `sqrt 2 ≤ hl ul`); `TEZFFSK` at
`k - 1` identifies the truncation, `p13_dd_hl_ge_of_omega_eq` transfers
`sqrt 2 ≤ hl vl`, and `mxi` agrees by `p13_dd_mxi_eq_of_omega` (which uses
`p13_dd_hl_trunc2_ge_of_omega_eq`, `WAUFCHE1/2`, `OMEGA_LIST_LEMMA`,
`HD_TRUNCATE_SIMPLEX`). `k = 2` additionally reads `{u0,u1} = {v0,v1}` off
the shared truncation (`BARV_3_EXPLICIT` + `TRUNCATE_SIMPLEX_EXPLICIT_1`),
`k = 1`'s tail case discharges the `rconeGt` factor by
`RCONE_GT_EQ_EMPTY_LEMMA` once `sqrt 2 ≤ hl (truncateSimplex 1 ·)`, and
`k = 0` is the shared Rogers simplex minus the same ball. Cell definitions
dispatch via `MCELL_EXPLICIT`. -/
theorem DDZUPHJ (V : Set V3) (ul vl : List V3) (k : ℕ)
    (hs : saturated V) (hp : Packing V) (hk : k ≤ 4)
    (hb1 : barV V 3 ul) (hb2 : barV V 3 vl)
    (hrogers : rogers V ul = rogers V vl) (hdim : affDim (rogers V ul) = 3)
    (hne : mcell k V ul ≠ ∅) :
    mcell k V ul = mcell k V vl := by
  have homega : ∀ i : ℕ, i ≤ 3 → omegaListN V ul i = omegaListN V vl i :=
    NJIUTIU V ul vl hs hp hb1 hb2 hrogers hdim
  have hHD : hdV ul = hdV vl := homega 0 (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk5 with rfl | rfl | rfl | rfl | rfl
  · -- ===================== k = 0 =====================
    rw [(MCELL_EXPLICIT 0 V ul).1, (MCELL_EXPLICIT 0 V vl).1]
    simp only [mcell0]
    rw [hrogers, hHD]
  · -- ===================== k = 1 =====================
    have hH : Real.sqrt 2 ≤ hl ul := by
      by_contra h
      have hempty : mcell1 V ul = ∅ := by rw [mcell1, if_neg h]
      rw [(MCELL_EXPLICIT 1 V ul).2.1, hempty] at hne
      exact hne rfl
    have hHv : Real.sqrt 2 ≤ hl vl :=
      p13_dd_hl_ge_of_omega_eq V ul vl hp hb1 hb2 homega hH
    by_cases hlt1 : hl (truncateSimplex 1 ul) < Real.sqrt 2
    · -- truncation below sqrt 2: TEZFFSK identifies the pair
      obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb1
      obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb2
      have htr1 : truncateSimplex 1 [u0, u1, u2, u3] =
          truncateSimplex 1 [v0, v1, v2, v3] :=
        TEZFFSK V [u0, u1, u2, u3] [v0, v1, v2, v3] 1 hs hp hb1 hb2 hrogers hdim
          (by norm_num) hlt1
      have hpair : [u0, u1] = [v0, v1] := by
        simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
          (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2] using htr1
      have hpair' : u0 = v0 ∧ u1 = v1 := by
        simpa [List.cons.injEq] using hpair
      have hu0 : u0 = v0 := hpair'.1
      have hu1 : u1 = v1 := hpair'.2
      have e0 : hdV [u0, u1, u2, u3] = u0 := rfl
      have e1 : hdV [u0, u1, u2, u3].tail = u1 := rfl
      have f0 : hdV [v0, v1, v2, v3] = v0 := rfl
      have f1 : hdV [v0, v1, v2, v3].tail = v1 := rfl
      conv_lhs => rw [(MCELL_EXPLICIT 1 V [u0, u1, u2, u3]).2.1, mcell1, if_pos hH]
      conv_rhs => rw [(MCELL_EXPLICIT 1 V [v0, v1, v2, v3]).2.1, mcell1, if_pos hHv]
      rw [hrogers, htr1, e0, e1, f0, f1, hu0, hu1]
    · -- truncation at least sqrt 2: both strict cones are empty
      have hge1 : Real.sqrt 2 ≤ hl (truncateSimplex 1 ul) := le_of_not_gt hlt1
      have hge1v : Real.sqrt 2 ≤ hl (truncateSimplex 1 vl) := by
        by_contra h
        have hltv : hl (truncateSimplex 1 vl) < Real.sqrt 2 := lt_of_not_ge h
        have hdimv : affDim (rogers V vl) = 3 := by rw [← hrogers]; exact hdim
        have htr := TEZFFSK V vl ul 1 hs hp hb2 hb1 hrogers.symm hdimv
          (by norm_num) hltv
        have hsmall : hl (truncateSimplex 1 ul) < Real.sqrt 2 := by
          rw [← htr]
          exact hltv
        exact absurd hsmall (not_lt.mpr hge1)
      have hempty_u : rconeGt (hdV ul) (hdV ul.tail)
          (hl (truncateSimplex 1 ul) / Real.sqrt 2) = ∅ :=
        RCONE_GT_EQ_EMPTY_LEMMA _ _ _ ((le_div_iff₀ h2pos).mpr (by linarith))
      have hempty_v : rconeGt (hdV vl) (hdV vl.tail)
          (hl (truncateSimplex 1 vl) / Real.sqrt 2) = ∅ :=
        RCONE_GT_EQ_EMPTY_LEMMA _ _ _ ((le_div_iff₀ h2pos).mpr (by linarith))
      conv_lhs => rw [(MCELL_EXPLICIT 1 V ul).2.1, mcell1, if_pos hH]
      conv_rhs => rw [(MCELL_EXPLICIT 1 V vl).2.1, mcell1, if_pos hHv]
      rw [hempty_u, hempty_v]
      simp only [Set.sdiff_empty]
      rw [hrogers, hHD]
  · -- ===================== k = 2 =====================
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb1
    obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb2
    have hcond : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
      by_contra h
      have hempty : mcell2 V [u0, u1, u2, u3] = ∅ := by rw [mcell2, if_neg h]
      rw [(MCELL_EXPLICIT 2 V [u0, u1, u2, u3]).2.2.1, hempty] at hne
      exact hne rfl
    have htr1 : truncateSimplex 1 [u0, u1, u2, u3] =
        truncateSimplex 1 [v0, v1, v2, v3] :=
      TEZFFSK V [u0, u1, u2, u3] [v0, v1, v2, v3] 1 hs hp hb1 hb2 hrogers hdim
        (by norm_num) hcond.1
    have hge_vl : Real.sqrt 2 ≤ hl [v0, v1, v2, v3] :=
      p13_dd_hl_ge_of_omega_eq V [u0, u1, u2, u3] [v0, v1, v2, v3] hp hb1 hb2
        homega hcond.2
    have hcondv : hl (truncateSimplex 1 [v0, v1, v2, v3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [v0, v1, v2, v3] := by
      rw [← htr1]
      exact ⟨hcond.1, hge_vl⟩
    have hmxi : mxi V [u0, u1, u2, u3] = mxi V [v0, v1, v2, v3] :=
      p13_dd_mxi_eq_of_omega V [u0, u1, u2, u3] [v0, v1, v2, v3] hp hb1 hb2 homega
    have hpair : [u0, u1] = [v0, v1] := by
      simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u3).2.2,
        (TRUNCATE_SIMPLEX_EXPLICIT_1 v0 v1 v2 v3).2.2] using htr1
    have hpair' : u0 = v0 ∧ u1 = v1 := by
      simpa [List.cons.injEq] using hpair
    have hu0 : u0 = v0 := hpair'.1
    have hu1 : u1 = v1 := hpair'.2
    have e0 : hdV [u0, u1, u2, u3] = u0 := rfl
    have e1 : hdV [u0, u1, u2, u3].tail = u1 := rfl
    have f0 : hdV [v0, v1, v2, v3] = v0 := rfl
    have f1 : hdV [v0, v1, v2, v3].tail = v1 := rfl
    conv_lhs => rw [(MCELL_EXPLICIT 2 V [u0, u1, u2, u3]).2.2.1, mcell2, if_pos hcond]
    conv_rhs => rw [(MCELL_EXPLICIT 2 V [v0, v1, v2, v3]).2.2.1, mcell2, if_pos hcondv]
    dsimp only
    rw [htr1, hmxi, e0, e1, f0, f1, homega 3 (by norm_num), hu0, hu1]
  · -- ===================== k = 3 =====================
    have hcond : hl (truncateSimplex 2 ul) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl ul := by
      by_contra h
      have hempty : mcell3 V ul = ∅ := by rw [mcell3, if_neg h]
      rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, hempty] at hne
      exact hne rfl
    have htr2 : truncateSimplex 2 ul = truncateSimplex 2 vl :=
      TEZFFSK V ul vl 2 hs hp hb1 hb2 hrogers hdim (by norm_num) hcond.1
    have hge_vl : Real.sqrt 2 ≤ hl vl :=
      p13_dd_hl_ge_of_omega_eq V ul vl hp hb1 hb2 homega hcond.2
    have hcondv : hl (truncateSimplex 2 vl) < Real.sqrt 2 ∧ Real.sqrt 2 ≤ hl vl := by
      rw [← htr2]
      exact ⟨hcond.1, hge_vl⟩
    have hmxi : mxi V ul = mxi V vl :=
      p13_dd_mxi_eq_of_omega V ul vl hp hb1 hb2 homega
    conv_lhs => rw [(MCELL_EXPLICIT 3 V ul).2.2.2.1, mcell3, if_pos hcond]
    conv_rhs => rw [(MCELL_EXPLICIT 3 V vl).2.2.2.1, mcell3, if_pos hcondv]
    rw [htr2, hmxi]
  · -- ===================== k = 4 =====================
    have hlt : hl ul < Real.sqrt 2 := by
      by_contra h
      have hempty : mcell4 V ul = ∅ := by rw [mcell4, if_neg h]
      rw [(MCELL_EXPLICIT 4 V ul).2.2.2.2 (le_refl 4), hempty] at hne
      exact hne rfl
    obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb1
    obtain ⟨v0, v1, v2, v3, rfl⟩ := BARV_3_EXPLICIT V vl hb2
    have hlt3 : hl (truncateSimplex 3 [u0, u1, u2, u3]) < Real.sqrt 2 := by
      rw [TRUNCATE_SIMPLEX_EXPLICIT_3]
      exact hlt
    have htr := TEZFFSK V [u0, u1, u2, u3] [v0, v1, v2, v3] 3 hs hp hb1 hb2
      hrogers hdim (by norm_num) hlt3
    have heq : [u0, u1, u2, u3] = [v0, v1, v2, v3] := by
      simpa [(TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 u2 u3),
        (TRUNCATE_SIMPLEX_EXPLICIT_3 v0 v1 v2 v3)] using htr
    rw [heq]


end Kepler.Text
