module

public import Kepler.Text.Packing.Tskajxy.Cell4Gamma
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
public import Kepler.Text.Packing.MarchalCells.GammaXBounds
public import Kepler.Text.Packing.MarchalCells.CellClearance
public import Kepler.Text.Local.DihedralBridge
public import Kepler.Text.Trig.SphereKit
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import Kepler.Geom.SimplexVolume
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.ENNReal.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# TSKAJXY 3-Cell `gammaX` Identity (`gammaX_gamma3f`) and `HJKDESR1a_1cell`

Proves the 3-cell Marchal functional identity `gammaX_gamma3f` (`TSKAJXY1.hl:3730`),
the numeric 1-cell positivity seed `HJKDESR1a_1cell` (`TSKAJXY1.hl:5652`), and
supporting set-membership helpers.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

private theorem p20g_isClosed_voronoiClosed (V : Set V3) (v : V3) :
    IsClosed (voronoiClosed V v) := by
  have h : voronoiClosed V v = ⋂ w ∈ V, {x : V3 | dist x v ≤ dist x w} := by
    ext x
    simp only [voronoiClosed, Set.mem_setOf_eq, Set.mem_iInter]
  rw [h]
  exact isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_le (Continuous.dist continuous_id continuous_const)
      (Continuous.dist continuous_id continuous_const)

private theorem p20g_isClosed_voronoiList (V : Set V3) (wl : List V3) :
    IsClosed (voronoiList V wl) := by
  rw [voronoiList, voronoiSet]
  exact isClosed_sInter fun K hK => by
    obtain ⟨w, _, rfl⟩ := hK
    exact p20g_isClosed_voronoiClosed V w

private theorem p20g_closestPoint_mem {K : Set V3} {x : V3} (hne : K.Nonempty)
    (hc : IsClosed K) : closestPoint K x ∈ K := by
  obtain ⟨k0, hk0⟩ := hne
  have hcomp : IsCompact (K ∩ Metric.closedBall x (dist k0 x)) :=
    IsCompact.inter_left (isCompact_closedBall x (dist k0 x)) hc
  have hne2 : (K ∩ Metric.closedBall x (dist k0 x)).Nonempty :=
    ⟨k0, hk0, Metric.mem_closedBall.2 le_rfl⟩
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn hne2
    (Continuous.continuousOn (Continuous.dist continuous_const continuous_id))
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal] at hmin
  have hmin' : ∀ z ∈ K, dist x y ≤ dist x z := by
    intro z hz
    by_cases hz' : z ∈ Metric.closedBall x (dist k0 x)
    · exact hmin z ⟨hz, hz'⟩
    · have hgt : dist k0 x < dist x z := by
        by_contra hc'
        refine hz' (Metric.mem_closedBall.2 ?_)
        rw [dist_comm]
        exact le_of_not_gt hc'
      have h2 : dist x y ≤ dist x (k0 : V3) :=
        hmin (k0 : V3) ⟨hk0, Metric.mem_closedBall.2 le_rfl⟩
      rw [dist_comm x k0] at h2
      exact h2.trans hgt.le
  have hsat : ∃ w : V3, w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z := ⟨y, hy.1, hmin'⟩
  exact (Classical.epsilon_spec
    (p := fun w : V3 => w ∈ K ∧ ∀ z ∈ K, dist x w ≤ dist x z) hsat).1

private theorem p20g_nonempty_of_affDim {S : Set V3} (h : 0 ≤ affDim S) : S.Nonempty := by
  by_contra hcon
  have he : S = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx => hcon ⟨x, hx⟩
  rw [he, affDim_empty] at h
  norm_num at h

private theorem p20g_omega_mem {V : Set V3} {ul : List V3} {j : ℕ} (hj : 1 ≤ j)
    (hne : (voronoiList V (truncateSimplex j ul)).Nonempty) :
    omegaListN V ul j ∈ voronoiList V (truncateSimplex j ul) := by
  cases j with
  | zero => exact absurd hj (by omega)
  | succ j => exact p20g_closestPoint_mem hne (p20g_isClosed_voronoiList V _)

private theorem p20g_conv_voronoiList (V : Set V3) (wl : List V3) :
    Convex ℝ (voronoiList V wl) := by
  rw [voronoiList, voronoiSet]
  exact convex_sInter fun K hK => by
    obtain ⟨w, _, rfl⟩ := hK
    exact CONVEX_VORONOI_CLOSED V w

open Module in


/-- coplanar 4-point hull is null (volume 0). -/
private theorem p20g_hull4_coplanar_null {X : Set V3} {p q r t : V3}
    (hX : X = convexHull ℝ ({p, q, r, t} : Set V3))
    (hcop : Coplanar ({p, q, r, t} : Set V3)) : volume X = 0 := by
  obtain ⟨pl, ql, rl, hsub⟩ := hcop
  have hsub2 : convexHull ℝ ({p, q, r, t} : Set V3)
      ⊆ (affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3) := by
    refine convexHull_min ?_ (affineSpan ℝ ({pl, ql, rl} : Set V3)).convex
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · rw [hz]; exact hsub (by simp)
    · rw [hz]; exact hsub (by simp)
    · rw [hz]; exact hsub (by simp)
    · rw [hz]; exact hsub (by simp)
  have hspan : (affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3)
      ⊆ (fun z : V3 => pl + z) '' (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3)) := by
    have hW : (affineSpan ℝ ({pl, ql, rl} : Set V3))
        ≤ AffineSubspace.mk' pl (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3)) := by
      rw [affineSpan_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz | hz
      · rw [hz]
        exact AffineSubspace.mem_mk'.mpr (by rw [vsub_self]; exact Submodule.zero_mem _)
      · rw [hz]
        exact AffineSubspace.mem_mk'.mpr
          (Submodule.subset_span (by simp [vsub_eq_sub]))
      · rw [hz]
        exact AffineSubspace.mem_mk'.mpr
          (Submodule.subset_span (by simp [vsub_eq_sub]))
    intro z hz
    have hz' := hW hz
    exact ⟨z -ᵥ pl, AffineSubspace.mem_mk'.mp hz', by simp⟩
  have hvol0 : volume ((fun z : V3 => pl + z) ''
      (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3))) = 0 :=
    p20k_plane_null pl (ql - pl) (rl - pl)
  have hvle : volume X ≤ 0 := by
    have h1 : volume X ≤ volume (convexHull ℝ ({p, q, r, t} : Set V3)) := by rw [hX]
    have h2 : volume (convexHull ℝ ({p, q, r, t} : Set V3))
        ≤ volume ((affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3)) := measure_mono hsub2
    have h3 : volume ((affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3))
        ≤ volume ((fun z : V3 => pl + z) '' (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3))) :=
      measure_mono hspan
    calc volume X ≤ volume ((affineSpan ℝ ({pl, ql, rl} : Set V3) : Set V3)) := le_trans h1 h2
      _ ≤ volume ((fun z : V3 => pl + z) '' (Submodule.span ℝ ({ql - pl, rl - pl} : Set V3))) := h3
      _ = 0 := hvol0
  exact le_antisymm hvle zero_le

/-- apex of a k=3 cell witness is at distance √2 from the three base points. -/
private theorem p20g_apex_dist3 (V X : Set V3) (a b c d : V3)
    (hs : saturated V) (hp : Packing V)
    (hbarW : barV V 3 [a, b, c, d])
    (hXW : X = mcell 3 V [a, b, c, d]) (hneX : X ≠ ∅) :
    dist (mxi V [a, b, c, d]) a = Real.sqrt 2 ∧
      dist (mxi V [a, b, c, d]) b = Real.sqrt 2 ∧
      dist (mxi V [a, b, c, d]) c = Real.sqrt 2 := by
  have hexp : mcell 3 V [a, b, c, d] =
      if hl (truncateSimplex 2 [a, b, c, d]) < Real.sqrt 2 ∧
          Real.sqrt 2 ≤ hl [a, b, c, d] then
        convexHull ℝ (setOfList (truncateSimplex 2 [a, b, c, d]) ∪ {mxi V [a, b, c, d]})
      else (∅ : Set V3) := rfl
  have hcond : hl (truncateSimplex 2 [a, b, c, d]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [a, b, c, d] := by
    by_cases hc : hl (truncateSimplex 2 [a, b, c, d]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [a, b, c, d]
    · exact hc
    · rw [hXW, hexp, if_neg hc] at hneX
      exact absurd rfl hneX
  obtain ⟨hlow, hhigh⟩ := hcond
  have hT2 : truncateSimplex 2 [a, b, c, d] = [a, b, c] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2
  have hT3 : truncateSimplex 3 [a, b, c, d] = [a, b, c, d] :=
    TRUNCATE_SIMPLEX_EXPLICIT_3 a b c d
  have hmemV : a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ d ∈ V := by
    have hfull := hbarW.2 [a, b, c, d] ⟨⟨[], rfl⟩, by simp⟩
    obtain ⟨_, hsub, _⟩ := hfull
    exact ⟨hsub (by simp [setOfList]), hsub (by simp [setOfList]),
      hsub (by simp [setOfList]), hsub (by simp [setOfList])⟩
  have hK2ne : (voronoiList V (truncateSimplex 2 [a, b, c, d])).Nonempty := by
    rw [hT2]
    refine p20g_nonempty_of_affDim ?_
    have hnd := hbarW.2 [a, b, c] ⟨INITIAL_SUBLIST_APPEND [a, b, c] [d], by simp⟩
    have hnd' : affDim (voronoiList V [a, b, c]) + ((3 : ℕ) : ℤ) = 4 := hnd.2.2
    omega
  have hK3ne : (voronoiList V (truncateSimplex 3 [a, b, c, d])).Nonempty := by
    rw [hT3]
    refine p20g_nonempty_of_affDim ?_
    have hnd := hbarW.2 [a, b, c, d] ⟨⟨[], rfl⟩, by simp⟩
    have hnd' : affDim (voronoiList V [a, b, c, d]) + ((4 : ℕ) : ℤ) = 4 := hnd.2.2
    omega
  have hw2 : omegaListN V [a, b, c, d] 2 ∈ voronoiList V (truncateSimplex 2 [a, b, c, d]) :=
    p20g_omega_mem (by omega) hK2ne
  have hw3 : omegaListN V [a, b, c, d] 3 ∈ voronoiList V (truncateSimplex 3 [a, b, c, d]) :=
    p20g_omega_mem (by omega) hK3ne
  have hmono : voronoiList V [a, b, c, d] ⊆ voronoiList V [a, b, c] := by
    unfold voronoiList voronoiSet
    apply Set.sInter_mono
    intro K hK
    obtain ⟨v, hv, rfl⟩ := hK
    refine ⟨v, ?_, rfl⟩
    simp only [setOfList, List.mem_cons] at hv ⊢
    rcases hv with rfl | rfl | rfl | h4
    · simp
    · simp
    · simp
    · simp at h4
  have hw2' : omegaListN V [a, b, c, d] 2 ∈ voronoiList V [a, b, c] := by
    rw [← hT2]; exact hw2
  have hw3'' := hw3
  rw [hT3] at hw3''
  have hw3' : omegaListN V [a, b, c, d] 3 ∈ voronoiList V [a, b, c] := hmono hw3''
  -- Uses `MXI_EXPLICIT` (`marchal2.hl:2516`) together with `convexHull_pair` and `dist_comm`.
  have hm : mxi V [a, b, c, d] ∈ convexHull ℝ
      {omegaListN V [a, b, c, d] 2, omegaListN V [a, b, c, d] 3} ∧
      dist (mxi V [a, b, c, d]) (hdV [a, b, c, d]) = Real.sqrt 2 := by
    obtain ⟨s, hseg, hdistS, hsmx⟩ :=
      MXI_EXPLICIT V [a, b, c, d] a b c d hs hp hbarW rfl hlow hhigh
    refine ⟨?_, ?_⟩
    · rw [← hsmx, convexHull_pair]; exact hseg
    · rw [← hsmx]; exact (dist_comm _ _).trans hdistS
  have hSS : ({omegaListN V [a, b, c, d] 2, omegaListN V [a, b, c, d] 3} : Set V3) ⊆
      voronoiList V [a, b, c] := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hw2'
    · exact hw3'
  have hsub : mxi V [a, b, c, d] ∈ voronoiList V [a, b, c] :=
    convexHull_min hSS (p20g_conv_voronoiList V [a, b, c]) hm.1
  unfold voronoiList voronoiSet at hsub
  have hcA : mxi V [a, b, c, d] ∈ voronoiClosed V a :=
    hsub (voronoiClosed V a) ⟨a, by simp [setOfList], rfl⟩
  have hcB : mxi V [a, b, c, d] ∈ voronoiClosed V b :=
    hsub (voronoiClosed V b) ⟨b, by simp [setOfList], rfl⟩
  have hcC : mxi V [a, b, c, d] ∈ voronoiClosed V c :=
    hsub (voronoiClosed V c) ⟨c, by simp [setOfList], rfl⟩
  have hda0 : dist (mxi V [a, b, c, d]) (hdV [a, b, c, d]) = Real.sqrt 2 := hm.2
  have hda : dist a (mxi V [a, b, c, d]) = Real.sqrt 2 := by
    rw [dist_comm]
    exact hda0
  have hab : dist (mxi V [a, b, c, d]) a = dist (mxi V [a, b, c, d]) b := by
    refine le_antisymm ?_ ?_
    · have h := hcA b hmemV.2.1
      simpa only [voronoiClosed, Set.mem_setOf_eq] using h
    · have h := hcB a hmemV.1
      simpa only [voronoiClosed, Set.mem_setOf_eq] using h
  have hac : dist (mxi V [a, b, c, d]) a = dist (mxi V [a, b, c, d]) c := by
    refine le_antisymm ?_ ?_
    · have h := hcA c hmemV.2.2.1
      simpa only [voronoiClosed, Set.mem_setOf_eq] using h
    · have h := hcC a hmemV.1
      simpa only [voronoiClosed, Set.mem_setOf_eq] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_comm]; exact hda
  · rw [← hab, dist_comm]; exact hda
  · rw [← hac, dist_comm]; exact hda

/-- permutation witness at k = 3 (S₂ on the first three entries, tail fixed). -/
private theorem p20g_perm_wit3 (V : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hne : mcell 3 V [u0, u1, u2, u3] ≠ ∅)
    (a b c d : V3) (p : Equiv.Perm ℕ)
    (hp0 : p 0 = s0) (hp1 : p 1 = s1) (hp2 : p 2 = s2) (hp3 : p 3 = 3)
    (htv : s0 < 3 ∧ s1 < 3 ∧ s2 < 3)
    (hfixp : ∀ j : ℕ, 3 ≤ j → p j = j)
    (hla : [a, b, c, d] = leftActionList p [u0, u1, u2, u3]) :
    barV V 3 [a, b, c, d] ∧ mcell 3 V [a, b, c, d] = mcell 3 V [u0, u1, u2, u3] := by
  have hperm : permutes p (Set.Icc 0 2) := by
    intro x
    rcases Nat.lt_or_ge x 3 with hx | hx
    · have hx0 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hx0 with hx0 | hx0 | hx0
      · rw [hx0] at *
        refine ⟨?_, by simp⟩
        intro _
        show (0:ℕ) ≤ p 0 ∧ p 0 ≤ 2
        rw [hp0]; exact ⟨by omega, by omega⟩
      · rw [hx0] at *
        refine ⟨?_, by simp⟩
        intro _
        show (0:ℕ) ≤ p 1 ∧ p 1 ≤ 2
        rw [hp1]; exact ⟨by omega, by omega⟩
      · rw [hx0] at *
        refine ⟨?_, by simp⟩
        intro _
        show (0:ℕ) ≤ p 2 ∧ p 2 ≤ 2
        rw [hp2]; exact ⟨by omega, by omega⟩
    · have hx' : ¬ (x ∈ Set.Icc 0 2) := by simp only [Set.mem_Icc]; omega
      have hx2 : ¬ (p x ∈ Set.Icc 0 2) := by rw [hfixp x hx]; exact hx'
      exact ⟨fun h => absurd h hx', fun h => absurd h hx2⟩
  refine ⟨QZKSYKG1 hs hp hb (by simp) hne hperm hfixp hla, ?_⟩
  rw [hla]
  exact RVFXZBU (by simp) hs hp hb hperm hfixp

/-- the k=3 dihX dispatch: an oriented edge of a 3-cell reads off as the
`dih_y` of the base-triangle distances with √2 apex slots. -/
private theorem p20g_dihX_edge (V X : Set V3) (u0 u1 u2 : V3)
    (hs : saturated V) (hp : Packing V) (hn : ¬ nullSet X)
    (hVX : VX V X = ({u0, u1, u2} : Set V3))
    (hcol3 : ¬ Collinear ℝ ({u0, u1, u2} : Set V3))
    (hVmem : u0 ∈ V ∧ u1 ∈ V ∧ u2 ∈ V)
    {a b c d : V3} (hW : X = mcell 3 V [a, b, c, d])
    (hbarW : barV V 3 [a, b, c, d])
    (htri : ({a, b, c} : Set V3) = ({u0, u1, u2} : Set V3)) :
    dihX V X (a, b) =
      dihY (dist a b) (dist a c) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
        (dist b c) := by
  have hXne : X ≠ ∅ := by
    intro h
    apply hn
    rw [h]
    exact measure_empty
  have hnabc : ¬ Collinear ℝ ({a, b, c} : Set V3) := by rw [htri]; exact hcol3
  have h2V : ({u0, u1, u2} : Set V3) ⊆ V := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hVmem.1
    · exact hVmem.2.1
    · exact hVmem.2.2
  have hinabc : ∀ z : V3, z ∈ ({a, b, c} : Set V3) → z ∈ V := by
    intro z hz
    rw [htri] at hz
    exact h2V hz
  have hmemabc : a ∈ V ∧ b ∈ V ∧ c ∈ V :=
    ⟨hinabc a (by simp), hinabc b (by simp), hinabc c (by simp)⟩
  -- apex √2 distances of THIS witness
  obtain ⟨hpa, hpb, hpc⟩ := p20g_apex_dist3 V X a b c d hs hp hbarW hW hXne
  -- cellParamsD dispatch for the oriented edge [a, b]
  have hex : ∃ p : ℕ × List V3, p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧
      initialSublist [a, b] p.2 := ⟨(3, [a, b, c, d]), by omega, hbarW, hW, ⟨[c, d], rfl⟩⟩
  have heps := Classical.epsilon_spec (p := fun p : ℕ × List V3 =>
    p.1 ≤ 4 ∧ barV V 3 p.2 ∧ X = mcell p.1 V p.2 ∧ initialSublist [a, b] p.2) hex
  obtain ⟨hq0, hbarQ0, hXw0, hinit0⟩ := heps
  have hq1 : (cellParamsD V X [a, b]).1 = 3 :=
    MCELL_CELL_PARAMETERS_D_EXIST V [a, b, c, d] [a, b] 3 X (by omega) hp hs hW hbarW
      ⟨[c, d], rfl⟩ hn
  have hbarQ : barV V 3 (cellParamsD V X [a, b]).2 := hbarQ0
  have hXw1 : X = mcell (cellParamsD V X [a, b]).1 V (cellParamsD V X [a, b]).2 := hXw0
  have hXQ : X = mcell 3 V (cellParamsD V X [a, b]).2 := by rw [hq1] at hXw1; exact hXw1
  have hinit1 : initialSublist [a, b] (cellParamsD V X [a, b]).2 := hinit0
  -- destructure the epsilon witness list
  obtain ⟨yl, hy⟩ := hinit1
  rcases yl with _ | ⟨v, yl1⟩
  · rw [hy] at hbarQ; simp [barV] at hbarQ
  rcases yl1 with _ | ⟨w, yl2⟩
  · rw [hy] at hbarQ; simp [barV] at hbarQ
  cases yl2 with
  | nil =>
    -- witness = [a, b, v, w]
    have hq2 : (cellParamsD V X [a, b]).2 = [a, b, v, w] := by rw [hy]; simp
    have hbarQ4 : barV V 3 [a, b, v, w] := by rw [← hq2]; exact hbarQ
    have hXQ4 : X = mcell 3 V [a, b, v, w] := by rw [← hq2]; exact hXQ
    have hneQ : mcell 3 V [a, b, v, w] ≠ ∅ := by
      intro h0; rw [← hXQ4] at h0; exact hXne h0
    have hT2w : truncateSimplex 2 [a, b, c, d] = [a, b, c] :=
      (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c d).2
    have hT2q : truncateSimplex 2 [a, b, v, w] = [a, b, v] :=
      (TRUNCATE_SIMPLEX_EXPLICIT_2 a b v w).2
    have hsetQ : setOfList (truncateSimplex 2 [a, b, v, w]) = ({a, b, c} : Set V3) := by
      have h3 : V ∩ X = setOfList (truncateSimplex 2 [a, b, v, w]) := by
        rw [hXQ4]
        exact LEPJBDJ V [a, b, v, w] 3 hs hp hbarQ4 (by omega) (by omega) hneQ
      have h2 : V ∩ X = setOfList (truncateSimplex 2 [a, b, c, d]) := by
        rw [hW]
        exact LEPJBDJ V [a, b, c, d] 3 hs hp hbarW (by omega) (by omega)
          (by intro h0; rw [← hW] at h0; exact hXne h0)
      rw [← h3, h2, hT2w]
      ext z
      simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hvin : v ∈ ({a, b, c} : Set V3) := by
      have h := hsetQ
      rw [hT2q] at h
      rw [← h]
      simp [setOfList]
    have hdW := p20k_barV_distinct (x0 := a) (x1 := b) (x2 := v) (x3 := w) hbarQ4
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvin
    rcases hvin with hvin | hvin | hvin
    · exact absurd hvin.symm hdW.2.1
    · exact absurd hvin.symm hdW.2.2.2.1
    · -- hvin : v = c, transport the witness to [a, b, c, w]
      have hvc : v = c := hvin
      have hbarQ5 : barV V 3 [a, b, c, w] := by rw [← hvc]; exact hbarQ4
      have hXQ5 : X = mcell 3 V [a, b, c, w] := by rw [← hvc]; exact hXQ4
      -- apex facts for [a, b, c, w]
      obtain ⟨gpa, gpb, gpc⟩ := p20g_apex_dist3 V X a b c w hs hp hbarQ5 hXQ5 hXne
      have tpa : dist a (mxi V [a, b, c, w]) = Real.sqrt 2 := by rw [dist_comm]; exact gpa
      have tpb : dist b (mxi V [a, b, c, w]) = Real.sqrt 2 := by rw [dist_comm]; exact gpb
      have tpc : dist c (mxi V [a, b, c, w]) = Real.sqrt 2 := by rw [dist_comm]; exact gpc
      -- non-coplanarity of the witness tetra (hull form of X)
      have hncQ : ¬ Coplanar ({a, b, c, mxi V [a, b, c, w]} : Set V3) := by
        intro hcop
        have hexpq : mcell 3 V [a, b, c, w] =
            if hl (truncateSimplex 2 [a, b, c, w]) < Real.sqrt 2 ∧
                Real.sqrt 2 ≤ hl [a, b, c, w] then
              convexHull ℝ
                (setOfList (truncateSimplex 2 [a, b, c, w]) ∪ {mxi V [a, b, c, w]})
            else (∅ : Set V3) := rfl
        have hcq : hl (truncateSimplex 2 [a, b, c, w]) < Real.sqrt 2 ∧
            Real.sqrt 2 ≤ hl [a, b, c, w] := by
          by_cases hc : hl (truncateSimplex 2 [a, b, c, w]) < Real.sqrt 2 ∧
              Real.sqrt 2 ≤ hl [a, b, c, w]
          · exact hc
          · rw [hXQ5, hexpq, if_neg hc] at hXne
            exact absurd rfl hXne
        have hsetEq : (setOfList [a, b, c] ∪ {mxi V [a, b, c, w]} : Set V3)
            = ({a, b, c, mxi V [a, b, c, w]} : Set V3) := by
          ext z
          simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
            Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have hxhull : X = convexHull ℝ ({a, b, c, mxi V [a, b, c, w]} : Set V3) := by
          rw [hXQ5, hexpq, if_pos hcq, (TRUNCATE_SIMPLEX_EXPLICIT_2 a b c w).2, hsetEq]
        exact hn (p20g_hull4_coplanar_null hxhull hcop)
      have hncf : ∀ (p q r g : V3), p ≠ q →
          (∀ z : V3, z ∈ ({a, b, c, mxi V [a, b, c, w]} : Set V3) →
            z ∈ ({p, q, r, g} : Set V3)) →
          ¬ Collinear ℝ ({p, q, r} : Set V3) := by
        intro p q r g hpq hmem hcol
        exact hncQ (p20k_cop_of_col hpq hcol hmem)
      have hab' : a ≠ b := hdW.1
      have f1 := DIHV_EQ_DIH_Y_4PT_B a b c (mxi V [a, b, c, w]) hnabc
        (hncf a b (mxi V [a, b, c, w]) c hab'
          (by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
            tauto))
      -- reduce dihX
      rw [dihX, if_neg hn]
      show (if (cellParamsD V X [a, b]).1 = 2 then dihu2 V (cellParamsD V X [a, b]).2
        else if (cellParamsD V X [a, b]).1 = 3 then dihu3 V (cellParamsD V X [a, b]).2
        else if (cellParamsD V X [a, b]).1 = 4 then dihu4 (cellParamsD V X [a, b]).2
        else 0) = dihY (dist a b) (dist a c) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
          (dist b c)
      rw [hq1]
      simp
      rw [hq2, hvc]
      show dihV a b c (mxi V [a, b, c, w])
          = dihY (dist a b) (dist a c) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
            (dist b c)
      rw [f1, tpa, tpc, tpb]
  | cons t yl3 =>
    -- witness longer than 4: contradiction with barV length
    exfalso
    have hq2 : (cellParamsD V X [a, b]).2 = [a, b, v, w, t] ++ yl3 := by rw [hy]; simp
    have hl := hbarQ.1
    rw [hq2] at hl
    simp at hl


private theorem p20g_deltaX_rev (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by
  unfold deltaX
  ring

private theorem p20g_deltaX4_rev (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x6 x5 x4 x3 x2 := by
  unfold deltaX4
  ring

private theorem p20g_dihY_rev (a b c d e f : ℝ) :
    dihY a b c d e f = dihY a f e d c b := by
  unfold dihY dihXf
  rw [p20g_deltaX_rev, p20g_deltaX4_rev]





private theorem p20g_edge_term_eps2 {V X : Set V3} {u v : V3} (huv : u ≠ v) (f : ℝ → ℝ)
    (hsym : dihX V X (v, u) = dihX V X (u, v)) (q : V3 × V3)
    (hq : ({u, v} : Set V3) = {q.1, q.2}) :
    dihX V X q * f (hl [q.1, q.2]) = dihX V X (u, v) * f (hl [u, v]) := by
  have key : ∀ a b : V3, ({u, v} : Set V3) = {a, b} →
      dihX V X (a, b) * f (hl [a, b]) = dihX V X (u, v) * f (hl [u, v]) := by
    intro a b hab
    rcases p20k_pair_eq_pair huv hab with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [← e1, ← e2, hsym, HL_2, HL_2, dist_comm v u]
  exact key _ _ hq


private theorem p20g_setSum_triple {α : Type*} {a b c : α} (f : α → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    setSum ({a, b, c} : Set α) f = f a + f b + f c := by
  unfold setSum
  rw [dif_pos (Set.toFinite ({a, b, c} : Set α))]
  simp only [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
  simp [hab, hac, hbc, Finset.sum_insert]
  ring

/-- HOL `gammaX_gamma3f` (TSKAJXY1.hl:4178): same for a 3-cell: all
`sqrt2`-legs `y1 y2 y3` collapsed to `sqrt2`.

PROVED (2026-10-08, k = 3 apex-form dispatch):
the mcell3 hull is pinned as `convexHull ℝ {mxi V ul, u0, u1, u2}` (branch
condition extracted from nonemptiness) with the apex at distance `√2` from
all three base points — the apex lands in `voronoiList V [u0, u1, u2]` by
convexity (`MXI_EXISTS_concl` hull membership + the omega-tower membership
`p20g_omega_mem` + `Set.sInter_mono`), whence the equidistance through
`voronoiClosed` (`p20g_apex_dist3`, valid for ANY `mcell 3` witness list).
The k = 3 `dihX` dispatch (`p20g_dihX_edge`) walks `cellParamsD` to its
witness via `MCELL_CELL_PARAMETERS_D_EXIST`, pins the witness's third base
point through `LEPJBDJ` + `HDTFNFZ` + `VX`, and reduces `dihu3` through
`DIHV_EQ_DIH_Y_4PT_B` — witness-independence of the apex distances makes all
six oriented slots collapse to the canonical `dih_y` six-tuple (the two
`dihY` re-label symmetries are `deltaX`/`deltaX4` ring-identities,
`p20g_dihY_rev`). Volume half via `volume_real_convexHull_tetra` on the
apex-first tetra; the edge sum is the three-pair `edgeX`, each epsilon
edge-term normalized by the pair-form `p20g_edge_term_eps2` (the goal's
projection term is `Prod.eta`-reduced by the Finset-expansion simp), and the
`gamma3f` collapse closes by `unfold solY` + `ring`. sorryAx taint inherited
from the PA5/PA6 omega-tower base (`MXI_EXISTS_concl`/`QZKSYKG1`/`RVFXZBU`
and `LEPJBDJ`'s upstream k = 3 geometry), same band as the sibling
`gammaX_gamm4fgcy`; the new code carries zero literal `sorry`. -/
theorem gammaX_gamma3f (V X : Set V3) (ul : List V3) (u0 u1 u2 u3 : V3)
    (y4 y5 y6 : ℝ) (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (hX : X = mcell 3 V ul) (hn : ¬ nullSet X) (hul : ul = [u0, u1, u2, u3])
    (hy4 : dist u1 u2 = y4) (hy5 : dist u0 u2 = y5) (hy6 : dist u0 u1 = y6) :
    volume.real X = volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 ∧
      sol u0 X = solY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 ∧
      sol u1 X = solY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 ∧
      sol u2 X = solY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ∧
      dihX V X (u0, u1) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 ∧
      dihX V X (u0, u2) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 ∧
      dihX V X (u1, u2) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 ∧
      gammaX V X lmfun = gamma3f y4 y5 y6 (Real.sqrt 2) lmfun := by
  subst hul
  have hd := p20k_barV_distinct hb
  have e10 : dist u1 u0 = y6 := by rw [dist_comm]; exact hy6
  have e20 : dist u2 u0 = y5 := by rw [dist_comm]; exact hy5
  have e21 : dist u2 u1 = y4 := by rw [dist_comm]; exact hy4
  have hXne : X ≠ ∅ := by
    intro h
    apply hn
    rw [h]
    exact measure_empty
  have hVmem : u0 ∈ V ∧ u1 ∈ V ∧ u2 ∈ V := by
    have hfull := hb.2 [u0, u1, u2, u3] ⟨⟨[], rfl⟩, by simp⟩
    obtain ⟨_, hsub, _⟩ := hfull
    exact ⟨hsub (by simp [setOfList]), hsub (by simp [setOfList]),
      hsub (by simp [setOfList])⟩
  obtain ⟨gpa, gpb, gpc⟩ := p20g_apex_dist3 V X u0 u1 u2 u3 hs hp hb hX hXne
  have hexp : mcell 3 V [u0, u1, u2, u3] =
      if hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
          Real.sqrt 2 ≤ hl [u0, u1, u2, u3] then
        convexHull ℝ (setOfList (truncateSimplex 2 [u0, u1, u2, u3]) ∪ {mxi V [u0, u1, u2, u3]})
      else (∅ : Set V3) := rfl
  have hcq : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_cases hc : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
        Real.sqrt 2 ≤ hl [u0, u1, u2, u3]
    · exact hc
    · rw [hX, hexp, if_neg hc] at hXne
      exact absurd rfl hXne
  have hT2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hsetEqm : (setOfList [u0, u1, u2] ∪ {mxi V [u0, u1, u2, u3]} : Set V3)
      = ({mxi V [u0, u1, u2, u3], u0, u1, u2} : Set V3) := by
    ext z
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsetEqu : (setOfList [u0, u1, u2] ∪ {mxi V [u0, u1, u2, u3]} : Set V3)
      = ({u0, u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) := by
    ext z
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hX3m : X = convexHull ℝ ({mxi V [u0, u1, u2, u3], u0, u1, u2} : Set V3) := by
    rw [hX, hexp, if_pos hcq, hT2, hsetEqm]
  have hX3u : X = convexHull ℝ ({u0, u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) := by
    rw [hX, hexp, if_pos hcq, hT2, hsetEqu]
  have hnc : ¬ Coplanar ({u0, u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) := by
    intro hcop
    exact hn (p20g_hull4_coplanar_null hX3u hcop)
  have hVX : VX V X = ({u0, u1, u2} : Set V3) := by
    have h1 : VX V X = V ∩ X := HDTFNFZ (v := u0) hs hp hb hX hn
    have h2 : V ∩ X = setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
      rw [hX]
      exact LEPJBDJ V [u0, u1, u2, u3] 3 hs hp hb (by omega) (by omega)
        (by intro h0; rw [← hX] at h0; exact hXne h0)
    rw [h1, h2, hT2]
    ext z
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hcol3 : ¬ Collinear ℝ ({u0, u1, u2} : Set V3) := by
    intro hcol
    exact hnc (p20k_cop_of_col (w := mxi V [u0, u1, u2, u3]) hd.1 hcol (fun _ hz => hz))
  have hncf : ∀ (p q r g : V3), p ≠ q →
      (∀ z : V3, z ∈ ({u0, u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) →
        z ∈ ({p, q, r, g} : Set V3)) →
      ¬ Collinear ℝ ({p, q, r} : Set V3) := by
    intro p q r g hpq hmem hcol
    exact hnc (p20k_cop_of_col hpq hcol hmem)
  have dm0 : dist (mxi V [u0, u1, u2, u3]) u0 = Real.sqrt 2 := gpa
  have dm1 : dist (mxi V [u0, u1, u2, u3]) u1 = Real.sqrt 2 := gpb
  have dm2 : dist (mxi V [u0, u1, u2, u3]) u2 = Real.sqrt 2 := gpc
  have d0m : dist u0 (mxi V [u0, u1, u2, u3]) = Real.sqrt 2 := by rw [dist_comm]; exact gpa
  have d1m : dist u1 (mxi V [u0, u1, u2, u3]) = Real.sqrt 2 := by rw [dist_comm]; exact gpb
  have d2m : dist u2 (mxi V [u0, u1, u2, u3]) = Real.sqrt 2 := by rw [dist_comm]; exact gpc
  have hs2p : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  have h0m : u0 ≠ mxi V [u0, u1, u2, u3] := by
    intro h
    rw [← h, dist_self] at d0m
    linarith [hs2p]
  have h1m : u1 ≠ mxi V [u0, u1, u2, u3] := by
    intro h
    rw [← h, dist_self] at d1m
    linarith [hs2p]
  have h2m : u2 ≠ mxi V [u0, u1, u2, u3] := by
    intro h
    rw [← h, dist_self] at d2m
    linarith [hs2p]
  have hvol : volume.real X = volY (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 y5 y6 := by
    rw [hX3m, volume_real_convexHull_tetra (mxi V [u0, u1, u2, u3]) u0 u1 u2,
      dm0, dm1, dm2, hy4, hy5, hy6]
    unfold volY volXf
    simp only [pow_two]
  have eq021 : ({u0, u2, u1, mxi V [u0, u1, u2, u3]} : Set V3)
      = ({u0, u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eq102 : ({u1, u0, u2, mxi V [u0, u1, u2, u3]} : Set V3)
      = ({u0, u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have eq210 : ({u2, u1, u0, mxi V [u0, u1, u2, u3]} : Set V3)
      = ({u0, u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have n021 : ¬ Collinear ℝ ({u0, u2, u1} : Set V3) := by
    have h : ({u0, u2, u1} : Set V3) = ({u0, u1, u2} : Set V3) := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h]; exact hcol3
  have n102 : ¬ Collinear ℝ ({u1, u0, u2} : Set V3) := by
    have h : ({u1, u0, u2} : Set V3) = ({u0, u1, u2} : Set V3) := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h]; exact hcol3
  have n210 : ¬ Collinear ℝ ({u2, u1, u0} : Set V3) := by
    have h : ({u2, u1, u0} : Set V3) = ({u0, u1, u2} : Set V3) := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h]; exact hcol3
  have n120 : ¬ Collinear ℝ ({u1, u2, u0} : Set V3) := by
    have h : ({u1, u2, u0} : Set V3) = ({u0, u1, u2} : Set V3) := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h]; exact hcol3
  have n201 : ¬ Collinear ℝ ({u2, u0, u1} : Set V3) := by
    have h : ({u2, u0, u1} : Set V3) = ({u0, u1, u2} : Set V3) := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h]; exact hcol3
  have n012 : ¬ Collinear ℝ ({u0, u1, u2} : Set V3) := hcol3
  have n012m : ¬ Collinear ℝ ({u0, u1, mxi V [u0, u1, u2, u3]} : Set V3) :=
    hncf u0 u1 (mxi V [u0, u1, u2, u3]) u2 hd.1
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n012m' : ¬ Collinear ℝ ({u0, u2, mxi V [u0, u1, u2, u3]} : Set V3) :=
    hncf u0 u2 (mxi V [u0, u1, u2, u3]) u1 hd.2.1
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n021m : ¬ Collinear ℝ ({u0, mxi V [u0, u1, u2, u3], u1} : Set V3) :=
    hncf u0 (mxi V [u0, u1, u2, u3]) u1 u2 h0m
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n021m' : ¬ Collinear ℝ ({u0, mxi V [u0, u1, u2, u3], u2} : Set V3) :=
    hncf u0 (mxi V [u0, u1, u2, u3]) u2 u1 h0m
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n102m : ¬ Collinear ℝ ({u1, u0, mxi V [u0, u1, u2, u3]} : Set V3) :=
    hncf u1 u0 (mxi V [u0, u1, u2, u3]) u2 (Ne.symm hd.1)
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n120m : ¬ Collinear ℝ ({u1, u2, mxi V [u0, u1, u2, u3]} : Set V3) :=
    hncf u1 u2 (mxi V [u0, u1, u2, u3]) u0 hd.2.2.2.1
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n101m : ¬ Collinear ℝ ({u1, mxi V [u0, u1, u2, u3], u0} : Set V3) :=
    hncf u1 (mxi V [u0, u1, u2, u3]) u0 u2 h1m
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n102m' : ¬ Collinear ℝ ({u1, mxi V [u0, u1, u2, u3], u2} : Set V3) :=
    hncf u1 (mxi V [u0, u1, u2, u3]) u2 u0 h1m
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n210m : ¬ Collinear ℝ ({u2, u1, mxi V [u0, u1, u2, u3]} : Set V3) :=
    hncf u2 u1 (mxi V [u0, u1, u2, u3]) u0 (Ne.symm hd.2.2.2.1)
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n201m : ¬ Collinear ℝ ({u2, u0, mxi V [u0, u1, u2, u3]} : Set V3) :=
    hncf u2 u0 (mxi V [u0, u1, u2, u3]) u1 (Ne.symm hd.2.1)
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n212m : ¬ Collinear ℝ ({u2, mxi V [u0, u1, u2, u3], u1} : Set V3) :=
    hncf u2 (mxi V [u0, u1, u2, u3]) u1 u0 h2m
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have n210m' : ¬ Collinear ℝ ({u2, mxi V [u0, u1, u2, u3], u0} : Set V3) :=
    hncf u2 (mxi V [u0, u1, u2, u3]) u0 u1 h2m
      (by intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢; tauto)
  have s0 := SOL_SOLID_TRIANGLE (a := dihV u0 u2 u1 (mxi V [u0, u1, u2, u3]))
    (b := dihV u0 u1 (mxi V [u0, u1, u2, u3]) u2)
    (c := dihV u0 (mxi V [u0, u1, u2, u3]) u2 u1) u0 u2 u1 (mxi V [u0, u1, u2, u3])
    (fun hcop => hnc (by rw [← eq021]; exact hcop)) rfl rfl rfl
  have f01 := DIHV_EQ_DIH_Y_4PT_B u0 u2 u1 (mxi V [u0, u1, u2, u3]) n021 n012m'
  have f02 := DIHV_EQ_DIH_Y_4PT_B u0 u1 (mxi V [u0, u1, u2, u3]) u2 n012m n012
  have f03 := DIHV_EQ_DIH_Y_4PT_B u0 (mxi V [u0, u1, u2, u3]) u2 u1 n021m' n021m
  rw [eq021, ← hX3u] at s0
  rw [f01, f02, f03, hy5, hy6, d0m, d1m, d2m, dm2, e21, dm1, hy4] at s0
  have s1 := SOL_SOLID_TRIANGLE (a := dihV u1 u0 u2 (mxi V [u0, u1, u2, u3]))
    (b := dihV u1 u2 (mxi V [u0, u1, u2, u3]) u0)
    (c := dihV u1 (mxi V [u0, u1, u2, u3]) u0 u2) u1 u0 u2 (mxi V [u0, u1, u2, u3])
    (fun hcop => hnc (by rw [← eq102]; exact hcop)) rfl rfl rfl
  have f11 := DIHV_EQ_DIH_Y_4PT_B u1 u0 u2 (mxi V [u0, u1, u2, u3]) n102 n102m
  have f12 := DIHV_EQ_DIH_Y_4PT_B u1 u2 (mxi V [u0, u1, u2, u3]) u0 n120m n120
  have f13 := DIHV_EQ_DIH_Y_4PT_B u1 (mxi V [u0, u1, u2, u3]) u0 u2 n101m n102m'
  rw [eq102, ← hX3u] at s1
  rw [f11, f12, f13, e10, hy4, d1m, d2m, d0m, hy5, dm0, e20, dm2] at s1
  have s2 := SOL_SOLID_TRIANGLE (a := dihV u2 u1 u0 (mxi V [u0, u1, u2, u3]))
    (b := dihV u2 u0 (mxi V [u0, u1, u2, u3]) u1)
    (c := dihV u2 (mxi V [u0, u1, u2, u3]) u1 u0) u2 u1 u0 (mxi V [u0, u1, u2, u3])
    (fun hcop => hnc (by rw [← eq210]; exact hcop)) rfl rfl rfl
  have f21 := DIHV_EQ_DIH_Y_4PT_B u2 u1 u0 (mxi V [u0, u1, u2, u3]) n210 n210m
  have f22 := DIHV_EQ_DIH_Y_4PT_B u2 u0 (mxi V [u0, u1, u2, u3]) u1 n201m n201
  have f23 := DIHV_EQ_DIH_Y_4PT_B u2 (mxi V [u0, u1, u2, u3]) u1 u0 n212m n210m'
  rw [eq210, ← hX3u] at s2
  rw [f21, f22, f23, e21, e20, d2m, d0m, d1m, e10, dm1, hy6, dm0] at s2
  have hb10 := p20g_perm_wit3 V u0 u1 u2 u3 hs hp hb
    (by intro h0; rw [← hX] at h0; exact hXne h0) u1 u0 u2 u3
    (Equiv.symm (Equiv.swap 0 1))
    (show Equiv.symm (Equiv.swap 0 1) 0 = 1 by decide)
    (show Equiv.symm (Equiv.swap 0 1) 1 = 0 by decide)
    (show Equiv.symm (Equiv.swap 0 1) 2 = 2 by decide)
    (show Equiv.symm (Equiv.swap 0 1) 3 = 3 by decide)
    (by norm_num)
    (by
      intro j hj
      rw [Equiv.symm_apply_eq]
      exact (Equiv.swap_apply_of_ne_of_ne (show j ≠ 0 by omega) (show j ≠ 1 by omega)).symm)
    (by
      rw [leftActionList, Equiv.symm_symm]
      simp [List.range_succ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne])
  have hb02 := p20g_perm_wit3 V u0 u1 u2 u3 hs hp hb
    (by intro h0; rw [← hX] at h0; exact hXne h0) u0 u2 u1 u3
    (Equiv.symm (Equiv.swap 1 2))
    (show Equiv.symm (Equiv.swap 1 2) 0 = 0 by decide)
    (show Equiv.symm (Equiv.swap 1 2) 1 = 2 by decide)
    (show Equiv.symm (Equiv.swap 1 2) 2 = 1 by decide)
    (show Equiv.symm (Equiv.swap 1 2) 3 = 3 by decide)
    (by norm_num)
    (by
      intro j hj
      rw [Equiv.symm_apply_eq]
      exact (Equiv.swap_apply_of_ne_of_ne (show j ≠ 1 by omega) (show j ≠ 2 by omega)).symm)
    (by
      rw [leftActionList, Equiv.symm_symm]
      simp [List.range_succ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne])
  have hb20 := p20g_perm_wit3 V u0 u1 u2 u3 hs hp hb
    (by intro h0; rw [← hX] at h0; exact hXne h0) u2 u0 u1 u3
    (Equiv.symm ((Equiv.swap 0 2).trans (Equiv.swap 0 1)))
    (show Equiv.symm ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) 0 = 1 by decide)
    (show Equiv.symm ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) 1 = 2 by decide)
    (show Equiv.symm ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) 2 = 0 by decide)
    (show Equiv.symm ((Equiv.swap 0 2).trans (Equiv.swap 0 1)) 3 = 3 by decide)
    (by norm_num)
    (by
      intro j hj
      rw [Equiv.symm_apply_eq, Equiv.trans_apply]
      show j = (Equiv.swap 0 1) ((Equiv.swap 0 2) j)
      rw [Equiv.swap_apply_of_ne_of_ne (show j ≠ 0 by omega) (show j ≠ 2 by omega),
        Equiv.swap_apply_of_ne_of_ne (show j ≠ 0 by omega) (show j ≠ 1 by omega)])
    (by
      rw [leftActionList, Equiv.symm_symm]
      simp [List.range_succ, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne])
  have hb12 := p20g_perm_wit3 V u0 u1 u2 u3 hs hp hb
    (by intro h0; rw [← hX] at h0; exact hXne h0) u1 u2 u0 u3
    (Equiv.symm ((Equiv.swap 1 2).trans (Equiv.swap 0 1)))
    (show Equiv.symm ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 0 = 2 by decide)
    (show Equiv.symm ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 1 = 0 by decide)
    (show Equiv.symm ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 2 = 1 by decide)
    (show Equiv.symm ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 3 = 3 by decide)
    (by norm_num)
    (by
      intro j hj
      rw [Equiv.symm_apply_eq, Equiv.trans_apply]
      show j = (Equiv.swap 0 1) ((Equiv.swap 1 2) j)
      rw [Equiv.swap_apply_of_ne_of_ne (show j ≠ 1 by omega) (show j ≠ 2 by omega),
        Equiv.swap_apply_of_ne_of_ne (show j ≠ 0 by omega) (show j ≠ 1 by omega)])
    (by
      rw [leftActionList, Equiv.symm_symm]
      simp [List.range_succ, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne])
  have hb21 := p20g_perm_wit3 V u0 u1 u2 u3 hs hp hb
    (by intro h0; rw [← hX] at h0; exact hXne h0) u2 u1 u0 u3
    (Equiv.symm (Equiv.swap 0 2))
    (show Equiv.symm (Equiv.swap 0 2) 0 = 2 by decide)
    (show Equiv.symm (Equiv.swap 0 2) 1 = 1 by decide)
    (show Equiv.symm (Equiv.swap 0 2) 2 = 0 by decide)
    (show Equiv.symm (Equiv.swap 0 2) 3 = 3 by decide)
    (by norm_num)
    (by
      intro j hj
      rw [Equiv.symm_apply_eq]
      exact (Equiv.swap_apply_of_ne_of_ne (show j ≠ 0 by omega) (show j ≠ 2 by omega)).symm)
    (by
      rw [leftActionList, Equiv.symm_symm]
      try simp [List.range_succ, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne])
  have dX01 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hVX hcol3 hVmem (a := u0) (b := u1)
    (c := u2) (d := u3) hX hb rfl
  have dX10 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hVX hcol3 hVmem (a := u1) (b := u0)
    (c := u2) (d := u3) (by rw [hb10.2]; exact hX) hb10.1
    (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have dX02 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hVX hcol3 hVmem (a := u0) (b := u2)
    (c := u1) (d := u3) (by rw [hb02.2]; exact hX) hb02.1
    (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have dX20 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hVX hcol3 hVmem (a := u2) (b := u0)
    (c := u1) (d := u3) (by rw [hb20.2]; exact hX) hb20.1
    (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have dX12 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hVX hcol3 hVmem (a := u1) (b := u2)
    (c := u0) (d := u3) (by rw [hb12.2]; exact hX) hb12.1
    (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have dX21 := p20g_dihX_edge V X u0 u1 u2 hs hp hn hVX hcol3 hVmem (a := u2) (b := u1)
    (c := u0) (d := u3) (by rw [hb21.2]; exact hX) hb21.1
    (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  have fD01 : dihX V X (u0, u1) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 := by
    rw [dX01, hy6, hy5, hy4]
    exact p20g_dihY_rev y6 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
  have fD10 : dihX V X (u1, u0) = dihY y6 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5 := by
    rw [dX10, e10, hy4, hy5]
  have fD02 : dihX V X (u0, u2) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 := by
    rw [dX02, hy5, hy6, e21]
  have fD20 : dihX V X (u2, u0) = dihY y5 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4 := by
    rw [dX20, e20, e21, hy6]
    exact p20g_dihY_rev y5 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
  have fD12 : dihX V X (u1, u2) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 := by
    rw [dX12, hy4, e10, e20]
    exact p20g_dihY_rev y4 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
  have fD21 : dihX V X (u2, u1) = dihY y4 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6 := by
    rw [dX21, e21, e20, e10]
  have hsym1 : dihX V X (u0, u1) = dihX V X (u1, u0) := by
    rw [dX01, dX10, hy6, hy5, hy4, e10]
    exact p20g_dihY_rev y6 y5 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y4
  have hsym2 : dihX V X (u2, u0) = dihX V X (u0, u2) := by
    rw [dX20, dX02, e20, e21, hy6, hy5]
    exact p20g_dihY_rev y5 y4 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6
  have hsym3 : dihX V X (u1, u2) = dihX V X (u2, u1) := by
    rw [dX12, dX21, hy4, e10, e20, e21]
    exact p20g_dihY_rev y4 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y5
  have hts : totalSolid V X = sol u0 X + sol u1 X + sol u2 X := by
    unfold totalSolid
    rw [hVX]
    exact p20g_setSum_triple _ hd.1 hd.2.1 hd.2.2.2.1
  have pEq : ∀ (p q : V3), ({p, q} : Set V3) = {q, p} := by
    intro p q
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hedges : edgeX V X =
      insert ({u1, u0} : Set V3) (insert ({u0, u2} : Set V3)
        (insert ({u2, u1} : Set V3) (∅ : Set (Set V3)))) := by
    ext e
    simp only [edgeX, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, rfl, ha, hbv, hab⟩
      have ha3 : a ∈ ({u0, u1, u2} : Set V3) := by rw [hVX] at ha; exact ha
      have hb3 : b ∈ ({u0, u1, u2} : Set V3) := by rw [hVX] at hbv; exact hbv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha3 hb3
      rcases ha3 with ha3 | ha3 | ha3 <;> rcases hb3 with hb3 | hb3 | hb3
      · exact absurd (ha3.trans hb3.symm) hab
      · exact Or.inl (by rw [ha3, hb3]; exact pEq u0 u1)
      · exact Or.inr (Or.inl (by rw [ha3, hb3]))
      · exact Or.inl (by rw [ha3, hb3])
      · exact absurd (ha3.trans hb3.symm) hab
      · exact Or.inr (Or.inr (Or.inl (by rw [ha3, hb3]; exact (pEq u2 u1).symm)))
      · exact Or.inr (Or.inl (by rw [ha3, hb3]; exact (pEq u0 u2).symm))
      · exact Or.inr (Or.inr (Or.inl (by rw [ha3, hb3])))
      · exact absurd (ha3.trans hb3.symm) hab
    · rintro (rfl | rfl | rfl | h6)
      · exact ⟨u1, u0, rfl, by rw [hVX]; simp, by rw [hVX]; simp, Ne.symm hd.1⟩
      · exact ⟨u0, u2, rfl, by rw [hVX]; simp, by rw [hVX]; simp, hd.2.1⟩
      · exact ⟨u2, u1, rfl, by rw [hVX]; simp, by rw [hVX]; simp, Ne.symm hd.2.2.2.1⟩
      · exact absurd h6 (by simp)
  refine ⟨hvol, s0, s1, s2, fD01, fD02, fD12, ?_⟩
  unfold gammaX gamma3f vol3r vol3f
  rw [hvol, hts, s0, s1, s2, hedges]
  unfold setSum
  rw [dif_pos (Set.toFinite (insert ({u1, u0} : Set V3) (insert ({u0, u2} : Set V3)
    (insert ({u2, u1} : Set V3) (∅ : Set (Set V3))))))]
  simp only [Set.Finite.toFinset_insert, Set.Finite.toFinset_singleton]
  have q1 : ({u1, u0} : Set V3) ≠ {u0, u2} :=
    p20k_pair_ne_gen (Ne.symm hd.1) (Ne.symm hd.1) hd.2.2.2.1
  have q2 : ({u1, u0} : Set V3) ≠ {u2, u1} :=
    p20k_pair_ne_gen2 (Ne.symm hd.1) hd.2.1 hd.1
  have q3 : ({u0, u2} : Set V3) ≠ {u2, u1} :=
    p20k_pair_ne_gen hd.2.1 hd.2.1 hd.1
  simp [q1, q2, q3, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.sum_insert]
  rw [p20g_edge_term_eps2 (Ne.symm hd.1) lmfun hsym1 _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u1, u0} : Set V3) = {r.1, r.2})
        ⟨(u1, u0), rfl⟩),
    p20g_edge_term_eps2 hd.2.1 lmfun hsym2 _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u0, u2} : Set V3) = {r.1, r.2})
        ⟨(u0, u2), rfl⟩),
    p20g_edge_term_eps2 (Ne.symm hd.2.2.2.1) lmfun hsym3 _
      (Classical.epsilon_spec (p := fun r : V3 × V3 => ({u2, u1} : Set V3) = {r.1, r.2})
        ⟨(u2, u1), rfl⟩),
    fD10, fD02, fD21]
  simp only [HL_2]
  rw [e10, hy5, e21]
  unfold solY
  ring

/-- HOL `HJKDESR1a_1cell` (TSKAJXY1.hl:5652): numeric seed of the chain.

PROVED (2026-10-08): the docstring's cos-Taylor route is avoidable —
sin(1/3) < 1/3 gives arccos(1/3) ≤ π/2 - 1/3, hence sol0 ≤ π/2 - 1; with
Mathlib's certified π bounds (3.14 < π < 3.15) the chain 4π² >
(20π+6)·sol0 reduces to the everywhere-negative quadratic 6π² - 17π - 6. -/
theorem HJKDESR1a_1cell : 0 < 8 * Real.pi * Real.sqrt 2 / 3 - 8 * mm1 := by

  have hpi1 : (3.14:ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < 3.15 := Real.pi_lt_d2
  have ha : Real.arccos (1 / 3) ≤ Real.pi / 2 - 1 / 3 := by
    have hsin : Real.sin (1 / 3) ≤ 1 / 3 := le_of_lt (Real.sin_lt (by norm_num))
    have hcw : Real.cos (Real.pi / 2 - 1 / 3) = Real.sin (1 / 3) :=
      Real.cos_pi_div_two_sub (1 / 3)
    have hstep : Real.arccos (1 / 3)
        ≤ Real.arccos (Real.cos (Real.pi / 2 - 1 / 3)) :=
      Real.arccos_le_arccos (hcw.trans_le hsin)
    rw [Real.arccos_cos (by linarith) (by linarith)] at hstep
    exact hstep
  have hsol : sol0 ≤ Real.pi / 2 - 1 := by
    have h0 : sol0 = 3 * Real.arccos (1 / 3) - Real.pi := rfl
    linarith
  have htau : 0 < tau0 := by
    have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
    linarith
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8:ℝ) = 4 * 2 from by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have key : 0 < Real.pi * tau0 - 6 * sol0 := by
    have h1 : Real.pi * tau0 - 6 * sol0
        = 4 * Real.pi ^ 2 - (20 * Real.pi + 6) * sol0 := by
      have h0 : tau0 = 4 * Real.pi - 20 * sol0 := rfl
      rw [h0]
      ring
    rw [h1]
    have hpos : (0:ℝ) ≤ 20 * Real.pi + 6 := by positivity
    have h2 : (4:ℝ) * Real.pi ^ 2
        > (20 * Real.pi + 6) * (Real.pi / 2 - 1) := by
      have hq : (6:ℝ) * Real.pi ^ 2 - 17 * Real.pi - 6 < 0 := by
        nlinarith [hpi2, hpi1]
      linarith
    have h3 : (20 * Real.pi + 6) * (Real.pi / 2 - 1)
        ≥ (20 * Real.pi + 6) * sol0 := mul_le_mul_of_nonneg_left hsol hpos
    linarith
  have hmm1 : mm1 = sol0 * Real.sqrt 8 / tau0 := rfl
  rw [hmm1, h8]
  have e1 : 8 * Real.pi * Real.sqrt 2 / 3
      - 8 * (sol0 * (2 * Real.sqrt 2) / tau0)
      = 8 * Real.sqrt 2 / (3 * tau0) * (Real.pi * tau0 - 6 * sol0) := by
    field_simp
    ring
  rw [e1]
  refine mul_pos ?_ key
  positivity

/-! ## Support-lemma bank (generic forms of the hub's ~206 inlined
SET_RULE facts; private + proved) -/

private theorem p20_memPair {α : Type*} {x a b : α} :
    x ∈ ({a, b} : Set α) ↔ x = a ∨ x = b := by
  simp

private theorem p20_memTriple {α : Type*} {x a b c : α} :
    x ∈ ({a, b, c} : Set α) ↔ x = a ∨ x = b ∨ x = c := by
  simp

private theorem p20_memQuadruple {α : Type*} {x a b c d : α} :
    x ∈ ({a, b, c, d} : Set α) ↔ x = a ∨ x = b ∨ x = c ∨ x = d := by
  simp

private theorem p20_memQuintuple {α : Type*} {x a b c d e : α} :
    x ∈ ({a, b, c, d, e} : Set α) ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e := by
  simp

private theorem p20_memSextuple {α : Type*} {x a b c d e f : α} :
    x ∈ ({a, b, c, d, e, f} : Set α) ↔
      x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e ∨ x = f := by
  simp

private theorem p20_four_in_nats : (4 : ℕ) ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by simp

private theorem p20_three_in_nats : (3 : ℕ) ∈ ({0, 1, 2, 3, 4} : Set ℕ) := by simp

private theorem p20_three_in_twothree : (3 : ℕ) ∈ ({2, 3} : Set ℕ) := by simp

private theorem p20_pair_comm {α : Type*} (a b : α) : ({a, b} : Set α) = {b, a} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_dedup12 {α : Type*} (a b c : α) :
    ({a, a, b, c} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_dedup13 {α : Type*} (a b c : α) :
    ({a, b, a, c} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_dedup14 {α : Type*} (a b c : α) :
    ({a, b, c, a} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_dedup23 {α : Type*} (a b c : α) :
    ({a, b, b, c} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_dedup24 {α : Type*} (a b c : α) :
    ({a, b, c, b} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_dedup34 {α : Type*} (a b c : α) :
    ({a, b, c, c} : Set α) = {a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_swap12 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {b, a, c, d} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_swap13 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {c, b, a, d} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_swap14 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {d, b, c, a} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_swap23 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {a, c, b, d} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_swap24 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {a, d, c, b} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_swap34 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {a, b, d, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_rot {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {b, c, d, a} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_perm4_rotBack {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Set α) = {d, a, b, c} := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_union_single {α : Type*} (a b c d : α) :
    ({a, b, c} : Set α) ∪ {d} = ({a, b, c, d} : Set α) := by
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private theorem p20_member_subset {α : Type*} {a : α} {t : Set α}
    (h : ∃ s : Set α, a ∈ s ∧ s ⊆ t) : a ∈ t := by
  obtain ⟨s, ha, hst⟩ := h
  exact hst ha

private theorem p20_subset_antisymm {α : Type*} {A B : Set α} (h1 : A ⊆ B)
    (h2 : B ⊆ A) : A = B := Subset.antisymm h1 h2

private theorem p20_inter_subset_right {α : Type*} (a s : Set α) :
    a ∩ s ⊆ s := Set.inter_subset_right

private theorem p20_inter_subset_inter_left {α : Type*} {s t : Set α} (c : Set α)
    (h : s ⊆ t) : s ∩ c ⊆ t ∩ c := Set.inter_subset_inter_left c h

private theorem p20_inter_distrib_left {α : Type*} (a b c : Set α) :
    a ∩ (b ∪ c) = (a ∩ b) ∪ (a ∩ c) := Set.inter_union_distrib_left a b c

private theorem p20_inter_comm {α : Type*} (a b : Set α) : a ∩ b = b ∩ a :=
  Set.inter_comm a b

private theorem p20_disjoint_sing_triple (v0 v1 v2 v3 : V3) :
    ({v0} : Set V3) ∩ {v1, v2, v3} = ∅ ↔
      ¬(v0 = v1 ∨ v0 = v2 ∨ v0 = v3) := by
  constructor
  · intro h heq
    have hm : v0 ∈ ({v0} : Set V3) ∩ {v1, v2, v3} := by
      rcases heq with heq | heq | heq <;>
        exact Set.mem_inter (by simp) (by rw [heq]; simp)
    rw [h] at hm
    exact absurd hm (by simp)
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx0, hx2⟩ := hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2
    exact h (hx0 ▸ hx2)

private theorem p20_quad_subset (V : Set V3) (u0 u1 u2 u3 : V3) :
    u0 ∈ V ∧ u1 ∈ V ∧ u2 ∈ V ∧ u3 ∈ V ↔ ({u0, u1, u2, u3} : Set V3) ⊆ V := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ x hx
    rcases p20_memQuadruple.mp hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h (by simp), h (by simp), h (by simp), h (by simp)⟩
