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

@[expose] public section

/-!
# Marchal Cells: Null-Boundary Coordinate Kit and `mcell {0,2} ∩ mcell 3` (`SLTSTLO.hl`, Part 2)

Port of Flyspeck `packing/SLTSTLO.hl` (Part 2):
* Shared affine/linear coordinate uniqueness framework (`p13t_li_triple`,
  `p13t_hull_ky5`, `p13t_omega_coords_unique`, `p13t_circ2_notMem_aff_pair`).
* Proof that `mcell 2 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell2_mcell3_subset_Z`) and
  `mcell 0 ∩ mcell 3 ⊆ sltZ` (`p13t_mcell0_mcell3_subset_Z`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

/-! ## shared affine/linear framework for B8c-e -/

/-- Uniqueness of affine coordinates in a 4-point basis, phrased through
linear independence of the three differences from the fourth point. -/
private theorem p13t_aff_coords_unique {a b c d p : V3}
    (hli : LinearIndependent ℝ ![a - d, b - d, c - d])
    {k1 k2 k3 k4 m1 m2 m3 m4 : ℝ}
    (hsum : k1 + k2 + k3 + k4 = 1)
    (hsum' : m1 + m2 + m3 + m4 = 1)
    (hp : p = k1 • a + k2 • b + k3 • c + k4 • d)
    (hp' : p = m1 • a + m2 • b + m3 • c + m4 • d) :
    k1 = m1 ∧ k2 = m2 ∧ k3 = m3 ∧ k4 = m4 := by
  have h0 : (k1 - m1) • a + (k2 - m2) • b + (k3 - m3) • c + (k4 - m4) • d = 0 := by
    have hsub : (k1 • a + k2 • b + k3 • c + k4 • d) -
        (m1 • a + m2 • b + m3 • c + m4 • d) = 0 := by
      rw [← hp, ← hp', sub_self]
    calc (k1 - m1) • a + (k2 - m2) • b + (k3 - m3) • c + (k4 - m4) • d
        = (k1 • a + k2 • b + k3 • c + k4 • d) -
          (m1 • a + m2 • b + m3 • c + m4 • d) := by module
      _ = 0 := hsub
  have hsumdiff : (k1 - m1) + (k2 - m2) + (k3 - m3) + (k4 - m4) = 0 := by linarith
  have hrel : (k1 - m1) • (a - d) + (k2 - m2) • (b - d) + (k3 - m3) • (c - d) = 0 := by
    calc (k1 - m1) • (a - d) + (k2 - m2) • (b - d) + (k3 - m3) • (c - d)
        = ((k1 - m1) • a + (k2 - m2) • b + (k3 - m3) • c + (k4 - m4) • d)
          - ((k1 - m1) + (k2 - m2) + (k3 - m3) + (k4 - m4)) • d := by module
      _ = 0 := by rw [h0, hsumdiff, zero_smul, sub_zero]
  have hw : (∑ i : Fin 3, (![k1 - m1, k2 - m2, k3 - m3] : Fin 3 → ℝ) i •
      (![a - d, b - d, c - d] : Fin 3 → V3) i) = 0 := by
    rw [Fin.sum_univ_three]
    simpa using hrel
  have hz := (Fintype.linearIndependent_iff.mp hli) ![k1 - m1, k2 - m2, k3 - m3] hw
  have h1 : k1 - m1 = 0 := by simpa using hz 0
  have h2 : k2 - m2 = 0 := by simpa using hz 1
  have h3 : k3 - m3 = 0 := by simpa using hz 2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Inserting a point outside the affine span raises the affine dimension by
one (copy of PA6's private `p6_affDim_insert`). -/
private theorem p13t_affDim_insert (S : Set V3) (y : V3) (hne : S.Nonempty)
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


/-- Monotonicity of the Voronoi list in the defining list's point set. -/
theorem p13t_voronoiList_mono {V : Set V3} {vl ul : List V3}
    (h : setOfList vl ⊆ setOfList ul) : voronoiList V ul ⊆ voronoiList V vl := by
  intro x hx
  rw [voronoiList, voronoiSet, Set.mem_sInter] at hx ⊢
  intro s hs
  obtain ⟨v, hv, rfl⟩ := hs
  exact hx (voronoiClosed V v) ⟨v, h hv, rfl⟩

/-- In a `barV V 2 [a,b,c]` list the three points are pairwise distinct
(set-equality of Voronoi lists forces equal affine dimensions). -/
theorem p13t_barV2_ne (V : Set V3) (a b c : V3) (hb : barV V 2 [a,b,c]) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hv3 : voronoiNondg V [a,b,c] := hb.2 [a,b,c] ⟨⟨[], by simp⟩, by simp⟩
  have h3 : affDim (voronoiList V [a,b,c]) + 3 = 4 := hv3.2.2
  have hv2 : voronoiNondg V [a,b] := hb.2 [a,b] ⟨⟨[c], rfl⟩, by simp⟩
  have h2 : affDim (voronoiList V [a,b]) + 2 = 4 := hv2.2.2
  have hv1 : voronoiNondg V [a] := hb.2 [a] ⟨⟨[b,c], rfl⟩, by simp⟩
  have h1 : affDim (voronoiList V [a]) + 1 = 4 := hv1.2.2
  have hset1 : setOfList [a,a] = setOfList [a] := by ext x; simp [setOfList]; try tauto
  have hset2 : setOfList [a,b,a] = setOfList [a,b] := by ext x; simp [setOfList]; try tauto
  have hset3 : setOfList [a,b,b] = setOfList [a,b] := by ext x; simp [setOfList]; try tauto
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst he
    have hset : voronoiList V [a,a] = voronoiList V [a] := by
      unfold voronoiList; rw [hset1]
    rw [hset] at h2
    omega
  · intro he
    subst he
    have hset : voronoiList V [a,b,a] = voronoiList V [a,b] := by
      unfold voronoiList; rw [hset2]
    rw [hset] at h3
    omega
  · intro he
    subst he
    have hset : voronoiList V [a,b,b] = voronoiList V [a,b] := by
      unfold voronoiList; rw [hset3]
    rw [hset] at h3
    omega

/-- `s2 = omegaListN .. 2` is the circumcenter of the triangle. -/
theorem p13t_omega2_cc (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hbar2 : barV V 2 [u0,u1,u2]) (h2lt : hl [u0,u1,u2] < Real.sqrt 2) :
    omegaListN V [u0,u1,u2,u3] 2 = circumcenter (setOfList [u0,u1,u2]) := by
  rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
  exact XNHPWAB1 V [u0,u1,u2] 2 hp hbar2 h2lt

/-- Distance from `u0` to `omegaListN .. 2` is the triangle circumradius. -/
theorem p13t_omega2_dist (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hbar2 : barV V 2 [u0,u1,u2]) (h2lt : hl [u0,u1,u2] < Real.sqrt 2) :
    dist u0 (omegaListN V [u0,u1,u2,u3] 2) = hl [u0,u1,u2] := by
  rw [p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt]
  have h := HL_EQ_DIST0 V 2 [u0,u1,u2] hp hbar2
  rw [show hdV [u0,u1,u2] = u0 from rfl] at h
  calc dist u0 (circumcenter (setOfList [u0,u1,u2]))
      = dist (circumcenter (setOfList [u0,u1,u2])) u0 := dist_comm ..
    _ = hl [u0,u1,u2] := h.symm

/-- A point of the triangle's Voronoi list farther from `u0` than the
circumradius cannot lie in the triangle's affine hull. -/
theorem p13t_notMem_aff_of_vor (V : Set V3) (u0 u1 u2 : V3) (x : V3)
    (hp : Packing V) (hbar2 : barV V 2 [u0,u1,u2])
    (hxvor : x ∈ voronoiList V [u0,u1,u2])
    (hxfar : hl [u0,u1,u2] < dist u0 x) :
    x ∉ (affineSpan ℝ ({u0,u1,u2} : Set V3) : Set V3) := by
  intro hmem
  have hset : ({u0,u1,u2} : Set V3) = setOfList [u0,u1,u2] := by ext x; simp [setOfList]
  have hmem' : x ∈ (affineSpan ℝ (setOfList [u0,u1,u2]) : Set V3) := by
    rwa [hset] at hmem
  have hperp := MHFTTZN4 V [u0,u1,u2] 2 x x hp hbar2
    (subset_affineSpan ℝ _ hxvor) hmem'
  have hxcc : x = circumcenter (setOfList [u0,u1,u2]) := by
    have hz : inner ℝ (x - circumcenter (setOfList [u0,u1,u2]))
        (x - circumcenter (setOfList [u0,u1,u2])) = 0 := by
      rw [inner_eq_dot]; exact hperp
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hd : dist u0 x = hl [u0,u1,u2] := by
    rw [hxcc]
    have h := HL_EQ_DIST0 V 2 [u0,u1,u2] hp hbar2
    rw [show hdV [u0,u1,u2] = u0 from rfl] at h
    calc dist u0 (circumcenter (setOfList [u0,u1,u2]))
        = dist (circumcenter (setOfList [u0,u1,u2])) u0 := dist_comm ..
      _ = hl [u0,u1,u2] := h.symm
  linarith


/-- Linear independence of the three differences for four points of which the
last is outside the affine hull of the first three. -/
theorem p13t_li_triple (u0 u1 u2 s : V3)
    (hdim3 : affDim ({u0,u1,u2} : Set V3) = 2)
    (hsnot : s ∉ (affineSpan ℝ ({u0,u1,u2} : Set V3) : Set V3))
    (hu02 : u0 ≠ u2) (hu12 : u1 ≠ u2) (hs2 : s ≠ u2) (hu01 : u0 ≠ u1)
    (hs0 : u0 ≠ s) (hs1 : u1 ≠ s) :
    LinearIndependent ℝ ![u0 - u2, u1 - u2, s - u2] := by
  have hcard : (Nat.card ({u0,u1,u2,s} : Set V3) : ℤ)
      ≤ affDim ({u0,u1,u2,s} : Set V3) + 1 := by
    have hnat : Nat.card ({u0,u1,u2,s} : Set V3) ≤ 4 := by
      have hE : ({u0,u1,u2,s} : Set V3) = (({u0,u1,u2,s} : Finset V3) : Set V3) := by
        ext x; simp
      rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
      have hsub : ({u0,u1,u2,s} : Finset V3) ⊆ ([u0,u1,u2,s] : List V3).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
          List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        tauto
      calc ({u0,u1,u2,s} : Finset V3).card
          ≤ ([u0,u1,u2,s] : List V3).toFinset.card := Finset.card_le_card hsub
        _ ≤ ([u0,u1,u2,s] : List V3).length := List.toFinset_card_le _
        _ = 4 := rfl
    have hd4 : affDim ({u0,u1,u2,s} : Set V3) = 3 := by
      have hins : ({u0,u1,u2,s} : Set V3) = insert s ({u0,u1,u2} : Set V3) := by
        ext x; simp; tauto
      rw [hins, p13t_affDim_insert _ _ ⟨u0, by simp⟩ hsnot, hdim3]
      norm_num
    rw [hd4]
    omega
  have hfin : ({u0,u1,u2,s} : Set V3).Finite := by simp
  have hind4 : ¬affineDependent ({u0,u1,u2,s} : Set V3) :=
    p6_affdep_of_dim _ hfin hcard
  have hliSet := AFFINE_INDEPENDENT_IMP_INDEPENDENT ({u0,u1,u2,s} : Set V3) hind4 u2
    (by simp)
  let e : Fin 3 ↪ {y // y ∈ ({u0,u1,u2,s} : Set V3) \ {u2}} :=
  { toFun := fun i =>
      match i with
      | 0 => ⟨u0, by simp [hu02]⟩
      | 1 => ⟨u1, by simp [hu12]⟩
      | 2 => ⟨s, by simp [hs2]⟩
    inj' := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have h : u0 = u1 := by simpa using congrArg Subtype.val hij
        exact hu01 h
      · exfalso
        have h : u0 = s := by simpa using congrArg Subtype.val hij
        exact hs0 h
      · exfalso
        have h : u1 = u0 := by simpa using congrArg Subtype.val hij
        exact hu01 h.symm
      · rfl
      · exfalso
        have h : u1 = s := by simpa using congrArg Subtype.val hij
        exact hs1 h
      · exfalso
        have h : s = u0 := by simpa using congrArg Subtype.val hij
        exact hs0 h.symm
      · exfalso
        have h : s = u1 := by simpa using congrArg Subtype.val hij
        exact hs1 h.symm
      · rfl }
  have hcomp := hliSet.comp e e.injective
  have hfun : ((fun y : {y // y ∈ ({u0,u1,u2,s} : Set V3) \ {u2}} =>
      (y : V3) - u2) ∘ e) = ![u0 - u2, u1 - u2, s - u2] := by
    funext i; fin_cases i <;> rfl
  rwa [hfun] at hcomp

/-- Affine coordinates from linear independence of the differences from
the base point `c`: if a linear combination of `{a,b,c,d}` with zero
coefficient sum vanishes, then all coefficients vanish. -/
private theorem p13t_aff_eq_zero {a b c d : V3}
    (hli : LinearIndependent ℝ ![a - c, b - c, d - c])
    {A B C D : ℝ} (hsum : A + B + C + D = 0)
    (h : A • a + B • b + C • c + D • d = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have hrel : A • (a - c) + B • (b - c) + D • (d - c) = 0 := by
    calc A • (a - c) + B • (b - c) + D • (d - c)
        = (A • a + B • b + C • c + D • d) - (A + B + C + D) • c := by
          module
      _ = 0 := by rw [h, hsum, zero_smul, sub_zero]
  have hw : (∑ i : Fin 3, (![A, B, D] : Fin 3 → ℝ) i •
      (![a - c, b - c, d - c] : Fin 3 → V3) i) = 0 := by
    rw [Fin.sum_univ_three]
    simpa using hrel
  have hz := (Fintype.linearIndependent_iff.mp hli) ![A, B, D] hw
  have hA : A = 0 := by simpa using hz 0
  have hB : B = 0 := by simpa using hz 1
  have hD : D = 0 := by simpa using hz 2
  exact ⟨hA, hB, by linarith, hD⟩

/-- Swap of the base point in a linear independence statement for three
differences: `![a-c,b-c,d-c]` independent implies `![a-d,b-d,c-d]`
independent.  (The change of basis is `a-d = (a-c)-(d-c)`, etc.) -/
theorem p13t_li_base_swap {a b c d : V3}
    (hli : LinearIndependent ℝ ![a - c, b - c, d - c]) :
    LinearIndependent ℝ ![a - d, b - d, c - d] := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg
  have hg' : g 0 • (a - d) + g 1 • (b - d) + g 2 • (c - d) = 0 := by
    rw [Fin.sum_univ_three] at hg
    simpa using hg
  have hrel : g 0 • (a - c) + g 1 • (b - c) + (-(g 0) - g 1 - g 2) • (d - c)
      = 0 := by
    have hexp : g 0 • (a - c) + g 1 • (b - c) + (-(g 0) - g 1 - g 2) • (d - c)
        = g 0 • (a - d) + g 1 • (b - d) + g 2 • (c - d) := by
      module
    rw [hexp]; exact hg'
  have hw : (∑ i : Fin 3,
      (![g 0, g 1, -(g 0) - g 1 - g 2] : Fin 3 → ℝ) i •
        (![a - c, b - c, d - c] : Fin 3 → V3) i) = 0 := by
    rw [Fin.sum_univ_three]
    simpa using hrel
  have hz := hli ![g 0, g 1, -(g 0) - g 1 - g 2] hw
  have h0 : g 0 = 0 := by simpa using hz 0
  have h1 : g 1 = 0 := by simpa using hz 1
  have h2 : g 2 = 0 := by
    have hz2 := hz 2
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hz2
    linarith
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- HOL `CONVEX_HULL_KY_LEMMA_5` (marchal2.hl:3536), affine-coordinate
form.  If `{a,b,c,d}` is affinely independent (LI of the differences from
`d`), `x ∈ hull{a,b,c}` lies off the line `ab`, and `d ∈ [x,y]`, then
`hull{a,b,c,d} ∩ hull{a,b,x,y} ⊆ hull{a,b,x,d}`. -/
theorem p13t_hull_ky5 (a b c d x y p : V3)
    (hli : LinearIndependent ℝ ![a - d, b - d, c - d])
    (hdx : d ≠ x)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set V3))
    (hxab : x ∉ (affineSpan ℝ ({a, b} : Set V3) : Set V3))
    (hseg : d ∈ segment ℝ x y)
    (hpd : p ∈ convexHull ℝ ({a, b, c, d} : Set V3))
    (hpxy : p ∈ convexHull ℝ ({a, b, x, y} : Set V3)) :
    p ∈ convexHull ℝ ({a, b, x, d} : Set V3) := by
  have hx4 : x ∈ convexHull ℝ ({a, b, c, c} : Set V3) := by
    rw [show ({a, b, c, c} : Set V3) = {a, b, c} from by ext z; simp]
    exact hx
  rw [CONVEX_HULL_4] at hx4
  obtain ⟨νa, νb, νc, νc', hνa, hνb, hνc, hνc', hνsum, hxeq⟩ := hx4
  have hxrepr : x = νa • a + νb • b + (νc + νc') • c := by
    rw [hxeq]; module
  rw [CONVEX_HULL_4] at hpxy
  obtain ⟨lA, lB, lX, lY, hlA, hlB, hlX, hlY, hlsum, hpeq⟩ := hpxy
  rw [mem_segment_iff_div] at hseg
  obtain ⟨α, β, hα, hβ, hαβ, hdiv⟩ := hseg
  set τ : ℝ := α / (α + β) with hτdef
  set η : ℝ := β / (α + β) with hηdef
  have hτ0 : 0 ≤ τ := by rw [hτdef]; positivity
  have hη0 : 0 ≤ η := by rw [hηdef]; positivity
  have hτη : τ + η = 1 := by
    rw [hτdef, hηdef, ← add_div]
    field_simp
  have hηpos : 0 < η := by
    rcases lt_or_eq_of_le hη0 with h | h
    · exact h
    · exfalso
      have hηz : η = 0 := h.symm
      have hβ0 : β = 0 := by
        have hzero : β / (α + β) = 0 := by
          rw [← hηdef]; exact hηz
        rcases div_eq_zero_iff.mp hzero with h' | h'
        · exact h'
        · linarith
      have hτ1 : τ = 1 := by linarith [hτη, hηz]
      apply hdx
      calc d = τ • x + η • y := hdiv.symm
        _ = x := by rw [hτ1, hηz, one_smul, zero_smul, add_zero]
  have hyeq : y = η⁻¹ • (d - τ • x) := by
    have h1 : τ • x + η • y = d := hdiv
    have h2 : η • y = d - τ • x := by rw [← h1]; abel
    rw [← h2, smul_smul, inv_mul_cancel₀ (ne_of_gt hηpos), one_smul]
  have hy1 : lY * η⁻¹ = lY / η := by rw [div_eq_mul_inv]
  have hy2 : lY * η⁻¹ * τ = lY * τ / η := by rw [div_eq_mul_inv]; ring
  set μx : ℝ := lX - lY * τ / η with hμxdef
  have hp1 : p = lA • a + lB • b + μx • x + (lY / η) • d := by
    rw [hpeq, hyeq, hμxdef, smul_smul, smul_sub, smul_smul, hy2, hy1]
    module
  have hsumμ : lA + lB + μx + lY / η = 1 := by
    have h1 : lY / η + -(lY * τ / η) = lY := by
      have h2 : lY / η + -(lY * τ / η) = lY * (1 - τ) / η := by ring
      rw [h2, show 1 - τ = η from by linarith [hτη]]
      exact mul_div_cancel_right₀ lY (ne_of_gt hηpos)
    rw [hμxdef]
    linarith
  rw [CONVEX_HULL_4] at hpd
  obtain ⟨κa, κb, κc, κd, hκa, hκb, hκc, hκd, hκsum, hκeq⟩ := hpd
  have hp2 : p = (lA + μx * νa) • a + (lB + μx * νb) • b
      + (μx * (νc + νc')) • c + (lY / η) • d := by
    rw [hp1, hxrepr]
    module
  have hsum2 : (lA + μx * νa) + (lB + μx * νb) + (μx * (νc + νc'))
      + (lY / η) = 1 := by
    have h1 : (lA + μx * νa) + (lB + μx * νb) + (μx * (νc + νc'))
        + (lY / η)
        = (lA + lB + μx + lY / η) + μx * (νa + νb + νc + νc' - 1) := by
      ring
    rw [h1, hsumμ, hνsum]; ring
  have hcoef := p13t_aff_coords_unique hli hsum2 hκsum hp2 hκeq
  have hμν : μx * (νc + νc') = κc := hcoef.2.2.1
  have hνcpos : 0 < νc + νc' := by
    rcases lt_or_eq_of_le (add_nonneg hνc hνc') with h | h
    · exact h
    · exfalso
      apply hxab
      have hνcz : νc = 0 := by linarith
      have hνc'z : νc' = 0 := by linarith
      have hab : x = νa • a + νb • b := by
        rw [hxrepr, hνcz, hνc'z]
        simp
      have hsumab : νa + νb = 1 := by linarith [hνsum, hνcz, hνc'z]
      have hmem : x ∈ convexHull ℝ ({a, b} : Set V3) := by
        rw [convexHull_pair]
        exact ⟨νa, νb, hνa, hνb, hsumab, hab.symm⟩
      exact convexHull_subset_affineSpan _ hmem
  have hμx0 : 0 ≤ μx := by
    have hprod : 0 ≤ μx * (νc + νc') := by
      rw [hμν]; exact hκc
    exact nonneg_of_mul_nonneg_left hprod hνcpos
  rw [CONVEX_HULL_4]
  exact ⟨lA, lB, μx, lY / η, hlA, hlB, hμx0, div_nonneg hlY hηpos.le,
    hsumμ, hp1⟩

/-- Affine-coordinate uniqueness in the omega basis `{u0,s1,s2,s3}`, where
`s1` is the midpoint of `u0,u1` and `s2` has a nonzero `u2` coordinate
(`{u0,u1,u2,s3}` being affinely independent).  The matrices are triangular
after substituting `s1 = (u0+u1)/2` and `s2 = m0 u0 + m1 u1 + m2 u2`. -/
theorem p13t_omega_coords_unique {u0 u1 u2 s1 s2 s3 p : V3}
    (hli : LinearIndependent ℝ ![u0 - u2, u1 - u2, s3 - u2])
    (hs1 : s1 = midpoint ℝ u0 u1)
    {m0 m1 m2 : ℝ} (hm2 : m2 ≠ 0) (hmsum : m0 + m1 + m2 = 1)
    (hs2 : s2 = m0 • u0 + m1 • u1 + m2 • u2)
    {k0 k1 k2 k3 l0 l1 l2 l3 : ℝ}
    (hsumk : k0 + k1 + k2 + k3 = 1)
    (hsuml : l0 + l1 + l2 + l3 = 1)
    (hpk : p = k0 • u0 + k1 • s1 + k2 • s2 + k3 • s3)
    (hpl : p = l0 • u0 + l1 • s1 + l2 • s2 + l3 • s3) :
    k0 = l0 ∧ k1 = l1 ∧ k2 = l2 ∧ k3 = l3 := by
  have hrel : (k0 - l0) • u0 + (k1 - l1) • s1 + (k2 - l2) • s2
      + (k3 - l3) • s3 = 0 := by
    calc (k0 - l0) • u0 + (k1 - l1) • s1 + (k2 - l2) • s2 + (k3 - l3) • s3
        = (k0 • u0 + k1 • s1 + k2 • s2 + k3 • s3)
          - (l0 • u0 + l1 • s1 + l2 • s2 + l3 • s3) := by module
      _ = 0 := by rw [← hpk, ← hpl, sub_self]
  have hs1half : s1 = (1/2 : ℝ) • u0 + (1/2 : ℝ) • u1 := by
    rw [hs1, midpoint_eq_smul_add, show (⅟(2:ℝ)) = (1/2:ℝ) from by norm_num]
    module
  have hsub : (k0 - l0) • u0 + (k1 - l1) • s1 + (k2 - l2) • s2
      + (k3 - l3) • s3
      = ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0) • u0
        + ((k1 - l1) / 2 + (k2 - l2) * m1) • u1
        + ((k2 - l2) * m2) • u2 + (k3 - l3) • s3 := by
    rw [hs1half, hs2]
    module
  have hrel' : ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0) • u0
      + ((k1 - l1) / 2 + (k2 - l2) * m1) • u1
      + ((k2 - l2) * m2) • u2 + (k3 - l3) • s3 = 0 := by
    rw [← hsub]; exact hrel
  have hsum0 : ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0)
      + ((k1 - l1) / 2 + (k2 - l2) * m1) + ((k2 - l2) * m2) + (k3 - l3) = 0 := by
    have h1 : ((k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0)
        + ((k1 - l1) / 2 + (k2 - l2) * m1) + ((k2 - l2) * m2) + (k3 - l3)
        = (k0 - l0) + (k1 - l1) + (k2 - l2) * (m0 + m1 + m2) + (k3 - l3) := by
      ring
    rw [h1, hmsum, mul_one]
    linarith
  have hzero := p13t_aff_eq_zero hli hsum0 hrel'
  obtain ⟨hA, hB, hC, hD⟩ := hzero
  have h2eq : k2 = l2 := by
    have hC' : (k2 - l2) * m2 = 0 := hC
    rcases mul_eq_zero.mp hC' with h | h
    · linarith
    · exact absurd h hm2
  have h1eq : k1 = l1 := by
    have hB' : (k1 - l1) / 2 + (k2 - l2) * m1 = 0 := hB
    rw [h2eq, sub_self, zero_mul, add_zero] at hB'
    linarith
  have h3eq : k3 = l3 := by linarith
  have h0eq : k0 = l0 := by
    have hA' : (k0 - l0) + (k1 - l1) / 2 + (k2 - l2) * m0 = 0 := hA
    rw [h1eq, h2eq] at hA'
    ring_nf at hA'
    linarith
  exact ⟨h0eq, h1eq, h2eq, h3eq⟩

/-- The circumcenter of a triangle `{u0,u1,u2}` is not on the line `u0u1`
when its circumradius strictly exceeds the half-length of `u0u1`. -/
theorem p13t_circ2_notMem_aff_pair (V : Set V3) (u0 u1 u2 : V3)
    (hp : Packing V) (hbar2 : barV V 2 [u0, u1, u2])
    (hlt : hl [u0, u1, u2] < Real.sqrt 2) (hu01 : u0 ≠ u1) :
    circumcenter (setOfList [u0, u1, u2]) ∉
      (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
  intro hmem
  obtain ⟨c, hc⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq
    (p := circumcenter (setOfList [u0, u1, u2]))
    (p₁ := u0) (p₂ := u1)).mp hmem
  have hc' : circumcenter (setOfList [u0, u1, u2])
      = (1 - c) • u0 + c • u1 := by
    rw [← hc, AffineMap.lineMap_apply_module]
  set cc := circumcenter (setOfList [u0, u1, u2]) with hccdef
  have hd0 := HL_PROPERTIES V [u0, u1, u2] 2 hp hbar2 u0 (by simp [setOfList])
  have hd1 := HL_PROPERTIES V [u0, u1, u2] 2 hp hbar2 u1 (by simp [setOfList])
  have hdpos : 0 < dist u1 u0 := dist_pos.mpr (Ne.symm hu01)
  have e0 : dist cc u0 = |c| * dist u1 u0 := by
    rw [hc', dist_eq_norm]
    have he : (1 - c) • u0 + c • u1 - u0 = c • (u1 - u0) := by module
    rw [he, norm_smul, Real.norm_eq_abs]
    rw [show dist u1 u0 = ‖u1 - u0‖ from dist_eq_norm u1 u0]
  have e1 : dist cc u1 = |1 - c| * dist u1 u0 := by
    rw [hc', dist_eq_norm]
    have he : (1 - c) • u0 + c • u1 - u1 = (1 - c) • (u0 - u1) := by module
    have he2 : (1 - c) • (u0 - u1) = -((1 - c) • (u1 - u0)) := by module
    rw [he, he2, norm_neg, norm_smul, Real.norm_eq_abs]
    rw [show dist u1 u0 = ‖u1 - u0‖ from dist_eq_norm u1 u0]
  have habs : |c| = |1 - c| := by
    have h1 : dist cc u0 = dist cc u1 := by rw [hd0, hd1]
    rw [e0, e1] at h1
    exact mul_right_cancel₀ (ne_of_gt hdpos) h1
  have hc12 : c = 1/2 := by
    rcases abs_eq_abs.mp habs with h | h
    · linarith
    · linarith
  have hd : dist cc u0 = hl [u0, u1] := by
    rw [e0, hc12]
    rw [show |(1/2:ℝ)| = 1/2 from by norm_num]
    rw [p13_hl_pair u0 u1, dist_comm u1 u0]
    ring
  have hstrict : hl [u0, u1] < hl [u0, u1, u2] := by
    have h4 := XNHPWAB4 V [u0, u1, u2] 2 hp hbar2 hlt 1 2
      (by norm_num) (by norm_num)
    rwa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1,
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u2).1] at h4
  have h2eq : hl [u0, u1] = hl [u0, u1, u2] := by rw [← hd, hd0]
  linarith

/-- (2,3): `mcell2 ∩ mcell3` off `Z` lands in `B4 = aff{u0,u1,mxi}`. -/
theorem p13t_mcell2_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h2 : p ∈ mcell 2 V ul) (h3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 2 V [u0, u1, u2, u3]).2.2.1] at h2
  rw [(MCELL_EXPLICIT 3 V [u0, u1, u2, u3]).2.2.2.1] at h3
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hcond2 : hl (truncateSimplex 1 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra h
    rw [mcell2, if_neg h] at h2
    exact absurd h2 (Set.notMem_empty p)
  rw [mcell2, if_pos hcond2] at h2
  dsimp only at h2
  have hcond3 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra h
    rw [mcell3, if_neg h] at h3
    exact absurd h3 (Set.notMem_empty p)
  rw [mcell3, if_pos hcond3] at h3
  have hbar2 : barV V 2 [u0, u1, u2] := by
    rw [← hTR2]
    exact TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := by
    rw [← hTR2]; exact hcond3.1
  have hH : Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := hcond3.2
  obtain ⟨s, hseg, hdist, hsm⟩ :=
    MXI_EXPLICIT_OLD V [u0, u1, u2, u3] u0 u1 u2 u3 hs hp hb rfl hcond3.1 hH
  have hdist' : dist u0 s = Real.sqrt 2 := by simpa using hdist
  have h3h0 : p ∈ convexHull ℝ (setOfList [u0, u1, u2] ∪
      ({mxi V [u0, u1, u2, u3]} : Set V3)) := by
    simpa [hTR2] using h3
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    have hset : setOfList [u0, u1, u2] ∪ ({mxi V [u0, u1, u2, u3]} : Set V3)
        = ({u0, u1, u2, s} : Set V3) := by
      ext x
      simp [setOfList, ← hsm]
      try tauto
    rwa [hset] at h3h0
  have hs2cc := p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2dist := p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2hull : omegaListN V [u0, u1, u2, u3] 2 ∈
      convexHull ℝ (setOfList [u0, u1, u2]) := by
    rw [OMEGA_LIST_TRUNCATE_2 V u0 u1 u2 u3]
    exact XNHPWAB2 V [u0, u1, u2] 2 hp hbar2 h2lt
  have hs2hull' : omegaListN V [u0, u1, u2, u3] 2 ∈
      convexHull ℝ ({u0, u1, u2, u2} : Set V3) := by
    have hset : ({u0, u1, u2, u2} : Set V3) = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList]; try tauto
    rw [hset]; exact hs2hull
  rw [CONVEX_HULL_4] at hs2hull'
  obtain ⟨m0, m1, m2, m3, hm0, hm1, hm2, hm3, hmsum, hs2eq⟩ := hs2hull'
  have hs2repr : omegaListN V [u0, u1, u2, u3] 2
      = m0 • u0 + m1 • u1 + (m2 + m3) • u2 := by
    rw [hs2eq]; module
  rw [CONVEX_HULL_4] at h3h
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hksum, hkeq⟩ := h3h
  have h2aff : p ∈ affGe ({u0, u1} : Set V3)
      ({s, omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    have hh := h2.2
    simpa [hdV, show mxi V [u0, u1, u2, u3] = s from hsm.symm] using hh
  have hs2vor : omegaListN V [u0, u1, u2, u3] 2 ∈ voronoiList V [u0, u1, u2] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 2 hb (by norm_num)
    rwa [hTR2] at h
  have hs3vor : omegaListN V [u0, u1, u2, u3] 3 ∈ voronoiList V [u0, u1, u2] := by
    have h := OMEGA_LIST_N_IN_VORONOI_LIST V [u0, u1, u2, u3] 3 3 hb le_rfl
    rw [TRUNCATE_SIMPLEX_REFL 3 _ hb.1] at h
    refine p13t_voronoiList_mono ?_ h
    intro x hx
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hx ⊢
    tauto
  have hseg' := hseg
  rw [mem_segment_iff_div] at hseg'
  obtain ⟨α, β, hα, hβ, hαβpos, hsdiv⟩ := hseg'
  set A : ℝ := α / (α + β) with hAdef
  set B : ℝ := β / (α + β) with hBdef
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hAB : A + B = 1 := by rw [hAdef, hBdef, ← add_div]; field_simp
  have hsegdiv : s = A • omegaListN V [u0, u1, u2, u3] 2
      + B • omegaListN V [u0, u1, u2, u3] 3 := hsdiv.symm
  have hsvor : s ∈ voronoiList V [u0, u1, u2] := by
    rw [hsegdiv]
    exact CONVEX_VORONOI_LIST V [u0, u1, u2] hs2vor hs3vor hA0 hB0 hAB
  have hsnot : s ∉ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 s hp hbar2 hsvor (by rw [hdist']; exact h2lt)
  have hs3cc : omegaListN V [u0, u1, u2, u3] 3 =
      circumcenter (setOfList [u0, u1, u2, u3]) := by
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
  have hd03 : dist u0 (omegaListN V [u0, u1, u2, u3] 3) = hl [u0, u1, u2, u3] := by
    rw [hs3cc]
    have h := HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb
    rw [show hdV [u0, u1, u2, u3] = u0 from rfl] at h
    calc dist u0 (circumcenter (setOfList [u0, u1, u2, u3]))
        = dist (circumcenter (setOfList [u0, u1, u2, u3])) u0 := dist_comm ..
      _ = hl [u0, u1, u2, u3] := h.symm
  have hs3not : omegaListN V [u0, u1, u2, u3] 3 ∉
      (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
    p13t_notMem_aff_of_vor V u0 u1 u2 _ hp hbar2 hs3vor (by rw [hd03]; linarith [hcond3.2, h2lt])
  have hu0s : u0 ≠ s := fun h =>
    hsnot (h ▸ subset_affineSpan ℝ ({u0, u1, u2} : Set V3) (by simp))
  have hu1s : u1 ≠ s := fun h =>
    hsnot (h ▸ subset_affineSpan ℝ ({u0, u1, u2} : Set V3) (by simp))
  have hu0s3 : u0 ≠ omegaListN V [u0, u1, u2, u3] 3 := fun h =>
    hs3not (h ▸ subset_affineSpan ℝ ({u0, u1, u2} : Set V3) (by simp))
  have hu1s3 : u1 ≠ omegaListN V [u0, u1, u2, u3] 3 := fun h =>
    hs3not (h ▸ subset_affineSpan ℝ ({u0, u1, u2} : Set V3) (by simp))
  have hdis : Disjoint ({u0, u1} : Set V3)
      ({s, omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    rcases hx1 with h1 | h1
    · rcases hx2 with h2 | h2
      · exact hu0s (h1.symm.trans h2)
      · exact hu0s3 (h1.symm.trans h2)
    · rcases hx2 with h2 | h2
      · exact hu1s (h1.symm.trans h2)
      · exact hu1s3 (h1.symm.trans h2)
  rw [AFF_GE_2_2 u0 u1 s (omegaListN V [u0, u1, u2, u3] 3) hdis] at h2aff
  obtain ⟨t1, t2, t3, t4, ht3, ht4, htsum, hpeq⟩ := h2aff
  -- write s3 through s and s2
  have hBpos : 0 < B := by
    rcases lt_or_eq_of_le hB0 with hbpos | hb0
    · exact hbpos
    · exfalso
      have hA1 : A = 1 := by linarith
      have hs2eq' : s = omegaListN V [u0, u1, u2, u3] 2 := by
        calc s = A • omegaListN V [u0, u1, u2, u3] 2
              + B • omegaListN V [u0, u1, u2, u3] 3 := hsegdiv
          _ = omegaListN V [u0, u1, u2, u3] 2 := by
              have hB0eq : B = 0 := hb0.symm
              rw [hA1, hB0eq, one_smul, zero_smul, add_zero]
      have : dist u0 s = hl [u0, u1, u2] := by rw [hs2eq']; exact hs2dist
      rw [hdist'] at this
      linarith
  set b1 : ℝ := B⁻¹ with hb1def
  set r : ℝ := -(A * b1) with hrdef
  have hb1β : b1 * B = 1 := by
    rw [hb1def]; exact inv_mul_cancel₀ (ne_of_gt hBpos)
  have hs3repr : omegaListN V [u0, u1, u2, u3] 3 = b1 • s
      + r • omegaListN V [u0, u1, u2, u3] 2 := by
    rw [hsegdiv]
    have h1 : b1 • (A • omegaListN V [u0, u1, u2, u3] 2
          + B • omegaListN V [u0, u1, u2, u3] 3)
        + r • omegaListN V [u0, u1, u2, u3] 2
        = (b1 * B) • omegaListN V [u0, u1, u2, u3] 3
          + (b1 * A + r) • omegaListN V [u0, u1, u2, u3] 2 := by module
    rw [h1, hb1β]
    have h2 : b1 * A + r = 0 := by rw [hrdef]; ring
    rw [h2, zero_smul, add_zero, one_smul]
  have hsum3 : b1 + r = 1 := by
    have h1 : b1 + r = b1 * (1 - A) := by rw [hrdef]; ring
    rw [h1, show 1 - A = B from by linarith, hb1β]
  have hrle : r ≤ 0 := by
    rw [hrdef]
    exact neg_nonpos.mpr (mul_nonneg hA0 (inv_nonneg.mpr hB0))
  -- two affine representations of p in the basis (u0,u1,s,u2)
  have hpc1 : p = (t1 + t4 * r * m0) • u0 + (t2 + t4 * r * m1) • u1
      + (t3 + t4 * b1) • s + (t4 * r * (m2 + m3)) • u2 := by
    rw [hpeq, hs3repr, hs2repr]
    module
  have hpc2 : p = k0 • u0 + k1 • u1 + k3 • s + k2 • u2 := by
    rw [hkeq]; module
  have hsum1 : (t1 + t4 * r * m0) + (t2 + t4 * r * m1) + (t3 + t4 * b1)
      + (t4 * r * (m2 + m3)) = 1 := by
    have e1 : (t1 + t4 * r * m0) + (t2 + t4 * r * m1) + (t3 + t4 * b1)
        + (t4 * r * (m2 + m3))
        = (t1 + t2 + t3 + t4) + t4 * (b1 + r - 1)
          + t4 * r * (m0 + m1 + m2 + m3 - 1) := by ring
    rw [e1, htsum, hsum3, hmsum]; ring
  have hsum2 : k0 + k1 + k3 + k2 = 1 := by linarith
  -- distinctness and linear independence
  obtain ⟨hu01, hu02, hu12⟩ := p13t_barV2_ne V u0 u1 u2 hbar2
  have hs2ne : s ≠ u2 := fun h => hsnot (by
    have hmem : u2 ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) :=
      subset_affineSpan ℝ _ (by simp)
    simpa [h] using hmem)
  have hdim3 : affDim ({u0, u1, u2} : Set V3) = 2 := by
    have hset : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList]; try tauto
    rw [hset]
    exact MHFTTZN1 V [u0, u1, u2] 2 hp hbar2
  have hli := p13t_li_triple u0 u1 u2 s hdim3 hsnot hu02 hu12 hs2ne hu01 hu0s hu1s
  have hcoef := p13t_aff_coords_unique hli hsum1 hsum2 hpc1 hpc2
  have hK2le : t4 * r * (m2 + m3) ≤ 0 := by
    have h1 : r * (m2 + m3) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hrle (add_nonneg hm2 hm3)
    have h2 : t4 * (r * (m2 + m3)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht4 h1
    calc t4 * r * (m2 + m3) = t4 * (r * (m2 + m3)) := by ring
      _ ≤ 0 := h2
  have hk2z : k2 = 0 := by
    have := hcoef.2.2.2
    linarith
  -- p lies in B4
  have hdir : (p - u0) ∈ (affineSpan ℝ ({u0, u1, s} : Set V3)).direction := by
    have h1 : (u1 - u0) ∈ (affineSpan ℝ ({u0, u1, s} : Set V3)).direction :=
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have h2 : (s - u0) ∈ (affineSpan ℝ ({u0, u1, s} : Set V3)).direction :=
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have he : p - u0 = k1 • (u1 - u0) + k3 • (s - u0) := by
      rw [hkeq, hk2z, zero_smul, add_zero]
      rw [show k0 = 1 - k1 - k3 from by linarith]
      module
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  have hB4 : p ∈ (affineSpan ℝ ({u0, u1, s} : Set V3) : Set V3) := by
    have hpv : p = (p - u0) +ᵥ u0 := by simp
    rw [hpv]
    exact AffineSubspace.vadd_mem_of_mem_direction hdir
      (subset_affineSpan ℝ _ (by simp))
  have hB4' : p ∈ (affineSpan ℝ ({hdV [u0, u1, u2, u3],
      hdV [u0, u1, u2, u3].tail, mxi V [u0, u1, u2, u3]} : Set V3) : Set V3) := by
    simpa [hdV, show mxi V [u0, u1, u2, u3] = s from hsm.symm] using hB4
  simp only [sltZ, Set.mem_union]
  tauto



/-- (0,3): `mcell0 ∩ mcell3` off `Z` lands in `B6`, and the boundary case in
`B5`.  Pyramid coordinates of the Rogers simplex: a point of
`mcell0 ∩ mcell3` has a height `t` above the plane `u0u1u2` with `t ≤ λ`,
where `mxi = s2 + λ(s3-s2)`; distance comparison forces `t = λ` and base
point `s2`, hence `p ∈ [s2,s3] = B5`, unless `t = 0` and `p` lies in the
base plane `B6`. -/
theorem p13t_mcell0_mcell3_subset_Z (V : Set V3) (ul : List V3) (p : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 ul)
    (h0 : p ∈ mcell 0 V ul) (h3 : p ∈ mcell 3 V ul) : p ∈ sltZ V ul := by
  obtain ⟨u0, u1, u2, u3, rfl⟩ := BARV_3_EXPLICIT V ul hb
  rw [(MCELL_EXPLICIT 0 V [u0, u1, u2, u3]).1] at h0
  rw [(MCELL_EXPLICIT 3 V [u0, u1, u2, u3]).2.2.2.1] at h3
  rw [mcell0] at h0
  have hTR2 : truncateSimplex 2 [u0, u1, u2, u3] = [u0, u1, u2] :=
    (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2
  have hcond3 : hl (truncateSimplex 2 [u0, u1, u2, u3]) < Real.sqrt 2 ∧
      Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := by
    by_contra h
    rw [mcell3, if_neg h] at h3
    exact absurd h3 (Set.notMem_empty p)
  rw [mcell3, if_pos hcond3] at h3
  have hbar2 : barV V 2 [u0, u1, u2] := by
    rw [← hTR2]
    exact TRUNCATE_SIMPLEX_BARV V 2 3 [u0, u1, u2, u3] hb (by omega)
  have h2lt : hl [u0, u1, u2] < Real.sqrt 2 := by
    rw [← hTR2]; exact hcond3.1
  have hH : Real.sqrt 2 ≤ hl [u0, u1, u2, u3] := hcond3.2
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
  have h3h : p ∈ convexHull ℝ ({u0, u1, u2, s} : Set V3) := by
    have h0h : p ∈ convexHull ℝ (setOfList [u0, u1, u2] ∪
        ({mxi V [u0, u1, u2, u3]} : Set V3)) := by
      simpa [hTR2] using h3
    have hset : setOfList [u0, u1, u2] ∪ ({mxi V [u0, u1, u2, u3]} : Set V3)
        = ({u0, u1, u2, s} : Set V3) := by
      ext x; simp [setOfList, ← hsdef]
      try tauto
    rwa [hset] at h0h
  have hfar : Real.sqrt 2 ≤ dist p u0 := by
    have hh := h0.2
    simpa [Metric.mem_ball, not_lt, show hdV [u0, u1, u2, u3] = u0 from rfl] using hh
  have hrog4 : p ∈ convexHull ℝ ({u0, s1, s2, s3} : Set V3) := by
    have h := h0.1
    rw [ROGERS_EXPLICIT V [u0, u1, u2, u3] hs hp hb] at h
    have hset : ({hdV [u0, u1, u2, u3], omegaListN V [u0, u1, u2, u3] 1,
        omegaListN V [u0, u1, u2, u3] 2, omegaListN V [u0, u1, u2, u3] 3}
        : Set V3) = ({u0, s1, s2, s3} : Set V3) := by
      ext x; simp [show hdV [u0, u1, u2, u3] = u0 from rfl, ← hs1def, ← hs2def,
        ← hs3def]
    rwa [hset] at h
  -- s1 is the midpoint of u0 u1
  have hhh : hl [u0, u1] < Real.sqrt 2 := by
    have hdec : hl [u0, u1] ≤ hl [u0, u1, u2] := by
      simpa [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1,
        (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u0).1] using
        (HL_DECREASE V [u0, u1, u2] 2 1 hp hbar2 (by omega))
    exact lt_of_le_of_lt hdec h2lt
  have hbar1 : barV V 1 [u0, u1] := by
    rw [← (TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u2).2.1]
    exact TRUNCATE_SIMPLEX_BARV V 1 2 [u0, u1, u2] hbar2 (by omega)
  have hs1mid : s1 = midpoint ℝ u0 u1 := by
    rw [hs1def, OMEGA_LIST_TRUNCATE_1 V u0 u1 u2 u3,
      XNHPWAB1 V [u0, u1] 1 hp hbar1 hhh]
    have hset : setOfList [u0, u1] = ({u0, u1} : Set V3) := by
      ext x; simp [setOfList]; try tauto
    rw [hset, CIRCUMCENTER_2]
  have hs2cc : s2 = circumcenter (setOfList [u0, u1, u2]) := by
    rw [hs2def]
    exact p13t_omega2_cc V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2dist : dist u0 s2 = hl [u0, u1, u2] := by
    rw [hs2def]
    exact p13t_omega2_dist V u0 u1 u2 u3 hp hbar2 h2lt
  have hs2P : s2 ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    have hset : ({u0, u1, u2} : Set V3) = setOfList [u0, u1, u2] := by
      ext x; simp [setOfList]; try tauto
    rw [hs2cc, hset]
    exact BARV_CIRCUMCENTER_EXISTS V [u0, u1, u2] 2 hp hbar2
  have hs1P : s1 ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3) := by
    have hmem : s1 ∈ (affineSpan ℝ ({u0, u1} : Set V3) : Set V3) := by
      rw [hs1mid]
      exact convexHull_subset_affineSpan _ (Convex.midpoint_mem
        (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)))
    have hsub : ({u0, u1} : Set V3) ⊆ ({u0, u1, u2} : Set V3) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto
    exact affineSpan_mono (k := ℝ) hsub hmem
  -- s3 and the normal n
  have hs3cc : s3 = circumcenter (setOfList [u0, u1, u2, u3]) := by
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
    rw [hs3def, h1, hsing, CLOSEST_POINT_SING, hacc]
  have hd03 : dist u0 s3 = hl [u0, u1, u2, u3] := by
    rw [hs3cc]
    have h := HL_EQ_DIST0 V 3 [u0, u1, u2, u3] hp hb
    rw [show hdV [u0, u1, u2, u3] = u0 from rfl] at h
    calc dist u0 (circumcenter (setOfList [u0, u1, u2, u3]))
        = dist (circumcenter (setOfList [u0, u1, u2, u3])) u0 := dist_comm ..
      _ = hl [u0, u1, u2, u3] := h.symm
  obtain ⟨n, hn, horth⟩ :=
    BARV_CIRCUMCENTER_PROJECTION V [u0, u1, u2, u3] 3 2 hp hb (by norm_num)
  have hs3n : s3 = s2 + n := by
    rw [hs3cc, hn, hTR2, ← hs2cc]
  have hnne : n ≠ 0 := by
    intro hn0
    have hs3s2 : s3 = s2 := by rw [hs3n, hn0, add_zero]
    have h1 : dist u0 s3 = hl [u0, u1, u2, u3] := hd03
    rw [hs3s2, hs2dist] at h1
    linarith [hcond3.2, h2lt]
  have hnnI : inner ℝ n n ≠ 0 := by
    have hpos : 0 < inner ℝ n n := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_pos (norm_pos_iff.mpr hnne) 2
    exact ne_of_gt hpos
  -- orthogonality of n to the plane P
  have hspanorth : ∀ z ∈ vectorSpan ℝ ({u0, u1, u2} : Set V3), z ⬝ᵥ n = 0 := by
    intro z hz
    have hz' : z ∈ Submodule.span ℝ
        (({u0, u1, u2} : Set V3) -ᵥ ({u0, u1, u2} : Set V3)) := by
      rwa [vectorSpan_def] at hz
    refine Submodule.span_induction
      (p := fun (z : V3) (_ : z ∈ Submodule.span ℝ
        (({u0, u1, u2} : Set V3) -ᵥ ({u0, u1, u2} : Set V3))) => z ⬝ᵥ n = 0)
      ?_ ?_ ?_ ?_ hz'
    · intro z hz
      obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_vsub.1 hz
      have hv' : v ∈ setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
        rw [hTR2]; simpa [setOfList] using hv
      have hw' : w ∈ setOfList (truncateSimplex 2 [u0, u1, u2, u3]) := by
        rw [hTR2]; simpa [setOfList] using hw
      exact horth v hv' w hw'
    · simp
    · intro a b ha hb hpa hpb
      rw [WithLp.ofLp_add, add_dotProduct, hpa, hpb, add_zero]
    · intro c a ha hpa
      rw [WithLp.ofLp_smul, smul_dotProduct, hpa, smul_eq_mul, mul_zero]
  have hPorthI : ∀ x ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3) : Set V3),
      inner ℝ (x - s2) n = 0 := by
    intro x hx
    have hdir : (x - s2) ∈ (affineSpan ℝ ({u0, u1, u2} : Set V3)).direction :=
      AffineSubspace.vsub_mem_direction hx hs2P
    rw [direction_affineSpan] at hdir
    have h := hspanorth _ hdir
    rwa [inner_eq_dot]
  -- coordinates of s on the segment [s2,s3]
  rw [mem_segment_iff_div] at hseg
  obtain ⟨α, β, hα, hβ, hαβpos, hsdiv⟩ := hseg
  set B : ℝ := β / (α + β) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hB1 : B ≤ 1 := by
    rw [hBdef, div_le_one hαβpos]; linarith
  have hs_eq : s = (1 - B) • s2 + B • s3 := by
    have h1 : (1 - B) = α / (α + β) := by rw [hBdef]; field_simp; ring
    rw [h1, hBdef]; exact hsdiv.symm
  have hss2 : s - s2 = B • n := by rw [hs_eq, hs3n]; module
  -- weights
  rw [CONVEX_HULL_4] at hrog4
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hasum, haeq⟩ := hrog4
  rw [CONVEX_HULL_4] at h3h
  obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hcsum, hceq⟩ := h3h
  have hdotrog : inner ℝ (p - s2) n = a3 * inner ℝ n n := by
    have hps2 : p - s2 = a0 • (u0 - s2) + a1 • (s1 - s2) + a2 • (s2 - s2)
        + a3 • (s3 - s2) := by
      have hsub : p - s2 = (a0 • u0 + a1 • s1 + a2 • s2 + a3 • s3) - s2 := by
        rw [haeq]
      rw [hsub, show a0 = 1 - a1 - a2 - a3 from by linarith]
      module
    rw [hps2]
    simp only [inner_add_left, real_inner_smul_left,
      hPorthI u0 (subset_affineSpan ℝ _ (by simp)), hPorthI s1 hs1P,
      hPorthI s2 hs2P, mul_zero, zero_add, add_zero]
    rw [show s3 - s2 = n from by rw [hs3n]; abel]
  have hdot3 : inner ℝ (p - s2) n = B * c3 * inner ℝ n n := by
    have hps2 : p - s2 = c0 • (u0 - s2) + c1 • (u1 - s2) + c2 • (u2 - s2)
        + c3 • (s - s2) := by
      have hsub : p - s2 = (c0 • u0 + c1 • u1 + c2 • u2 + c3 • s) - s2 := by
        rw [hceq]
      rw [hsub, show c0 = 1 - c1 - c2 - c3 from by linarith]
      module
    rw [hps2]
    simp only [inner_add_left, real_inner_smul_left,
      hPorthI u0 (subset_affineSpan ℝ _ (by simp)),
      hPorthI u1 (subset_affineSpan ℝ _ (by simp)),
      hPorthI u2 (subset_affineSpan ℝ _ (by simp)), mul_zero, zero_add, add_zero]
    rw [hss2]
    rw [real_inner_smul_left]
    try ring
  have ha3eqBc3 : a3 = B * c3 := by
    have h : a3 * inner ℝ n n = (B * c3) * inner ℝ n n := by
      rw [← hdotrog, hdot3]; try ring
    exact mul_right_cancel₀ hnnI h
  have ha3le : a3 ≤ B := by
    have hc3le : c3 ≤ 1 := by linarith only [hc0, hc1, hc2, hcsum]
    rw [ha3eqBc3]; exact mul_le_of_le_one_right hB0 hc3le
  -- decomposition p - u0
  set T : ℝ := 1 - a3 with hTdef
  set μ0 : ℝ := a0 / T with hμ0def
  set μ1 : ℝ := a1 / T with hμ1def
  set w : V3 := μ0 • (u0 - s2) + μ1 • (s1 - s2) with hwdef
  by_cases ha3one : a3 = 1
  · have ha0z : a0 = 0 := by linarith only [hasum, ha0, ha1, ha2, ha3one]
    have ha1z : a1 = 0 := by linarith only [hasum, ha0, ha1, ha2, ha3one]
    have ha2z : a2 = 0 := by linarith only [hasum, ha0, ha1, ha2, ha3one]
    have hp3 : p = s3 := by
      rw [haeq, ha0z, ha1z, ha2z, ha3one]; simp
    have hB5 : p ∈ convexHull ℝ ({s2, s3} : Set V3) := by
      rw [convexHull_pair, hp3]
      exact right_mem_segment ℝ s2 s3
    have hB5' : p ∈ convexHull ℝ ({omegaListN V [u0, u1, u2, u3] 2,
        omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
      rw [← hs2def, ← hs3def]; exact hB5
    simp only [sltZ, Set.mem_union]; tauto
  have hTpos : 0 < T := by
    rw [hTdef]
    have hle : a3 ≤ 1 := by linarith [hasum, ha0, ha1, ha2]
    have hlt : a3 < 1 := lt_of_le_of_ne hle ha3one
    linarith
  have hTa : T ≠ 0 := ne_of_gt hTpos
  -- geometry: v = y+z with y ⟂ z
  obtain ⟨m, hm, hmorth⟩ :=
    BARV_CIRCUMCENTER_PROJECTION V [u0, u1, u2] 2 1 hp hbar2 (by norm_num)
  have hm' : circumcenter (setOfList (truncateSimplex 1 [u0, u1, u2])) = s1 := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1]
    have hset : setOfList [u0, u1] = ({u0, u1} : Set V3) := by
      ext x; simp [setOfList]; try tauto
    rw [hset, CIRCUMCENTER_2]; exact hs1mid.symm
  have hs2m : s2 = s1 + m := by rw [hs2cc, hm, hm']
  have hmem1 : u1 ∈ setOfList (truncateSimplex 1 [u0, u1, u2]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1]; simp [setOfList]
  have hmem0 : u0 ∈ setOfList (truncateSimplex 1 [u0, u1, u2]) := by
    rw [(TRUNCATE_SIMPLEX_EXPLICIT_1 u0 u1 u2 u0).2.1]; simp [setOfList]
  have hm0 : (u1 - u0) ⬝ᵥ m = 0 := hmorth u1 hmem1 u0 hmem0
  have hperp_yz : inner ℝ (s1 - s2) (u0 - s1) = 0 := by
    have hy : (s1 - s2 : V3) = -m := by rw [hs2m]; abel
    have hz : (u0 - s1 : V3) = (-(1/2 : ℝ)) • (u1 - u0) := by
      rw [hs1mid, left_sub_midpoint, show u0 - u1 = -(u1 - u0) from by abel,
        smul_neg, neg_smul]
      rw [show (⅟(2:ℝ)) = (1/2:ℝ) from by norm_num]
    have hmid : inner ℝ m (u1 - u0) = 0 := by
      rw [inner_eq_dot, dotProduct_comm]; exact hm0
    calc inner ℝ (s1 - s2) (u0 - s1)
        = inner ℝ (-m) ((-(1/2 : ℝ)) • (u1 - u0)) := by rw [hy, hz]
      _ = (-(1/2)) * inner ℝ (-m) (u1 - u0) :=
          real_inner_smul_right (-m) (u1 - u0) (-(1/2 : ℝ))
      _ = (-(1/2)) * (-(inner ℝ m (u1 - u0))) := by
          rw [inner_neg_left]
      _ = 0 := by rw [hmid]; ring
  have hYaddZ : ‖u0 - s2‖ ^ 2 = ‖s1 - s2‖ ^ 2 + ‖u0 - s1‖ ^ 2 := by
    have hde : (u0 - s2 : V3) = (s1 - s2) + (u0 - s1) := by abel
    rw [hde, norm_add_sq_real, hperp_yz, mul_zero, add_zero]
  have hw' : T • w = a0 • (u0 - s2) + a1 • (s1 - s2) := by
    calc T • w = T • (μ0 • (u0 - s2) + μ1 • (s1 - s2)) := by rw [hwdef]
      _ = (T * μ0) • (u0 - s2) + (T * μ1) • (s1 - s2) := by
          rw [smul_add, smul_smul, smul_smul]
      _ = a0 • (u0 - s2) + a1 • (s1 - s2) := by
          rw [hμ0def, hμ1def, mul_div_cancel₀ a0 hTa, mul_div_cancel₀ a1 hTa]
  have hp_u0 : p - u0 = (T • w - (u0 - s2)) + a3 • n := by
    have hdecomp : a0 • u0 + a1 • s1 + a2 • s2 + a3 • (s2 + n) - u0
        = (a0 • (u0 - s2) + a1 • (s1 - s2) + a3 • n) - (u0 - s2) := by
      rw [show a0 = 1 - a1 - a2 - a3 from by linarith [hasum]]
      module
    rw [haeq, hs3n, hdecomp, ← hw']
    module
  have horth_sum : inner ℝ (T • w - (u0 - s2)) n = 0 := by
    have hwP : inner ℝ w n = 0 := by
      rw [hwdef]
      simp only [inner_add_left, real_inner_smul_left,
        hPorthI u0 (subset_affineSpan ℝ _ (by simp)), hPorthI s1 hs1P,
        mul_zero, add_zero]
    simp only [inner_sub_left, real_inner_smul_left, hwP,
      hPorthI u0 (subset_affineSpan ℝ _ (by simp)), mul_zero, sub_zero]
  have hdistp : dist p u0 ^ 2 = ‖T • w - (u0 - s2)‖ ^ 2 + a3 ^ 2 * ‖n‖ ^ 2 := by
    rw [dist_eq_norm, hp_u0, norm_add_sq_real]
    have hstep : inner ℝ (T • w - (u0 - s2)) (a3 • n)
        = a3 * inner ℝ (T • w - (u0 - s2)) n :=
      real_inner_smul_right _ n a3
    rw [hstep, horth_sum, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ha3, mul_pow]
    try ring
  have hμ0le : μ0 ≤ 1 := by
    rw [hμ0def, div_le_one hTpos]; linarith [ha0, ha1, ha2, hasum]
  have hμ1le : μ1 ≤ 1 := by
    rw [hμ1def, div_le_one hTpos]; linarith [ha0, ha1, ha2, hasum]
  have hμ0nn : 0 ≤ μ0 := by rw [hμ0def]; exact div_nonneg ha0 hTpos.le
  have hμ1nn : 0 ≤ μ1 := by rw [hμ1def]; exact div_nonneg ha1 hTpos.le
  have hsumμ : μ0 + μ1 ≤ 1 := by
    rw [hμ0def, hμ1def, ← add_div, div_le_one hTpos]
    linarith [ha0, ha1, ha2, hasum]
  have hA1 : 0 ≤ (1 - a3) * (μ0 + μ1) :=
    mul_nonneg (by linarith) (by linarith)
  have hA1le : (1 - a3) * (μ0 + μ1) ≤ 1 := by
    have h1 : 0 ≤ 1 - a3 := by linarith only [hasum, ha0, ha1, ha2]
    nlinarith only [h1, ha3, hsumμ]
  have hBcoef : 0 ≤ (1 - a3) * μ0 := mul_nonneg (by linarith only [hasum, ha0, ha1, ha2]) hμ0nn
  have hBcoefle : (1 - a3) * μ0 ≤ 1 := by
    have h1 : 0 ≤ 1 - a3 := by linarith only [hasum, ha0, ha1, ha2]
    nlinarith only [h1, ha3, hμ0le]
  have hTvw : T • w - (u0 - s2)
      = ((1 - a3) * (μ0 + μ1) - 1) • (s1 - s2)
        + ((1 - a3) * μ0 - 1) • (u0 - s1) := by
    have hv : (u0 - s2 : V3) = (s1 - s2) + (u0 - s1) := by abel
    rw [hwdef, hTdef, hv]
    module
  have hnormw : ‖T • w - (u0 - s2)‖ ^ 2
      = ((1 - a3) * (μ0 + μ1) - 1) ^ 2 * ‖s1 - s2‖ ^ 2
        + ((1 - a3) * μ0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2 := by
    rw [hTvw, norm_add_sq_real]
    simp only [real_inner_smul_left, real_inner_smul_right, hperp_yz, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hbound1 : ‖T • w - (u0 - s2)‖ ^ 2 ≤ ‖u0 - s2‖ ^ 2 := by
    rw [hnormw, hYaddZ]
    have hα : ((1 - a3) * (μ0 + μ1) - 1) ^ 2 ≤ 1 := by
      nlinarith only [hA1, hA1le]
    have hβ : ((1 - a3) * μ0 - 1) ^ 2 ≤ 1 := by
      nlinarith only [hBcoef, hBcoefle]
    linarith only [mul_le_mul_of_nonneg_right hα (sq_nonneg ‖s1 - s2‖),
      mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖u0 - s1‖)]
  have hsnorm : dist u0 s ^ 2 = ‖u0 - s2‖ ^ 2 + B ^ 2 * ‖n‖ ^ 2 := by
    have hsdec : (u0 - s : V3) = (u0 - s2) - B • n := by
      rw [show u0 - s = (u0 - s2) - (s - s2) from by abel, hss2]
    rw [dist_eq_norm, hsdec, norm_sub_sq_real]
    have hov : inner ℝ (u0 - s2) (B • n) = 0 := by
      simp only [real_inner_smul_right, hPorthI u0 (subset_affineSpan ℝ _ (by simp)), mul_zero]
    rw [hov, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hB0, mul_pow]
    try ring
  have hdist2 : dist u0 s ^ 2 = 2 := by
    rw [hdist, Real.sq_sqrt (by norm_num)]
  have hfar2 : 2 ≤ dist p u0 ^ 2 := by
    have h1 : 0 ≤ dist p u0 - Real.sqrt 2 := by linarith
    have h2 : 0 ≤ dist p u0 + Real.sqrt 2 := by positivity
    have h3 : 0 ≤ (dist p u0 - Real.sqrt 2) * (dist p u0 + Real.sqrt 2) :=
      mul_nonneg h1 h2
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [h3, hs]
  have h1 : a3 ^ 2 * ‖n‖ ^ 2 ≤ B ^ 2 * ‖n‖ ^ 2 := by
    have hsq : a3 ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ ha3 ha3le 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hle2 : dist p u0 ^ 2 ≤ 2 := by
    calc dist p u0 ^ 2 = ‖T • w - (u0 - s2)‖ ^ 2 + a3 ^ 2 * ‖n‖ ^ 2 := hdistp
      _ ≤ ‖u0 - s2‖ ^ 2 + a3 ^ 2 * ‖n‖ ^ 2 :=
          by simpa [add_comm] using add_le_add_right hbound1 (a3 ^ 2 * ‖n‖ ^ 2)
      _ ≤ ‖u0 - s2‖ ^ 2 + B ^ 2 * ‖n‖ ^ 2 := by linarith [h1]
      _ = 2 := by rw [← hsnorm, hdist2]
  have hEq : dist p u0 ^ 2 = 2 := le_antisymm hle2 hfar2
  have hsum1 : ‖u0 - s2‖ ^ 2 + a3 ^ 2 * ‖n‖ ^ 2 = 2 := by
    linarith [hEq, hdistp]
  have hsum2 : ‖u0 - s2‖ ^ 2 + B ^ 2 * ‖n‖ ^ 2 = 2 := by
    linarith [hsnorm, hdist2]
  have hψeq : ‖T • w - (u0 - s2)‖ ^ 2 = ‖u0 - s2‖ ^ 2 := by
    linarith [hbound1, h1, hsum1, hsum2]
  have hνeq : a3 ^ 2 * ‖n‖ ^ 2 = B ^ 2 * ‖n‖ ^ 2 := by
    linarith [hbound1, h1, hsum1, hsum2]
  have ha3eqB : a3 = B := by
    exact (sq_eq_sq₀ ha3 hB0).mp
      (mul_right_cancel₀ (by positivity : ‖n‖ ^ 2 ≠ 0) hνeq)
  have hnormeq : ‖T • w - (u0 - s2)‖ ^ 2 = ‖u0 - s2‖ ^ 2 := hψeq
  have hw0 : w = 0 := by
    rw [hnormw, hYaddZ] at hnormeq
    have hcoefA : ((1 - a3) * (μ0 + μ1) - 1) ^ 2 ≤ 1 := by
      nlinarith only [hA1, hA1le]
    have hcoefB : ((1 - a3) * μ0 - 1) ^ 2 ≤ 1 := by
      nlinarith only [hBcoef, hBcoefle]
    have hleA : ((1 - a3) * (μ0 + μ1) - 1) ^ 2 * ‖s1 - s2‖ ^ 2
        ≤ ‖s1 - s2‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hcoefA
    have hleB : ((1 - a3) * μ0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2
        ≤ ‖u0 - s1‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hcoefB
    have hAeq : ((1 - a3) * (μ0 + μ1) - 1) ^ 2 * ‖s1 - s2‖ ^ 2
        = ‖s1 - s2‖ ^ 2 := by linarith [hleA, hleB, hnormeq]
    have hBeq : ((1 - a3) * μ0 - 1) ^ 2 * ‖u0 - s1‖ ^ 2
        = ‖u0 - s1‖ ^ 2 := by linarith [hleA, hleB, hnormeq]
    have hnA0 : 0 ≤ 1 - (1 - a3) * (μ0 + μ1) := by linarith [hA1le]
    have hnB0 : 0 ≤ 1 - (1 - a3) * μ0 := by linarith [hBcoefle]
    by_cases hY0 : ‖s1 - s2‖ ^ 2 = 0
    · -- y = 0
      have hy0 : s1 - s2 = 0 := by
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hY0
        simpa using this
      by_cases hZ0 : ‖u0 - s1‖ ^ 2 = 0
      · exfalso
        have hz0 : u0 - s1 = 0 := by
          have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hZ0
          simpa using this
        have hv0 : u0 - s2 = 0 := by
          rw [show u0 - s2 = (u0 - s1) + (s1 - s2) from by abel, hz0, hy0,
            add_zero]
        have hdist0' : dist u0 s2 = 0 := by rw [dist_eq_norm, hv0, norm_zero]
        rw [hs2dist] at hdist0'
        have hu0u1 : u0 ≠ u1 := (p13t_barV2_ne V u0 u1 u2 hbar2).1
        have hsl := HL_PROPERTIES V [u0, u1, u2] 2 hp hbar2 u1 (by simp [setOfList])
        have hs2u0 : u0 = s2 := sub_eq_zero.mp hv0
        have hdist_eq : dist u0 u1 = 0 := by
          rw [hs2u0, hs2cc, hsl]
          exact hdist0'
        exact hu0u1 (dist_eq_zero.mp hdist_eq)
      · have hZpos : 0 < ‖u0 - s1‖ ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm hZ0)
        have hsqB : ((1 - a3) * μ0 - 1) ^ 2 = 1 :=
          mul_right_cancel₀ (ne_of_gt hZpos) (by simpa using hBeq)
        have hβ0 : (1 - a3) * μ0 = 0 := by
          have h2 := sq_eq_one_iff.mp hsqB
          rcases h2 with h2 | h2
          · linarith [hBcoefle]
          · linarith
        have hμ0 : μ0 = 0 := by
          rcases mul_eq_zero.mp hβ0 with h | h
          · linarith
          · exact h
        rw [hwdef, hy0, hμ0]; simp
    · -- α = 0 forces μ0 = μ1 = 0
      have hYpos : 0 < ‖s1 - s2‖ ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm hY0)
      have hsqA : ((1 - a3) * (μ0 + μ1) - 1) ^ 2 = 1 :=
        mul_right_cancel₀ (ne_of_gt hYpos) (by simpa using hAeq)
      have hα0 : (1 - a3) * (μ0 + μ1) = 0 := by
        have h2 := sq_eq_one_iff.mp hsqA
        rcases h2 with h2 | h2
        · linarith [hA1le]
        · linarith
      have hμsum : μ0 + μ1 = 0 := by
        rcases mul_eq_zero.mp hα0 with h | h
        · linarith
        · exact h
      have hμ0 : μ0 = 0 := by linarith
      have hμ1 : μ1 = 0 := by linarith
      rw [hwdef, hμ0, hμ1]; simp
  have hpseg : p = (1 - a3) • s2 + a3 • s3 := by
    have hp' : p - u0 = s2 - u0 + a3 • n := by
      rw [hp_u0, hw0, smul_zero, zero_sub, neg_sub]
    calc p = (p - u0) + u0 := by abel
      _ = (s2 - u0 + a3 • n) + u0 := by rw [hp']
      _ = (1 - a3) • s2 + a3 • s3 := by rw [hs3n]; module
  have hB5 : p ∈ convexHull ℝ ({omegaListN V [u0, u1, u2, u3] 2,
      omegaListN V [u0, u1, u2, u3] 3} : Set V3) := by
    rw [← hs2def, ← hs3def, convexHull_pair, hpseg]
    exact ⟨1 - a3, a3, by linarith [ha3], ha3, by ring, rfl⟩
  simp only [sltZ, Set.mem_union]
  tauto


end Kepler.Text
