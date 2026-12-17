module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Fan.Polytope
public import Kepler.Text.Packing.Rogers.ProjectionAngles
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Simplices: Circumcenter Projections and `XNHPWAB` (`Rogers.hl`, Part 2)

Port of Flyspeck `packing/Rogers.hl` (`BARV_AFFINE_INDEPENDENT` through
`AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS`):
* `barV` affine independence and cardinality (`BARV_AFFINE_INDEPENDENT`,
  `BARV_IMP_LENGTH_EQ_CARD`).
* Affine-hull projections, circumradius monotonicity, and `hl` decrease
  (`AFFINE_HULL_PROJECTION_*`, `AFFINE_HULL_CIRCUMCENTER_PROJECTION`, `RADV_MONO`,
  `HL_PROPERTIES`, `HL_DECREASE`).
* Rogers/Voronoi separation and neighborhood characterizations (`XNHPWAB1`, `XNHPWAB2`,
  `XNHPWAB4`, `WAUFCHE1`, `WAUFCHE2`, `NEIGHBORHOOD_lemma`, `VORONOI_LIST_EQ_INTERS_BIS`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-- HL `BARV_AFFINE_INDEPENDENT` (Rogers.hl:6650). -/
theorem BARV_AFFINE_INDEPENDENT (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) : ¬ affineDependent (setOfList ul) := by
  classical
  have hlen : ul.length = k + 1 := hb.1
  have hfin : (setOfList ul).Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (s := ul.toFinset)) ?_
    intro x hx
    exact List.mem_toFinset.mpr hx
  haveI := hfin.fintype
  have hcardle : Nat.card (setOfList ul) ≤ ul.length := by
    have h1 : Nat.card (setOfList ul) = hfin.toFinset.card := by
      rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset hfin]
    rw [h1]
    have h2 : hfin.toFinset = ul.toFinset := by
      ext x
      rw [hfin.mem_toFinset, List.mem_toFinset]
      exact Iff.rfl
    rw [h2]
    exact List.toFinset_card_le ul
  have hcard : (Nat.card (setOfList ul) : ℤ) ≤ affDim (setOfList ul) + 1 := by
    rw [MHFTTZN1 V ul k hV hb]
    omega
  exact p6_affdep_of_dim _ hfin hcard

/-- HL `BARV_IMP_LENGTH_EQ_CARD` (Rogers.hl:6680). -/
theorem BARV_IMP_LENGTH_EQ_CARD (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) :
    ul.length = k + 1 ∧ Nat.card (setOfList ul) = k + 1 := by
  classical
  refine ⟨hb.1, ?_⟩
  have hlen : ul.length = k + 1 := hb.1
  have hulne : ul ≠ [] := by
    rintro rfl
    simp at hlen
  have hx := List.head_mem hulne
  have hfin : (setOfList ul).Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (s := ul.toFinset)) ?_
    intro x hx
    exact List.mem_toFinset.mpr hx
  haveI := hfin.fintype
  have hpos : 0 < Nat.card (setOfList ul) := Nat.card_pos_iff.mpr ⟨⟨_, hx⟩, hfin⟩
  have hind := BARV_AFFINE_INDEPENDENT V ul k hV hb
  have hcardEq : Nat.card ↥(setOfList ul) = Fintype.card ↥(setOfList ul) :=
    Nat.card_eq_fintype_card
  have hcardle : Nat.card (setOfList ul) ≤ ul.length := by
    have h1 : Nat.card (setOfList ul) = hfin.toFinset.card := by
      rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset hfin]
    rw [h1]
    have h2 : hfin.toFinset = ul.toFinset := by
      ext x
      rw [hfin.mem_toFinset, List.mem_toFinset]
      exact Iff.rfl
    rw [h2]
    exact List.toFinset_card_le ul
  have haff : AffineIndependent ℝ (fun x : ↥(setOfList ul) => (x : V3)) :=
    not_not.mp hind
  have h4 : Module.finrank ℝ (vectorSpan ℝ (Set.range fun x : ↥(setOfList ul) => (x : V3)))
      = Nat.card (setOfList ul) - 1 :=
    (affineIndependent_iff_finrank_vectorSpan_eq ℝ _
      (show Fintype.card ↥(setOfList ul) = Nat.card (setOfList ul) - 1 + 1 by
        omega)).mp haff
  have hrange : Set.range (fun x : ↥(setOfList ul) => (x : V3)) = setOfList ul := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact x.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  rw [hrange] at h4
  have hne : setOfList ul ≠ ∅ := by
    intro he
    rw [he] at hpos
    simp at hpos
  have haffdim : affDim (setOfList ul) =
      (Module.finrank ℝ (vectorSpan ℝ (setOfList ul)) : ℤ) :=
    if_neg hne
  have hdimk : affDim (setOfList ul) = (k : ℤ) := MHFTTZN1 V ul k hV hb
  omega

/-- HL `AFFINE_HULL_PROJECTION_EXISTS` (Rogers.hl:6694). -/
theorem AFFINE_HULL_PROJECTION_EXISTS (S : Set V3) (p : V3) (hne : S ≠ ∅) :
    ∃ x n : V3, p = x + n ∧ x ∈ (affineSpan ℝ S : Set V3) ∧
      ∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ n = 0 := by
  classical
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hzK : (z:V3) ∈ (affineSpan ℝ S : Set V3) := mem_affineSpan ℝ hz
  obtain ⟨d, hdD, n, hnD, hdec⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := (affineSpan ℝ S).direction) (p - z)
  refine ⟨z + d, n, ?_, ?_, ?_⟩
  · rw [add_assoc, hdec.symm]
    abel
  · have hvd : (z + d : V3) = d +ᵥ z := add_comm z d
    rw [hvd]
    exact AffineSubspace.vadd_mem_of_mem_direction hdD hzK
  · intro v hv w hw
    have hvK : (v:V3) ∈ (affineSpan ℝ S : Set V3) := mem_affineSpan ℝ hv
    have hwK : (w:V3) ∈ (affineSpan ℝ S : Set V3) := mem_affineSpan ℝ hw
    have hvwD : (v - w : V3) ∈ (affineSpan ℝ S).direction :=
      AffineSubspace.vsub_mem_direction hvK hwK
    have hinner : inner ℝ n (v - w) = 0 := by
      rw [Submodule.mem_orthogonal'] at hnD
      exact hnD _ hvwD
    rw [← inner_eq_dot, real_inner_comm]
    exact hinner

/-- HL `AFFINE_HULL_PROJECTION_DIST_EQ` (Rogers.hl:6776). -/
theorem AFFINE_HULL_PROJECTION_DIST_EQ (S : Set V3) (p v w x n : V3)
    (hv : v ∈ S) (hw : w ∈ S) (hdist : dist p v = dist p w) (hpxn : p = x + n)
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v = dist x w := by
  have hinn : inner ℝ (p - v) n = inner ℝ (p - w) n := by
    have h1 : inner ℝ (w - v) n = 0 := by
      have h0 := hn v hv w hw
      rw [← inner_eq_dot] at h0
      rw [show (w - v : V3) = -(v - w) from by abel, inner_neg_left]
      linarith
    have h3 : inner ℝ ((p - v) - (p - w)) n = 0 := by
      rw [show ((p - v) - (p - w) : V3) = w - v from by abel]
      exact h1
    rw [inner_sub_left] at h3
    linarith
  have hxv : x - v = (p - v) - n := by rw [hpxn]; abel
  have hxw : x - w = (p - w) - n := by rw [hpxn]; abel
  have s2 : ‖x - v‖ ^ 2 = ‖x - w‖ ^ 2 := by
    rw [hxv, hxw]
    rw [norm_sub_sq_real (p - v) n, norm_sub_sq_real (p - w) n]
    rw [hinn]
    rw [show ‖p - v‖ = dist p v from (dist_eq_norm p v).symm,
      show ‖p - w‖ = dist p w from (dist_eq_norm p w).symm, hdist]
  rcases (sq_eq_sq_iff_eq_or_eq_neg (a := ‖x - v‖) (b := ‖x - w‖)).mp s2 with h5 | h5
  · rw [dist_eq_norm, dist_eq_norm]; exact h5
  · rw [dist_eq_norm, dist_eq_norm]
    linarith [norm_nonneg (x - v), norm_nonneg (x - w)]

/-- HL `ORTHOGONAL_TO_AFFINE_HULL_EQ` (Rogers.hl:6799). -/
theorem ORTHOGONAL_TO_AFFINE_HULL_EQ (S : Set V3) (n : V3) :
    (∀ v ∈ S, ∀ w ∈ S, (v - w) ⬝ᵥ n = 0) ↔
      ∀ v ∈ (affineSpan ℝ S : Set V3), ∀ w ∈ (affineSpan ℝ S : Set V3),
        (v - w) ⬝ᵥ n = 0 := by
  constructor
  · intro h v hv w hw
    set U := (Submodule.span ℝ ({n} : Set V3)).orthogonal with hU
    have hgen : ∀ a ∈ S, ∀ b ∈ S, (a - b : V3) ∈ U := by
      intro a ha b hb
      rw [hU, Submodule.mem_orthogonal']
      intro y hy
      simp only [Submodule.mem_span_singleton] at hy
      obtain ⟨t, rfl⟩ := hy
      rw [inner_smul_right, real_inner_comm, inner_eq_dot, dotProduct_comm,
        h a ha b hb]
      ring
    have hsp : vectorSpan ℝ S ≤ U := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact hgen a ha b hb
    have h2 : (v - w : V3) ∈ vectorSpan ℝ S := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hv hw
    have h3 := hsp h2
    rw [hU, Submodule.mem_orthogonal'] at h3
    have hy := h3 n (Submodule.subset_span (by simp))
    rw [← inner_eq_dot]
    exact hy
  · intro h v hv w hw
    exact h v (mem_affineSpan ℝ hv) w (mem_affineSpan ℝ hw)

/-- HL `AFFINE_HULL_PROJECTION_DIST_LE` (Rogers.hl:6863). -/
theorem AFFINE_HULL_PROJECTION_DIST_LE (S : Set V3) (p v x n : V3)
    (hv : v ∈ S) (hpxn : p = x + n) (hx : x ∈ (affineSpan ℝ S : Set V3))
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v ≤ dist p v := by
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ S n).mp hn x hx v (mem_affineSpan ℝ hv)
  have hdeq : (p - v : V3) = (x - v) + n := by rw [hpxn]; abel
  have hsq : ‖x - v‖ ^ 2 ≤ ‖(x - v) + n‖ ^ 2 := by
    rw [norm_add_sq_real, inner_eq_dot, horth]
    linarith [sq_nonneg ‖x - v‖, sq_nonneg ‖n‖]
  rw [dist_eq_norm, dist_eq_norm, hdeq]
  have h0v : 0 ≤ ‖x - v‖ := norm_nonneg _
  have hle := abs_le_of_sq_le_sq hsq (norm_nonneg _)
  rw [abs_of_nonneg h0v] at hle
  exact hle

/-- A subset of an affinely independent set is affinely independent
(factored from the three circumcenter-projection theorems below). -/
private theorem p7_hind_subset (s t : Set V3) (hind : ¬ affineDependent s)
    (hts : t ⊆ s) : ¬ affineDependent t := by
  classical
  rw [affineDependent, not_not]
  rcases Set.eq_empty_or_nonempty t with hE | hne
  · rw [hE]
    have hsub : Subsingleton ↥t := by
      rw [hE]
      exact ⟨fun a b => absurd a.2 (Set.notMem_empty _)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · obtain ⟨w₀, hw₀t⟩ := hne
    have hw₀s : w₀ ∈ s := hts hw₀t
    have hsi : AffineIndependent ℝ (fun y : ↥s => (y : V3)) := not_not.mp hind
    have hw₀S : w₀ ∈ Set.range (fun y : ↥s => (y : V3)) := ⟨⟨w₀, hw₀s⟩, rfl⟩
    have hw₀T : w₀ ∈ Set.range (fun i : ↥t => (i : V3)) := ⟨⟨w₀, hw₀t⟩, rfl⟩
    have hlsi : LinearIndependent ℝ
        (fun i : {y : ↥s // y ≠ (⟨w₀, hw₀s⟩ : ↥s)} => ((i : V3) - w₀)) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨w₀, hw₀s⟩).mp hsi
    refine (affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨w₀, hw₀t⟩).mpr ?_
    refine hlsi.comp (f := fun i : {x : ↥t // x ≠ (⟨w₀, hw₀t⟩ : ↥t)} =>
      (⟨⟨(i : V3), hts i.1.2⟩, ?_⟩ : {y : ↥s // y ≠ (⟨w₀, hw₀s⟩ : ↥s)})) ?_
    · intro h
      exact i.2 (Subtype.ext (Subtype.mk.inj h))
    · intro a b hab
      exact Subtype.ext (Subtype.ext (by simpa using hab))

/-- HL `AFFINE_HULL_CIRCUMCENTER_PROJECTION` (Rogers.hl:6923). -/
theorem AFFINE_HULL_CIRCUMCENTER_PROJECTION (s t : Set V3)
    (hind : ¬ affineDependent s) (hts : t ⊆ s) (hne : t ≠ ∅) :
    ∃ n : V3, circumcenter s = circumcenter t + n ∧
      ∀ v ∈ t, ∀ w ∈ t, (v - w) ⬝ᵥ n = 0 := by
  classical
  obtain ⟨x, n, hdec, hx, hn⟩ := AFFINE_HULL_PROJECTION_EXISTS t (circumcenter s) hne
  have horth' := (ORTHOGONAL_TO_AFFINE_HULL_EQ t n).mp hn
  have hsq : ∀ w ∈ t, dist x w ^ 2 = radV s ^ 2 - ‖n‖ ^ 2 := by
    intro w hw
    have hwt : w ∈ s := hts hw
    have hradw : radV s = dist (circumcenter s) w := OAPVION2 s hind w hwt
    have hdec' : (circumcenter s - w : V3) = (x - w) + n := by rw [hdec]; abel
    have h1 : dist x w ^ 2 = dist (circumcenter s) w ^ 2 - ‖n‖ ^ 2 := by
      rw [dist_eq_norm, dist_eq_norm, hdec', norm_add_sq_real, inner_eq_dot,
        horth' x hx w (mem_affineSpan ℝ hw)]
      ring
    rw [h1, hradw]
  obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hind_t : ¬affineDependent t := p7_hind_subset s t hind hts
  have hxct : x = circumcenter t := by
    refine OAPVION3 t hind_t x hx ⟨dist x w₀, ?c⟩
    intro w hw
    have h1 := hsq w hw
    have h2 := hsq w₀ hw₀
    have h3 : 0 ≤ dist x w := dist_nonneg
    have h4 : 0 ≤ dist x w₀ := dist_nonneg
    rcases (sq_eq_sq_iff_eq_or_eq_neg (a := dist x w) (b := dist x w₀)).mp (by rw [h1, h2]) with h | h
    · exact h
    · linarith [h3, h4]
  refine ⟨n, ?_, hn⟩
  rw [hxct] at hdec
  exact hdec


/-- HL `AFFINE_HULL_RADV` (Rogers.hl:6986): Pythagoras for circumradii. -/
theorem AFFINE_HULL_RADV (s t : Set V3) (hind : ¬ affineDependent s)
    (hts : t ⊆ s) (hne : t ≠ ∅) :
    radV s ^ 2 = radV t ^ 2 + dist (circumcenter t) (circumcenter s) ^ 2 ∧
      0 ≤ radV s ∧ 0 ≤ radV t := by
  classical
  obtain ⟨n, hdec, hn⟩ := AFFINE_HULL_CIRCUMCENTER_PROJECTION s t hind hts hne
  have horth' := (ORTHOGONAL_TO_AFFINE_HULL_EQ t n).mp hn
  have hind_t : ¬affineDependent t := p7_hind_subset s t hind hts
  have hct : circumcenter t ∈ (affineSpan ℝ t : Set V3) := OAPVION1 t hne hind_t
  obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have h1 : radV s = dist (circumcenter s) w₀ := OAPVION2 s hind w₀ (hts hw₀)
  have h2 : radV t = dist (circumcenter t) w₀ := OAPVION2 t hind_t w₀ hw₀
  have hdec' : (circumcenter s - w₀ : V3) = (circumcenter t - w₀) + n := by rw [hdec]; abel
  have h3 : dist (circumcenter s) w₀ ^ 2 = dist (circumcenter t) w₀ ^ 2 + ‖n‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, hdec', norm_add_sq_real, inner_eq_dot,
      horth' (circumcenter t) hct w₀ (mem_affineSpan ℝ hw₀)]
    ring
  have h4 : ‖n‖ = dist (circumcenter t) (circumcenter s) := by
    have hsub : (circumcenter t - circumcenter s : V3) = -n := by rw [hdec]; abel
    rw [dist_eq_norm, hsub, norm_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2, h3, h4]
  · rw [h1]; exact dist_nonneg
  · rw [h2]; exact dist_nonneg

/-- HL `RADV_MONO` (Rogers.hl:7030). -/
theorem RADV_MONO (s t : Set V3) (hind : ¬ affineDependent s) (hts : t ⊆ s)
    (hne : t ≠ ∅) : radV t ≤ radV s := by
  have h := AFFINE_HULL_RADV s t hind hts hne
  have h4 : radV t ^ 2 ≤ radV s ^ 2 := by
    rw [h.1]; linarith [pow_two_nonneg (dist (circumcenter t) (circumcenter s))]
  by_contra hcon
  have hcon' : radV s < radV t := lt_of_not_ge hcon
  have h7 : 0 < radV t + radV s := by linarith
  have h8 : 0 < (radV t - radV s) * (radV t + radV s) := by
    apply mul_pos <;> linarith
  have key : radV s ^ 2 < radV t ^ 2 := by nlinarith [h8]
  linarith [key, pow_two_nonneg (dist (circumcenter t) (circumcenter s))]

/-- HL `CIRCUMCENTER_LEMMA` (Rogers.hl:3816, part A): the circumcenter is
equidistant from all points of `S`, at distance `radV S`.
NEEDS: PackingAuto6 (part A worker owns this proof). -/
private theorem circumcenter_lemma_p7 (S : Set V3) (hne : S.Nonempty)
    (hind : ¬ affineDependent S) (w : V3) (hw : w ∈ S) :
    dist (circumcenter S) w = radV S :=
  (OAPVION2_concl S hind w hw).symm

/-- HL `HL_PROPERTIES` (Rogers.hl:7046). -/
theorem HL_PROPERTIES (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) :
    ∀ w ∈ setOfList ul, dist (circumcenter (setOfList ul)) w = hl ul := by
  intro w hw
  exact circumcenter_lemma_p7 (setOfList ul) ⟨w, hw⟩
    (BARV_AFFINE_INDEPENDENT V ul k hV hb) w hw

/-- HL `BARV_CIRCUMCENTER_EXISTS` (Rogers.hl:7057). -/
theorem BARV_CIRCUMCENTER_EXISTS (V : Set V3) (ul : List V3) (k : ℕ)
    (hV : Packing V) (hb : barV V k ul) :
    circumcenter (setOfList ul) ∈ (affineSpan ℝ (setOfList ul) : Set V3) :=
  OAPVION1_concl (setOfList ul)
    (Set.nonempty_iff_ne_empty.mp ⟨hdV ul, HD_IN_SET_OF_LIST ul (by rw [hb.1]; omega)⟩)
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)

/-- HL `HL_EQ_DIST0` (Rogers.hl:7081). -/
theorem HL_EQ_DIST0 (V : Set V3) (k : ℕ) (ul : List V3) (hV : Packing V)
    (hb : barV V k ul) : hl ul = dist (circumcenter (setOfList ul)) (hdV ul) := by
  have hlen : 1 ≤ ul.length := by rw [hb.1]; omega
  cases ul with
  | nil =>
    have h0 := hb.1
    simp at h0
  | cons a t =>
    have hhd : hdV (a :: t) = a := rfl
    have hmem : a ∈ setOfList (a :: t) := by simp [setOfList]
    rw [hhd]
    exact (HL_PROPERTIES V (a :: t) k hV hb a hmem).symm

/-- HL `BARV_CIRCUMCENTER_PROJECTION` (Rogers.hl:7093). -/
theorem BARV_CIRCUMCENTER_PROJECTION (V : Set V3) (ul : List V3) (k i : ℕ)
    (hV : Packing V) (hb : barV V k ul) (hik : i ≤ k) :
    ∃ n : V3, circumcenter (setOfList ul)
        = circumcenter (setOfList (truncateSimplex i ul)) + n ∧
      ∀ v ∈ setOfList (truncateSimplex i ul), ∀ w ∈ setOfList (truncateSimplex i ul),
        (v - w) ⬝ᵥ n = 0 := by
  have hlen : i + 1 ≤ ul.length := by rw [hb.1]; omega
  have hinit : initialSublist (truncateSimplex i ul) ul :=
    (Classical.epsilon_spec
      (p := fun vl : List V3 => vl.length = i + 1 ∧ initialSublist vl ul)
      ⟨ul.take (i + 1), by rw [List.length_take]; omega,
        ⟨ul.drop (i + 1), (List.take_append_drop (i + 1) ul).symm⟩⟩).2
  exact AFFINE_HULL_CIRCUMCENTER_PROJECTION (setOfList ul)
    (setOfList (truncateSimplex i ul))
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)
    (SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit)
    (Set.nonempty_iff_ne_empty.mp ⟨hdV (truncateSimplex i ul),
      HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul hlen]; omega)⟩)

/-- HL `HL_DECREASE` (Rogers.hl:7135). -/
theorem HL_DECREASE (V : Set V3) (ul : List V3) (k i : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hik : i ≤ k) : hl (truncateSimplex i ul) ≤ hl ul := by
  have hlen : i + 1 ≤ ul.length := by rw [hb.1]; omega
  have hinit : initialSublist (truncateSimplex i ul) ul :=
    (Classical.epsilon_spec
      (p := fun vl : List V3 => vl.length = i + 1 ∧ initialSublist vl ul)
      ⟨ul.take (i + 1), by rw [List.length_take]; omega,
        ⟨ul.drop (i + 1), (List.take_append_drop (i + 1) ul).symm⟩⟩).2
  show radV (setOfList (truncateSimplex i ul)) ≤ radV (setOfList ul)
  exact RADV_MONO (setOfList ul) (setOfList (truncateSimplex i ul))
    (BARV_AFFINE_INDEPENDENT V ul k hV hb)
    (SET_OF_LIST_INITIAL_SUBLIST_SUBSET hinit)
    (Set.nonempty_iff_ne_empty.mp ⟨hdV (truncateSimplex i ul),
      HD_IN_SET_OF_LIST _ (by rw [LENGTH_TRUNCATE_SIMPLEX i ul hlen]; omega)⟩)

/-- Auxiliary for `XNHPWAB1` (existence half of HOL `CLOSEST_POINT_EXISTS`,
sphere.hl): for a nonempty closed convex set the `closestPoint` epsilon is a
genuine nearest point (Mathlib Hilbert projection theorem). -/
private theorem p7_closest_point_exists (K : Set V3) (x : V3)
    (hne : K.Nonempty) (hc : IsClosed K) (hcv : Convex ℝ K) :
    closestPoint K x ∈ K ∧ ∀ z ∈ K, dist x (closestPoint K x) ≤ dist x z := by
  obtain ⟨v, hvK, hnorm⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hcv x
  have hstep : ∀ w : {y // y ∈ K}, ‖x - v‖ ≤ ‖x - (w : V3)‖ := by
    intro w
    rw [hnorm]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 fun y => norm_nonneg _⟩ w
  have hmin : ∀ z ∈ K, dist x v ≤ dist x z := by
    intro z hz
    rw [dist_eq_norm, dist_eq_norm]
    exact hstep ⟨z, hz⟩
  exact Classical.epsilon_spec (p := fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z)
    ⟨v, hvK, hmin⟩

/-- Auxiliary for `XNHPWAB1` (HOL `CLOSEST_POINT_UNIQUE`, sphere.hl): nearest
points on convex sets are unique (first-order condition via the real inner
product). -/
private theorem p7_closest_point_unique (K : Set V3) (x p : V3)
    (hcv : Convex ℝ K) (hpK : p ∈ K) (hp : ∀ z ∈ K, dist x p ≤ dist x z) :
    closestPoint K x = p := by
  have hbd : BddBelow (Set.range fun w : {z // z ∈ K} => ‖x - (w : V3)‖) :=
    ⟨0, Set.forall_mem_range.2 fun w => norm_nonneg _⟩
  haveI : Nonempty {z // z ∈ K} := ⟨⟨p, hpK⟩⟩
  have hspec : ∀ y : V3, y ∈ K → (∀ z ∈ K, dist x y ≤ dist x z) → y = p := by
    intro y hyK hy
    have hymin : ‖x - y‖ = ⨅ w : {z // z ∈ K}, ‖x - (w : V3)‖ :=
      le_antisymm
        (le_ciInf fun w => by simpa only [dist_eq_norm] using hy w w.2)
        (ciInf_le hbd ⟨y, hyK⟩)
    have hpmin : ‖x - p‖ = ⨅ w : {z // z ∈ K}, ‖x - (w : V3)‖ :=
      le_antisymm
        (le_ciInf fun w => by simpa only [dist_eq_norm] using hp w w.2)
        (ciInf_le hbd ⟨p, hpK⟩)
    have hch1 := (norm_eq_iInf_iff_real_inner_le_zero hcv hyK).mp hymin
    have hch2 := (norm_eq_iInf_iff_real_inner_le_zero hcv hpK).mp hpmin
    have h1 : inner ℝ (x - y) (p - y) ≤ 0 := hch1 p hpK
    have hC : 0 ≤ inner ℝ (x - p) (p - y) := by
      have h2 : inner ℝ (x - p) (y - p) ≤ 0 := hch2 y hyK
      have e2 : inner ℝ (x - p) (y - p) = -(inner ℝ (x - p) (p - y)) := by
        rw [show ((y - p : V3)) = -(p - y) from by abel, inner_neg_right]
      linarith
    have hnn : 0 ≤ inner ℝ (p - y) (p - y) := real_inner_self_nonneg
    have hkey : inner ℝ (p - y) (p - y) = 0 := by
      have hsum : inner ℝ (p - y) (p - y)
          = inner ℝ (x - y) (p - y) - inner ℝ (x - p) (p - y) := by
        rw [← inner_sub_left, show (((x - y) - (x - p) : V3)) = p - y from by abel]
      rw [hsum]
      linarith
    have hzero : (p - y : V3) = 0 := inner_self_eq_zero.mp hkey
    exact (sub_eq_zero.mp hzero).symm
  have heq : (fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z) = (fun y : V3 => y = p) := by
    funext y
    exact propext ⟨fun h => hspec y h.1 h.2, fun h => by subst h; exact ⟨hpK, hp⟩⟩
  show (Classical.epsilon fun y : V3 => y ∈ K ∧ ∀ z ∈ K, dist x y ≤ dist x z) = p
  rw [heq]
  exact Classical.epsilon_singleton p

/-- Auxiliary for `XNHPWAB1`: affine-hull variant of
`AFFINE_HULL_PROJECTION_DIST_LT` (the public lemma freezes `v ∈ S`; here
`v` may be any point of the affine hull, as in Rogers.hl:6889). -/
private theorem p7_proj_dist_lt_affine (S : Set V3) (p v x n : V3)
    (hv : v ∈ (affineSpan ℝ S : Set V3)) (hp : ¬ p ∈ (affineSpan ℝ S : Set V3))
    (hpxn : p = x + n) (hx : x ∈ (affineSpan ℝ S : Set V3))
    (hn : ∀ u ∈ S, ∀ z ∈ S, (u - z) ⬝ᵥ n = 0) : dist x v < dist p v := by
  have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ S n).mp hn x hx v hv
  have hn0 : n ≠ 0 := by
    intro h0
    apply hp
    rw [hpxn, h0, add_zero]
    exact hx
  have hdeq : (p - v : V3) = (x - v) + n := by rw [hpxn]; abel
  have hpos : (0 : ℝ) < ‖n‖ ^ 2 := by
    have h1 : 0 < ‖n‖ := norm_pos_iff.mpr hn0
    nlinarith [sq_nonneg ‖n‖]
  have hsq : ‖x - v‖ ^ 2 < ‖(x - v) + n‖ ^ 2 := by
    rw [norm_add_sq_real, inner_eq_dot, horth]
    linarith [sq_nonneg ‖x - v‖, hpos]
  rw [dist_eq_norm, dist_eq_norm, hdeq]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- HL `XNHPWAB1` (Rogers.hl:7194). -/
theorem XNHPWAB1 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    omegaList V ul = circumcenter (setOfList ul) := by
  classical
  revert hb
  revert hl2
  revert ul
  induction k with
  | zero =>
    intro ul hl2 hb
    have hlen : ul.length = 1 := hb.1
    have hset : setOfList ul = {hdV ul} := by
      have h1 : ul = [hdV ul] := LENGTH_1_LEMMA ul hlen
      rw [h1, show hdV [hdV ul] = hdV ul from by simp [hdV]]
      ext x
      simp [setOfList]
    have hw : omegaList V ul = hdV ul := by
      have hzero : ul.length - 1 = 0 := by omega
      calc omegaList V ul = omegaListN V ul (ul.length - 1) := rfl
        _ = omegaListN V ul 0 := by rw [hzero]
        _ = hdV ul := rfl
    rw [hw, hset, CIRCUMCENTER_1]
  | succ k ih =>
    intro ul hl2 hb
    have hlenU : ul.length = k + 1 + 1 := hb.1
    have hvb : barV V k (truncateSimplex k ul) :=
      TRUNCATE_SIMPLEX_BARV V k (k + 1) ul hb (by omega)
    have hlm : hl (truncateSimplex k ul) ≤ hl ul :=
      HL_DECREASE V ul (k + 1) k hV hb (by omega)
    have hlt : hl (truncateSimplex k ul) < Real.sqrt 2 := lt_of_le_of_lt hlm hl2
    have hihr : omegaList V (truncateSimplex k ul)
        = circumcenter (setOfList (truncateSimplex k ul)) :=
      ih (truncateSimplex k ul) hlt hvb
    have hsubV : setOfList (truncateSimplex k ul) ⊆ setOfList ul :=
      SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul k (by rw [hlenU]; omega)
    have hp0 : circumcenter (setOfList (truncateSimplex k ul)) ∈
        (affineSpan ℝ (setOfList ul) : Set V3) := by
      have h1 : (affineSpan ℝ (setOfList (truncateSimplex k ul)) : AffineSubspace ℝ V3) ≤
          (affineSpan ℝ (setOfList ul) : AffineSubspace ℝ V3) := affineSpan_mono ℝ hsubV
      exact h1 (BARV_CIRCUMCENTER_EXISTS V (truncateSimplex k ul) k hV hvb)
    have hvne : (voronoiList V ul).Nonempty := Set.nonempty_iff_ne_empty.mpr
      (BARV_IMP_VORONOI_LIST_NOT_EMPTY V ul (k + 1) hb)
    have hAne : ((affineSpan ℝ (voronoiList V ul) : AffineSubspace ℝ V3) : Set V3).Nonempty :=
      ⟨hvne.some, mem_affineSpan ℝ hvne.some_mem⟩
    have hAcv : Convex ℝ ((affineSpan ℝ (voronoiList V ul) : AffineSubspace ℝ V3) : Set V3) :=
      AffineSubspace.convex _
    have hAcl : IsClosed ((affineSpan ℝ (voronoiList V ul) : AffineSubspace ℝ V3) : Set V3) :=
      AffineSubspace.closed_of_finiteDimensional _
    obtain ⟨p, hpA, hpclose⟩ :
        ∃ q : V3, q ∈ ((affineSpan ℝ (voronoiList V ul) : AffineSubspace ℝ V3) : Set V3) ∧
          ∀ z ∈ ((affineSpan ℝ (voronoiList V ul) : AffineSubspace ℝ V3) : Set V3),
            dist (circumcenter (setOfList (truncateSimplex k ul))) q ≤
              dist (circumcenter (setOfList (truncateSimplex k ul))) z :=
      ⟨closestPoint _ _, p7_closest_point_exists _ _ hAne hAcl hAcv⟩
    have hhdmem : hdV ul ∈ setOfList ul := HD_IN_SET_OF_LIST ul (by rw [hlenU]; omega)
    have hpspan : p ∈ (affineSpan ℝ (setOfList ul) : Set V3) := by
      by_contra hcontra
      obtain ⟨x, n, hpxn, hx, horth⟩ := AFFINE_HULL_PROJECTION_EXISTS (setOfList ul) p
        (Set.nonempty_iff_ne_empty.mp ⟨hdV ul, hhdmem⟩)
      have hlt2 : dist x (circumcenter (setOfList (truncateSimplex k ul))) <
          dist p (circumcenter (setOfList (truncateSimplex k ul))) :=
        p7_proj_dist_lt_affine (setOfList ul) p
          (circumcenter (setOfList (truncateSimplex k ul))) x n
          hp0 hcontra hpxn hx horth
      have hxeq : ∀ u ∈ setOfList ul, dist x u = dist x (hdV ul) := by
        intro u hu
        have hpbis : dist p (hdV ul) = dist p u :=
          (MHFTTZN2 V ul (k + 1) hV hb p).mp hpA u hu
        exact AFFINE_HULL_PROJECTION_DIST_EQ (setOfList ul) p u (hdV ul) x n hu hhdmem
          hpbis.symm hpxn horth
      have hxA : x ∈ ((affineSpan ℝ (voronoiList V ul) : AffineSubspace ℝ V3) : Set V3) :=
        (MHFTTZN2 V ul (k + 1) hV hb x).mpr (fun u hu => (hxeq u hu).symm)
      rw [dist_comm x, dist_comm p] at hlt2
      exact absurd hlt2 (not_lt.mpr (hpclose x hxA))
    have hc : p = circumcenter (setOfList ul) := by
      have h2 := MHFTTZN3 V ul (k + 1) hV hb
      have hmem : p ∈ ((affineSpan ℝ (voronoiList V ul) : AffineSubspace ℝ V3) : Set V3) ∩
          (affineSpan ℝ (setOfList ul) : Set V3) := ⟨hpA, hpspan⟩
      rw [h2] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have hpvl : p ∈ voronoiList V ul := by
      rw [hc]
      show (circumcenter (setOfList ul) : V3) ∈ ⋂₀ {voronoiClosed V v | v ∈ setOfList ul}
      rw [Set.mem_sInter]
      intro T hT
      obtain ⟨v, hv, rfl⟩ := by simpa using hT
      intro w hw
      by_cases hwS : w ∈ setOfList ul
      · have h1 := HL_PROPERTIES V ul (k + 1) hV hb v hv
        have h2 := HL_PROPERTIES V ul (k + 1) hV hb w hwS
        rw [h1, h2]
      · rw [dist_comm (circumcenter (setOfList ul)) v,
          dist_comm (circumcenter (setOfList ul)) w]
        exact le_of_lt (XYOFCGX V (setOfList ul) (circumcenter (setOfList ul)) hV
          (BARV_SUBSET V (k + 1) ul hb) (BARV_AFFINE_INDEPENDENT V ul (k + 1) hV hb) rfl hl2
          v w hv ⟨hw, hwS⟩)
    have homega : omegaListN V ul k = circumcenter (setOfList (truncateSimplex k ul)) := by
      rw [← hihr]
      exact (OMEGA_LIST_LEMMA V ul k (by rw [hlenU]; omega)).symm
    have htrunc : truncateSimplex (k + 1) ul = ul :=
      ((TRUNCATE_SIMPLEX_INITIAL_SUBLIST (k + 1) ul ul).mpr
        ⟨⟨[], by simp⟩, hb.1⟩).1
    have hfinal : omegaList V ul = p := by
      have e1 : omegaList V ul = omegaListN V ul (k + 1) := by
        show omegaListN V ul (ul.length - 1) = omegaListN V ul (k + 1)
        rw [show ul.length - 1 = k + 1 from by rw [hlenU]; omega]
      rw [e1, omegaListN, htrunc, homega]
      exact p7_closest_point_unique (voronoiList V ul) _ p (CONVEX_VORONOI_LIST V ul) hpvl
        (fun z hz => hpclose z (subset_affineSpan ℝ (voronoiList V ul) hz))
    rw [hfinal, hc]

/-! ## AFFINE_HULL_PROJECTION_SEPARATES .. AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS -/

/-! ### Private `V3` dot-product linearity helpers

Transports `add`, `smul`, and `Finset.sum` across `WithLp.ofLp` for `dotProduct`. -/

/-- Dot symmetry at `V3`. -/
private theorem p7_dot_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a :=
  dotProduct_comm (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

/-- Scalar action in the left dot argument at `V3`. -/
private theorem p7_smul_dot_left (t : ℝ) (a b : V3) : (t • a) ⬝ᵥ b = t * (a ⬝ᵥ b) :=
  smul_dotProduct t (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)

/-- Distributivity in the left dot argument at `V3`. -/
private theorem p7_add_dot_left (a b c : V3) : (a + b) ⬝ᵥ c = a ⬝ᵥ c + b ⬝ᵥ c := by
  simp only [WithLp.ofLp_add, add_dotProduct]

/-- Finset-sum exchange in the left dot argument at `V3` (by Finset induction,
since the `V3`-sum and the pi-sum live in different `AddCommMonoid` instances). -/
private theorem p7_sum_dot_left {ι : Type*} (s : Finset ι) (f : ι → V3) (c : V3) :
    ((∑ j ∈ s, f j : V3)) ⬝ᵥ c = ∑ j ∈ s, (f j ⬝ᵥ c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, p7_add_dot_left, ih]

-- Proved via `mem_affineSpan_iff_eq_affineCombination` and `Finset.centerMass_mem_convexHull`.
/-- HL `AFFINE_HULL_PROJECTION_SEPARATES` (Rogers.hl:7431). -/
theorem AFFINE_HULL_PROJECTION_SEPARATES (S : Set V3) (p : V3) (hfin : S.Finite)
    (hp : p ∈ (affineSpan ℝ S : Set V3)) (hnc : ¬ p ∈ convexHull ℝ S) :
    ∃ u ∈ S, ∀ x n : V3, p = x + n → x ∈ (affineSpan ℝ (S \ {u}) : Set V3) →
      (∀ v ∈ S \ {u}, ∀ w ∈ S \ {u}, (v - w) ⬝ᵥ n = 0) →
        (p - x) ⬝ᵥ (u - x) ≤ 0 := by
  classical
  have hne : S.Nonempty := by
    by_contra hcon
    push_neg at hcon
    rw [hcon, AffineSubspace.span_empty, AffineSubspace.bot_coe] at hp
    exact absurd hp (Set.notMem_empty p)
  have hrange : Set.range (Subtype.val : S → V3) = S := Subtype.range_val
  rw [← hrange] at hp
  obtain ⟨s, w, hwsum, hpw⟩ :=
    (mem_affineSpan_iff_eq_affineCombination (k := ℝ) (V := V3) (P := V3) (p1 := p)
      (p := (Subtype.val : S → V3))).mp hp
  have h1 : s.affineCombination ℝ (Subtype.val : S → V3) w = ∑ j ∈ s, w j • ((j : V3)) :=
    s.affineCombination_eq_linear_combination (Subtype.val : S → V3) w hwsum
  have hpc : ∑ j ∈ s, w j • ((j : V3)) = p := h1.symm.trans hpw.symm
  have hall : ∃ j ∈ s, w j < 0 := by
    by_contra hcon
    push_neg at hcon
    refine hnc ?_
    have hcm : s.centerMass w (fun x : S => (x : V3)) ∈ convexHull ℝ S :=
      s.centerMass_mem_convexHull hcon (by rw [hwsum]; positivity) (fun j _ => j.property)
    have hcmeq : s.centerMass w (fun x : S => (x : V3)) = p := by
      have hz : s.centerMass w (fun x : S => (x : V3))
          = ∑ j ∈ s, w j • ((j : V3)) :=
        s.centerMass_eq_of_sum_1 (fun x : S => (x : V3)) hwsum
      rw [hz, hpc]
    rwa [hcmeq] at hcm
  obtain ⟨i, his, hwi⟩ := hall
  refine ⟨(i : V3), i.property, ?_⟩
  intro x n hpxn hxspan horth
  have hsubn : n = p - x := by rw [hpxn]; abel
  have hsum : ∑ j ∈ s, w j • ((j : V3) - x) = n := by
    calc ∑ j ∈ s, w j • ((j : V3) - x)
        = ∑ j ∈ s, (w j • (j : V3) - w j • x) :=
          Finset.sum_congr rfl (fun j _ => smul_sub _ _ _)
      _ = (∑ j ∈ s, w j • (j : V3)) - (∑ j ∈ s, w j • x) :=
          Finset.sum_sub_distrib (fun j => w j • (j : V3)) (fun j => w j • x)
      _ = p - (∑ j ∈ s, w j) • x := by rw [hpc, Finset.sum_smul]
      _ = p - x := by rw [hwsum, one_smul]
      _ = n := hsubn.symm
  have hdot : n ⬝ᵥ n = ∑ j ∈ s, w j * (((j : V3) - x) ⬝ᵥ n) := by
    calc n ⬝ᵥ n = ((∑ j ∈ s, w j • ((j : V3) - x) : V3)) ⬝ᵥ n := by rw [hsum]
      _ = ∑ j ∈ s, ((w j • ((j : V3) - x)) ⬝ᵥ n) := p7_sum_dot_left _ _ _
      _ = ∑ j ∈ s, w j * (((j : V3) - x) ⬝ᵥ n) :=
          Finset.sum_congr rfl
            (fun j _ => p7_smul_dot_left (w j) ((j : V3) - x) n)
  have hzero : ∀ j ∈ s, (j : V3) ≠ (i : V3) → ((j : V3) - x) ⬝ᵥ n = 0 := by
    intro j hj hjne
    have hjS : (j : V3) ∈ S \ {(i : V3)} :=
      ⟨j.property, fun hh => hjne (Set.mem_singleton_iff.mp hh)⟩
    exact (ORTHOGONAL_TO_AFFINE_HULL_EQ (S \ {(i : V3)}) n).mp horth (j : V3)
      (mem_affineSpan ℝ hjS) x hxspan
  have hnn : 0 ≤ n ⬝ᵥ n := by rw [← norm_sq_eq_dot n]; exact sq_nonneg _
  have hkey : ((i : V3) - x) ⬝ᵥ n ≤ 0 := by
    by_contra hcon
    push_neg at hcon
    have hneg : w i * (((i : V3) - x) ⬝ᵥ n) < 0 := mul_neg_of_neg_of_pos hwi hcon
    have hsingle : ∑ j ∈ s, w j * (((j : V3) - x) ⬝ᵥ n)
        = w i * (((i : V3) - x) ⬝ᵥ n) :=
      Finset.sum_eq_single_of_mem i his
        (fun j hj hjne => by
          rw [hzero j hj (fun hh => hjne (Subtype.ext hh)), mul_zero])
    rw [hsingle] at hdot
    linarith
  rw [← hsubn, p7_dot_comm]
  exact hkey

-- Proved via `AFFINE_HULL_PROJECTION_SEPARATES`, `AFFINE_HULL_CIRCUMCENTER_PROJECTION`, `OAPVION1/2`, and `XYOFCGX`.
/-- HL `XNHPWAB2` (Rogers.hl:7497). -/
theorem XNHPWAB2 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    omegaList V ul ∈ convexHull ℝ (setOfList ul) := by
  classical
  by_cases hmem : omegaList V ul ∈ convexHull ℝ (setOfList ul)
  · exact hmem
  · have hc : omegaList V ul = circumcenter (setOfList ul) := XNHPWAB1 V ul k hV hb hl2
    have hind : ¬ affineDependent (setOfList ul) := BARV_AFFINE_INDEPENDENT V ul k hV hb
    have hSV : setOfList ul ⊆ V := BARV_SUBSET V k ul hb
    have hfin : (setOfList ul).Finite :=
      finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp hind)
    obtain ⟨u, huS, husep⟩ := AFFINE_HULL_PROJECTION_SEPARATES (setOfList ul)
      (omegaList V ul) hfin
      (by rw [hc]; exact BARV_CIRCUMCENTER_EXISTS V ul k hV hb) hmem
    by_cases hdel : setOfList ul \ {u} = ∅
    · -- `S` is a singleton: `omegaList = u ∈ convex hull {u}`
      have hSu : setOfList ul = {u} :=
        Set.Subset.antisymm (fun x hx => by
          by_contra hne
          have hxx : x ∈ setOfList ul \ {u} := ⟨hx, hne⟩
          rw [hdel] at hxx
          exact absurd hxx (Set.notMem_empty x)) (Set.singleton_subset_iff.mpr huS)
      have hpu : omegaList V ul = u := by
        rw [hc, hSu, CIRCUMCENTER_1]
      refine absurd ?_ hmem
      rw [hpu, hSu, convexHull_singleton]
      exact Set.mem_singleton u
    · -- main case: project the circumcenter of `S \ {u}`
      have hne : setOfList ul \ {u} ≠ ∅ := hdel
      have hind_t : ¬ affineDependent (setOfList ul \ {u}) :=
        p7_hind_subset (setOfList ul) (setOfList ul \ {u}) hind (Set.diff_subset)
      obtain ⟨n0, hdec, hn0⟩ := AFFINE_HULL_CIRCUMCENTER_PROJECTION (setOfList ul)
        (setOfList ul \ {u}) hind (Set.diff_subset) hne
      obtain ⟨v, hvdel⟩ := Set.nonempty_iff_ne_empty.mpr hne
      set p0 : V3 := circumcenter (setOfList ul \ {u}) with hp0def
      have hvS : v ∈ setOfList ul := Set.diff_subset hvdel
      have hp0mem : p0 ∈ (affineSpan ℝ (setOfList ul \ {u}) : Set V3) :=
        OAPVION1 (setOfList ul \ {u}) hne hind_t
      have hvmem : v ∈ (affineSpan ℝ (setOfList ul \ {u}) : Set V3) :=
        mem_affineSpan ℝ hvdel
      have horth := (ORTHOGONAL_TO_AFFINE_HULL_EQ (setOfList ul \ {u}) n0).mp hn0
      have hpe : omegaList V ul = p0 + n0 := hc.trans hdec
      have hsubn : (p0 - omegaList V ul : V3) = -n0 := by rw [hpe]; abel
      have hnn0 : dist p0 (omegaList V ul) = ‖n0‖ := by
        rw [dist_eq_norm, hsubn, norm_neg]
      have hdec1 : ((p0 + n0) - v : V3) = (p0 - v) + n0 := by abel
      have hA : dist (omegaList V ul) v ^ 2 = dist p0 v ^ 2 + ‖n0‖ ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, hpe, hdec1, norm_add_sq_real, inner_eq_dot,
          horth p0 hp0mem v hvmem]
        ring
      have hdec2 : ((p0 + n0) - u : V3) = (p0 - u) + n0 := by abel
      have hB : dist (omegaList V ul) u ^ 2
          = dist p0 u ^ 2 + ‖n0‖ ^ 2 + 2 * ((p0 - u) ⬝ᵥ n0) := by
        rw [dist_eq_norm, dist_eq_norm, hpe, hdec2, norm_add_sq_real, inner_eq_dot]
        ring
      have hpu : dist (omegaList V ul) u = dist (omegaList V ul) v := by
        rw [hc, ← OAPVION2_concl (setOfList ul) hind u huS,
          ← OAPVION2_concl (setOfList ul) hind v hvS]
      have hsep := husep p0 n0 hpe hp0mem hn0
      have hcross : 0 ≤ (p0 - u) ⬝ᵥ n0 := by
        have h1' : (omegaList V ul - p0 : V3) = n0 := by rw [hpe]; abel
        have h0 : ((n0 : V3)) ⬝ᵥ ((u - p0 : V3))
            = ((u - p0 : V3)) ⬝ᵥ ((n0 : V3)) := p7_dot_comm n0 (u - p0)
        have hsep2 : (u - p0) ⬝ᵥ n0 ≤ 0 := by
          rw [← h0]
          have h5 : ((n0 : V3)) ⬝ᵥ ((u - p0 : V3))
              = ((omegaList V ul - p0 : V3)) ⬝ᵥ ((u - p0 : V3)) := by rw [h1']
          rw [h5]
          exact hsep
        have hcomm : (p0 - u) ⬝ᵥ n0 + (u - p0) ⬝ᵥ n0 = 0 := by
          have e1 : (p0 - u) ⬝ᵥ n0 = (p0 ⬝ᵥ n0) - (u ⬝ᵥ n0) := by
            rw [← inner_eq_dot (p0 - u) n0, ← inner_eq_dot p0 n0, ← inner_eq_dot u n0,
              inner_sub_left]
          have e3 : (u - p0) ⬝ᵥ n0 = (u ⬝ᵥ n0) - (p0 ⬝ᵥ n0) := by
            rw [← inner_eq_dot (u - p0) n0, ← inner_eq_dot u n0, ← inner_eq_dot p0 n0,
              inner_sub_left]
          rw [e1, e3]
          ring
        linarith
      have hsq : dist p0 u ^ 2 ≤ dist p0 v ^ 2 := by
        have hpu2 : dist (omegaList V ul) u ^ 2 = dist (omegaList V ul) v ^ 2 := by
          rw [hpu]
        have e2 : dist p0 u ^ 2
            = dist (omegaList V ul) u ^ 2 - ‖n0‖ ^ 2 - 2 * ((p0 - u) ⬝ᵥ n0) := by
          linarith [hB]
        linarith [hA, hpu2, hcross, e2]
      have hr2 : radV (setOfList ul \ {u}) < Real.sqrt 2 :=
        lt_of_le_of_lt (RADV_MONO (setOfList ul) (setOfList ul \ {u}) hind
          (Set.diff_subset) hne) hl2
      have hu' : u ∈ V \ (setOfList ul \ {u}) :=
        ⟨hSV huS, fun hh => hh.2 rfl⟩
      have hxy := XYOFCGX V (setOfList ul \ {u}) p0 hV
        (Set.diff_subset.trans hSV) hind_t rfl hr2 v u hvdel hu'
      rw [dist_comm u p0, dist_comm v p0] at hxy
      have hle : dist p0 u ≤ dist p0 v := by
        have g1 := dist_nonneg (x := p0) (y := u)
        have g2 := dist_nonneg (x := p0) (y := v)
        nlinarith
      linarith

/-- HL `XNHPWAB4` (Rogers.hl:7691): the truncated circumradii increase
strictly. -/
theorem XNHPWAB4 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    ∀ i j : ℕ, i < j → j ≤ k →
      hl (truncateSimplex i ul) < hl (truncateSimplex j ul) := by
  intro i j hij hjk
  have hblen : ul.length = k + 1 := hb.1
  have hbj : barV V j (truncateSimplex j ul) := TRUNCATE_SIMPLEX_BARV V j k ul hb hjk
  have hbi : barV V i (truncateSimplex i ul) :=
    TRUNCATE_SIMPLEX_BARV V i k ul hb (le_trans (le_of_lt hij) hjk)
  have hlenj : (truncateSimplex j ul).length = j + 1 := hbj.1
  have hleni : (truncateSimplex i ul).length = i + 1 := hbi.1
  have hlsj : hl (truncateSimplex j ul) < Real.sqrt 2 :=
    lt_of_le_of_lt (HL_DECREASE V ul k j hV hb hjk) hl2
  have hlsi : hl (truncateSimplex i ul) < Real.sqrt 2 :=
    lt_of_le_of_lt (HL_DECREASE V ul k i hV hb (le_trans (le_of_lt hij) hjk)) hl2
  have htr : truncateSimplex i (truncateSimplex j ul) = truncateSimplex i ul :=
    TRUNCATE_TRUNCATE_SIMPLEX ul i j (le_of_lt hij) (by omega)
  have hsub : setOfList (truncateSimplex i ul) ⊆ setOfList (truncateSimplex j ul) := by
    rw [← htr]
    exact SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET (truncateSimplex j ul) i (by rw [hlenj]; omega)
  have hyne : setOfList (truncateSimplex i ul) ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨hdV (truncateSimplex i ul),
      HD_IN_SET_OF_LIST _ (by rw [hleni]; omega)⟩
  have hinx : ¬ affineDependent (setOfList (truncateSimplex j ul)) :=
    BARV_AFFINE_INDEPENDENT V (truncateSimplex j ul) j hV hbj
  have hiny : ¬ affineDependent (setOfList (truncateSimplex i ul)) :=
    BARV_AFFINE_INDEPENDENT V (truncateSimplex i ul) i hV hbi
  obtain ⟨v, hvx, hvy⟩ : ∃ v ∈ setOfList (truncateSimplex j ul),
      v ∉ setOfList (truncateSimplex i ul) := by
    by_contra hcon
    push_neg at hcon
    have heq : setOfList (truncateSimplex j ul) = setOfList (truncateSimplex i ul) :=
      Set.Subset.antisymm hcon hsub
    have h1 := MHFTTZN1 V (truncateSimplex j ul) j hV hbj
    have h2 := MHFTTZN1 V (truncateSimplex i ul) i hV hbi
    rw [heq] at h1
    have h3 : (i : ℤ) = (j : ℤ) := h2.symm.trans h1
    omega
  by_cases hd0 : dist (circumcenter (setOfList (truncateSimplex i ul)))
      (circumcenter (setOfList (truncateSimplex j ul))) = 0
  · -- same circumcenter: strict inequality from the XYOFCGX gap at the extra vertex
    have hcxy : circumcenter (setOfList (truncateSimplex i ul))
        = circumcenter (setOfList (truncateSimplex j ul)) := dist_eq_zero.mp hd0
    have hxy := XYOFCGX V (setOfList (truncateSimplex i ul))
      (circumcenter (setOfList (truncateSimplex i ul))) hV
      (BARV_SUBSET V i (truncateSimplex i ul) hbi) hiny rfl hlsi
      (hdV (truncateSimplex i ul)) v
      (HD_IN_SET_OF_LIST _ (by rw [hleni]; omega))
      ⟨BARV_SUBSET V j (truncateSimplex j ul) hbj hvx, hvy⟩
    have hdydx : hdV (truncateSimplex i ul) = hdV (truncateSimplex j ul) := by
      rw [HD_TRUNCATE_SIMPLEX ul i (by omega),
        HD_TRUNCATE_SIMPLEX ul j (by omega)]
    have hr1 : radV (setOfList (truncateSimplex i ul))
        = dist (circumcenter (setOfList (truncateSimplex i ul)))
            (hdV (truncateSimplex i ul)) :=
      OAPVION2_concl _ hiny _ (HD_IN_SET_OF_LIST _ (by rw [hleni]; omega))
    have hr2 : radV (setOfList (truncateSimplex j ul))
        = dist (circumcenter (setOfList (truncateSimplex j ul))) v :=
      OAPVION2_concl _ hinx _ hvx
    rw [hcxy, hdydx] at hxy
    show radV (setOfList (truncateSimplex i ul)) < radV (setOfList (truncateSimplex j ul))
    rw [hr1, hr2, hcxy, hdydx,
      dist_comm (circumcenter (setOfList (truncateSimplex j ul)))
        (hdV (truncateSimplex j ul)),
      dist_comm (circumcenter (setOfList (truncateSimplex j ul))) v]
    exact hxy
  · -- different centers: Pythagoras gives the strict square inequality
    have hA := AFFINE_HULL_RADV (setOfList (truncateSimplex j ul))
      (setOfList (truncateSimplex i ul)) hinx hsub hyne
    have hd : 0 < dist (circumcenter (setOfList (truncateSimplex i ul)))
        (circumcenter (setOfList (truncateSimplex j ul))) :=
      lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    have hsq : radV (setOfList (truncateSimplex i ul)) ^ 2
        < radV (setOfList (truncateSimplex j ul)) ^ 2 := by
      rw [hA.1]
      have hdp : 0 < dist (circumcenter (setOfList (truncateSimplex i ul)))
          (circumcenter (setOfList (truncateSimplex j ul))) ^ 2 :=
        pow_pos hd 2
      linarith [hA.2.2]
    show radV (setOfList (truncateSimplex i ul)) < radV (setOfList (truncateSimplex j ul))
    exact (sq_lt_sq₀ hA.2.2 hA.2.1).mp hsq

/-- HL `OMEGA_LIST_N_IN_CONVEX_HULL` (Rogers.hl:7869). -/
theorem OMEGA_LIST_N_IN_CONVEX_HULL (V : Set V3) (ul : List V3) (k i : ℕ)
    (hV : Packing V) (hb : barV V k ul) (hik : i ≤ k)
    (hl2 : hl ul < Real.sqrt 2) :
    omegaListN V ul i ∈ convexHull ℝ (setOfList ul) := by
  have hblen : ul.length = k + 1 := hb.1
  have hbvl : barV V i (truncateSimplex i ul) := TRUNCATE_SIMPLEX_BARV V i k ul hb hik
  have heq : omegaListN V ul i = omegaList V (truncateSimplex i ul) :=
    (OMEGA_LIST_LEMMA V ul i (by rw [hblen]; omega)).symm
  rw [heq]
  have hl2i : hl (truncateSimplex i ul) < Real.sqrt 2 :=
    lt_of_le_of_lt (HL_DECREASE V ul k i hV hb hik) hl2
  have hsub : setOfList (truncateSimplex i ul) ⊆ setOfList ul :=
    SET_OF_LIST_TRUNCATE_SIMPLEX_SUBSET ul i (by rw [hblen]; omega)
  exact convexHull_mono hsub (XNHPWAB2 V (truncateSimplex i ul) i hV hbvl hl2i)

/-- HL `WAUFCHE1` (Rogers.hl:8186). -/
theorem WAUFCHE1 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) : hl ul ≤ dist (omegaList V ul) (hdV ul) := by
  have hlen : 1 ≤ ul.length := by rw [hb.1]; omega
  have hdVmem : hdV ul ∈ setOfList ul := HD_IN_SET_OF_LIST ul hlen
  have hind := BARV_AFFINE_INDEPENDENT V ul k hV hb
  obtain ⟨x, n, hp, hx, hn⟩ := AFFINE_HULL_PROJECTION_EXISTS (setOfList ul)
    (omegaList V ul) (Set.nonempty_iff_ne_empty.mp ⟨hdV ul, hdVmem⟩)
  have homem := OMEGA_LIST_IN_VORONOI_LIST V ul k hb
  have hxeq : ∀ v ∈ setOfList ul, dist x v = dist x (hdV ul) := by
    intro v hv
    have hv2 : v ∈ V := BARV_SUBSET V k ul hb hv
    have hvd : hdV ul ∈ V := BARV_SUBSET V k ul hb hdVmem
    have h2 : omegaList V ul ∈ voronoiClosed V v := homem _ (by simpa using ⟨v, hv, rfl⟩)
    have h3 : omegaList V ul ∈ voronoiClosed V (hdV ul) :=
      homem _ (by simpa using ⟨hdV ul, hdVmem, rfl⟩)
    have h1 : dist (omegaList V ul) v = dist (omegaList V ul) (hdV ul) :=
      le_antisymm (h2 (hdV ul) hvd) (h3 v hv2)
    exact AFFINE_HULL_PROJECTION_DIST_EQ (setOfList ul) (omegaList V ul) v (hdV ul) x n
      hv hdVmem h1 hp hn
  have hxc : x = circumcenter (setOfList ul) :=
    OAPVION3_concl (setOfList ul) hind x hx ⟨dist x (hdV ul), fun w hw => hxeq w hw⟩
  have hle : dist x (hdV ul) ≤ dist (omegaList V ul) (hdV ul) :=
    AFFINE_HULL_PROJECTION_DIST_LE (setOfList ul) (omegaList V ul) (hdV ul) x n
      hdVmem hp hx hn
  show radV (setOfList ul) ≤ dist (omegaList V ul) (hdV ul)
  rw [OAPVION2_concl (setOfList ul) hind (hdV ul) hdVmem, ← hxc]
  exact hle

/-- HL `WAUFCHE2` (Rogers.hl:8249). -/
theorem WAUFCHE2 (V : Set V3) (ul : List V3) (k : ℕ) (hV : Packing V)
    (hb : barV V k ul) (hl2 : hl ul < Real.sqrt 2) :
    hl ul = dist (omegaList V ul) (hdV ul) := by
  rw [HL_EQ_DIST0 V k ul hV hb, XNHPWAB1 V ul k hV hb hl2]

/-- HL `CIRCUMCENTER_IN_VORONOI_SET` (Rogers.hl:8276). -/
theorem CIRCUMCENTER_IN_VORONOI_SET (V S : Set V3) (hV : Packing V)
    (hSV : S ⊆ V) (hind : ¬ affineDependent S) (hr : radV S < Real.sqrt 2) :
    circumcenter S ∈ voronoiSet V S := by
  have hxy := XYOFCGX V S (circumcenter S) hV hSV hind rfl hr
  show circumcenter S ∈ ⋂₀ {voronoiClosed V v | v ∈ S}
  rw [Set.mem_sInter]
  intro T hT
  obtain ⟨w, hwS, rfl⟩ := by simpa using hT
  intro w' hw'
  by_cases hmem : w' ∈ S
  · have h1 := OAPVION2_concl S hind w hwS
    have h2 := OAPVION2_concl S hind w' hmem
    rw [← h1, ← h2]
  · have hw'V : w' ∈ V \ S := ⟨hw', hmem⟩
    have hgap := hxy w w' hwS hw'V
    rw [dist_comm w' (circumcenter S), dist_comm w (circumcenter S)] at hgap
    exact le_of_lt hgap

/-- HL `NEIGHBORHOOD_lemma` (Rogers.hl:8305). -/
theorem NEIGHBORHOOD_lemma (V S : Set V3) (p : V3) (hV : Packing V)
    (hSV : S ⊆ V)
    (hgap : ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball p r, ∀ u ∈ S, ∀ v ∈ V \ S,
      dist v x > dist u x := by
  by_cases hSE : S = ∅
  · refine ⟨1, by norm_num, ?_⟩
    rw [hSE]
    intro x _ u hu
    exact absurd hu (by simp)
  by_cases hVE : V \ S = ∅
  · refine ⟨1, by norm_num, ?_⟩
    intro x _ u _ v hv
    exact absurd hv (by simp [hVE])
  obtain ⟨v0, hv0⟩ := Set.nonempty_iff_ne_empty.mpr hVE
  have hR : ∀ u ∈ S, dist u p < dist v0 p := fun u hu => hgap u hu v0 hv0
  have hfin1 : (V ∩ Metric.ball p (dist v0 p)).Finite := KIUMVTC p (dist v0 p) V hV
  have hfin2 : (V ∩ Metric.ball p (dist v0 p + 2)).Finite :=
    KIUMVTC p (dist v0 p + 2) V hV
  have hSfin : S.Finite := hfin1.subset fun u hu =>
    ⟨hSV hu, Metric.mem_ball.mpr (hR u hu)⟩
  have hWfin : ((V \ S) ∩ Metric.ball p (dist v0 p + 2)).Finite :=
    hfin2.subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨u0, hu0⟩ := Set.nonempty_iff_ne_empty.mpr hSE
  have hv0b : v0 ∈ Metric.ball p (dist v0 p + 2) :=
    Metric.mem_ball.mpr (show dist v0 p < dist v0 p + 2 by linarith)
  have hv0W : v0 ∈ (V \ S) ∩ Metric.ball p (dist v0 p + 2) := ⟨hv0, hv0b⟩
  have hPW : (S ×ˢ ((V \ S) ∩ Metric.ball p (dist v0 p + 2))).Finite :=
    hSfin.prod hWfin
  have hmem0 : (u0, v0) ∈ S ×ˢ ((V \ S) ∩ Metric.ball p (dist v0 p + 2)) :=
    ⟨hu0, hv0W⟩
  have hPWne : (S ×ˢ ((V \ S) ∩ Metric.ball p (dist v0 p + 2))).Nonempty :=
    ⟨(u0, v0), hmem0⟩
  have hgapU : (fun z : V3 × V3 => dist z.2 p - dist z.1 p) (u0, v0) ∈
      (Set.Finite.toFinset hPW).image
        (fun z : V3 × V3 => dist z.2 p - dist z.1 p) := by
    refine Finset.mem_image.mpr ⟨(u0, v0), ?_, rfl⟩
    exact Set.Finite.mem_toFinset _ |>.mpr hmem0
  have hgne : ((Set.Finite.toFinset hPW).image
      (fun z : V3 × V3 => dist z.2 p - dist z.1 p)).Nonempty :=
    ⟨_, hgapU⟩
  set gaps : Finset ℝ := (Set.Finite.toFinset hPW).image
      (fun z : V3 × V3 => dist z.2 p - dist z.1 p) with hgdef
  set d : ℝ := Finset.min' gaps hgne with hddef
  have hdmin2 : ∀ b ∈ gaps, d ≤ b := fun b hb => Finset.min'_le gaps b hb
  have hdm0 : d ≤ dist v0 p - dist u0 p := by
    have h1 := hdmin2 ((fun z : V3 × V3 => dist z.2 p - dist z.1 p) (u0, v0)) hgapU
    simpa using h1
  have hdin2 : d ∈ gaps := Finset.min'_mem gaps hgne
  obtain ⟨w, hwU, hdweq⟩ := Finset.mem_image.mp hdin2
  have hwP : w ∈ S ×ˢ ((V \ S) ∩ Metric.ball p (dist v0 p + 2)) :=
    (Set.Finite.mem_toFinset _).mp hwU
  have hdw : dist w.2 p - dist w.1 p = d := hdweq
  have hgtw : dist w.1 p < dist w.2 p := hgap w.1 hwP.1 w.2 hwP.2.1
  have hdpos : 0 < d := by rw [← hdw]; linarith
  refine ⟨min (d / 2) (1 / 2), lt_min (by linarith) (by norm_num), ?_⟩
  intro x hx u hu v hv
  have hxp : dist p x < min (d / 2) (1 / 2) := by
    rw [dist_comm]; exact Metric.mem_ball.mp hx
  have hxd : dist p x < d / 2 := lt_of_lt_of_le hxp (min_le_left _ _)
  have hxh : dist p x < 1 / 2 := lt_of_lt_of_le hxp (min_le_right _ _)
  have hsymm : dist p x = dist x p := dist_comm p x
  by_cases hvin : v ∈ (V \ S) ∩ Metric.ball p (dist v0 p + 2)
  · have hmem2 : (u, v) ∈ S ×ˢ ((V \ S) ∩ Metric.ball p (dist v0 p + 2)) :=
      ⟨hu, hvin⟩
    have hd' : d ≤ dist v p - dist u p := by
      have h1 := hdmin2 ((fun z : V3 × V3 => dist z.2 p - dist z.1 p) (u, v))
        (Finset.mem_image.mpr ⟨(u, v), Set.Finite.mem_toFinset _ |>.mpr hmem2, rfl⟩)
      simpa using h1
    have h1 : dist v p ≤ dist v x + dist x p := dist_triangle v x p
    have h2 : dist u x ≤ dist u p + dist p x := dist_triangle u p x
    linarith
  · have hfar : dist v0 p + 2 ≤ dist v p := by
      have h1' : ¬ dist v p < dist v0 p + 2 := fun h =>
        hvin ⟨hv, Metric.mem_ball.mpr h⟩
      exact le_of_not_gt h1'
    have h2' : dist u p < dist v0 p := hR u hu
    have h3 : dist v p - dist x p ≤ dist v x := by
      linarith [dist_triangle v x p]
    have h4' : dist u x ≤ dist u p + dist p x := dist_triangle u p x
    linarith
/-- HL `SUBSPACES_INTER_BALL_EQ_IMP_EQ` (Rogers.hl:8454). HL `subspace s`
(linear-subspace-as-set predicate) is rendered by the existential over
`Submodule ℝ V3`. -/
theorem SUBSPACES_INTER_BALL_EQ_IMP_EQ (s t : Set V3) (r : ℝ)
    (hs : ∃ K : Submodule ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : Submodule ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball 0 r = t ∩ Metric.ball 0 r) :
    s = t := by
  obtain ⟨Ks, rfl⟩ := hs
  obtain ⟨Kt, rfl⟩ := ht
  have key : ∀ K₁ K₂ : Submodule ℝ V3,
      ((K₁ ∩ Metric.ball 0 r : Set V3) : Set V3) =
        ((K₂ ∩ Metric.ball 0 r : Set V3) : Set V3) →
      (K₁ : Set V3) ⊆ K₂ := by
    intro K₁ K₂ h'
    intro v hv
    rcases eq_or_ne v 0 with h0 | h0
    · exact h0.symm ▸ K₂.zero_mem
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr h0
      have hcpos : 0 < r / (‖v‖ + 1) := div_pos hr (by positivity)
      have hcne : r / (‖v‖ + 1) ≠ 0 := ne_of_gt hcpos
      have hcball : ‖((r / (‖v‖ + 1)) • v : V3)‖ < r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcpos, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity : (0:ℝ) < ‖v‖ + 1)]
        linarith
      have hmem : ((r / (‖v‖ + 1)) • v : V3) ∈ (K₁ ∩ Metric.ball 0 r : Set V3) :=
        ⟨K₁.smul_mem _ hv, Metric.mem_ball.2 (by rw [dist_zero_right]; exact hcball)⟩
      have h3 : ((r / (‖v‖ + 1)) • v : V3) ∈ K₂ := by
        have h2 : ((r / (‖v‖ + 1)) • v : V3) ∈ (K₂ ∩ Metric.ball 0 r : Set V3) := by
          rw [← h']; exact hmem
        exact h2.1
      have h4 : ((r / (‖v‖ + 1))⁻¹ • ((r / (‖v‖ + 1)) • v) : V3) ∈ K₂ :=
        K₂.smul_mem _ h3
      rwa [inv_smul_smul₀ hcne] at h4
  refine Set.ext fun v => ⟨fun hv => key Ks Kt heq hv, fun hv => key Kt Ks heq.symm hv⟩

/-- HL `AFFINES_INTER_BALL_EQ_IMP_EQ` (Rogers.hl:8527). HL `affine s`
(affine-set predicate) is rendered by the existential over
`AffineSubspace ℝ V3`. -/
theorem AFFINES_INTER_BALL_EQ_IMP_EQ (s t : Set V3) (x : V3) (r : ℝ)
    (hs : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball x r = t ∩ Metric.ball x r)
    (hx : x ∈ s) : s = t := by
  have hxt : x ∈ t := by
    have h1 : x ∈ s ∩ Metric.ball x r := ⟨hx, Metric.mem_ball.mpr (by simpa using hr)⟩
    rw [heq] at h1
    exact h1.1
  obtain ⟨Ks, rfl⟩ := hs
  obtain ⟨Kt, rfl⟩ := ht
  -- the shift `p ↦ p - x` carries a carrier through `x` onto its direction
  have shift : ∀ K : AffineSubspace ℝ V3, x ∈ K →
      ∃ L : Submodule ℝ V3, (L : Set V3) = (fun p : V3 => p - x) '' (K : Set V3) := by
    intro K hxK
    refine ⟨K.direction, ?_⟩
    ext q
    constructor
    · intro hq
      exact ⟨q + x, AffineSubspace.vadd_mem_of_mem_direction hq hxK, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      exact AffineSubspace.vsub_mem_direction hp hxK
  obtain ⟨Ls, hLs⟩ := shift Ks hx
  obtain ⟨Lt, hLt⟩ := shift Kt hxt
  -- the ball intersection transfers through the shift
  have key : ∀ K₁ K₂ : AffineSubspace ℝ V3,
      (K₁ : Set V3) ∩ Metric.ball x r = (K₂ : Set V3) ∩ Metric.ball x r →
      ((fun p : V3 => p - x) '' (K₁ : Set V3)) ∩ Metric.ball 0 r =
        ((fun p : V3 => p - x) '' (K₂ : Set V3)) ∩ Metric.ball 0 r := by
    intro K₁ K₂ h'
    ext q
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_image, Set.mem_image]
    constructor
    · rintro ⟨⟨p, hpK, rfl⟩, hqb⟩
      have hpx : dist p x < r := by
        rw [dist_eq_norm]
        simpa using hqb
      have hp2 : p ∈ (K₂ : Set V3) ∩ Metric.ball x r := by
        rw [← h']
        exact ⟨hpK, hpx⟩
      exact ⟨⟨p, hp2.1, rfl⟩, hqb⟩
    · rintro ⟨⟨p, hpK, rfl⟩, hqb⟩
      have hpx : dist p x < r := by
        rw [dist_eq_norm]
        simpa using hqb
      have hp2 : p ∈ (K₁ : Set V3) ∩ Metric.ball x r := by
        rw [h']
        exact ⟨hpK, hpx⟩
      exact ⟨⟨p, hp2.1, rfl⟩, hqb⟩
  have hshift := key Ks Kt heq
  have hsubspace := SUBSPACES_INTER_BALL_EQ_IMP_EQ
    ((fun p : V3 => p - x) '' (Ks : Set V3)) ((fun p : V3 => p - x) '' (Kt : Set V3)) r
    ⟨Ls, hLs⟩ ⟨Lt, hLt⟩ hr hshift
  -- translate back
  ext p
  constructor
  · intro hp
    have h1 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Ks : Set V3) := ⟨p, hp, rfl⟩
    have h2 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Kt : Set V3) := by
      rw [← hsubspace]
      exact h1
    obtain ⟨p', hp'Kt, hp'q⟩ := h2
    have hp'p : p' = p := by simpa using hp'q
    rw [hp'p] at hp'Kt
    exact hp'Kt
  · intro hp
    have h1 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Kt : Set V3) := ⟨p, hp, rfl⟩
    have h2 : (p - x : V3) ∈ (fun p : V3 => p - x) '' (Ks : Set V3) := by
      rw [hsubspace]
      exact h1
    obtain ⟨p', hp'Ks, hp'q⟩ := h2
    have hp'p : p' = p := by simpa using hp'q
    rw [hp'p] at hp'Ks
    exact hp'Ks

/-- HL `VORONOI_LIST_EQ_INTERS_BIS` (Rogers.hl:8576). -/
theorem VORONOI_LIST_EQ_INTERS_BIS (V : Set V3) (ul : List V3)
    (hsub : setOfList ul ⊆ V) (h1 : 1 ≤ ul.length) :
    voronoiList V ul =
      voronoiClosed V (hdV ul) ∩ ⋂₀ {bis (hdV ul) u | u ∈ setOfList ul} := by
  have hhd_mem : hdV ul ∈ setOfList ul := by
    cases ul with
    | nil => exact absurd h1 (by simp)
    | cons a t => simp [setOfList, hdV]
  ext x
  constructor
  · intro hx
    have hx2 : x ∈ ⋂₀ {voronoiClosed V v | v ∈ setOfList ul} := hx
    rw [Set.mem_sInter] at hx2
    have hx' : ∀ w ∈ setOfList ul, ∀ w' ∈ V, dist x w ≤ dist x w' := by
      intro w hw w' hw'
      have hzw : x ∈ voronoiClosed V w := hx2 _ (by simpa using ⟨w, hw, rfl⟩)
      exact hzw w' hw'
    have hA : ∀ w ∈ V, dist x (hdV ul) ≤ dist x w := hx' (hdV ul) hhd_mem
    have hB : ∀ w ∈ setOfList ul, dist x (hdV ul) = dist x w := by
      intro w hw
      exact le_antisymm (hA w (hsub hw)) (hx' w hw (hdV ul) (hsub hhd_mem))
    refine ⟨hA, ?_⟩
    rw [Set.mem_sInter]
    intro T hT
    obtain ⟨u, hu, rfl⟩ := by simpa using hT
    exact hB u hu
  · intro hx
    have hx1 : ∀ w' ∈ V, dist x (hdV ul) ≤ dist x w' := hx.1
    have hxI : ∀ T ∈ {bis (hdV ul) u | u ∈ setOfList ul}, x ∈ T := hx.2
    show x ∈ ⋂₀ {voronoiClosed V v | v ∈ setOfList ul}
    rw [Set.mem_sInter]
    intro U hU
    obtain ⟨u, hu, rfl⟩ := by simpa using hU
    intro w hw
    have hC : dist x (hdV ul) = dist x u := hxI _ (by simpa using ⟨u, hu, rfl⟩)
    rw [← hC]
    exact hx1 w hw

/-- HL `AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS` (Rogers.hl:8623). -/
theorem AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS (V : Set V3) (ul : List V3)
    (hsub : setOfList ul ⊆ V) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) ⊆
      ⋂₀ {bis (hdV ul) u | u ∈ setOfList ul} := by
  cases ul with
  | nil =>
    intro z hz
    rw [Set.mem_sInter]
    intro T hT
    exact absurd hT (by simp [setOfList])
  | cons a t =>
    have h1 : 1 ≤ (a :: t).length := by
      show 1 ≤ t.length + 1
      exact Nat.succ_le_succ (Nat.zero_le t.length)
    rw [VORONOI_LIST_EQ_INTERS_BIS V (a :: t) hsub h1]
    intro z hz
    rw [Set.mem_sInter]
    intro T hT
    obtain ⟨u, hu, rfl⟩ := by simpa using hT
    obtain ⟨K, hK⟩ := AFFINE_BIS (hdV (a :: t)) u
    have hsubK : voronoiClosed V (hdV (a :: t)) ∩
        ⋂₀ {bis (hdV (a :: t)) u | u ∈ setOfList (a :: t)} ⊆ (K : Set V3) := by
      intro w hw
      have hw2 : w ∈ ⋂₀ {bis (hdV (a :: t)) u | u ∈ setOfList (a :: t)} := hw.2
      rw [Set.mem_sInter] at hw2
      rw [hK]
      exact hw2 _ (by simpa using ⟨u, hu, rfl⟩)
    have hle : affineSpan ℝ (voronoiClosed V (hdV (a :: t)) ∩
        ⋂₀ {bis (hdV (a :: t)) u | u ∈ setOfList (a :: t)}) ≤ K :=
      affineSpan_le.mpr hsubK
    have hzK : z ∈ (K : Set V3) := hle hz
    rw [hK] at hzK
    exact hzK

end Kepler.Text
