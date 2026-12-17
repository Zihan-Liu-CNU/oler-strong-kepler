/-
Kepler.Text.Packing.Grutoti.BisectorRegion — Bisector hyperplane, midpoint bridge,
critical radius, and interface cone lemmas for `GRUTOTI`.
-/

module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.ConicCapVolume
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Packing.MarchalCells.CellClosure
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Text.Packing.MarchalCells.ConicCapPositivity
public import Kepler.Text.Packing.MarchalCells.CellClearance

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## The edge-cell family (HL GRUTOTI.hl:7227 `s`) -/

/-- HOL `conic_cap` (marchal3.hl; Auto15:109 `conicCap`, no olean yet —
private copy). -/
noncomputable def grutotiConicCap (v0 v1 : V3) (r a : ℝ) : Set V3 :=
  Metric.closedBall v0 r ∩ rconeGt v0 v1 a

/-- marchal3.hl `RCONE_GT_SUBSET` (Auto15:289, proved; private copy). -/
theorem grutoti_rconeGt_subset (u0 u1 : V3) (a b : ℝ) (h : a ≤ b) :
    rconeGt u0 u1 b ⊆ rconeGt u0 u1 a := by
  intro x hx
  simp only [rconeGt, Set.mem_setOf_eq] at hx ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) hx

/-- marchal3.hl:1054 `HL_LE_SQRT2_IMP_BARV_1` wrapper. -/
private theorem grutoti_hl_barV (V : Set V3) (u0 u1 : V3) (hs : saturated V)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) : barV V 1 [u0, u1] :=
  HL_LE_SQRT2_IMP_BARV_1 V u0 u1 hs hp hu0 hu1 hne hhl

/-- HL GRUTOTI.hl:7227: `s = {X | mcell_set V X /\ edgeX V X e}` — the index
set of the final sums (identical to the GRUTOTI1_concl set by definition). -/
def grutotiEdgeCells (V : Set V3) (e : Set V3) : Set (Set V3) :=
  {X | X ∈ mcellSet V ∧ e ∈ edgeX V X}

/-! ## Mechanical chain links (proved) -/

/-- HL GRUTOTI.hl:62-64: the edge is a `barV V 1` simplex
(`grutoti_hl_barV`, marchal3.hl:1054). -/
theorem grutoti_barV (V : Set V3) (u0 u1 : V3) (hs : saturated V)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) : barV V 1 [u0, u1] :=
  grutoti_hl_barV V u0 u1 hs hp hu0 hu1 hne hhl

/-- HL GRUTOTI.hl:76-84: `3` lies in the GLTVHUM_lemma1 index set, giving the
`k = 3` Rogers/Voronoi cover of `voronoiList V [u0, u1]`. -/
private theorem grutoti_3mem (V : Set V3) (u0 u1 : V3) (hp : Packing V)
    (hs : saturated V) (hbar : barV V 1 [u0, u1]) :
    voronoiList V [u0, u1] =
      ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 1 (3 - 1)} ∪
        voronoiList V vl) | vl ∈ {vl : List V3 |
        barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}} := by
  have h := GLTVHUM_lemma1 V [u0, u1] 1 hp hs (by norm_num) hbar
  have hmem : (3 : ℕ) ∈ {k : ℕ | k ∈ (Finset.Icc 1 3 : Set ℕ) ∧
      voronoiList V [u0, u1] =
        ⋃₀ {convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 1 (k - 1)} ∪
          voronoiList V vl) | vl ∈ {vl : List V3 |
          barV V k vl ∧ truncateSimplex 1 vl = [u0, u1]}}} := by
    rw [h]
    simp
  exact hmem.2

/-- HL GRUTOTI.hl:1487-1488 analogue: the cap is inside the radius-`r`
closed ball. -/
theorem grutoti_cap_subset_closedBall (u0 u1 : V3) (r d : ℝ) :
    grutotiConicCap u0 u1 r d ⊆ Metric.closedBall u0 r := Set.inter_subset_left

/-- HL GRUTOTI.hl:2620-2629: `D ⊆ rcone_gt u0 u1 c` (with `c ≤ d`) via
`RCONE_GT_SUBSET`. -/
theorem grutoti_cap_rcone_mono (u0 u1 : V3) (r c d : ℝ) (h : c ≤ d) :
    grutotiConicCap u0 u1 r d ⊆ rconeGt u0 u1 c :=
  Set.inter_subset_right.trans (grutoti_rconeGt_subset u0 u1 c d h)

/-- HL GRUTOTI.hl:7964-7968: SUM_EQ + SUM_LMUL — pulling a constant
coefficient out of a `setSum`. -/
theorem grutoti_setSum_mul_div (T : Set (Set V3)) (c : ℝ) (f : Set V3 → ℝ)
    (hT : T.Finite) :
    setSum T (fun X => c * f X / (2 * Real.pi)) = c * setSum T f / (2 * Real.pi) := by
  rw [setSum, dif_pos hT, setSum, dif_pos hT]
  rw [← Finset.sum_div, ← Finset.mul_sum]

/-- HL GRUTOTI.hl:7971-8001: cancelling the positive factor `vol D`. -/
private theorem grutoti_cancel (S D : ℝ) (hD : 0 < D)
    (h : D * S / (2 * Real.pi) = D) : S = 2 * Real.pi := by
  have h2 : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  refine mul_left_cancel₀ (ne_of_gt hD) ?_
  rwa [div_eq_iff (ne_of_gt h2)] at h

/-- Final assembly (HL GRUTOTI.hl:7962-8001): from `sum = vol D` and the
wedge pivot, `sum dihX = 2π`. -/
theorem grutoti_concl_arith (w S volD : ℝ) (hvol : 0 < volD)
    (hsum : w = volD) (hpivot : w = volD * S / (2 * Real.pi)) :
    S = 2 * Real.pi :=
  grutoti_cancel S volD hvol (by rw [← hpivot]; exact hsum)

/-! ## GT-2 lane private kit (proved 2026-09-28)

The finite Pack2-measure bridge and SUM_EQ assembly lemmas feeding
`grutoti_sum_volD` / `grutoti_pivot`. -/

/-- HOL `SUM_EQ` finite form: on a finite index set, pointwise equal functions
have equal `setSum`s. -/
theorem p23_setSum_congr {α : Type*} {s : Set α} {f g : α → ℝ}
    (hs : s.Finite) (h : ∀ x ∈ s, f x = g x) : setSum s f = setSum s g := by
  rw [setSum, dif_pos hs, setSum, dif_pos hs]
  refine Finset.sum_congr rfl fun x hx => ?_
  exact h x ((Set.Finite.mem_toFinset hs).mp hx)

/-- HOL `dihX` junk branch: `dihX` vanishes on null cells (PA2 encoding, the
`nullSet X → 0` first branch of `PackingAuto2.dihX`). -/
theorem p23_dihX_of_nullSet (V : Set V3) (X : Set V3) (p : V3 × V3)
    (h : nullSet X) : dihX V X p = 0 := if_pos h

/-- Finite `MEASURE_NEGLIGIBLE_UNIONS_IMAGE` (Pack2 bridge; grutoti-scout §2.2):
over a finite family of measurable, individually finite-volume sets with
pairwise-null intersections, the sum of the volumes equals the volume of the
union of the images. -/
theorem p23_measure_setSum_biUnion {ι : Type*} {s : Set ι} {f : ι → Set V3}
    (hs : s.Finite) (hmeas : ∀ i ∈ s, MeasurableSet (f i))
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → volume (f i ∩ f j) = 0)
    (hne : ∀ i ∈ s, volume (f i) ≠ ⊤) :
    setSum s (fun i => volume.real (f i)) = volume.real (⋃₀ (f '' s)) := by
  classical
  have hbU : (⋃ a ∈ s, f a) = ⋃ a ∈ hs.toFinset, f a := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hfx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨a, (Set.Finite.mem_toFinset hs).mpr ha, hfx⟩
    · intro hx
      obtain ⟨a, ha, hfx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨a, (Set.Finite.mem_toFinset hs).mp ha, hfx⟩
  have hd : Set.Pairwise (↑hs.toFinset) (Function.onFun (AEDisjoint volume) f) := by
    intro i hi j hj hij
    show volume (f i ∩ f j) = 0
    exact hpair i ((Set.Finite.mem_toFinset hs).mp hi) j
      ((Set.Finite.mem_toFinset hs).mp hj) hij
  have hm : ∀ b ∈ hs.toFinset, NullMeasurableSet (f b) volume := fun b hb =>
    (hmeas b ((Set.Finite.mem_toFinset hs).mp hb)).nullMeasurableSet
  rw [setSum, dif_pos hs, Set.sUnion_image, hbU]
  show (∑ w ∈ hs.toFinset, (volume (f w)).toReal)
      = (volume (⋃ a ∈ hs.toFinset, f a)).toReal
  rw [MeasureTheory.measure_biUnion_finset₀ hd hm]
  rw [ENNReal.toReal_sum fun i hi => hne i ((Set.Finite.mem_toFinset hs).mp hi)]

/-! ## GT-3 lane private kit (2026-09-30)

The `grutoti_cell_vol`/`grutoti_pivot` arm kit: private copies of PA24's
`coplanarAzimEq` + `p24_coplanar_measure_null` (PA23 does not import PA24 —
ccv_-convention private copies, provenance notes inline) plus the
null-intersection/counting combos that close the `k = 0,1` arms and the
degenerate branches of the per-cell analysis (HL §E/§H junk arms). -/

/-! ### PA24 copies (bodies verbatim modulo the `p23_` renaming; all proved
upstream in PackingAuto24.lean, 2026-09-19/30) -/


/-! ### The azim witness/affine-span kit (2026-09-19 fill, proved) -/

theorem p23_mem_affineSpan_triple (v0 v1 w z : V3) (c₂ c₃ : ℝ)
    (hz : z = v0 + c₂ • (v1 - v0) + c₃ • (w - v0)) :
    z ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)) := by
  have h0 : v0 ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)) := mem_affineSpan (k := ℝ) (by simp)
  have h1 : v1 ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)) := mem_affineSpan (k := ℝ) (by simp)
  have h2 : w ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)) := mem_affineSpan (k := ℝ) (by simp)
  have d1 : (v1 - v0 : V3) ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction h1 h0
  have d2 : (w - v0 : V3) ∈ (affineSpan ℝ ({v0, v1, w} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction h2 h0
  have dsum : c₂ • (v1 - v0) + c₃ • (w - v0) ∈
      (affineSpan ℝ ({v0, v1, w} : Set V3)).direction :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ d1) (Submodule.smul_mem _ _ d2)
  have hv := AffineSubspace.vadd_mem_of_mem_direction dsum h0
  rw [show ((c₂ • (v1 - v0) + c₃ • (w - v0)) +ᵥ v0)
    = v0 + (c₂ • (v1 - v0) + c₃ • (w - v0))
    from (vadd_eq_add _ _).trans (add_comm _ _)] at hv
  rw [hz, add_assoc]
  exact hv

/-- The affine span of a triple, as a set, is coplanar in the root-`Coplanar`
sense (Mathlib `coplanar_triple` transported along `direction_affineSpan`). -/
theorem p23_coplanar_affineSpan_triple (u v w : V3) :
    Coplanar ℝ ((affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) := by
  have h := _root_.coplanar_triple (k := ℝ) u v w
  show Module.rank ℝ ↥((affineSpan ℝ ({u, v, w} : Set V3)).direction) ≤ 2
  rw [direction_affineSpan]
  exact h

/-! ### New combos: the `grutoti_cell_vol` arm-closers (2026-09-30) -/

/-- COPLANAR_AFFINE_HULL_COPLANAR + NEGLIGIBLE_SUBSET in one piece: a set
inside the affine hull of a coplanar set is Lebesgue-null (the HL §E/§H
`NEGLIGIBLE_SUBSET (affine hull …) + COPLANAR_IMP_NEGLIGIBLE` workhorse,
34 uses). Adapted from `p24_coplanar_measure_null`'s proof. -/
theorem p23_coplanar_affineSpan_null {T S : Set V3} (hS : Coplanar ℝ S)
    (hT : T ⊆ (affineSpan ℝ S : Set V3)) : volume T = 0 := by
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ S) := hS.finiteDimensional_vectorSpan
  have hfin2 : Module.finrank ℝ (vectorSpan ℝ S) ≤ 2 :=
    (coplanar_iff_finrank_le_two (k := ℝ)).mp hS
  have hvs : (vectorSpan ℝ S : Submodule ℝ V3) ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hfin2
    have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    rw [h3] at hfin2
    norm_num at hfin2
  have htop_aff : (affineSpan ℝ S : AffineSubspace ℝ V3) ≠ ⊤ := fun hE =>
    hvs (AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ V3 V3 hE)
  exact measure_mono_null hT (Measure.addHaar_affineSubspace volume _ htop_aff)

/-- `truncateSimplex` ε-选取属性 (PA2 私件 `p2g_trunc_init_len` 的链复制:
PA23 需要, PA2 未公开). -/
theorem p23_trunc_init_len (k : ℕ) (zl : List V3) (h : k + 1 ≤ zl.length) :
    initialSublist (truncateSimplex k zl) zl ∧ (truncateSimplex k zl).length = k + 1 := by
  have heps := @Classical.epsilon_spec _
    (fun vl : List V3 => vl.length = k + 1 ∧ initialSublist vl zl)
    ⟨zl.take (k + 1), List.length_take_of_le (by omega),
      ⟨zl.drop (k + 1), (List.take_append_drop (k + 1) zl).symm⟩⟩
  exact ⟨heps.2, heps.1⟩

/-- HL §H arm (a) (GRUTOTI.hl:7536-7556): an edge cell carrying two DISTINCT
edge points has `cellParams`-`k ≥ 2` — `k ≤ 1` gives `VX V X` of card ≤ 1
(list truncation), too small for `{u0, u1}`. Kills the `k = 0,1` arms of
`grutoti_cell_vol`/`grutoti_pivot` inside the edge-cell context. -/
theorem p23_edge_cell_k_ge_two (V : Set V3) (X : Set V3) (u0 u1 : V3)
    (hm : X ∈ mcellSet V) (hu0 : u0 ∈ VX V X) (hu1 : u1 ∈ VX V X) (hne : u0 ≠ u1) :
    2 ≤ (cellParams V X).1 := by
  obtain ⟨i, ul, hX, hbar⟩ := Set.mem_setOf_eq.mp hm
  have hX4 : X = mcell (min i 4) V ul := by
    rcases Nat.lt_or_ge i 4 with hlt | hle
    · rw [hX, min_eq_left (le_of_lt hlt)]
    · rw [hX, min_eq_right hle, (MCELL_EXPLICIT i V ul).2.2.2.2 hle,
        (MCELL_EXPLICIT 4 V ul).2.2.2.2 (Nat.le_refl 4)]
  have hwit : (cellParams V X).1 ≤ 4 ∧ barV V 3 (cellParams V X).2 ∧
      X = mcell (cellParams V X).1 V (cellParams V X).2 :=
    Classical.epsilon_spec
      (p := fun q : ℕ × List V3 => q.1 ≤ 4 ∧ barV V 3 q.2 ∧ X = mcell q.1 V q.2)
      ⟨(min i 4, ul), by omega, hbar, hX4⟩
  have hnnull : ¬ nullSet X := by
    intro hnull
    unfold VX at hu0
    rw [if_pos hnull] at hu0
    simp at hu0
  unfold VX at hu0 hu1
  simp only [if_neg hnnull] at hu0 hu1
  by_cases hk0 : (cellParams V X).1 = 0
  · rw [if_pos hk0] at hu0
    simp at hu0
  · rw [if_neg hk0] at hu0 hu1
    have h4 : (cellParams V X).2.length = 4 := hwit.2.1.1
    have hlen : (truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2).length
        = (cellParams V X).1 := by
      have h := p23_trunc_init_len ((cellParams V X).1 - 1) (cellParams V X).2
        (by omega)
      omega
    set l := truncateSimplex ((cellParams V X).1 - 1) (cellParams V X).2 with hleq
    simp only [setOfList, Set.mem_setOf_eq] at hu0 hu1
    rcases l with _ | ⟨a, t⟩
    · simp at hu0
    · rcases t with _ | ⟨b, t2⟩
      · simp only [List.mem_singleton] at hu0 hu1
        exact absurd (hu0.trans hu1.symm) hne
      · simp only [List.length_cons] at hlen
        omega

/-! ## Voronoi cover of the edge interface -/

/-- HL GRUTOTI.hl:86-160: the `k = 3` specialization of `grutoti_3mem` — the
Voronoi cell of the edge is the union of the Rogers hulls
`convex hull {ω₁, ω₂, ω₃}` over `barV V 3` lists truncating to `[u0, u1]`. -/
theorem grutoti_vor_cover (V : Set V3) (u0 u1 : V3) (hp : Packing V)
    (hs : saturated V) (hbar : barV V 1 [u0, u1]) :
    voronoiList V [u0, u1] =
      ⋃₀ {convexHull ℝ {omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} |
          vl ∈ {vl : List V3 | barV V 3 vl ∧ truncateSimplex 1 vl = [u0, u1]}} := by
  have key : ∀ vl : List V3, barV V 3 vl → truncateSimplex 1 vl = [u0, u1] →
      convexHull ℝ ({omegaListN V vl i | i ∈ Finset.Icc 1 (3 - 1)} ∪ voronoiList V vl) =
        convexHull ℝ {omegaListN V vl 1, omegaListN V vl 2, omegaListN V vl 3} := by
    intro vl hb _htr
    obtain ⟨a, hsingle, hcc, -⟩ := VORONOI_LIST_3_SINGLETON_EXPLICIT V vl hp hs hb
    have hlen : vl.length = 4 := hb.1
    have homeg : omegaListN V vl 3 = a := by
      have h3 : omegaListN V vl 3
          = closestPoint (voronoiList V (truncateSimplex 3 vl)) (omegaListN V vl 2) := rfl
      rw [h3, TRUNCATE_SIMPLEX_REFL 3 vl hlen, hsingle]
      exact CLOSEST_POINT_SING a (omegaListN V vl 2)
    have hIcc : {omegaListN V vl i | i ∈ Finset.Icc 1 (3 - 1)}
        = {omegaListN V vl 1, omegaListN V vl 2} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Finset.mem_coe, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi1, hi2, rfl⟩
        rcases Nat.eq_zero_or_pos (i - 1) with h0 | _h0
        · exact Or.inl (by rw [show i = 1 by omega])
        · exact Or.inr (by rw [show i = 2 by omega])
      · rintro (rfl | rfl)
        · exact ⟨1, by norm_num, rfl⟩
        · exact ⟨2, by norm_num, rfl⟩
    congr 1
    rw [hIcc, hsingle, homeg]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  rw [grutoti_3mem V u0 u1 hp hs hbar]
  refine Set.ext fun X => ?_
  constructor
  · intro hX
    rw [Set.mem_sUnion] at hX
    obtain ⟨t, ht, hX⟩ := hX
    rw [Set.mem_setOf_eq] at ht
    obtain ⟨vl, hmem, rfl⟩ := ht
    rw [Set.mem_setOf_eq] at hmem
    obtain ⟨hb, htr⟩ := hmem
    rw [key vl hb htr] at hX
    refine Set.mem_sUnion.mpr ⟨convexHull ℝ {omegaListN V vl 1, omegaListN V vl 2,
      omegaListN V vl 3}, ?_, hX⟩
    exact ⟨vl, Set.mem_setOf.mpr ⟨hb, htr⟩, rfl⟩
  · intro hX
    rw [Set.mem_sUnion] at hX
    obtain ⟨t, ht, hX⟩ := hX
    rw [Set.mem_setOf_eq] at ht
    obtain ⟨vl, hmem, rfl⟩ := ht
    rw [Set.mem_setOf_eq] at hmem
    obtain ⟨hb, htr⟩ := hmem
    rw [(key vl hb htr).symm] at hX
    refine Set.mem_sUnion.mpr ⟨convexHull ℝ ({omegaListN V vl i |
      i ∈ Finset.Icc 1 (3 - 1)} ∪ voronoiList V vl), ?_, hX⟩
    exact ⟨vl, Set.mem_setOf.mpr ⟨hb, htr⟩, rfl⟩

/-! ## B1-B4 region-block bridges

HL GRUTOTI.hl:161-1143 (B1-B4): the bisector hyperplane S1, the interface
S = voronoiList V [u0,u1], the midpoint bridge (Rogers.XYOFCGX), the critical
radius δ and the cone threshold c. These feed the P1-P4 extremal arguments
(B5-B7) that assemble grutoti_region below; p23_region_exists_c is the
current milestone. NOTE: HL's S2 = S1 \ relative_interior S is replaced by
the explicit relative neighbourhood S' = S1 ∩ ball(p,d₀) ⊆ S (HL B2's
nearest-point selection); this avoids both the aff-dim equality
aff hull S = S1 (whose Lean counterpart AFF_DIM_VORONOI_LIST is unported)
and the intrinsicInterior bridge.
-/

/-! ## B1: the bisector hyperplane -/

/-- The bisector hyperplane of the edge (HL `S1`, GRUTOTI.hl:252), in the
ray-friendly form `(x - u0) · (u1 - u0) = d²/2`. -/
def p23Bis (u0 u1 : V3) : Set V3 :=
  {x | inner ℝ (x - u0) (u1 - u0) = dist u0 u1 ^ 2 / 2}

private theorem p23_inner_expand (a b c d : V3) :
    inner ℝ (a - b) (c - d) = inner ℝ a c - inner ℝ a d - inner ℝ b c + inner ℝ b d := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  ring

private theorem p23_dist_sq (x v : V3) :
    dist x v ^ 2 = inner ℝ x x - 2 * inner ℝ x v + inner ℝ v v := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_comm v x]
  ring

/-- equidistance characterizes the bisector -/
private theorem p23_dist_eq_bis (u0 u1 x : V3) :
    dist x u0 = dist x u1 ↔ x ∈ p23Bis u0 u1 := by
  have e0 := p23_dist_sq x u0
  have e1 := p23_dist_sq x u1
  have hd : dist u0 u1 ^ 2 = inner ℝ u1 u1 - 2 * inner ℝ u0 u1 + inner ℝ u0 u0 := by
    rw [dist_comm u0 u1, dist_eq_norm, ← real_inner_self_eq_norm_sq]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u1 u0]
    ring
  have hx : inner ℝ (x - u0) (u1 - u0)
      = inner ℝ x u1 - inner ℝ x u0 - inner ℝ u0 u1 + inner ℝ u0 u0 :=
    p23_inner_expand x u0 u1 u0
  constructor
  · intro h
    rw [← h] at e1
    show inner ℝ (x - u0) (u1 - u0) = _
    rw [hx]
    linarith
  · intro h
    show dist x u0 = dist x u1
    rw [p23Bis, Set.mem_setOf_eq] at h
    have h2 : dist x u0 ^ 2 = dist x u1 ^ 2 := by rw [e0, e1]; linarith
    have h3 := congrArg Real.sqrt h2
    rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h3
    exact h3

/-- HL CLOSED_HYPERPLANE: the bisector is closed. -/
private theorem p23_bis_closed (u0 u1 : V3) : IsClosed (p23Bis u0 u1) := by
  set f : V3 → ℝ := fun x => inner ℝ (x - u0) (u1 - u0) with hf
  have hcont : Continuous f := by
    unfold f
    exact (continuous_id.sub continuous_const).inner continuous_const
  have h1 : IsClosed {x : V3 | f x ≤ dist u0 u1 ^ 2 / 2} :=
    isClosed_le hcont continuous_const
  have h2 : IsClosed {x : V3 | dist u0 u1 ^ 2 / 2 ≤ f x} :=
    isClosed_le continuous_const hcont
  have h3 : p23Bis u0 u1 = {x : V3 | f x ≤ dist u0 u1 ^ 2 / 2} ∩
      {x : V3 | dist u0 u1 ^ 2 / 2 ≤ f x} := by
    ext x
    simp only [p23Bis, Set.mem_setOf_eq, Set.mem_inter_iff, hf]
    constructor
    · intro h; exact ⟨le_of_eq h, le_of_eq h.symm⟩
    · intro h; exact le_antisymm h.1 h.2
  rw [h3]
  exact h1.inter h2

/-- `voronoi_list V [u0;u1]` = the intersection of the two cells -/
theorem p23_voronoiList_pair (V : Set V3) (u0 u1 : V3) :
    voronoiList V [u0, u1] = voronoiClosed V u0 ∩ voronoiClosed V u1 := by
  show ⋂₀ {voronoiClosed V v | v ∈ setOfList [u0, u1]} = _
  ext x
  constructor
  · intro hx
    have h0 := hx (voronoiClosed V u0)
      (Set.mem_image_of_mem _ (by simp [setOfList]))
    have h1 := hx (voronoiClosed V u1)
      (Set.mem_image_of_mem _ (by simp [setOfList]))
    exact ⟨h0, h1⟩
  · intro hx t ht
    obtain ⟨v, hv, rfl⟩ := ht
    have hv' : v ∈ ({u0, u1} : Set V3) := by simpa [setOfList] using hv
    rcases Set.mem_insert_iff.mp hv' with rfl | rfl
    · exact hx.1
    · exact hx.2

/-- the interface is inside the bisector -/
theorem p23_voronoiList_sub_bis (V : Set V3) (u0 u1 : V3)
    (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) :
    voronoiList V [u0, u1] ⊆ p23Bis u0 u1 := by
  intro x hx
  rw [p23_voronoiList_pair V u0 u1] at hx
  refine p23_dist_eq_bis u0 u1 x |>.mp ?_
  refine le_antisymm ?_ ?_
  · exact hx.1 u1 hu1
  · exact hx.2 u0 hu0

/-- nonzero vector orthogonal to the edge direction -/
private theorem p23_exists_orthogonal (u0 u1 : V3) (hne : u0 ≠ u1) :
    ∃ w : V3, w ≠ 0 ∧ inner ℝ w (u0 - u1) = 0 := by
  have hnz : (u0 - u1 : V3) ≠ 0 := sub_ne_zero.mpr hne
  set N : Submodule ℝ V3 := Submodule.span ℝ ({u0 - u1} : Set V3) with hN
  have h3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  have hrk : 0 < Module.finrank ℝ ↥Nᗮ := by
    have hdim := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℝ) (E := V3) N
    have hrkN : Module.finrank ℝ ↥N = 1 := by
      rw [hN]
      exact finrank_span_singleton hnz
    rw [h3] at hdim
    linarith
  obtain ⟨x, hx0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := ↥Nᗮ)).mp hrk
  refine ⟨(x : V3), ?_, ?_⟩
  · intro hwx
    exact hx0 (Subtype.ext hwx)
  · have hxm : (x : V3) ∈ Nᗮ := x.property
    exact (Submodule.mem_orthogonal' N (x : V3)).mp hxm (u0 - u1)
      (by rw [hN]; exact Submodule.mem_span_singleton_self _)

/-- HL UNBOUNDED_HYPERPLANE: the bisector hyperplane is unbounded -/
private theorem p23_bisector_unbounded (u0 u1 : V3) (hne : u0 ≠ u1) :
    ¬ Bornology.IsBounded (p23Bis u0 u1) := by
  intro hb
  rw [Metric.isBounded_iff] at hb
  obtain ⟨K, hK⟩ := hb
  obtain ⟨w, hw0, hwdot⟩ := p23_exists_orthogonal u0 u1 hne
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0) with hpdef
  have hpn : p - u0 = (1 / 2 : ℝ) • (u1 - u0) := by rw [hpdef]; module
  have hpm : p ∈ p23Bis u0 u1 := by
    show inner ℝ (p - u0) (u1 - u0) = _
    rw [hpn, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [show dist u0 u1 = ‖u1 - u0‖ from by
      rw [dist_comm u0 u1, dist_eq_norm, norm_sub_rev]]
    ring
  have hwne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hwpos : (0:ℝ) < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hwne)
  have hwdot' : inner ℝ w (u1 - u0) = 0 := by
    have : (u1 - u0 : V3) = (-1 : ℝ) • (u0 - u1) := by module
    rw [this, real_inner_smul_right, hwdot]
    ring
  have hmem : ∀ t : ℝ, p + t • w ∈ p23Bis u0 u1 := by
    intro t
    show inner ℝ (p + t • w - u0) (u1 - u0) = _
    have h1 : p + t • w - u0 = (p - u0) + t • w := by abel
    rw [h1, inner_add_left, real_inner_smul_left, hpm, hwdot']
    ring
  have hy : p + (((|K| : ℝ) + 1) / ‖w‖) • w ∈ p23Bis u0 u1 := hmem _
  have hdist : K < dist p (p + (((|K| : ℝ) + 1) / ‖w‖) • w) := by
    have h1 : dist p (p + (((|K| : ℝ) + 1) / ‖w‖) • w)
        = (((|K| : ℝ) + 1) / ‖w‖) * ‖w‖ := by
      rw [dist_eq_norm]
      have h2 : p - (p + (((|K| : ℝ) + 1) / ‖w‖) • w)
          = (-(((|K| : ℝ) + 1) / ‖w‖)) • w := by
        module
      have h4 : 0 < ((|K| : ℝ) + 1) / ‖w‖ :=
        div_pos (by linarith [abs_nonneg K]) hwpos
      have h3 : -((((|K| : ℝ) + 1) / ‖w‖) : ℝ) < 0 := by linarith
      rw [h2, norm_smul, Real.norm_eq_abs, abs_of_neg h3]
      ring
    rw [h1]
    field_simp
    linarith [le_abs_self K]
  exact absurd (hK hpm hy) (not_le.mpr hdist)

/-! ## B2: the midpoint bridge (HL Rogers.XYOFCGX, GRUTOTI.hl:561-575) -/

/-- HL Rogers.XYOFCGX (strict form): every packing point other than the two
edge points is strictly farther from the edge midpoint than the half-length. -/
private theorem p23_midpoint_dist_gt (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∀ w ∈ V, w ≠ u0 → w ≠ u1 →
      dist u0 u1 / 2 < dist (u0 + (1 / 2 : ℝ) • (u1 - u0)) w := by
  intro w hw hw0 hw1
  have hHL2 : hl [u0, u1] = dist u0 u1 / 2 := HL_2 u0 u1
  set d := dist u0 u1 with hddef
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0) with hpdef
  have hdpos : 0 ≤ d := dist_nonneg
  have hd8 : d ^ 2 < 8 := by
    rw [hHL2] at hhl
    have h1 : d < 2 * Real.sqrt 2 := by nlinarith
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (by norm_num : (0:ℝ) < 2))]
      norm_num
    nlinarith [hdpos, h1, h2]
  have apol : 4 * dist p w ^ 2
      = 2 * (dist w u0 ^ 2 + dist w u1 ^ 2) - d ^ 2 := by
    have h1 : p - w = (1 / 2 : ℝ) • ((u0 - w) + (u1 - w)) := by rw [hpdef]; module
    have h2 : dist p w = ‖(u0 - w) + (u1 - w)‖ / 2 := by
      rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      field_simp
    have e1 : inner ℝ ((u0 - w) + (u1 - w)) ((u0 - w) + (u1 - w))
        = inner ℝ (u0 - w) (u0 - w) + 2 * inner ℝ (u0 - w) (u1 - w)
          + inner ℝ (u1 - w) (u1 - w) := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (u1 - w) (u0 - w)]
      ring
    have e2 : d ^ 2 = inner ℝ (u0 - w) (u0 - w)
        - 2 * inner ℝ (u0 - w) (u1 - w) + inner ℝ (u1 - w) (u1 - w) := by
      have h3 : d = ‖(u0 - w) - (u1 - w)‖ := by
        rw [hddef, dist_eq_norm]
        congr 1
        module
      rw [h3, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    have n1 : ‖u0 - w‖ = dist w u0 := by rw [dist_eq_norm, norm_sub_rev]
    have n2 : ‖u1 - w‖ = dist w u1 := by rw [dist_eq_norm, norm_sub_rev]
    have n3 : ‖(u0 - w) + (u1 - w)‖ ^ 2
        = inner ℝ ((u0 - w) + (u1 - w)) ((u0 - w) + (u1 - w)) :=
      (real_inner_self_eq_norm_sq _).symm
    have h4 : dist p w ^ 2 = ‖(u0 - w) + (u1 - w)‖ ^ 2 / 4 := by
      rw [h2]
      field_simp
      ring
    rw [h4, n3, e1, e2]
    rw [real_inner_self_eq_norm_sq (u0 - w), real_inner_self_eq_norm_sq (u1 - w), n1, n2]
    field_simp
    linarith
  have hge0 : 2 ≤ dist w u0 := hp.dist_ge_two hw hu0 hw0
  have hge1 : 2 ≤ dist w u1 := hp.dist_ge_two hw hu1 hw1
  have hq0 : 4 ≤ dist w u0 ^ 2 := by nlinarith
  have hq1 : 4 ≤ dist w u1 ^ 2 := by nlinarith
  by_contra hcc
  push_neg at hcc
  have hdpw : (0:ℝ) ≤ dist p w := dist_nonneg
  have hsum : 0 ≤ d / 2 + dist p w := by linarith
  have hsq : (d / 2) ^ 2 = d ^ 2 / 4 := by ring
  have hs : dist p w ^ 2 < (d / 2) ^ 2 := by nlinarith [hcc, hsum, hdpw]
  linarith [apol, hq0, hq1, hd8, hs, hsq]

/-- HL Rogers.XYOFCGX: the edge midpoint is weakly closer to u0/u1 than every
other point of the packing (needs only `hl < √2` for the strictness). -/
theorem p23_midpoint_mem_voronoiList (V : Set V3) (u0 u1 : V3)
    (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V) (hne : u0 ≠ u1)
    (hhl : hl [u0, u1] < Real.sqrt 2) :
    u0 + (1 / 2 : ℝ) • (u1 - u0) ∈ voronoiList V [u0, u1] := by
  have hHL2 : hl [u0, u1] = dist u0 u1 / 2 := HL_2 u0 u1
  set d := dist u0 u1 with hddef
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0) with hpdef
  have hdpos : 0 ≤ d := dist_nonneg
  have hd8 : d ^ 2 < 8 := by
    rw [hHL2] at hhl
    have h1 : d < 2 * Real.sqrt 2 := by nlinarith
    have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (by norm_num : (0:ℝ) < 2))]
      norm_num
    nlinarith [hdpos, h1, h2]
  have hpu0 : dist p u0 = d / 2 := by
    rw [dist_eq_norm]
    have h1 : p - u0 = (1 / 2 : ℝ) • (u1 - u0) := by rw [hpdef]; module
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    rw [dist_eq_norm] at hddef
    rw [hddef, norm_sub_rev]
    ring
  have hpu1 : dist p u1 = d / 2 := by
    rw [dist_eq_norm]
    have h1 : p - u1 = (1 / 2 : ℝ) • (u0 - u1) := by rw [hpdef]; module
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    rw [dist_eq_norm] at hddef
    rw [hddef, norm_sub_rev]
    ring
  have apol : ∀ w : V3, 4 * dist p w ^ 2
      = 2 * (dist w u0 ^ 2 + dist w u1 ^ 2) - d ^ 2 := by
    intro w
    have h1 : p - w = (1 / 2 : ℝ) • ((u0 - w) + (u1 - w)) := by rw [hpdef]; module
    have h2 : dist p w = ‖(u0 - w) + (u1 - w)‖ / 2 := by
      rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      field_simp
    have e1 : inner ℝ ((u0 - w) + (u1 - w)) ((u0 - w) + (u1 - w))
        = inner ℝ (u0 - w) (u0 - w) + 2 * inner ℝ (u0 - w) (u1 - w)
          + inner ℝ (u1 - w) (u1 - w) := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (u1 - w) (u0 - w)]
      ring
    have e2 : d ^ 2 = inner ℝ (u0 - w) (u0 - w)
        - 2 * inner ℝ (u0 - w) (u1 - w) + inner ℝ (u1 - w) (u1 - w) := by
      have h3 : d = ‖(u0 - w) - (u1 - w)‖ := by
        rw [hddef, dist_eq_norm]
        congr 1
        module
      rw [h3, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    have n1 : ‖u0 - w‖ = dist w u0 := by rw [dist_eq_norm, norm_sub_rev]
    have n2 : ‖u1 - w‖ = dist w u1 := by rw [dist_eq_norm, norm_sub_rev]
    have n3 : ‖(u0 - w) + (u1 - w)‖ ^ 2
        = inner ℝ ((u0 - w) + (u1 - w)) ((u0 - w) + (u1 - w)) :=
      (real_inner_self_eq_norm_sq _).symm
    have h4 : dist p w ^ 2 = ‖(u0 - w) + (u1 - w)‖ ^ 2 / 4 := by
      rw [h2]
      field_simp
      ring
    rw [h4, n3, e1, e2]
    rw [real_inner_self_eq_norm_sq (u0 - w), real_inner_self_eq_norm_sq (u1 - w), n1, n2]
    field_simp
    linarith
  have key : ∀ w ∈ V, w ≠ u0 → w ≠ u1 → d / 2 ≤ dist p w :=
    fun w hw hw0 hw1 => le_of_lt (p23_midpoint_dist_gt V u0 u1 hp hu0 hu1 hne hhl w hw hw0 hw1)
  rw [p23_voronoiList_pair V u0 u1]
  constructor
  · rw [voronoiClosed, Set.mem_setOf_eq]
    intro w hw
    by_cases hw0 : w = u0
    · subst hw0
      exact le_refl _
    by_cases hw1 : w = u1
    · subst hw1
      rw [hpu0, hpu1]
    · rw [hpu0]
      exact key w hw hw0 hw1
  · rw [voronoiClosed, Set.mem_setOf_eq]
    intro w hw
    by_cases hw0 : w = u0
    · subst hw0
      rw [hpu1, hpu0]
    by_cases hw1 : w = u1
    · subst hw1
      exact le_refl _
    · rw [hpu1]
      exact key w hw hw0 hw1


/-! ## B1 conclusion: the critical radius -/

/-- Pythagoras on the bisector: `‖z - u0‖² = ‖z - p‖² + (d/2)²` for `z` on the
bisector and `p` the edge midpoint. -/
theorem p23_bis_pythagoras (u0 u1 z : V3) (hz : z ∈ p23Bis u0 u1) :
    dist u0 z ^ 2 = ‖z - (u0 + (1 / 2 : ℝ) • (u1 - u0))‖ ^ 2 + (dist u0 u1 / 2) ^ 2 := by
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0) with hpdef
  have hpn : p - u0 = (1 / 2 : ℝ) • (u1 - u0) := by rw [hpdef]; module
  have hbis : z ∈ p23Bis u0 u1 := hz
  rw [p23Bis, Set.mem_setOf_eq] at hbis
  have hzdot : inner ℝ (z - p) (u1 - u0) = 0 := by
    have h1 : z - p = (z - u0) - (p - u0) := by abel
    have h2 : inner ℝ (p - u0) (u1 - u0) = dist u0 u1 ^ 2 / 2 := by
      rw [hpn, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [show dist u0 u1 = ‖u1 - u0‖ from by
        rw [dist_comm u0 u1, dist_eq_norm, norm_sub_rev]]
      ring
    rw [h1, inner_sub_left, hbis, h2]
    ring
  have h1 : z - u0 = (z - p) + (p - u0) := by abel
  have h2 : dist u0 z = ‖z - u0‖ := by rw [dist_eq_norm, norm_sub_rev]
  have h3 : ‖p - u0‖ = dist u0 u1 / 2 := by
    rw [hpn, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    rw [show dist u0 u1 = ‖u1 - u0‖ from by
      rw [dist_comm u0 u1, dist_eq_norm, norm_sub_rev]]
    ring
  have h4 : inner ℝ (z - p) (p - u0) = 0 := by
    rw [hpn, real_inner_smul_right, hzdot]
    ring
  have h5 : dist u0 z ^ 2
      = ‖z - p‖ ^ 2 + 2 * inner ℝ (z - p) (p - u0) + ‖p - u0‖ ^ 2 := by
    have e0 : inner ℝ (z - u0) (z - u0)
        = inner ℝ (z - p) (z - p) + 2 * inner ℝ (z - p) (p - u0)
          + inner ℝ (p - u0) (p - u0) := by
      have hz1 : z - u0 = (z - p) + (p - u0) := by abel
      rw [hz1, inner_add_left, inner_add_right, inner_add_right,
        real_inner_comm (p - u0) (z - p)]
      ring
    rw [h2, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, e0, h4]
  calc dist u0 z ^ 2
      = ‖z - p‖ ^ 2 + 2 * inner ℝ (z - p) (p - u0) + ‖p - u0‖ ^ 2 := h5
    _ = ‖z - p‖ ^ 2 + (dist u0 u1 / 2) ^ 2 := by rw [h4, h3]; ring

/-- translated form of `Packing.finite_inter_ball` (Statement.lean, centered
at 0) -/
theorem p23_finite_inter_ball (V : Set V3) (hp : Packing V) (v : V3) (r : ℝ) :
    (V ∩ Metric.ball v r).Finite := by
  have hp' : Packing ((fun x : V3 => x - v) '' V) := by
    intro u hu w hw hlt
    obtain ⟨u, huV, rfl⟩ := hu
    obtain ⟨w, hwV, rfl⟩ := hw
    refine congrArg (fun x => x - v) (hp u huV w hwV ?_)
    rw [dist_eq_norm]
    have hab : (u - v) - (w - v) = u - w := by abel
    rw [← hab, ← dist_eq_norm]
    exact hlt
  have hfin : (((fun x : V3 => x - v) '' V) ∩ Metric.ball 0 r).Finite :=
    Packing.finite_inter_ball hp' r
  have hsub : V ∩ Metric.ball v r
      ⊆ (fun x : V3 => v + x) '' (((fun x : V3 => x - v) '' V) ∩ Metric.ball 0 r) := by
    rintro x ⟨hxV, hxb⟩
    refine ⟨x - v, ⟨Set.mem_image_of_mem _ hxV, ?_⟩, by abel⟩
    rw [Metric.mem_ball] at hxb ⊢
    rw [dist_zero_right]
    rw [dist_comm, dist_eq_norm, norm_sub_rev] at hxb
    exact hxb
  exact ((hfin.image (fun x : V3 => v + x))).subset hsub

/-- B1 conclusion (HL GRUTOTI.hl:253-590): a critical radius `δ` strictly above
the half-length such that every bisector point closer than `δ` to `u0` lies in
the interface `S = voronoiList V [u0, u1]`.

Instead of HL's `S2 = S1 \ relative_interior S` (whose closedness needs the
aff-dim equality `aff hull S = S1`), we build the explicit relative
neighbourhood `S' = S1 ∩ ball(p, d₀) ⊆ S` from HL's B2 nearest-point selection
(`a'` in `V ∩ ball(p,8) \ {u0,u1}`, `d₀ = (dist(p,a') - d/2)/4`) and minimize
over the closed set `S1 ∩ (ball(p,d₀))ᶜ`. -/
private theorem p23_region_exists_delta (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∃ δ : ℝ, dist u0 u1 / 2 < δ ∧ ∀ y ∈ p23Bis u0 u1, dist u0 y < δ →
      y ∈ voronoiList V [u0, u1] := by
  set d := dist u0 u1 with hddef
  set p : V3 := u0 + (1 / 2 : ℝ) • (u1 - u0) with hpdef
  have hdpos : 0 < d := dist_pos.mpr (fun hcc => hne hcc)
  have hdp2 : 0 < d / 2 := by linarith
  have hdp8 : d / 2 < 2 := by
    have h1 : hl [u0, u1] = d / 2 := HL_2 u0 u1
    have h2 : hl [u0, u1] < Real.sqrt 2 := hhl
    have h3 : Real.sqrt 2 < 2 := by
      have h3a : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3b : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      by_contra h4
      push_neg at h4
      nlinarith [h3a, h3b, h4]
    rw [h1] at h2
    linarith
  -- the distances from p to the two edge points are d/2
  have hu0p : dist p u0 = d / 2 := by
    rw [dist_eq_norm]
    have h1 : p - u0 = (1 / 2 : ℝ) • (u1 - u0) := by rw [hpdef]; module
    rw [h1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    rw [show d = ‖u1 - u0‖ from by rw [hddef, dist_eq_norm, norm_sub_rev]]
    ring
  have hu1p : dist p u1 = d / 2 := by
    rw [dist_eq_norm]
    have h1 : p - u1 = (1 / 2 : ℝ) • (u0 - u1) := by rw [hpdef]; module
    rw [h1, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    rw [show d = ‖u0 - u1‖ from by rw [hddef, dist_eq_norm]]
    ring
  -- the strict nearest-point bound (XYOFCGX)
  have hgt := p23_midpoint_dist_gt V u0 u1 hp hu0 hu1 hne hhl
  -- B2: finite nonempty set of non-edge packing points inside ball(p,8)
  set A : Set V3 := (V ∩ Metric.ball p 8) \ {u0, u1} with hAdef
  have hAfin : A.Finite := (p23_finite_inter_ball V hp p 8).diff (t := {u0, u1})
  have hAne : A.Nonempty := by
    obtain ⟨y0, hy0⟩ : ∃ y0 : V3, dist p y0 = 4 :=
      ⟨p + (4 / (dist p u0)) • (u0 - p), by
        rw [dist_eq_norm]
        have h1 : p - (p + (4 / (dist p u0)) • (u0 - p))
            = -((4 / (dist p u0)) • (u0 - p)) := by abel
        have hnup : ‖u0 - p‖ = dist p u0 := by
          rw [← dist_eq_norm]
          exact dist_comm u0 p
        have hpu0pos : (0:ℝ) < dist p u0 := by rw [hu0p]; linarith
        have hq4 : (0:ℝ) < 4 / dist p u0 := div_pos (by norm_num) hpu0pos
        rw [h1, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hq4, hnup, hu0p]
        field_simp⟩
    obtain ⟨z', hz'V, hz'd⟩ := hs y0
    have hz'8 : dist p z' < 8 := by
      have h1 : dist p z' ≤ dist p y0 + dist y0 z' := dist_triangle p y0 z'
      rw [hy0] at h1
      linarith
    have hz'0 : z' ≠ u0 := by
      intro hcc
      have h1 : dist p y0 ≤ dist p u0 + dist u0 y0 := by
        rw [← hcc]
        exact dist_triangle p z' y0
      rw [hy0, hu0p] at h1
      have h2 : dist u0 y0 < 2 := by rw [← hcc, dist_comm]; exact hz'd
      linarith [h2, hdp8]
    have hz'1 : z' ≠ u1 := by
      intro hcc
      have h1 : dist p y0 ≤ dist p u1 + dist u1 y0 := by
        rw [← hcc]
        exact dist_triangle p z' y0
      rw [hy0, hu1p] at h1
      have h2 : dist u1 y0 < 2 := by rw [← hcc, dist_comm]; exact hz'd
      linarith [h2, hdp8]
    refine ⟨z', ⟨⟨hz'V, ?_⟩, by simp [hz'0, hz'1]⟩⟩
    rw [Metric.mem_ball, dist_comm]
    exact hz'8
  -- a' := the nearest point of A
  obtain ⟨a', ha'A, hamin⟩ :=
    Set.exists_min_image A (fun w : V3 => dist p w) hAfin hAne
  have ha'V : a' ∈ V := ha'A.1.1
  have ha'ball : dist p a' < 8 := by
    have h5 : dist a' p < 8 := Metric.mem_ball.mp ha'A.1.2
    rw [dist_comm]
    exact h5
  have ha'0 : a' ≠ u0 := fun hcc => ha'A.2 (by simp [hcc])
  have ha'1 : a' ≠ u1 := fun hcc => ha'A.2 (by simp [hcc])
  have hapos : d / 2 < dist p a' := hgt a' ha'V ha'0 ha'1
  set d0 := (dist p a' - d / 2) / 4 with hd0def
  have hd00 : 0 < d0 := by linarith
  have hapos4 : dist p a' = d / 2 + 4 * d0 := by rw [hd0def]; linarith
  -- S' = p23Bis ∩ ball(p,d0) is inside the interface
  have hS' : ∀ x ∈ p23Bis u0 u1, dist p x < d0 → x ∈ voronoiList V [u0, u1] := by
    intro x hxb hxd
    have hdist : dist x u0 = dist x u1 := (p23_dist_eq_bis u0 u1 x).mpr hxb
    rw [p23_voronoiList_pair V u0 u1]
    constructor
    · rw [voronoiClosed, Set.mem_setOf_eq]
      intro w hw
      by_cases hw0 : w = u0
      · subst hw0
        exact le_refl _
      by_cases hw1 : w = u1
      · subst hw1
        rw [hdist]
      · have hchain1 : dist p w - dist p x ≤ dist x w := by
          have := dist_triangle p x w
          linarith
        have hwge : dist p a' ≤ dist p w := by
          by_cases hwb : w ∈ Metric.ball p 8
          · have hwA : w ∈ A := by
              rw [hAdef, Set.mem_sdiff]
              exact ⟨⟨hw, hwb⟩, by simp [hw0, hw1]⟩
            exact hamin w hwA
          · have h1 : ¬ dist p w < 8 := fun hcc =>
              hwb (by rw [Metric.mem_ball, dist_comm]; exact hcc)
            have h2 : dist p w ≥ 8 := le_of_not_gt h1
            linarith
        have h2 : dist x u0 ≤ dist p x + d / 2 := by
          have h5b : dist x u0 ≤ dist x p + dist p u0 := dist_triangle x p u0
          rw [hu0p, dist_comm x p] at h5b
          linarith
        have h3 : dist x u0 < dist x w := by
          have h4 : dist p a' - d0 = d / 2 + 3 * d0 := by rw [hapos4]; linarith
          have h5 : dist p a' - dist p x > dist p a' - d0 := by linarith
          have h6 : dist x u0 < d / 2 + d0 := by linarith
          linarith
        linarith
    · rw [voronoiClosed, Set.mem_setOf_eq]
      intro w hw
      by_cases hw0 : w = u0
      · subst hw0
        rw [hdist]
      by_cases hw1 : w = u1
      · subst hw1
        exact le_refl _
      · have hchain1 : dist p w - dist p x ≤ dist x w := by
          have := dist_triangle p x w
          linarith
        have hwge : dist p a' ≤ dist p w := by
          by_cases hwb : w ∈ Metric.ball p 8
          · have hwA : w ∈ A := by
              rw [hAdef, Set.mem_sdiff]
              exact ⟨⟨hw, hwb⟩, by simp [hw0, hw1]⟩
            exact hamin w hwA
          · have h1 : ¬ dist p w < 8 := fun hcc =>
              hwb (by rw [Metric.mem_ball, dist_comm]; exact hcc)
            have h2 : dist p w ≥ 8 := le_of_not_gt h1
            linarith
        have h2 : dist x u1 ≤ dist p x + d / 2 := by
          have h5b : dist x u1 ≤ dist x p + dist p u1 := dist_triangle x p u1
          rw [hu1p, dist_comm x p] at h5b
          linarith
        have h3 : dist x u1 < dist x w := by
          have h4 : dist p a' - d0 = d / 2 + 3 * d0 := by rw [hapos4]; linarith
          linarith
        linarith
  -- minimize dist u0 · over the closed set S2 = p23Bis ∩ ball(p,d0)ᶜ
  have hS2cl : IsClosed (p23Bis u0 u1 ∩ (Metric.ball p d0)ᶜ) :=
    (p23_bis_closed u0 u1).inter Metric.isOpen_ball.isClosed_compl
  have hS2ne : (p23Bis u0 u1 ∩ (Metric.ball p d0)ᶜ).Nonempty := by
    by_contra hcon
    have hsub : p23Bis u0 u1 ⊆ Metric.ball p d0 := by
      intro x hx
      by_contra hx2
      rw [Metric.mem_ball] at hx2
      have hxmem : x ∈ p23Bis u0 u1 ∩ (Metric.ball p d0)ᶜ := ⟨hx, hx2⟩
      exact hcon ⟨x, hxmem⟩
    exact p23_bisector_unbounded u0 u1 hne
      ((Metric.isBounded_ball (x := p) (r := d0)).subset hsub)
  obtain ⟨z, hzS2, hdz⟩ := hS2cl.exists_infDist_eq_dist hS2ne u0
  obtain ⟨hzbis, hzball⟩ := hzS2
  rw [Set.mem_compl_iff, Metric.mem_ball] at hzball
  push_neg at hzball
  have hzp : z ≠ p := by
    intro hcc
    rw [hcc, dist_self] at hzball
    linarith
  have hpy := p23_bis_pythagoras u0 u1 z hzbis
  have hd2 : (d / 2) ^ 2 < dist u0 z ^ 2 := by
    rw [hpy]
    have hnz : ‖z - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzp)
    have hpos : 0 < ‖z - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnz)
    nlinarith [hpos]
  refine ⟨dist u0 z, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    have hx0 : (0:ℝ) ≤ dist u0 z := dist_nonneg
    have hs2 : 0 ≤ d / 2 + dist u0 z := by linarith
    nlinarith [hd2, hcon, hs2, hx0]
  · intro y hyb hlt
    have hyin : y ∈ Metric.ball p d0 := by
      by_contra hyball
      have hy2 : y ∈ p23Bis u0 u1 ∩ (Metric.ball p d0)ᶜ := ⟨hyb, hyball⟩
      have hle := Metric.infDist_le_dist_of_mem (s := p23Bis u0 u1 ∩ (Metric.ball p d0)ᶜ)
        (x := u0) (y := y) hy2
      rw [hdz] at hle
      exact absurd hlt (not_lt.mpr hle)
    have hlt2 : dist p y < d0 := by
      have h5c : dist y p < d0 := Metric.mem_ball.mp hyin
      rw [dist_comm] at h5c
      exact h5c
    exact hS' y hyb hlt2

/-! ## B3+B4: the cone over the interface contains a small rcone
(HL GRUTOTI.hl:590-1143) -/

/-- B3+B4 (HL GRUTOTI.hl:590-1143): there is a cosine-threshold `c ∈ (0,1)`
with `rconeGt u0 u1 c` inside the cone from `u0` over the interface `S`
(`affGeAlt {u0} S`) and inside `rconeGt u0 u1 (hl/√2)`. -/
theorem p23_region_exists_c (V : Set V3) (u0 u1 : V3)
    (hs : saturated V) (hp : Packing V) (hu0 : u0 ∈ V) (hu1 : u1 ∈ V)
    (hne : u0 ≠ u1) (hhl : hl [u0, u1] < Real.sqrt 2) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      rconeGt u0 u1 c ⊆ setOf (affGeAlt {u0} (voronoiList V [u0, u1])) ∧
      rconeGt u0 u1 c ⊆ rconeGt u0 u1 (hl [u0, u1] / Real.sqrt 2) := by
  obtain ⟨δ, hδcrit, hcrit⟩ := p23_region_exists_delta V u0 u1 hs hp hu0 hu1 hne hhl
  have hdpos : 0 < dist u0 u1 := dist_pos.mpr (fun hcc => hne hcc)
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) hδcrit
  -- the provisional threshold b = (d/2)/δ ∈ (0,1)
  set b := dist u0 u1 / 2 / δ with hbdef
  have hb0 : 0 < b := div_pos (by linarith) hδ0
  have hbne : b ≠ 0 := ne_of_gt hb0
  have hb1 : b < 1 := (div_lt_one hδ0).mpr hδcrit
  have hbkey : dist u0 u1 ^ 2 / 2 = dist u0 u1 * b * δ := by
    have hδne : δ ≠ 0 := ne_of_gt hδ0
    have h1b : b * δ = dist u0 u1 / 2 := by
      rw [hbdef]
      exact div_mul_cancel₀ _ hδne
    rw [mul_assoc, h1b]
    ring
  have hbincl : ∀ x, x ∈ rconeGt u0 u1 b →
      affGeAlt {u0} (voronoiList V [u0, u1]) x := by
    intro x hx
    rw [rconeGt, Set.mem_setOf_eq] at hx
    rw [dist_comm u1 u0] at hx
    have hx2 : inner ℝ (x - u0) (u1 - u0) > dist x u0 * (dist u0 u1 * b) := by
      rw [inner_eq_dot, ← mul_assoc]
      exact hx
    have hxn : x ≠ u0 := by
      intro hcc
      rw [hcc] at hx2
      simp at hx2
    have hD0 : 0 < dist u0 u1 := dist_pos.mpr (fun hcc => hne hcc)
    have hDne : dist u0 u1 ≠ 0 := fun hcc => hne (dist_eq_zero.mp hcc)
    have htne : dist x u0 ≠ 0 := fun hcc => hxn (dist_eq_zero.mp hcc)
    have ht0 : 0 < dist x u0 := lt_of_le_of_ne dist_nonneg (Ne.symm htne)
    have htp : 0 < (dist x u0)⁻¹ := inv_pos.mpr ht0
    obtain ⟨ww, hwdef⟩ : ∃ ww : V3, ww = (dist x u0)⁻¹ • (x - u0) := ⟨_, rfl⟩
    have hwn : ‖ww‖ = 1 := by
      rw [hwdef, norm_smul, Real.norm_eq_abs, abs_of_pos htp]
      rw [← dist_eq_norm, inv_mul_cancel₀ htne]
    have hwx : x - u0 = dist x u0 • ww := by
      rw [hwdef, smul_smul, mul_inv_cancel₀ htne, one_smul]
    have h1 : inner ℝ (x - u0) (u1 - u0)
        = dist x u0 * inner ℝ ww (u1 - u0) := by
      rw [hwx, real_inner_smul_left]
    have hwdot : dist u0 u1 * b < inner ℝ ww (u1 - u0) := by
      have h3 : dist x u0 * (dist u0 u1 * b)
          < dist x u0 * inner ℝ ww (u1 - u0) := by
        rw [← h1]
        exact hx2
      exact lt_of_mul_lt_mul_left h3 (le_of_lt ht0)
    have hq1 : 0 < dist u0 u1 * b := mul_pos hD0 hb0
    have hqpos : 0 < inner ℝ ww (u1 - u0) := by linarith
    have hqne : inner ℝ ww (u1 - u0) ≠ 0 := ne_of_gt hqpos
    -- the hit point of the ray u0 → x with the bisector hyperplane
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ,
        s = (dist u0 u1 ^ 2 / 2) / inner ℝ ww (u1 - u0) := ⟨_, rfl⟩
    have hs0 : 0 < s := by
      rw [hsdef]
      exact div_pos (div_pos (sq_pos_of_ne_zero hDne) (by norm_num)) hqpos
    obtain ⟨y, hydef⟩ : ∃ y : V3, y = u0 + s • ww := ⟨_, rfl⟩
    have hywu : y - u0 = s • ww := by rw [hydef]; module
    have hybis : y ∈ p23Bis u0 u1 := by
      show inner ℝ (y - u0) (u1 - u0) = _
      rw [hywu, real_inner_smul_left, hsdef]
      field_simp
    have hdy : dist u0 y = s := by
      rw [dist_eq_norm, norm_sub_rev, hywu, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs0, hwn, mul_one]
    have hyne : y ≠ u0 := by
      intro hcc
      rw [hcc, dist_self] at hdy
      exact absurd hdy.symm (ne_of_gt hs0)
    have hsδ : s < δ := by
      have h8' : s * inner ℝ ww (u1 - u0) = dist u0 u1 * b * δ := by
        rw [hsdef, div_mul_cancel₀ _ hqne]
        exact hbkey
      have h9 : dist u0 u1 * b * δ < inner ℝ ww (u1 - u0) * δ :=
        mul_lt_mul_of_pos_right hwdot hδ0
      have h10 : inner ℝ ww (u1 - u0) * s < inner ℝ ww (u1 - u0) * δ := by
        rw [mul_comm (inner ℝ ww (u1 - u0)) s, h8']
        linarith
      exact lt_of_mul_lt_mul_left h10 hqpos.le
    have hyS : y ∈ voronoiList V [u0, u1] := hcrit y hybis (by rw [hdy]; exact hsδ)
    -- assemble the affGeAlt witness
    have hsne : s ≠ 0 := ne_of_gt hs0
    obtain ⟨hh, hhdef⟩ : ∃ hh : ℝ, hh = dist x u0 / s := ⟨_, rfl⟩
    have hh0 : 0 < hh := by rw [hhdef]; exact div_pos ht0 hs0
    have key : x - u0 = hh • (y - u0) := by
      rw [hywu, hhdef, smul_smul, div_mul_cancel₀ _ hsne]
      exact hwx
    have hxeq : x = (1 - hh) • u0 + hh • y := by
      have e1 : x = u0 + (x - u0) := (add_sub_cancel u0 x).symm
      rw [e1, key]
      module
    refine ⟨fun v => if v = u0 then 1 - hh else if v = y then hh else 0, {y},
      Set.finite_singleton y, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hyS
    · have hfin : (({u0} ∪ {y} : Set V3)).Finite := by simp
      have htofin : hfin.toFinset = ({u0, y} : Finset V3) := by
        ext z
        simp
        tauto
      rw [linCombo, dif_pos hfin, htofin,
        Finset.sum_insert (by intro hcc; rw [Finset.mem_singleton] at hcc; exact hyne hcc.symm), Finset.sum_singleton]
      have hfu0 : (if u0 = u0 then 1 - hh else if u0 = y then hh else 0) = 1 - hh := by
        simp [hyne]
      have hfy : (if y = u0 then 1 - hh else if y = y then hh else 0) = hh := by
        simp [hyne]
      rw [hfu0, hfy]
      exact hxeq
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simp [hyne, hh0.le]
    · have hfin : (({u0} ∪ {y} : Set V3)).Finite := by simp
      have htofin : hfin.toFinset = ({u0, y} : Finset V3) := by
        ext z
        simp
        tauto
      rw [setSum, dif_pos hfin, htofin,
        Finset.sum_insert (by intro hcc; rw [Finset.mem_singleton] at hcc; exact hyne hcc.symm), Finset.sum_singleton]
      have hfu0 : (if u0 = u0 then 1 - hh else if u0 = y then hh else 0) = 1 - hh := by
        simp [hyne]
      have hfy : (if y = u0 then 1 - hh else if y = y then hh else 0) = hh := by
        simp [hyne]
      rw [hfu0, hfy]
      ring
  -- B4: raise the threshold to c = max b (hl/√2)
  have hhlpos : 0 < hl [u0, u1] := by rw [HL_2]; linarith
  have hhl1 : hl [u0, u1] / Real.sqrt 2 < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))).mpr hhl
  refine ⟨max b (hl [u0, u1] / Real.sqrt 2), lt_max_of_lt_left hb0, max_lt hb1 hhl1, ?_, ?_⟩
  · intro x hx
    exact hbincl _ (RCONE_GT_SUBSET u0 u1 b _ (le_max_left _ _) hx)
  · intro x hx
    exact RCONE_GT_SUBSET u0 u1 (hl [u0, u1] / Real.sqrt 2) _ (le_max_right _ _) hx

end Kepler.Text
