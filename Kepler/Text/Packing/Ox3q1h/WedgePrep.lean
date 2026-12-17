/-
Kepler.Text.Packing.Ox3q1h.WedgePrep — Modular `OXLZLEZ` / 3q1h cell-cluster layer.
-/
module

public import Kepler.Text.Packing.Ox3q1h.CellWedge

@[expose] public section

/-!
# Wedge Geometry and Periodic Cell-Cluster Preparation (`Kepler.Text.Packing.Ox3q1h.WedgePrep`)

Establishes Voronoi 4-simplex circumradius and dihedral bounds along leaf wedges
(`RAD_PI_IMP_WEDGE4`, `EDGE_LE_2RAD`, `WEDGE3_Y4`), characterizes the 4-cell case
(`cc_4_cc_ke4`, `cc_4_cc_cell`), and packages the real periodic cell-cluster
parameters (`real_periodic_data`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

private theorem p25rpi_azim0_of_affGe {v0 v1 w z : V3} (hw : ¬ Collinear3 v0 v1 w)
    (hv0v1 : v0 ≠ v1) (hw0 : w ≠ v0) (hw1 : w ≠ v1) (t1 t2 t3 : ℝ) (ht3 : 0 ≤ t3)
    (hsum : t1 + t2 + t3 = 1) (hz : z = t1 • v0 + t2 • v1 + t3 • w) :
    azim v0 v1 w z = 0 := by
  by_cases hcolz : Collinear3 v0 v1 z
  · unfold azim
    exact if_pos (Or.inr hcolz)
  · have ht3pos : 0 < t3 := by
      by_contra hle
      have ht3z : t3 = 0 := le_antisymm (not_lt.mp hle) ht3
      refine hcolz ?_
      have hz2 : z - v0 = t2 • (v1 - v0) := by
        rw [hz, ht3z, zero_smul, add_zero, show t1 = 1 - t2 from by linarith]
        module
      exact (collinear3_iff_smul (v := v0) (w := v1) (w1 := z)
        (Ne.symm hv0v1)).mpr ⟨t2, hz2⟩
    refine (azim_eq_zero_iff_alt hw hcolz).mpr ?_
    refine (affGt_pair_iff hv0v1 hw0 hw1).mpr ⟨t3, ht3pos, t2, ?_⟩
    rw [hz, show t1 = 1 - t2 - t3 from by linarith]
    module

private theorem p25rpi_affGe22_coeffs {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hz : z ∈ affGe ({a, b} : Set V3) ({x, y} : Set V3)) :
    ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧ aa + bb + xx + yy = 1 ∧
      z = aa • a + bb • b + xx • x + yy • y := by
  obtain ⟨f, hfin, hval, hpos, hone⟩ := hz
  have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
    ext w
    simp only [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hT] at hval hone
  rw [Finset.sum_insert (by simp [hax, hay, hab]),
    Finset.sum_insert (by simp [hbx, hby]),
    Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hone
  refine ⟨f a, f b, f x, f y, hpos x (by simp), hpos y (by simp), by linarith, ?_⟩
  rw [hval]
  abel

private theorem p25rpi_mem_affGt22 {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (aa bb xx yy : ℝ) (hxx : 0 < xx) (hyy : 0 < yy) (hsum : aa + bb + xx + yy = 1)
    (hz : z = aa • a + bb • b + xx • x + yy • y) :
    z ∈ affGt ({a, b} : Set V3) ({x, y} : Set V3) := by
  have hfin : (({a, b} : Set V3) ∪ ({x, y} : Set V3)).Finite :=
    ((Set.finite_singleton b).insert a).union ((Set.finite_singleton y).insert x)
  have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
    ext w
    simp only [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨fun w => if w = x then xx else if w = y then yy else
    if w = b then bb else aa, hfin, ?_, ?_, ?_⟩
  · rw [hT, hz, Finset.sum_insert (by simp [hax, hay, hab]),
      Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only
    rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
      if_neg (Ne.symm hxy)]
    simp only [if_true]
    abel
  · intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with hw | hw
    · rw [hw]
      show 0 < (if x = x then xx else if x = y then yy else
        if x = b then bb else aa)
      rw [if_pos (rfl : x = x)]
      exact hxx
    · rw [hw]
      show 0 < (if y = x then xx else if y = y then yy else
        if y = b then bb else aa)
      rw [if_neg (Ne.symm hxy), if_pos (rfl : y = y)]
      exact hyy
  · rw [hT, Finset.sum_insert (by simp [hax, hay, hab]),
      Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp only
    rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
      if_neg (Ne.symm hxy)]
    simp only [if_true]
    linarith

private theorem p25rpi_affGe22_subset_wedgeGe (u0 u1 w1 w2 : V3)
    (hw1 : ¬ Collinear3 u0 u1 w1) (hw2 : ¬ Collinear3 u0 u1 w2)
    (hpos : 0 < azim u0 u1 w1 w2) (hpi : azim u0 u1 w1 w2 < Real.pi) :
    affGe ({u0, u1} : Set V3) ({w1, w2} : Set V3) ⊆ wedgeGe u0 u1 w1 w2 := by
  have hu0u1 : u0 ≠ u1 := fun he => hw1 (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ u0 := fun he => hw1 (collinear3_pair_left he)
  have hw1v1 : w1 ≠ u1 := fun he => hw1 (collinear3_pair_right he)
  have hw2v0 : w2 ≠ u0 := fun he => hw2 (collinear3_pair_left he)
  have hw2v1 : w2 ≠ u1 := fun he => hw2 (collinear3_pair_right he)
  have hw1w2 : w1 ≠ w2 := by
    intro he
    subst he
    rw [azim_self] at hpos
    exact lt_irrefl 0 hpos
  intro z hz
  obtain ⟨aa, bb, xx, yy, hxx0, hyy0, hone, hzy⟩ :=
    p25rpi_affGe22_coeffs hu0u1 hw1w2 (Ne.symm hw1v0) (Ne.symm hw2v0) (Ne.symm hw1v1)
      (Ne.symm hw2v1) hz
  rw [wedgeGe, Set.mem_setOf_eq]
  by_cases hyyz : yy = 0
  ·
    have hzy0 : z = aa • u0 + bb • u1 + xx • w1 := by
      rw [hyyz] at hzy
      simpa using hzy
    have hz0 : azim u0 u1 w1 z = 0 :=
      p25rpi_azim0_of_affGe hw1 hu0u1 hw1v0 hw1v1 aa bb xx hxx0
        (by rw [hyyz] at hone; linarith) hzy0
    refine ⟨azim_nonneg u0 u1 w1 z, ?_⟩
    rw [hz0]
    exact azim_nonneg u0 u1 w1 w2
  ·
    have hyypos : 0 < yy := lt_of_le_of_ne hyy0 (Ne.symm hyyz)
    by_cases hxxz : xx = 0
    ·
      have haa : aa = 1 - bb - yy := by rw [hxxz] at hone; linarith
      have hzy2 : z - u0 = yy • (w2 - u0) + bb • (u1 - u0) := by
        rw [hzy, hxxz, haa]
        module
      have hzGt : z ∈ affGt ({u0, u1} : Set V3) ({w2} : Set V3) :=
        (affGt_pair_iff hu0u1 hw2v0 hw2v1).mpr ⟨yy, hyypos, bb, hzy2⟩
      have hncz : ¬ Collinear3 u0 u1 z := by
        intro hcol
        obtain ⟨t, ht⟩ :=
          (collinear3_iff_smul (v := u0) (w := u1) (w1 := z) (Ne.symm hu0u1)).mp hcol
        rw [hzy2] at ht
        have hstep : yy • (w2 - u0) = ((t - bb) • (u1 - u0) : V3) := by
          rw [sub_smul]
          linear_combination (norm := module) ht
        have h5 : yy • (w2 - u0) = yy • (((t - bb) / yy) • (u1 - u0) : V3) := by
          rw [smul_smul, mul_comm yy ((t - bb) / yy),
            div_mul_cancel₀ (t - bb) (ne_of_gt hyypos)]
          exact hstep
        have h6 : (w2 - u0 : V3) = ((t - bb) / yy) • (u1 - u0) :=
          smul_right_injective _ (ne_of_gt hyypos) h5
        exact hw2 ((collinear3_iff_smul (v := u0) (w := u1) (w1 := w2)
          (Ne.symm hu0u1)).mpr ⟨(t - bb) / yy, h6⟩)
      exact ⟨azim_nonneg u0 u1 w1 z,
        le_of_eq ((azim_eq_azim_iff_alt hw1 hncz hw2).mpr hzGt)⟩
    ·
      have hzGt : z ∈ affGt ({u0, u1} : Set V3) ({w1, w2} : Set V3) :=
        p25rpi_mem_affGt22 hu0u1 hw1w2 (Ne.symm hw1v0) (Ne.symm hw2v0) (Ne.symm hw1v1)
          (Ne.symm hw2v1) aa bb xx yy (lt_of_le_of_ne hxx0 (Ne.symm hxxz)) hyypos hone hzy
      have hzW : z ∈ Kepler.Geom.wedge u0 u1 w1 w2 := by
        rw [wedge_eq_affGt hw1 hw2 hpos hpi]
        exact hzGt
      exact WEDGE_SUBSET_WEDGE_GE u0 u1 w1 w2 hzW

private theorem p25rpi_finrank_span_pair_le_two (a b : V3) :
    Module.finrank ℝ (Submodule.span ℝ ({a, b} : Set V3)) ≤ 2 := by
  have h2 := finrank_span_finset_le_card (R := ℝ) ({a, b} : Finset V3)
  unfold Set.finrank at h2
  rw [show (({a, b} : Finset V3) : Set V3) = ({a, b} : Set V3) from by simp] at h2
  refine h2.trans ?_
  calc ({a, b} : Finset V3).card ≤ ({b} : Finset V3).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private theorem p25rpi_finrank_mono {S T : Submodule ℝ V3} (h : S ≤ T) :
    Module.finrank ℝ S ≤ Module.finrank ℝ T :=
  Submodule.finrank_mono h

private theorem p25rpi_coplanar_combo {u0 u1 w1 w2 : V3}
    (hw1 : ¬ Collinear3 u0 u1 w1)
    (hcop : Coplanar ({u0, u1, w1, w2} : Set V3)) :
    ∃ β γ : ℝ, w2 - u0 = β • (u1 - u0) + γ • (w1 - u0) := by
  obtain ⟨p, q, r, hsp⟩ := hcop
  set T : Set V3 := ({u0, u1, w1} : Set V3) with hTdef
  set U : Set V3 := ({u0, u1, w1, w2} : Set V3) with hUdef
  have hleUP : affineSpan ℝ U ≤ affineSpan ℝ ({p, q, r} : Set V3) :=
    affineSpan_le.mpr hsp
  have hdUle : vectorSpan ℝ U ≤ Submodule.span ℝ ({q - p, r - p} : Set V3) := by
    have h1 : vectorSpan ℝ U ≤ vectorSpan ℝ ({p, q, r} : Set V3) := by
      have hd := AffineSubspace.direction_le hleUP
      rwa [direction_affineSpan, direction_affineSpan] at hd
    refine h1.trans ?_
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show p ∈ ({p, q, r} : Set V3) from by simp)]
    rw [Submodule.span_le]
    rintro d ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl | rfl
    · simp
    · exact Submodule.subset_span (by left; rfl)
    · exact Submodule.subset_span (by right; rfl)
  have hTsubU : T ⊆ U := by
    intro x hx
    simp only [hTdef, hUdef, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hu0T : u0 ∈ T := by simp [hTdef]
  have hdT : Module.finrank ℝ (vectorSpan ℝ T) = 2 := by
    have hne : T ≠ ∅ := by
      intro he
      rw [he] at hu0T
      exact hu0T
    have hdim := NOT_COLLINEAR_AFF_DIM2 u0 u1 w1 hw1
    rw [affDim, if_neg hne] at hdim
    exact_mod_cast hdim
  have hdU2 : Module.finrank ℝ (vectorSpan ℝ U) = 2 := by
    have hle := p25rpi_finrank_mono (vectorSpan_mono (k := ℝ) hTsubU)
    have hle2 := p25rpi_finrank_mono hdUle
    have hpair := p25rpi_finrank_span_pair_le_two (q - p) (r - p)
    omega

  have hTeq : vectorSpan ℝ T = Submodule.span ℝ ({u1 - u0, w1 - u0} : Set V3) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show u0 ∈ T from hu0T)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro d ⟨y, hy, rfl⟩
      rcases hy with rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by left; rfl)
      · exact Submodule.subset_span (by right; rfl)
    · rw [Submodule.span_le]
      rintro d (rfl | rfl)
      · exact Submodule.subset_span ⟨u1, by simp [hTdef], rfl⟩
      · exact Submodule.subset_span ⟨w1, by simp [hTdef], rfl⟩

  have hm1 : (u1 - u0 : V3) ∈ vectorSpan ℝ U := by
    refine vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (s := U) (p₁ := u1) (p₂ := u0) ?_ ?_
    · exact mem_affineSpan ℝ (by simp [hUdef])
    · exact mem_affineSpan ℝ (by simp [hUdef])
  have hm2 : (w1 - u0 : V3) ∈ vectorSpan ℝ U := by
    refine vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (s := U) (p₁ := w1) (p₂ := u0) ?_ ?_
    · exact mem_affineSpan ℝ (by simp [hUdef])
    · exact mem_affineSpan ℝ (by simp [hUdef])
  have hspEq : Submodule.span ℝ ({u1 - u0, w1 - u0} : Set V3) = vectorSpan ℝ U :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | rfl
      · exact hm1
      · exact hm2))
      (by rw [← hTeq, hdT, hdU2])
  have hm4 : (w2 - u0 : V3) ∈ vectorSpan ℝ U := by
    refine vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
      (s := U) (p₁ := w2) (p₂ := u0) ?_ ?_
    · exact mem_affineSpan ℝ (by simp [hUdef])
    · exact mem_affineSpan ℝ (by simp [hUdef])
  rw [← hspEq] at hm4
  obtain ⟨β, γ, hcombo⟩ := Submodule.mem_span_pair.mp hm4
  exact ⟨β, γ, hcombo.symm⟩

private theorem p25rpi_azim_0_or_pi_of_combo {u0 u1 w1 w2 : V3}
    (hw1 : ¬ Collinear3 u0 u1 w1) (hw2 : ¬ Collinear3 u0 u1 w2)
    (hu0u1 : u0 ≠ u1)
    (hcombo : ∃ β γ : ℝ, w2 - u0 = β • (u1 - u0) + γ • (w1 - u0)) :
    azim u0 u1 w1 w2 = 0 ∨ azim u0 u1 w1 w2 = Real.pi := by
  obtain ⟨β, γ, hβγ⟩ := hcombo
  obtain ⟨f1, f2, f3, hon, halign⟩ :=
    exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr (Ne.symm hu0u1))
  have hax : (u1 - u0 : V3) = dist u1 u0 • f3 := by
    rw [dist_eq_norm]
    exact halign
  obtain ⟨psi, r1, r2, hr1, hr2, hz1, hz2⟩ :=
    azim_frame_spec hw1 hw2 hon hax (Ne.symm hu0u1)
  have hzline : zOf f1 f2 (w2 - u0)
      = ((γ : ℝ) : ℂ) * (((r1 : ℝ) : ℂ) * Complex.exp (((psi : ℝ) : ℂ) * Complex.I)) := by
    rw [hβγ, zOf_add, zOf_smul, zOf_smul, zOf_axis hax hon, hz1]
    push_cast
    ring
  rw [exp_add_I] at hz2
  have hkey : (r2 : ℂ) * Complex.exp (((azim u0 u1 w1 w2 : ℝ) : ℂ) * Complex.I)
      = ((γ : ℝ) : ℂ) * ((r1 : ℝ) : ℂ) := by
    refine mul_left_cancel₀ (Complex.exp_ne_zero (((psi : ℝ) : ℂ) * Complex.I)) ?_
    linear_combination (norm := ring_nf) (hz2.symm.trans hzline)
  have hsin : Real.sin (azim u0 u1 w1 w2) = 0 := by
    have him := congrArg Complex.im hkey
    rcases (by simpa using him :
        (r2 = 0) ∨ (Real.sin (azim u0 u1 w1 w2) = 0)) with h | h
    · exact absurd h hr2.ne'
    · exact h
  have h0 : 0 ≤ azim u0 u1 w1 w2 := azim_nonneg u0 u1 w1 w2
  have h2pi : azim u0 u1 w1 w2 < 2 * Real.pi := azim_lt_two_pi u0 u1 w1 w2
  rcases (Real.sin_eq_zero_iff).mp hsin with ⟨n, hn⟩
  rcases lt_trichotomy (n : ℤ) 0 with hneg | hzero | hposn
  · exfalso
    have hnz : (n : ℤ) ≤ -1 := by omega
    have hle : ((n : ℤ) : ℝ) ≤ ((-1 : ℤ) : ℝ) := by exact_mod_cast hnz
    have hmul := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
    have hppi : (0:ℝ) < Real.pi := Real.pi_pos
    push_cast at hmul ⊢
    linarith
  · refine Or.inl ?_
    rw [← hn, hzero]
    push_cast
    ring
  · rcases lt_trichotomy (n : ℤ) 1 with hone | hn1 | hge
    · refine Or.inr ?_
      have hn2 : n = 1 := by omega
      rw [← hn, hn2]
      push_cast
      ring
    · refine Or.inr ?_
      rw [← hn, hn1]
      push_cast
      ring
    · exfalso
      have hnz : 2 ≤ (n : ℤ) := by omega
      have hle : ((2 : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast hnz
      have h2p : ((2 : ℤ) : ℝ) = 2 := by push_cast; ring
      rw [h2p] at hle
      have hmul : (2:ℝ) * Real.pi ≤ ((n : ℤ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right hle Real.pi_pos.le
      linarith

private theorem p25rpi_affDim_singleton (a : V3) : affDim ({a} : Set V3) = 0 := by
  have hne : ({a} : Set V3) ≠ ∅ := by
    intro he
    have hm : a ∈ ({a} : Set V3) := Set.mem_singleton a
    rw [he] at hm
    exact hm
  rw [affDim, if_neg hne,
    vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_singleton a)]
  have hgen : ((fun x : V3 => x -ᵥ a) '' ({a} : Set V3)) = ({0} : Set V3) := by
    ext d
    simp only [Set.mem_image, Set.mem_singleton_iff, Set.mem_singleton_iff, vsub_eq_sub]
    constructor
    · rintro ⟨y, rfl, hdy⟩
      rw [← hdy]
      simp
    · rintro rfl
      exact ⟨a, rfl, by simp⟩
  rw [hgen, Submodule.span_singleton_eq_bot.mpr rfl]
  exact_mod_cast Submodule.finrank_eq_zero.mpr rfl

theorem p25rpi_vor4_affDim0 (V : Set V3) (hp : Packing V) (u0 u1 w1 w2 : V3)
    (hSV : ({u0, u1, w1, w2} : Set V3) ⊆ V)
    (hncop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3))
    (hrad : radV ({u0, u1, w1, w2} : Set V3) < Real.sqrt 2) :
    voronoiSet V ({u0, u1, w1, w2} : Set V3)
        = {circumcenter ({u0, u1, w1, w2} : Set V3)} ∧
      affDim (voronoiSet V ({u0, u1, w1, w2} : Set V3)) = 0 := by
  set S : Set V3 := ({u0, u1, w1, w2} : Set V3) with hSdef
  have hu0S : u0 ∈ S := by simp [hSdef]
  have hfin : S.Finite := by simp [hSdef]
  have hne : S ≠ ∅ := by
    intro he
    rw [he] at hu0S
    exact hu0S
  have haff3 : affDim S = 3 := NOT_COPLANAR_AFF_3 S hncop
  have hind : ¬ affineDependent S := by
    refine p6_affdep_of_dim S hfin ?_
    have hsub : S ⊆ Set.range ![u0, u1, w1, w2] := by
      intro x hx
      rw [hSdef] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | hx
      · exact ⟨0, rfl⟩
      rcases hx with rfl | hx
      · exact ⟨1, rfl⟩
      rcases hx with rfl | hx
      · exact ⟨2, rfl⟩
      · exact ⟨3, hx.symm⟩
    have hle : Nat.card S ≤ Nat.card (Set.range ![u0, u1, w1, w2]) := by
      refine Nat.card_le_card_of_injective (f := fun x : S => ⟨x, hsub x.2⟩) ?_
      intro a b hab
      exact Subtype.ext (by simpa using hab)
    have hdrange : Nat.card (Set.range (![u0, u1, w1, w2] : Fin 4 → V3))
        ≤ Nat.card (Set.univ : Set (Fin 4)) := by
      refine Nat.card_le_card_of_injective
        (f := fun y : { y // y ∈ Set.range (![u0, u1, w1, w2] : Fin 4 → V3) } =>
          (⟨Classical.choose
              ((Set.mem_range (f := (![u0, u1, w1, w2] : Fin 4 → V3))).mp y.property),
            Set.mem_univ _⟩ :
            { x // x ∈ (Set.univ : Set (Fin 4)) })) ?_
      intro a b hab
      simp only at hab
      have hab' : (Classical.choose ((Set.mem_range (f := (![u0, u1, w1, w2] : Fin 4 → V3))).mp a.property))
          = (Classical.choose ((Set.mem_range (f := (![u0, u1, w1, w2] : Fin 4 → V3))).mp b.property)) :=
        Subtype.ext_iff.mp hab
      have ha := Classical.choose_spec ((Set.mem_range (f := (![u0, u1, w1, w2] : Fin 4 → V3))).mp a.property)
      have hb := Classical.choose_spec ((Set.mem_range (f := (![u0, u1, w1, w2] : Fin 4 → V3))).mp b.property)
      rw [hab'] at ha
      exact Subtype.ext (ha.symm.trans hb)
    have h4 : (Nat.card (Set.range ![u0, u1, w1, w2]) : ℤ) ≤ 4 := by
      have hcr := hdrange
      have hfin4 : Nat.card (Set.univ : Set (Fin 4)) = 4 := by simp
      omega
    omega
  have hcc := CIRCUMCENTER_IN_VORONOI_SET V S hp hSV hind hrad
  have hmem : ∀ x ∈ voronoiSet V S, ∀ u ∈ S, ∀ v ∈ V, dist x u ≤ dist x v := by
    intro x hx u hu v hv
    rw [voronoiSet, Set.mem_sInter] at hx
    exact hx (voronoiClosed V u) ⟨u, hu, rfl⟩ v hv
  have hdist0 : ∀ x ∈ voronoiSet V S, ∀ u ∈ S, dist x u = dist x u0 := by
    intro x hx u hu
    exact le_antisymm (hmem x hx u hu u0 (hSV hu0S)) (hmem x hx u0 hu0S u (hSV hu))
  have hcceq : ∀ u ∈ S, dist (circumcenter S) u = radV S := fun u hu =>
    (OAPVION2_concl S hind u hu).symm

  have htop : vectorSpan ℝ S = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hdim : ((Module.finrank ℝ (vectorSpan ℝ S) : ℕ) : ℤ) = 3 := by
      rw [← haff3, affDim, if_neg hne]
    have hV3 : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
    have h1 : Module.finrank ℝ (vectorSpan ℝ S) = 3 := by exact_mod_cast hdim
    rw [h1, hV3]

  have hperp : ∀ z : V3, (∀ u ∈ S, ∀ u' ∈ S, inner ℝ z (u' - u) = 0) → z = 0 := by
    intro z hz
    have hzker : ∀ d ∈ vectorSpan ℝ S, inner ℝ z d = 0 := by
      intro d hd
      rw [vectorSpan_def] at hd
      refine Submodule.span_induction
        (p := fun e (_ : e ∈ Submodule.span ℝ (S -ᵥ S)) => inner ℝ z e = 0) ?_ ?_ ?_ ?_ hd
      · rintro d ⟨u, hu, u', hu', rfl⟩
        show inner ℝ z (u -ᵥ u') = 0
        rw [vsub_eq_sub]
        exact hz u' hu' u hu
      · simp
      · intro x y _ _ hx hy
        rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx
        rw [inner_smul_right, hx, mul_zero]
    have hzin : z ∈ vectorSpan ℝ S := by rw [htop]; exact Submodule.mem_top
    exact inner_self_eq_zero.mp (hzker z hzin)

  have huniq : ∀ x ∈ voronoiSet V S, x = circumcenter S := by
    intro x hx
    have hz := hperp (circumcenter S - x) ?_
    · rw [sub_eq_zero.mp hz]
    · intro u hu u' hu'
      have hxN : ‖x - u'‖ = ‖x - u‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, hdist0 x hx u' hu', hdist0 x hx u hu]
      have hcN : ‖circumcenter S - u'‖ = ‖circumcenter S - u‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, hcceq u' hu', hcceq u hu]
      have hXE : inner ℝ x u - inner ℝ x u' = (‖u‖ ^ 2 - ‖u'‖ ^ 2) / 2 := by
        have h1 := norm_sub_sq_real x u
        have h2 := norm_sub_sq_real x u'
        rw [congrArg (fun v => v ^ 2) hxN] at h2
        linear_combination (norm := ring_nf) (-(1 / 2)) * h1.symm.trans h2
      have hCE : inner ℝ (circumcenter S) u - inner ℝ (circumcenter S) u'
          = (‖u‖ ^ 2 - ‖u'‖ ^ 2) / 2 := by
        have h1 := norm_sub_sq_real (circumcenter S) u
        have h2 := norm_sub_sq_real (circumcenter S) u'
        rw [congrArg (fun v => v ^ 2) hcN] at h2
        linear_combination (norm := ring_nf) (-(1 / 2)) * h1.symm.trans h2
      rw [inner_sub_right, inner_sub_left, inner_sub_left]
      linear_combination (norm := ring_nf) (hXE - hCE)
  have hsing : voronoiSet V S = {circumcenter S} := by
    ext q
    simp only [Set.mem_singleton_iff]
    constructor
    · exact fun hq => huniq q hq
    · intro hq
      rw [hq]
      exact hcc
  refine ⟨hsing, ?_⟩
  rw [hsing]
  exact p25rpi_affDim_singleton (circumcenter S)

theorem p25rpi_init_len {xl zl : List V3} (h : initialSublist xl zl) :
    xl.length ≤ zl.length := by
  obtain ⟨t, ht⟩ := h
  rw [ht, List.length_append]
  omega

private theorem p25rpi_init_unique {xl yl zl : List V3} {n : ℕ}
    (h1 : initialSublist xl zl) (h2 : initialSublist yl zl)
    (hl1 : xl.length = n) (hl2 : yl.length = n) : xl = yl := by
  obtain ⟨t1, ht1⟩ := h1
  obtain ⟨t2, ht2⟩ := h2
  have heq : xl ++ t1 = yl ++ t2 := by rw [← ht1, ht2]
  rcases List.append_eq_append_iff.1 heq with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
  · rw [List.length_append, hl1] at hl2
    have ht0 : t.length = 0 := by omega
    rw [List.length_eq_zero_iff.1 ht0, List.append_nil]
  · rw [List.length_append, hl2] at hl1
    have ht0 : t.length = 0 := by omega
    rw [List.length_eq_zero_iff.1 ht0, List.append_nil]

theorem p25rpi_init_self {vl ul : List V3} (h : initialSublist vl ul)
    (hlen : vl.length = ul.length) : vl = ul :=
  p25rpi_init_unique h (⟨[], by simp⟩ : initialSublist ul ul) hlen rfl

theorem p25rpi_init_shift {vl : List V3} {a b c d : V3}
    (h : initialSublist vl [a, b, c, d]) (h3 : vl.length ≤ 3) :
    initialSublist vl [a, b, c] := by
  have hv : vl = [a, b, c, d].take vl.length := by
    obtain ⟨t, ht⟩ := h
    rw [ht, List.take_left]
  have htk : [a, b, c, d].take vl.length = [a, b, c].take vl.length := by
    have e : (([a, b, c] : List V3)) = [a, b, c, d].take 3 := rfl
    rw [e, List.take_take]
    congr 1
    omega
  have hlen3 : ([a, b, c].take vl.length).length = vl.length := by
    rw [List.length_take, show (([a, b, c] : List V3).length = 3) from rfl]
    omega
  refine ⟨[a, b, c].drop vl.length, ?_⟩
  rw [hv, htk, hlen3, List.take_append_drop vl.length ([a, b, c] : List V3)]

private theorem p25rpi_barV3_of_ncop (V : Set V3) (hp : Packing V) (u0 u1 w1 w2 : V3)
    (hleaf1 : leaf V [u0, u1, w1]) (hw2V : w2 ∈ V)
    (hncop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3))
    (hrad : radV ({u0, u1, w1, w2} : Set V3) < Real.sqrt 2) :
    barV V 3 [u0, u1, w1, w2] := by
  have hfull : initialSublist [u0, u1, w1, w2] [u0, u1, w1, w2] := ⟨[], by simp⟩
  have hvn3 : voronoiNondg V [u0, u1, w1] := hleaf1.1.2 _ ⟨⟨[], rfl⟩, by simp⟩
  have hV3 : setOfList [u0, u1, w1] ⊆ V := hvn3.2.1
  have hSV : setOfList [u0, u1, w1, w2] ⊆ V := by
    intro x hx
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.mem_singleton,
      List.not_mem_nil] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact hV3 (by simp [setOfList])
    · exact hV3 (by simp [setOfList])
    · exact hV3 (by simp [setOfList])
    · exact hw2V
    · exact absurd hx (by simp)
  have hset : setOfList [u0, u1, w1, w2] = ({u0, u1, w1, w2} : Set V3) := by
    ext x
    simp [setOfList]
  have hVset : ({u0, u1, w1, w2} : Set V3) ⊆ V := by rw [← hset]; exact hSV
  refine ⟨rfl, ?_⟩
  intro vl hinit
  obtain ⟨hinit, hpos⟩ := hinit
  rcases Nat.lt_or_ge vl.length 4 with h4 | h4
  · exact hleaf1.1.2 vl ⟨p25rpi_init_shift hinit (by omega), hpos⟩
  · have heq : vl = [u0, u1, w1, w2] :=
      p25rpi_init_self hinit (by
        have hf : ([u0, u1, w1, w2] : List V3).length = 4 := rfl
        have := p25rpi_init_len hinit
        omega)
    subst heq
    refine ⟨by simp, hSV, ?_⟩
    have h0 := p25rpi_vor4_affDim0 V hp u0 u1 w1 w2 hVset hncop hrad
    rw [voronoiList, hset]
    have h4 : ([u0, u1, w1, w2] : List V3).length = 4 := rfl
    omega

theorem RAD_PI_IMP_WEDGE4 (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (i : ℕ)
    (u0 u1 : V3) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hnc : ¬ Collinear3 u0 u1 w0) (hr : leaf_rank V [u0, u1] w0 n f)
    (hapi : azim u0 u1 (f i) (f (i + 1)) < Real.pi)
    (hrad : radV {u0, u1, f i, f (i + 1)} < Real.sqrt 2) :
    ∃ ul, mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧ barV V 3 ul ∧
      {u0, u1} ∈ edgeX V (mcell4 V ul) := by

  have hli : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hlip : leaf V [u0, u1, f (i + 1)] := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  have hcolA : ¬ Collinear3 u0 u1 (f i) := (LEAF_DOMAIN V [u0, u1, f i] hs hp hli).1
  have hcolB : ¬ Collinear3 u0 u1 (f (i + 1)) :=
    (LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hlip).1
  have hu0u1 : u0 ≠ u1 := fun he => hnc (collinear3_of_eq he.symm)
  have hA : ¬ (azim u0 u1 (f i) (f (i + 1)) = 0) :=
    LEAF_RANK_AZIM_NZ V [u0, u1] w0 n f i hs hp hr hn hnc
  have hposA : 0 < azim u0 u1 (f i) (f (i + 1)) :=
    lt_of_le_of_ne (azim_nonneg u0 u1 (f i) (f (i + 1))) (Ne.symm hA)
  have hw1v0 : f i ≠ u0 := fun he => hcolA (collinear3_pair_left he)
  have hw1v1 : f i ≠ u1 := fun he => hcolA (collinear3_pair_right he)
  have hw2v0 : f (i + 1) ≠ u0 := fun he => hcolB (collinear3_pair_left he)
  have hw2v1 : f (i + 1) ≠ u1 := fun he => hcolB (collinear3_pair_right he)

  have hncop : ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) := by
    intro hcop
    obtain ⟨β, γ, hcombo⟩ := p25rpi_coplanar_combo hcolA hcop
    rcases p25rpi_azim_0_or_pi_of_combo hcolA hcolB hu0u1 ⟨β, γ, hcombo⟩ with h0 | hπ
    · exact hA h0
    · rw [hπ] at hapi
      exact lt_irrefl Real.pi hapi

  have hw2V : f (i + 1) ∈ V := by
    have hmem := hlip.1.2 [u0, u1, f (i + 1)] ⟨⟨[], rfl⟩, by simp⟩
    exact hmem.2.1 (by simp [setOfList])
  have hbar : barV V 3 [u0, u1, f i, f (i + 1)] :=
    p25rpi_barV3_of_ncop V hp u0 u1 (f i) (f (i + 1)) hli hw2V hncop hrad

  have hset4 : setOfList [u0, u1, f i, f (i + 1)] = ({u0, u1, f i, f (i + 1)} : Set V3) := by
    ext x
    simp [setOfList]
  have hlt : hl [u0, u1, f i, f (i + 1)] < Real.sqrt 2 := by
    show radV (setOfList [u0, u1, f i, f (i + 1)]) < Real.sqrt 2
    rw [hset4]
    exact hrad
  have hnn : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := by
    intro h0
    rw [mcell4, if_pos hlt, hset4] at h0
    exact absurd h0 (ne_of_gt (ZWVCBMN u0 u1 (f i) (f (i + 1)) hncop))
  refine ⟨[u0, u1, f i, f (i + 1)], ?_, hbar, ?_⟩
  ·
    have hhull := MCELL4_CONVEX_HULL V [u0, u1, f i, f (i + 1)] hp hs hbar hnn
    rw [hhull]
    have helV : ({elV [u0, u1, f i, f (i + 1)] 0, elV [u0, u1, f i, f (i + 1)] 1,
        elV [u0, u1, f i, f (i + 1)] 2, elV [u0, u1, f i, f (i + 1)] 3} : Set V3)
        = ({u0, u1, f i, f (i + 1)} : Set V3) := by
      ext x
      simp [elV]
    rw [helV]
    exact (CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 (f i) (f (i + 1))).trans
      (p25rpi_affGe22_subset_wedgeGe u0 u1 (f i) (f (i + 1)) hcolA hcolB hposA hapi)
  ·
    rw [BumpP4.MCELL4_EDGE V [u0, u1, f i, f (i + 1)] u0 u1 hp hs hnn hbar]
    refine ⟨hu0u1, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact by simp [setOfList]
    · exact by simp [setOfList]

theorem LEAF_RANK_SUC_INJ (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) : f i ≠ f (i + 1) := by
  intro heq
  have hper : periodic f n := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr
  have h1 : f i = f (i % n) := (p25_f_mod hper i).symm
  have h2 : f (i + 1) = f ((i + 1) % n) := (p25_f_mod hper (i + 1)).symm
  have h3 : i % n < n := Nat.mod_lt i (by omega)
  have h4 : (i + 1) % n < n := Nat.mod_lt _ (by omega)
  rcases lt_trichotomy (i % n) ((i + 1) % n) with hlt | heq' | hgt
  · have hord := hr.2.2 _ _ h3 h4 hlt
    rw [← h2, ← h1, heq] at hord
    linarith
  · exact absurd heq' (MOD_INJ1_ALT_p25 (by omega) (by omega) (by omega) i)
  · have hord := hr.2.2 _ _ h4 h3 hgt
    rw [← h1, ← h2, heq] at hord
    linarith

theorem DIST_I_SUCI (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hnc : ¬ Collinear3 u0 u1 w0) (hr : leaf_rank V [u0, u1] w0 n f) :
    2 ≤ dist (f i) (f (i + 1)) := by
  have hmem : ∀ k : ℕ, f k ∈ V := by
    intro k
    have hz : f k ∈ s_leaf V [u0, u1] := by
      have h1 : f k ∈ f '' (univ : Set ℕ) := ⟨k, Set.mem_univ _, rfl⟩
      exact hr.1 ▸ h1
    have hpre := hz.1.1.2 [u0, u1, f k] ⟨⟨[], rfl⟩, by simp⟩
    exact hpre.2.1 (by simp [setOfList])
  have hne := LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn
  exact hp.dist_ge_two (hmem i) (hmem (i + 1)) hne

theorem p25w_atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · have hBA : 0 < B / A := div_pos hb2 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_pos hBA]
    ring
  · have hBA : B / A < 0 := div_neg_of_neg_of_pos hb3 hA
    have hrec : A / B = (B / A)⁻¹ := by field_simp
    rw [hrec, Real.arctan_inv_of_neg hBA]
    ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    have hle : A ≤ |B| := le_of_not_gt hb
    rw [hB, abs_zero] at hle
    linarith

private theorem p25w_delta_inv (x1 x2 x3 x4 x4' x5 x6 : ℝ) :
    (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4 x5 x6
      = (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2 + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 := by
  simp only [deltaX, deltaX4]
  ring

private theorem p25w_dX4_sub (x1 x2 x3 x4 x4' x5 x6 : ℝ) :
    deltaX4 x1 x2 x3 x4' x5 x6
      = deltaX4 x1 x2 x3 x4 x5 x6 - 2 * x1 * (x4' - x4) := by
  simp only [deltaX4]
  ring

private theorem p25w_dX_mid (x1 x2 x3 x4 x4' x5 x6 : ℝ) :
    2 * (deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6)
      = (deltaX4 x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4' x5 x6) * (x4' - x4) := by
  simp only [deltaX, deltaX4]
  ring

private theorem p25w_ratio_le {x1 x2 x3 x4 x4' x5 x6 : ℝ} (hx1 : 0 < x1)
    (h44 : x4 ≤ x4') (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hd' : 0 < deltaX x1 x2 x3 x4' x5 x6) :
    -(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ -(deltaX4 x1 x2 x3 x4' x5 x6)
          / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) := by
  have h4 : (0:ℝ) < 4 := by norm_num
  have hdec : deltaX4 x1 x2 x3 x4' x5 x6 ≤ deltaX4 x1 x2 x3 x4 x5 x6 := by
    have h2 := p25w_dX4_sub x1 x2 x3 x4 x4' x5 x6
    have hprod : 0 ≤ 2 * x1 * (x4' - x4) :=
      mul_nonneg (mul_nonneg zero_le_two hx1.le) (sub_nonneg.mpr h44)
    linarith
  have hmid := p25w_dX_mid x1 x2 x3 x4 x4' x5 x6
  have hs0p : 0 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 :=
    le_of_lt (mul_pos (mul_pos h4 hx1) hd)
  have hs1p : 0 ≤ 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 :=
    le_of_lt (mul_pos (mul_pos h4 hx1) hd')
  have hs0lt : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 :=
    mul_pos (mul_pos h4 hx1) hd
  have hs1lt : 0 < 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 :=
    mul_pos (mul_pos h4 hx1) hd'
  have hs0 : 0 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) := Real.sqrt_nonneg _
  rcases le_or_gt 0 (deltaX4 x1 x2 x3 x4' x5 x6) with hP1 | hP1
  ·
    have hP0 : 0 ≤ deltaX4 x1 x2 x3 x4 x5 x6 := hP1.trans hdec
    have hDle : deltaX x1 x2 x3 x4 x5 x6 ≤ deltaX x1 x2 x3 x4' x5 x6 := by
      nlinarith [hmid, hP0, hP1, h44]
    have hsq : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
        ≤ Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) :=
      Real.sqrt_le_sqrt (by nlinarith [hDle, hx1.le])
    have hnp0 : -(deltaX4 x1 x2 x3 x4 x5 x6) ≤ -(deltaX4 x1 x2 x3 x4' x5 x6) := by linarith
    have hnp1 : -(deltaX4 x1 x2 x3 x4' x5 x6) ≤ 0 := by linarith
    refine le_trans ((div_le_div_iff₀ (Real.sqrt_pos.mpr hs0lt)
      (Real.sqrt_pos.mpr hs0lt)).mpr
      (mul_le_mul_of_nonneg_right hnp0 (Real.sqrt_nonneg _)))
      ((div_le_div_iff₀ (Real.sqrt_pos.mpr hs0lt) (Real.sqrt_pos.mpr hs1lt)).mpr
        (mul_le_mul_of_nonpos_left hsq hnp1))
  · rcases le_or_gt 0 (deltaX4 x1 x2 x3 x4 x5 x6) with hP0 | hP0
    ·
      have hL : -(deltaX4 x1 x2 x3 x4 x5 x6)
            / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ≤ 0 :=
        (div_nonpos_iff).mpr (Or.inr ⟨by linarith, hs0⟩)
      have hR : 0 ≤ -(deltaX4 x1 x2 x3 x4' x5 x6)
            / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) :=
        (div_nonneg_iff).mpr (Or.inl ⟨by linarith, hs1⟩)
      linarith
    ·
      have hnp0 : 0 < -(deltaX4 x1 x2 x3 x4 x5 x6) := by linarith
      have hnp1 : 0 < -(deltaX4 x1 x2 x3 x4' x5 x6) := by linarith
      have hDle : deltaX x1 x2 x3 x4' x5 x6 ≤ deltaX x1 x2 x3 x4 x5 x6 := by
        nlinarith [hmid, hdec, hP0, h44]
      have hcert : (deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6)
          * ((deltaX4 x1 x2 x3 x4' x5 x6) ^ 2
              + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6) * (4 * x1) ≤ 0 := by
        have hbase : 0 ≤ 4 * x1 := by linarith
        have hdiff : deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6 ≤ 0 := by
          nlinarith [hmid, hdec, hP0, h44]
        have hpos : 0 ≤ (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2
            + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 := by nlinarith
        have hp1 : (deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6)
            * ((deltaX4 x1 x2 x3 x4' x5 x6) ^ 2
                + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hdiff hpos
        exact mul_nonpos_of_nonpos_of_nonneg hp1 hbase
      have heq : (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2
            * (4 * x1 * deltaX x1 x2 x3 x4' x5 x6)
          = (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2
              * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
            + (deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6)
              * ((deltaX4 x1 x2 x3 x4' x5 x6) ^ 2
                  + 4 * x1 * deltaX x1 x2 x3 x4' x5 x6) * (4 * x1) := by
        linear_combination (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) *
          p25w_delta_inv x1 x2 x3 x4 x4' x5 x6
      have hsqnum : (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2
            * (4 * x1 * deltaX x1 x2 x3 x4' x5 x6)
          ≤ (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2
              * (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by linarith
      have hsq0 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) ^ 2
          = 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := Real.sq_sqrt hs0p
      have hsq1 : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) ^ 2
          = 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 := Real.sq_sqrt hs1p
      have hA2 : (-(deltaX4 x1 x2 x3 x4 x5 x6)
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
          ≤ (-(deltaX4 x1 x2 x3 x4' x5 x6)
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6)) ^ 2 := by
        have h1 : (-(deltaX4 x1 x2 x3 x4 x5 x6)
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ^ 2
            = (deltaX4 x1 x2 x3 x4 x5 x6) ^ 2
                / (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) := by
          rw [div_pow, neg_sq, hsq0]
        have h2 : (-(deltaX4 x1 x2 x3 x4' x5 x6)
              / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6)) ^ 2
            = (deltaX4 x1 x2 x3 x4' x5 x6) ^ 2
                / (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) := by
          rw [div_pow, neg_sq, hsq1]
        rw [h1, h2]
        exact (div_le_div_iff₀ hs0lt hs1lt).mpr hsqnum
      exact (abs_le_of_sq_le_sq' hA2
        (le_of_lt (div_pos hnp1 (Real.sqrt_pos.mpr hs1lt)))).2

private theorem p25w_dihXf_mono_x4 {x1 x2 x3 x4 x4' x5 x6 : ℝ} (hx1 : 0 < x1)
    (h44 : x4 ≤ x4') (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hd' : 0 ≤ deltaX x1 x2 x3 x4' x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 ≤ dihXf x1 x2 x3 x4' x5 x6 := by
  have h4 : (0:ℝ) < 4 := by norm_num
  have hs0 : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 :=
    mul_pos (mul_pos h4 hx1) hd
  unfold dihXf
  rcases lt_or_ge 0 (deltaX x1 x2 x3 x4' x5 x6) with hD1 | hD1
  · have hs1 : 0 < 4 * x1 * deltaX x1 x2 x3 x4' x5 x6 :=
      mul_pos (mul_pos h4 hx1) hD1
    rw [p25w_atn2_eq_arctan (A := Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
        (B := -(deltaX4 x1 x2 x3 x4 x5 x6)) (Real.sqrt_pos.mpr hs0),
      p25w_atn2_eq_arctan (A := Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6))
        (B := -(deltaX4 x1 x2 x3 x4' x5 x6)) (Real.sqrt_pos.mpr hs1)]
    linarith [Real.arctan_le_arctan_iff.mpr (p25w_ratio_le hx1 h44 hd hD1)]
  ·
    have hP1le : deltaX4 x1 x2 x3 x4' x5 x6 ≤ 0 := by
      by_contra hcon
      push_neg at hcon
      have h2 := p25w_dX4_sub x1 x2 x3 x4 x4' x5 x6
      have hprod : 0 ≤ 2 * x1 * (x4' - x4) :=
        mul_nonneg (mul_nonneg zero_le_two hx1.le) (sub_nonneg.mpr h44)
      have hP0pos : 0 < deltaX4 x1 x2 x3 x4 x5 x6 := by linarith
      have hsum : 0 < deltaX4 x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4' x5 x6 := by
        linarith
      have hprod2 : 0 ≤ (deltaX4 x1 x2 x3 x4 x5 x6
            + deltaX4 x1 x2 x3 x4' x5 x6) * (x4' - x4) :=
        mul_nonneg (le_of_lt hsum) (sub_nonneg.mpr h44)
      have hm := p25w_dX_mid x1 x2 x3 x4 x4' x5 x6
      linarith [hm, hprod2, hd]
    have hz : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by nlinarith [hD1, hx1.le])
    rw [hz, p25w_atn2_eq_arctan (A := Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
        (B := -(deltaX4 x1 x2 x3 x4 x5 x6)) (Real.sqrt_pos.mpr hs0)]
    have hArcL : Real.arctan (-(deltaX4 x1 x2 x3 x4 x5 x6)
        / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)) ≤ Real.pi / 2 :=
      (Real.arctan_lt_pi_div_two _).le
    unfold atn2
    split_ifs with hb1 hb2 hb3
    · linarith [abs_nonneg (-(deltaX4 x1 x2 x3 x4' x5 x6)), hArcL]
    · simp only [zero_div, Real.arctan_zero]
      linarith [hArcL]
    · linarith
    · linarith [Real.pi_pos, hArcL]

private theorem p25w_dihY_mono_y4 {y1 y2 y3 y4 y4' y5 y6 : ℝ} (hy1 : 0 < y1)
    (hy4 : 0 ≤ y4) (h44 : y4 ≤ y4') (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd' : 0 ≤ deltaY y1 y2 y3 y4' y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 ≤ dihY y1 y2 y3 y4' y5 y6 := by
  show dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) ≤
    dihXf (y1 * y1) (y2 * y2) (y3 * y3) (y4' * y4') (y5 * y5) (y6 * y6)
  refine p25w_dihXf_mono_x4 (mul_pos hy1 hy1) ?_ hd hd'
  have hstep1 : y4 * y4 ≤ y4' * y4 := mul_le_mul_of_nonneg_right h44 hy4
  have hstep2 : y4' * y4 ≤ y4' * y4' := by
    refine mul_le_mul_of_nonneg_left h44 ?_
    linarith
  linarith

theorem EDGE_LE_2RAD {x1 x2 x3 x4 x5 x6 : ℝ} (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) (hup : 0 < upsX x4 x5 x6) :
    x4 ≤ 4 * rad2XP25 x1 x2 x3 x4 x5 x6 := by

  have hchi0 : (x4 * x5 * x6) * (4 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ upsX x4 x5 x6 * rhoX x1 x2 x3 x4 x5 x6 := by
    have hid : rhoX x1 x2 x3 x4 x5 x6 * upsX x4 x5 x6
        = (-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6 + x3*x4*x6
            + x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6) ^ 2
          + 4 * deltaX x1 x2 x3 x4 x5 x6 * (x4 * x5 * x6) := by
      simp only [rhoX, deltaX, upsX]
      ring
    have hcomm : 4 * deltaX x1 x2 x3 x4 x5 x6 * (x4 * x5 * x6)
        = (x4 * x5 * x6) * (4 * deltaX x1 x2 x3 x4 x5 x6) := by ring
    have hsq := sq_nonneg ((-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6
      + x3*x4*x6 + x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6 : ℝ))
    linarith

  have hface : upsX x4 x5 x6 ≤ 4 * x5 * x6 := by
    have h : 4 * x5 * x6 - upsX x4 x5 x6 = (x5 + x6 - x4) ^ 2 := by
      simp only [upsX]
      ring
    have hsq := sq_nonneg ((x5 + x6 - x4 : ℝ))
    linarith
  have hchord : x4 * upsX x4 x5 x6 ≤ 4 * x4 * x5 * x6 := by
    calc x4 * upsX x4 x5 x6 ≤ x4 * (4 * x5 * x6) :=
          mul_le_mul_of_nonneg_left hface (le_of_lt h4)
      _ = 4 * x4 * x5 * x6 := by ring
  have hchord' : x4 ≤ 4 * x4 * x5 * x6 / upsX x4 x5 x6 :=
    (le_div_iff₀ hup).mpr hchord
  have hd0 : 0 < 4 * deltaX x1 x2 x3 x4 x5 x6 := by linarith
  have heta : x4 * x5 * x6 / upsX x4 x5 x6
      ≤ rhoX x1 x2 x3 x4 x5 x6 / (4 * deltaX x1 x2 x3 x4 x5 x6) := by
    rw [div_le_div_iff₀ hup hd0]
    linarith [hchi0]
  calc x4 ≤ 4 * x4 * x5 * x6 / upsX x4 x5 x6 := hchord'
    _ = 4 * (x4 * x5 * x6 / upsX x4 x5 x6) := by ring
    _ ≤ 4 * (rhoX x1 x2 x3 x4 x5 x6 / (4 * deltaX x1 x2 x3 x4 x5 x6)) :=
          mul_le_mul_of_nonneg_left heta (by norm_num)
    _ = 4 * rad2XP25 x1 x2 x3 x4 x5 x6 := by
          simp only [rad2XP25, rad2X]
          field_simp

theorem RAD2_Y_SQRT8 {y1 y2 y3 y5 y6 : ℝ} (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h5' : y5 < 4) (h6' : y6 < 4)
    (hd : 0 < deltaY y1 y2 y3 (Real.sqrt 8) y5 y6) :
    2 ≤ rad2YP25 y1 y2 y3 (Real.sqrt 8) y5 y6 := by
  have hs8 : (Real.sqrt 8) * (Real.sqrt 8) = 8 :=
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have hd' : 0 < deltaX (y1 * y1) (y2 * y2) (y3 * y3) 8 (y5 * y5) (y6 * y6) := by
    have h : 0 < deltaY y1 y2 y3 (Real.sqrt 8) y5 y6 := hd
    rw [deltaY, hs8] at h
    exact h
  have hr : rad2YP25 y1 y2 y3 (Real.sqrt 8) y5 y6
      = rad2XP25 (y1 * y1) (y2 * y2) (y3 * y3) 8 (y5 * y5) (y6 * y6) := by
    rw [rad2YP25, hs8]
  rw [hr]
  have h8 : (0:ℝ) < 8 := by norm_num
  have e := EDGE_LE_2RAD hd' h8 (by positivity) (by positivity)
    (UPS_X8_POS h5 h5' h6 h6')
  linarith

set_option maxHeartbeats 10000000 in

theorem WEDGE3_Y4 (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (i : ℕ) (u0 u1 : V3)
    (y1 y2 y3 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n)
    (hp : Packing V) (hs : saturated V) (hnc : ¬ Collinear3 u0 u1 w0)
    (hr : leaf_rank V [u0, u1] w0 n f) (hcey : criticalEdgeY (dist u0 u1))
    (hno4 : ¬ ∃ vl, barV V 3 vl ∧ {u0, u1} ∈ edgeX V (mcell4 V vl) ∧
      mcell4 V vl ⊆ wedgeGe u0 u1 (f i) (f (i + 1)))
    (hy1 : y1 = dist u0 u1) (hy2 : y2 = dist u0 (f i))
    (hy3 : y3 = dist u0 (f (i + 1))) (hy5 : y5 = dist u1 (f (i + 1)))
    (hy6 : y6 = dist u1 (f i)) :
    ∃ y4, 2 ≤ y4 ∧ y4 ≤ 2 * Real.sqrt 2 ∧
      0 < deltaY y1 y2 y3 y4 y5 y6 ∧
      dihY y1 y2 y3 y4 y5 y6 ≤ azim u0 u1 (f i) (f (i + 1)) ∧
      2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6 ∧
      (azim u0 u1 (f i) (f (i + 1)) < Real.pi →
        dist (f i) (f (i + 1)) ≤ 2 * Real.sqrt 2 → y4 = dist (f i) (f (i + 1))) := by
  obtain rfl := hy1
  obtain rfl := hy2
  obtain rfl := hy3
  obtain rfl := hy5
  obtain rfl := hy6

  have hleafA : leaf V [u0, u1, f i] := by
    have hmem := LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr
    simp only [s_leaf, Set.mem_setOf_eq] at hmem
    exact hmem.1
  have hleafB : leaf V [u0, u1, f (i + 1)] := by
    have hmem := LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr
    simp only [s_leaf, Set.mem_setOf_eq] at hmem
    exact hmem.1
  obtain ⟨hcolA, h2_6, h2_2, h2_1, lt6, lt2, -, -⟩ :=
    LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA
  obtain ⟨hcolB, h2_5, h2_3, -, lt5, lt3, -, -⟩ :=
    LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB
  have eV0 : ∀ (p q r : V3), elV [p, q, r] 0 = p := fun _ _ _ => rfl
  have eV1 : ∀ (p q r : V3), elV [p, q, r] 1 = q := fun _ _ _ => rfl
  have eV2 : ∀ (p q r : V3), elV [p, q, r] 2 = r := fun _ _ _ => rfl
  simp only [eV0, eV1, eV2] at hcolA hcolB h2_6 h2_2 h2_1 lt6 lt2 h2_5 h2_3 lt5 lt3

  have hu0u1 : u0 ≠ u1 := by
    intro he
    refine hcolA ?_
    show Collinear ℝ ({u0, u1, f i} : Set V3)
    have hs' : ({u0, u1, f i} : Set V3) = ({u1, f i} : Set V3) := by
      rw [he]; ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hs']; exact collinear_pair _ u1 (f i)
  have hu0i : u0 ≠ f i := by
    intro he
    refine hcolA ?_
    show Collinear ℝ ({u0, u1, f i} : Set V3)
    have hs' : ({f i, u1, f i} : Set V3) = ({u1, f i} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he]; rw [hs']; exact collinear_pair _ u1 (f i)
  have hu1i : u1 ≠ f i := by
    intro he
    refine hcolA ?_
    show Collinear ℝ ({u0, u1, f i} : Set V3)
    have hs' : ({u0, f i, f i} : Set V3) = ({u0, f i} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he]; rw [hs']; exact collinear_pair _ u0 (f i)
  have hu0s : u0 ≠ f (i + 1) := by
    intro he
    refine hcolB ?_
    show Collinear ℝ ({u0, u1, f (i + 1)} : Set V3)
    have hs' : ({f (i + 1), u1, f (i + 1)} : Set V3) = ({u1, f (i + 1)} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he]; rw [hs']; exact collinear_pair _ u1 (f (i + 1))
  have hu1s : u1 ≠ f (i + 1) := by
    intro he
    refine hcolB ?_
    show Collinear ℝ ({u0, u1, f (i + 1)} : Set V3)
    have hs' : ({u0, f (i + 1), f (i + 1)} : Set V3) = ({u0, f (i + 1)} : Set V3) := by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [he]; rw [hs']; exact collinear_pair _ u0 (f (i + 1))

  have hdsuc : 2 ≤ dist (f i) (f (i + 1)) :=
    DIST_I_SUCI V u0 u1 w0 n f i hnl hn hp hs hnc hr
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h42 : (8:ℝ) = 4 * 2 := by norm_num
    have hge : (0:ℝ) ≤ 4 := by norm_num
    rw [h42, Real.sqrt_mul hge]
    norm_num
  have hone : (1:ℝ) ≤ Real.sqrt 2 :=
    (Real.le_sqrt (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 2 by norm_num)).mpr
      (by norm_num)
  have h28 : (2:ℝ) ≤ Real.sqrt 8 := by rw [hs8]; linarith [hone]
  have hsq2lt4 : (2:ℝ) * Real.sqrt 2 < 4 := by
    have h22 : Real.sqrt 2 < 2 :=
      lt_of_lt_of_eq (Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 2 by norm_num)
        (show (2:ℝ) < 4 by norm_num)) (by norm_num)
    linarith

  have hbank := proj_bank_FWGKMBZ hnl
  have hd8 : ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt 8 →
      0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) z
        (dist u1 (f (i + 1))) (dist u1 (f i)) := by
    intro z hz hz'
    exact hbank _ _ _ _ _ _ hcey.1 hcey.2 h2_2 (by rw [hs8]; exact lt2.le) h2_3
      (by rw [hs8]; exact lt3.le) hz hz' h2_5 (by rw [hs8]; exact lt5.le) h2_6
      (by rw [hs8]; exact lt6.le)

  have hrad8 : 2 ≤ rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (Real.sqrt 8) (dist u1 (f (i + 1))) (dist u1 (f i)) :=
    RAD2_Y_SQRT8 h2_5 h2_6 (by linarith [lt5, hsq2lt4]) (by linarith [lt6, hsq2lt4])
      (hd8 _ h28 le_rfl)
  have hdih8lt : dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) (Real.sqrt 8)
      (dist u1 (f (i + 1))) (dist u1 (f i)) < Real.pi :=
    DIH_Y_LT_PI (by linarith [h2_1]) (hd8 _ h28 le_rfl)
  rcases le_or_gt Real.pi (azim u0 u1 (f i) (f (i + 1))) with hapi | hlt
  ·
    refine ⟨Real.sqrt 8, by rw [hs8]; linarith [hone], by rw [hs8], hd8 _ h28 le_rfl,
      le_trans (le_of_lt hdih8lt) hapi, hrad8, ?_⟩
    intro hcon _
    exact absurd hcon (not_lt.mpr hapi)
  ·
    rcases le_or_gt (dist (f i) (f (i + 1))) (2 * Real.sqrt 2) with hle | hbig
    ·
      have hd3 := hd8 _ hdsuc (by rw [hs8]; exact hle)
      have hncop := (coplanar_delta_y u0 u1 (f i) (f (i + 1))).mpr hd3
      have haff : ¬ affineDependent ({u0, u1, f i, f (i + 1)} : Set V3) :=
        fun hdep => hncop (p25g_affdep4_coplanar hdep)
      have hnn : 0 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := by
        rw [OAPVION2_concl ({u0, u1, f i, f (i + 1)} : Set V3) haff u0 (by simp)]
        exact dist_nonneg
      refine ⟨dist (f i) (f (i + 1)), hdsuc, hle, hd3, ?_, ?_, ?_⟩
      · calc dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
              (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
            = dihV u0 u1 (f i) (f (i + 1)) :=
              (DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB).symm
          _ ≤ azim u0 u1 (f i) (f (i + 1)) :=
              DIHV_LE_AZIM u0 u1 (f i) (f (i + 1)) hcolA hcolB
      · by_contra hcon
        push_neg at hcon
        have hG := GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop
        have hY1 : rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
            (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
          = rad2XP25 (dist u0 u1 * dist u0 u1) (dist u0 (f i) * dist u0 (f i))
              (dist u0 (f (i + 1)) * dist u0 (f (i + 1)))
              (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
              (dist u1 (f (i + 1)) * dist u1 (f (i + 1)))
              (dist u1 (f i) * dist u1 (f i)) := rfl
        have hY2 : rad2XP25 (dist u0 u1 * dist u0 u1) (dist u0 (f i) * dist u0 (f i))
              (dist u0 (f (i + 1)) * dist u0 (f (i + 1)))
              (dist (f i) (f (i + 1)) * dist (f i) (f (i + 1)))
              (dist u1 (f (i + 1)) * dist u1 (f (i + 1)))
              (dist u1 (f i) * dist u1 (f i))
          = rad2XP25 (dist u0 u1 ^ 2) (dist u0 (f i) ^ 2)
              (dist u0 (f (i + 1)) ^ 2) (dist (f i) (f (i + 1)) ^ 2)
              (dist u1 (f (i + 1)) ^ 2) (dist u1 (f i) ^ 2) := by
          simp only [pow_two]
        have hY := hY1.trans hY2
        rw [hY, ← hG] at hcon
        have hrad : radV ({u0, u1, f i, f (i + 1)} : Set V3) < Real.sqrt 2 :=
          (Real.lt_sqrt hnn).mpr hcon
        obtain ⟨vl, hsub4, hbar4, hedge4⟩ :=
          RAD_PI_IMP_WEDGE4 V f w0 n i u0 u1 hn hp hs hnc hr hlt hrad
        exact hno4 ⟨vl, hbar4, hedge4, hsub4⟩
      · intro _ _
        rfl
    ·
      have hmono := p25w_dihY_mono_y4 (by linarith [h2_1]) (Real.sqrt_nonneg 8)
        (by rw [hs8]; exact le_of_lt hbig)
        (hd8 _ h28 le_rfl) (DELTA_Y_POS_4POINTS_B u0 u1 (f i) (f (i + 1)))
      refine ⟨Real.sqrt 8, by rw [hs8]; linarith [hone], by rw [hs8],
        hd8 _ h28 le_rfl, ?_, hrad8, ?_⟩
      · calc dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) (Real.sqrt 8)
              (dist u1 (f (i + 1))) (dist u1 (f i)) ≤
            dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
              (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := hmono
          _ = dihV u0 u1 (f i) (f (i + 1)) :=
              (DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB).symm
          _ ≤ azim u0 u1 (f i) (f (i + 1)) :=
              DIHV_LE_AZIM u0 u1 (f i) (f (i + 1)) hcolA hcolB
      · intro _ hle2
        linarith

theorem cc_4_cc_ke4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hper : periodic f n) (hn : 1 < n)
    (hl' : leaf V [u0, u1, f i]) (h4 : cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 4 := by
  obtain ⟨ul, hbarU, hedge, hwedge⟩ := h4
  obtain ⟨vl, hbarV, hv0, hv1, hswap⟩ :=
    MCELL4_EDGE_FIRST (V := V) (ul := ul) (u := u0) (v := u1) hs hp hbarU hedge
  rcases CC_KE_34 V [u0, u1, f i] with h3 | h4k
  · exfalso
    have hj := F_DEMOD hper hn i
    obtain ⟨he0, he1, -⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
    have e0 : (ccUh V [u0, u1, f i]).getD 0 0 = u0 := by rw [he0]; simp
    have e1 : (ccUh V [u0, u1, f i]).getD 1 0 = u1 := by rw [he1]; simp
    have hstem := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hl'
    rw [e0, e1] at hstem
    have hd4 : mcell 4 V ul = mcell4 V ul := by simp [mcell]
    have hnnV : ¬ nullSet (mcell4 V vl) := by
      intro hc
      rw [← hswap] at hc
      rw [← hd4, BumpP4.RIJRIED V ul 4 hc] at hedge
      simpa using hedge
    have hrV : leaf_rank V [elV vl 0, elV vl 1] w0 n f := by
      simp only [elV, ← hv0, ← hv1]
      exact hr
    have hncV : ¬ Collinear3 (elV vl 0) (elV vl 1) w0 := by
      simp only [elV, ← hv0, ← hv1]
      exact hnc
    have hjw : mcell4 V vl ⊆ wedgeGe (elV vl 0) (elV vl 1) (f (i % n)) (f (i % n + 1)) := by
      simp only [elV, ← hv0, ← hv1, hj.1, hj.2, ← hswap]
      exact hwedge
    have hk3' : ccCell V [u0, u1, f i] ⊆
        wedgeGe (elV vl 0) (elV vl 1) (f (i % n)) (f (i % n + 1)) := by
      simp only [elV, ← hv0, ← hv1, hj.1, hj.2]
      exact K3_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn h3
    have hstem' : ({elV vl 0, elV vl 1} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
      simp only [elV, ← hv0, ← hv1]
      exact hstem
    have huniq := MCELL4_FULL_WEDGE V (ccCell V [u0, u1, f i]) vl w0 n f (i % n) hp hs
      hrV hbarV hncV hn hnnV (CC_CELL_IN_MCELL_SET hs hp hl') hk3' hstem' hjw
    obtain ⟨hbarUh, -, -⟩ := (Classical.choose_spec (cc_uh_exists V [u0, u1, f i])) hp hs hl'
    have hj4 : mcell 4 V vl = mcell4 V vl := by simp [mcell]
    have hj3 : mcell 3 V (ccUh V [u0, u1, f i]) = ccCell V [u0, u1, f i] := by
      rw [ccCell, h3]
    have hvol : ¬ nullSet (mcell 4 V vl ∩ mcell 3 V (ccUh V [u0, u1, f i])) := by
      rw [hj4, hj3, huniq, Set.inter_self]
      exact hnnV
    obtain ⟨heqij, -⟩ := AJRIPQN V vl (ccUh V [u0, u1, f i]) 4 3 hs hp hbarV hbarUh
      (by simp) (by simp) hvol
    exact absurd heqij (by norm_num)
  · exact h4k

theorem cc_4_cc_cell (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hper : periodic f n)
    (hl' : leaf V [u0, u1, f i]) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    gg_mcell V f u0 u1 i =
      gammaX V (ccCell V [u0, u1, f i]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f i]) +
        betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) := by
  have hk4 := cc_4_cc_ke4 V u0 u1 w0 n f i hp hs hr hnc hper hn hl' h4
  obtain ⟨hbarUh, -, -⟩ := (Classical.choose_spec (cc_uh_exists V [u0, u1, f i])) hp hs hl'
  obtain ⟨he0, he1, -⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
  have e0 : (ccUh V [u0, u1, f i]).getD 0 0 = u0 := by rw [he0]; simp
  have e1 : (ccUh V [u0, u1, f i]).getD 1 0 = u1 := by rw [he1]; simp
  have hj4 : mcell 4 V (ccUh V [u0, u1, f i]) = mcell4 V (ccUh V [u0, u1, f i]) := by
    rw [mcell]; simp
  have hmcc : mcell4 V (ccUh V [u0, u1, f i]) = ccCell V [u0, u1, f i] := by
    rw [ccCell, hk4, hj4]
  have hnnU : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f i])) := by
    rw [hmcc]
    exact CC_CELL_NOT_NULLSET hp hs hl'
  have hrU : leaf_rank V [elV (ccUh V [u0, u1, f i]) 0, elV (ccUh V [u0, u1, f i]) 1]
      w0 n f := by
    simp only [elV, e0, e1]
    exact hr
  have hncU : ¬ Collinear3 (elV (ccUh V [u0, u1, f i]) 0)
      (elV (ccUh V [u0, u1, f i]) 1) w0 := by
    simp only [elV, e0, e1]
    exact hnc
  have hwU : mcell4 V (ccUh V [u0, u1, f i]) ⊆
      wedgeGe (elV (ccUh V [u0, u1, f i]) 0) (elV (ccUh V [u0, u1, f i]) 1)
        (f i) (f (i + 1)) := by
    simp only [hmcc, elV, e0, e1]
    exact K4_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn hk4
  have hgg := MCELL4_GG V (ccUh V [u0, u1, f i]) w0 n f i hp hs hrU hbarUh hncU hn
    (rfl : mcell4 V (ccUh V [u0, u1, f i]) = mcell4 V (ccUh V [u0, u1, f i])) hnnU hwU
  simp only [elV, e0, e1] at hgg
  rw [hmcc] at hgg
  exact hgg

private theorem p25_setSum_congr {α : Type*} {s t : Set α} {g : α → ℝ} (h : s = t) :
    setSum s g = setSum t g := by
  unfold setSum
  rw [h]

theorem cc_real_dat_def (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_qx_v11 (cc_data_v8 V f u0 u1) =
        (fun i => cc_4 V u0 u1 f i ∧
          ¬ (dist u0 (f i) < 2 * hminus ∧
            dist u1 (f i) < 2 * hminus ∧
            dist u0 (f (i + 1)) < 2 * hminus ∧
            dist u1 (f (i + 1)) < 2 * hminus ∧
            dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      cc_qy_v11 (cc_data_v8 V f u0 u1) = (fun i => ¬ cc_4 V u0 u1 f i) ∧
      cc_qu_v11 (cc_data_v8 V f u0 u1) =
        (fun i => cc_4 V u0 u1 f i ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧
          dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
      cc_hassmall_v11 (cc_data_v8 V f u0 u1) =
        (fun i => (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧
          dist u1 (f (i + 1)) < 2 * hminus) := by
  have h4 : cc_4cell_v11 (cc_data_v8 V f u0 u1) = fun i => cc_4 V u0 u1 f i := rfl
  have hsm : cc_small_v11 (cc_data_v8 V f u0 u1) =
      fun i => (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) := rfl
  have hsc : cc_subcrit_v11 (cc_data_v8 V f u0 u1) =
      fun i => dist (f i) (f (i + 1)) < 2 * hminus := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    simp only [cc_qx_v11, cc_qu_v11, cc_hassmall_v11, h4, hsm, hsc]
    apply propext
    tauto
  · funext i
    simp only [cc_qy_v11, h4]
  · funext i
    simp only [cc_qu_v11, cc_hassmall_v11, h4, hsm, hsc]
    apply propext
    tauto
  · funext i
    simp only [cc_hassmall_v11, hsm]

theorem real_periodic_data (V : Set V3) (u0 u1 : V3) (f : ℕ → V3) (n : ℕ)
    (hper : periodic f n) :
    periodic (azim_mcell V f u0 u1) n ∧ periodic (gg_mcell V f u0 u1) n ∧
      periodic (fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun) n ∧
      periodic (fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun) n ∧
      periodic (fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i])) n ∧
      periodic (fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)])) n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold azim_mcell
    refine p25_setSum_congr ?_
    refine Set.ext fun X => ?_
    simp only [Set.mem_setOf_eq]
    rw [hper i, show (i + n) + 1 = i + 1 + n from by omega, hper (i + 1)]
  · intro i
    unfold gg_mcell
    refine p25_setSum_congr ?_
    refine Set.ext fun X => ?_
    simp only [Set.mem_setOf_eq]
    rw [hper i, show (i + n) + 1 = i + 1 + n from by omega, hper (i + 1)]
  · intro i
    simp only [hper i]
  · intro i
    simp only [show (i + n) + 1 = i + 1 + n from by omega, hper (i + 1)]
  · intro i
    simp only [hper i]
  · intro i
    simp only [show (i + n) + 1 = i + 1 + n from by omega, hper (i + 1)]

theorem cc_4_UL (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    ccCell V [u0, u1, f i] = mcell4 V [u0, u1, f i, f (i + 1)] := by
  have hl' : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hper : periodic f n := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr
  have hk4 := cc_4_cc_ke4 V u0 u1 w0 n f i hp hs hr hnc hper hn hl' h4
  have hw := K4_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn hk4
  have he : ({u0, u1} : Set V3) = {elV [u0, u1] 0, elV [u0, u1] 1} := rfl
  have hmatch := CC_CELL_WEDGE_MATCH_UH V [u0, u1, f i] u0 u1 w0 n f i i hp hs hr hnc hn
    he hw hk4
  have hsuc := LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn
  rcases Set.pair_eq_pair_iff.mp hmatch with ⟨-, h3d⟩ | ⟨hbad, -⟩
  · obtain ⟨he0, he1, he2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
    have e0 : (ccUh V [u0, u1, f i]).getD 0 0 = u0 := by rw [he0]; simp
    have e1 : (ccUh V [u0, u1, f i]).getD 1 0 = u1 := by rw [he1]; simp
    have e2 : (ccUh V [u0, u1, f i]).getD 2 0 = f i := by rw [he2]; simp
    have hd4 : mcell 4 V (ccUh V [u0, u1, f i]) = mcell4 V (ccUh V [u0, u1, f i]) := by
      rw [mcell]; simp
    rw [ccCell, hk4, hd4, LIST_OF_CC_UH hs hp hl', e0, e1, e2, h3d]
  · exact absurd hbad hsuc

theorem p25m_vn_contra {V : Set V3} {ul vm : List V3}
    (h1 : voronoiNondg V ul) (h2 : voronoiNondg V vm)
    (hset : setOfList ul = setOfList vm) (hlen : ul.length = vm.length + 1) : False := by
  have e1 := h1.2.2
  have e2 := h2.2.2
  simp only [voronoiList] at e1 e2
  rw [hset, hlen] at e1
  omega

private theorem p25m_coplanar_hull_null {t : Set V3} (hcop : Coplanar t) :
    MeasureTheory.volume (convexHull ℝ t) = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  have hsub : (affineSpan ℝ t : Set V3) ⊆ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) :=
    affineSpan_le_of_subset_coe hsp
  exact measure_mono_null ((convexHull_subset_affineSpan (s := t)).trans hsub)
    (Measure.addHaar_affineSubspace volume
      (affineSpan ℝ ({u, v, w} : Set V3)) (p25_affineSpan_three_ne_top u v w))

theorem CC_4_PROPS (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 4 ∧
      hl [u0, u1, f i, f (i + 1)] < Real.sqrt 2 ∧
      convexHull ℝ ({u0, u1, f i, f (i + 1)} : Set V3) = ccCell V [u0, u1, f i] ∧
      ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) ∧
      ccCell V [u0, u1, f i] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u0, u1, f i] = mcell4 V [u0, u1, f i, f (i + 1)] ∧
      ¬ Collinear3 u0 u1 (f i) ∧ ¬ Collinear3 u0 u1 (f (i + 1)) ∧
      leaf V [u0, u1, f i] ∧ leaf V [u0, u1, f (i + 1)] ∧
      ¬ nullSet (ccCell V [u0, u1, f i]) ∧
      barV V 3 [u0, u1, f i, f (i + 1)] := by
  have hl' : leaf V [u0, u1, f i] := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hl'B : leaf V [u0, u1, f (i + 1)] := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  have hper : periodic f n := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr
  have hk4 := cc_4_cc_ke4 V u0 u1 w0 n f i hp hs hr hnc hper hn hl' h4
  have hcc4 := cc_4_UL V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hnull : ¬ nullSet (ccCell V [u0, u1, f i]) := CC_CELL_NOT_NULLSET hp hs hl'
  have hset4 : setOfList [u0, u1, f i, f (i + 1)]
      = ({u0, u1, f i, f (i + 1)} : Set V3) := by
    ext z
    simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hhl4 : hl [u0, u1, f i, f (i + 1)] < Real.sqrt 2 := by
    by_contra hcon
    have he4 : mcell4 V [u0, u1, f i, f (i + 1)] = ∅ := by
      unfold mcell4
      rw [if_neg hcon]
    rw [hcc4, he4] at hnull
    exact hnull measure_empty
  have hncop : ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) := by
    intro hcop
    refine hnull ?_
    rw [hcc4, mcell4, if_pos hhl4, hset4]
    exact p25m_coplanar_hull_null hcop
  refine ⟨hk4, hhl4, ?_, hncop, ?_, hcc4, ?_, ?_, hl', hl'B, hnull, ?_⟩
  · rw [hcc4, mcell4, if_pos hhl4, hset4]
  · exact K4_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn hk4
  · exact (LEAF_DOMAIN V [u0, u1, f i] hs hp hl').1
  · exact (LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hl'B).1
  ·
    obtain ⟨hbarUh, -, -⟩ :=
      (Classical.choose_spec (cc_uh_exists V [u0, u1, f i])) hp hs hl'
    have hj4 : mcell 4 V (ccUh V [u0, u1, f i]) = mcell4 V (ccUh V [u0, u1, f i]) := by
      rw [mcell]; simp
    have hmcc : mcell4 V (ccUh V [u0, u1, f i]) = ccCell V [u0, u1, f i] := by
      rw [ccCell, hk4, hj4]
    have hnnU : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f i])) := by
      rw [hmcc]
      exact hnull
    obtain ⟨he0, he1, he2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
    have e0 : (ccUh V [u0, u1, f i]).getD 0 0 = u0 := by rw [he0]; simp
    have e1 : (ccUh V [u0, u1, f i]).getD 1 0 = u1 := by rw [he1]; simp
    have hrU : leaf_rank V [elV (ccUh V [u0, u1, f i]) 0, elV (ccUh V [u0, u1, f i]) 1]
        w0 n f := by
      simp only [elV, e0, e1]
      exact hr
    have hncU : ¬ Collinear3 (elV (ccUh V [u0, u1, f i]) 0)
        (elV (ccUh V [u0, u1, f i]) 1) w0 := by
      simp only [elV, e0, e1]
      exact hnc
    have hwU : mcell4 V (ccUh V [u0, u1, f i]) ⊆
        wedgeGe (elV (ccUh V [u0, u1, f i]) 0) (elV (ccUh V [u0, u1, f i]) 1)
          (f i) (f (i + 1)) := by
      simp only [hmcc, elV, e0, e1]
      exact K4_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn hk4
    have hbar := MCELL4_BARV_FI V (ccUh V [u0, u1, f i]) w0 n f i hp hs hrU hbarUh hncU
      hn hnnU hwU
    simp only [elV, e0, e1] at hbar
    exact hbar.1

theorem p25w3_betaBumpV1_cc4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) =
      if criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
          dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
          dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus then
        bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2)
      else 0 := by
  obtain ⟨hke, hhl4, hcvx, hncop, hwsub, hcc4, hcolA, hcolB, hleafA, hleafB, hnull,
    hbar4⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hnn : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := by
    rw [← hcc4]; exact hnull
  have hmsC : ccCell V [u0, u1, f i] ∈ mcellSet V := by
    rw [hcc4]
    exact ⟨4, [u0, u1, f i, f (i + 1)],
      BumpP4.MCELL4 V [u0, u1, f i, f (i + 1)], hbar4⟩
  have hnnC : ¬ nullSet (ccCell V [u0, u1, f i]) := hnull

  have h01 : u0 ≠ u1 := by
    intro he
    apply hnc
    show Collinear ℝ ({u0, u1, w0} : Set V3)
    rw [he, Set.insert_eq_of_mem (Set.mem_insert u1 ({w0} : Set V3))]
    exact collinear_pair ℝ u1 w0
  have hd02 : 2 ≤ dist u0 (f i) := (LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA).2.2.1
  have hd12 : 2 ≤ dist u1 (f i) := (LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA).2.1
  have hd03 : 2 ≤ dist u0 (f (i + 1)) :=
    (LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB).2.2.1
  have hd13 : 2 ≤ dist u1 (f (i + 1)) :=
    (LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB).2.1
  have hne02 : u0 ≠ f i := by intro hc; rw [hc] at hd02; simp only [dist_self] at hd02; linarith
  have hne03 : u0 ≠ f (i + 1) := by intro hc; rw [hc] at hd03; simp only [dist_self] at hd03; linarith
  have hne12 : u1 ≠ f i := by intro hc; rw [hc] at hd12; simp only [dist_self] at hd12; linarith
  have hne13 : u1 ≠ f (i + 1) := by intro hc; rw [hc] at hd13; simp only [dist_self] at hd13; linarith
  have hvne : f i ≠ f (i + 1) := by
    have hnz := LEAF_RANK_AZIM_NZ V [u0, u1] w0 n f i hs hp hr hn hnc
    intro hcon
    rw [hcon] at hnz
    exact hnz (azim_self _ _ _)

  have hM1 : u0 ∈ ({u0, u1, f i, f (i + 1)} : Set V3) := by simp
  have hM2 : u1 ∈ ({u0, u1, f i, f (i + 1)} : Set V3) := by simp
  have hM3 : f i ∈ ({u0, u1, f i, f (i + 1)} : Set V3) := by simp
  have hM4 : f (i + 1) ∈ ({u0, u1, f i, f (i + 1)} : Set V3) := by simp

  have hne0 : mcell 4 V [u0, u1, f i, f (i + 1)] ≠ ∅ := by
    intro h0
    apply hnn
    rw [BumpP4.MCELL4 V [u0, u1, f i, f (i + 1)], h0]
    exact measure_empty
  have hVX4 : VX V (mcell4 V [u0, u1, f i, f (i + 1)])
      = ({u0, u1, f i, f (i + 1)} : Set V3) := by
    have h1 : VX V (mcell4 V [u0, u1, f i, f (i + 1)])
        = V ∩ mcell4 V [u0, u1, f i, f (i + 1)] :=
      HDTFNFZ (v := u0) (k := 4) hs hp hbar4
        (BumpP4.MCELL4 V [u0, u1, f i, f (i + 1)]) hnn
    rw [h1, BumpP4.MCELL4 V [u0, u1, f i, f (i + 1)],
      LEPJBDJ V [u0, u1, f i, f (i + 1)] 4 hs hp hbar4 (by omega) (by omega) hne0,
      TRUNCATE_SIMPLEX_EXPLICIT_3 u0 u1 (f i) (f (i + 1))]
    ext q
    simp only [setOfList, List.mem_cons, List.not_mem_nil, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_setOf_eq]
    tauto
  have hVXc : VX V (ccCell V [u0, u1, f i]) = ({u0, u1, f i, f (i + 1)} : Set V3) := by
    rw [hcc4]; exact hVX4
  have heqVXd : VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3)
      = ({f i, f (i + 1)} : Set V3) := by
    rw [hVXc]
    ext q
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, h2⟩
      rcases h with h | h | h | h
      · exact absurd (Or.inl h) h2
      · exact absurd (Or.inr h) h2
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨Or.inr (Or.inr (Or.inl h)), fun hh => by
          rcases hh with hh | hh
          · exact absurd (hh.symm.trans h) hne02
          · exact absurd (hh.symm.trans h) hne12⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)), fun hh => by
          rcases hh with hh | hh
          · exact absurd (hh.symm.trans h) hne03
          · exact absurd (hh.symm.trans h) hne13⟩

  have hedge : ∀ (a b : V3), a ≠ b → a ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
      b ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
      ({a, b} : Set V3) ∈ edgeX V (mcell4 V [u0, u1, f i, f (i + 1)]) := by
    intro a b hab ha hb
    refine (BumpP4.MCELL4_EDGE V [u0, u1, f i, f (i + 1)] a b hp hs hnn hbar4).mpr
      ⟨hab, fun z hz => ?_⟩
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [Set.mem_singleton_iff.mp h]; simpa [setOfList] using ha
    · rw [Set.mem_singleton_iff.mp h]; simpa [setOfList] using hb

  have hpair : criticalEdgeY (dist u0 u1) → criticalEdgeY (dist (f i) (f (i + 1))) →
      dist u0 (f i) < 2 * hminus → dist u0 (f (i + 1)) < 2 * hminus →
      dist u1 (f i) < 2 * hminus → dist u1 (f (i + 1)) < 2 * hminus →
      ∀ u v : V3, u ≠ v →
        ({u, v} : Set V3) ∈ edgeX V (mcell4 V [u0, u1, f i, f (i + 1)]) →
        ({u, v} : Set V3) = ({u0, u1} : Set V3) ∨
          ({u, v} : Set V3) = ({f i, f (i + 1)} : Set V3) ∨
          (dist u v < 2 * hminus ∧ dist v u < 2 * hminus) := by
    intro h6a h6b h6c h6d h6e h6f u v hne hg
    have hm := (BumpP4.MCELL4_EDGE V [u0, u1, f i, f (i + 1)] u v hp hs hnn hbar4).mp hg
    have hu4 : u = u0 ∨ u = u1 ∨ u = f i ∨ u = f (i + 1) := by
      simpa [setOfList] using hm.2 (Set.mem_insert_iff.mpr (Or.inl rfl))
    have hv4 : v = u0 ∨ v = u1 ∨ v = f i ∨ v = f (i + 1) := by
      simpa [setOfList] using hm.2 (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl)))
    rcases hu4 with hu | hu | hu | hu
    · rcases hv4 with hv | hv | hv | hv
      · exact absurd (hu.trans hv.symm) hne
      · exact Or.inl (by rw [hu, hv])
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f i) u0]; exact ⟨h6c, h6c⟩))
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f (i + 1)) u0]; exact ⟨h6d, h6d⟩))
    · rcases hv4 with hv | hv | hv | hv
      · exact Or.inl (Set.pair_eq_pair_iff.mpr (Or.inr ⟨hu, hv⟩))
      · exact absurd (hu.trans hv.symm) hne
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f i) u1]; exact ⟨h6e, h6e⟩))
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f (i + 1)) u1]; exact ⟨h6f, h6f⟩))
    · rcases hv4 with hv | hv | hv | hv
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f i) u0]; exact ⟨h6c, h6c⟩))
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f i) u1]; exact ⟨h6e, h6e⟩))
      · exact absurd (hu.trans hv.symm) hne
      · exact Or.inr (Or.inl (by rw [hu, hv]))
    · rcases hv4 with hv | hv | hv | hv
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f (i + 1)) u0]; exact ⟨h6d, h6d⟩))
      · exact Or.inr (Or.inr (by rw [hu, hv, dist_comm (f (i + 1)) u1]; exact ⟨h6f, h6f⟩))
      · exact Or.inr (Or.inl (Set.pair_eq_pair_iff.mpr (Or.inr ⟨hu, hv⟩)))
      · exact absurd (hu.trans hv.symm) hne

  have key : (ccCell V [u0, u1, f i] ∈ mcellSet V ∧
      ¬nullSet (ccCell V [u0, u1, f i]) ∧
      ({u0, u1} : Set V3) ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ∧
      VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3)
        ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ∧
      ∀ g ∈ edgeX V (ccCell V [u0, u1, f i]),
        g = ({u0, u1} : Set V3) ∨
          g = VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3) ∨
          g ∈ subcriticalEdgeX V (ccCell V [u0, u1, f i])) ↔
      (criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
        dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
        dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) := by
    constructor
    · rintro ⟨-, -, he, he', hall⟩
      rw [heqVXd] at he' hall
      unfold criticalEdgeX at he he'
      obtain ⟨p, q, hpq, -, hlo, hhi⟩ := Set.mem_setOf_eq.mp he
      have hHL : hl [p, q] = dist p q / 2 := HL_2 p q
      obtain ⟨p', q', hpq', -, hlo', hhi'⟩ := Set.mem_setOf_eq.mp he'
      have hHL' : hl [p', q'] = dist p' q' / 2 := HL_2 p' q'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [p25w3_dist_of_pair hpq]; exact ⟨by linarith, by linarith⟩
      · rw [p25w3_dist_of_pair hpq']; exact ⟨by linarith, by linarith⟩
      ·
        have hmem02 : ({u0, f i} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
          rw [hcc4]
          exact hedge u0 (f i) hne02 hM1 hM3
        rcases hall {u0, f i} hmem02 with h | h | h
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h2.symm hne12
          · exact absurd h1 h01
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 hne02
          · exact absurd h1 hne03
        · unfold subcriticalEdgeX at h
          obtain ⟨a, b, hab, -, hlo2⟩ := Set.mem_setOf_eq.mp h
          have hHL2 : hl [a, b] = dist a b / 2 := HL_2 a b
          rw [(p25w3_dist_of_pair hab.symm).symm]
          linarith
      ·
        have hmem03 : ({u0, f (i + 1)} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
          rw [hcc4]
          exact hedge u0 (f (i + 1)) hne03 hM1 hM4
        rcases hall {u0, f (i + 1)} hmem03 with h | h | h
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h2.symm hne13
          · exact absurd h1 h01
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 hne02
          · exact absurd h1 hne03
        · unfold subcriticalEdgeX at h
          obtain ⟨a, b, hab, -, hlo2⟩ := Set.mem_setOf_eq.mp h
          have hHL2 : hl [a, b] = dist a b / 2 := HL_2 a b
          rw [(p25w3_dist_of_pair hab.symm).symm]
          linarith
      ·
        have hmem12 : ({u1, f i} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
          rw [hcc4]
          exact hedge u1 (f i) hne12 hM2 hM3
        rcases hall {u1, f i} hmem12 with h | h | h
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h2.symm hne12
          · exact absurd h2.symm hne02
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 hne12
          · exact absurd h1 hne13
        · unfold subcriticalEdgeX at h
          obtain ⟨a, b, hab, -, hlo2⟩ := Set.mem_setOf_eq.mp h
          have hHL2 : hl [a, b] = dist a b / 2 := HL_2 a b
          rw [(p25w3_dist_of_pair hab.symm).symm]
          linarith
      ·
        have hmem13 : ({u1, f (i + 1)} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := by
          rw [hcc4]
          exact hedge u1 (f (i + 1)) hne13 hM2 hM4
        rcases hall {u1, f (i + 1)} hmem13 with h | h | h
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h2.symm hne13
          · exact absurd h2.symm hne03
        · rcases Set.pair_eq_pair_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact absurd h1 hne12
          · exact absurd h1 hne13
        · unfold subcriticalEdgeX at h
          obtain ⟨a, b, hab, -, hlo2⟩ := Set.mem_setOf_eq.mp h
          have hHL2 : hl [a, b] = dist a b / 2 := HL_2 a b
          rw [(p25w3_dist_of_pair hab.symm).symm]
          linarith
    · rintro ⟨s1, s2, s3, s4, s5, s6⟩
      obtain ⟨s1l, s1r⟩ := s1
      obtain ⟨s2l, s2r⟩ := s2
      refine ⟨hmsC, hnnC, ?_, ?_, ?_⟩
      · refine Set.mem_setOf_eq.mpr ⟨u0, u1, rfl, ?_, ?_, ?_⟩
        · rw [hcc4]
          exact hedge u0 u1 h01 hM1 hM2
        · rw [HL_2 u0 u1]; linarith
        · rw [HL_2 u0 u1]; linarith
      · refine Set.mem_setOf_eq.mpr ⟨f i, f (i + 1), heqVXd, ?_, ?_, ?_⟩
        · rw [heqVXd, hcc4]
          exact hedge (f i) (f (i + 1)) hvne hM3 hM4
        · rw [HL_2 (f i) (f (i + 1))]; linarith
        · rw [HL_2 (f i) (f (i + 1))]; linarith
      · intro g hg
        obtain ⟨u, v, huv, huX, hvX, huvne⟩ := Set.mem_setOf_eq.mp hg
        rw [huv, heqVXd]
        have hpt : ∀ z : V3, z ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
            z = u0 ∨ z = u1 ∨ z = f i ∨ z = f (i + 1) := by
          intro z hz
          rcases Set.mem_insert_iff.mp hz with h | h
          · exact Or.inl h
          · rcases Set.mem_insert_iff.mp h with h | h
            · exact Or.inr (Or.inl h)
            · rcases Set.mem_insert_iff.mp h with h | h
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mp h)))
        rw [hVXc] at huX hvX
        have hu4 := hpt u huX
        have hv4 := hpt v hvX
        have hg4 : ({u, v} : Set V3) ∈ edgeX V (mcell4 V [u0, u1, f i, f (i + 1)]) := by
          rw [← hcc4]
          rw [huv] at hg
          exact hg
        rcases hpair ⟨s1l, s1r⟩ ⟨s2l, s2r⟩ s3 s4 s5 s6 u v huvne hg4 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨hd1, -⟩ := h
          refine Or.inr (Or.inr (Set.mem_setOf_eq.mpr ⟨u, v, rfl, ?_, ?_⟩))
          · rw [hcc4]; exact hg4
          · rw [HL_2 u v]; linarith

  unfold betaBumpV1
  simp only []
  by_cases hS : criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus
  · rw [if_pos (key.mpr hS), if_pos hS, heqVXd, RADV2 u0 u1, RADV2 (f i) (f (i + 1))]
    unfold bump
    ring
  · have hK : ¬ (ccCell V [u0, u1, f i] ∈ mcellSet V ∧
        ¬nullSet (ccCell V [u0, u1, f i]) ∧
        ({u0, u1} : Set V3) ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ∧
        VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3)
          ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ∧
        ∀ g ∈ edgeX V (ccCell V [u0, u1, f i]),
          g = ({u0, u1} : Set V3) ∨
            g = VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3) ∨
            g ∈ subcriticalEdgeX V (ccCell V [u0, u1, f i])) :=
      fun hK => hS (key.mp hK)
    rw [if_neg hK, if_neg hS]

theorem CC_4_BETA_BUMP_0 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i)
    (hnot : ¬ (criticalEdgeY (dist u0 u1) ∧
      criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus)) :
    betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 := by

  rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]
  exact if_neg hnot

theorem critical_edgeX_critical_edge_y (V : Set V3) (X : Set V3) (u v : V3) :
    ({u, v} : Set V3) ∈ criticalEdgeX V X ↔
      ({u, v} : Set V3) ∈ edgeX V X ∧ criticalEdgeY (dist u v) := by
  constructor
  · rintro ⟨u', v', huv, hmem, h1, h2⟩
    rw [pair_eq_pair_iff] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨hmem, ?_⟩
      unfold criticalEdgeY
      rw [HL_2] at h1 h2
      exact ⟨by linarith, by linarith⟩
    · refine ⟨hmem, ?_⟩
      unfold criticalEdgeY
      rw [HL_2, dist_comm] at h1 h2
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hmem, h1, h2⟩
    have hhl := HL_2 u v
    exact ⟨u, v, rfl, hmem, by linarith, by linarith⟩

end Kepler.Text
