module

public import Kepler.Text.Packing.Ox3q1h.CoreDefs

/-!
# Kepler.Text.Packing.Ox3q1h.Defs

Circumradius formula `GDRQXLGv3`, critical-weight bounds, and the wedge
dihedral-sum theorem `REUHADY` for the `OXLZLEZ` / 3q1h cell-cluster proof;
re-exports `Ox3q1h.CoreDefs`.
-/

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory
open scoped Pointwise

set_option maxHeartbeats 25000000 in
/-- HOL `GDRQXLG`: squared circumradius of a non-coplanar tetrahedron equals `rad2XP25` of its squared edge lengths. -/
theorem GDRQXLGv3 (v0 v1 v2 v3 : V3) (hnc : ¬ Coplanar ({v0, v1, v2, v3} : Set V3)) :
    radV {v0, v1, v2, v3} ^ 2 =
      rad2XP25 (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
  have haff : ¬ affineDependent ({v0, v1, v2, v3} : Set V3) :=
    fun hd => hnc (p25g_affdep4_coplanar hd)

  have hgram : ∀ x y : V3, inner ℝ (x - y) (x - y)
      = inner ℝ x x + inner ℝ y y - 2 * inner ℝ x y := by
    intro x y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
    ring

  obtain ⟨ga, hga⟩ : ∃ x, x = inner ℝ (v1 - v0) (v1 - v0) := ⟨_, rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ x, x = inner ℝ (v2 - v0) (v2 - v0) := ⟨_, rfl⟩
  obtain ⟨gc, hgc⟩ : ∃ x, x = inner ℝ (v3 - v0) (v3 - v0) := ⟨_, rfl⟩
  obtain ⟨gab, hgab⟩ : ∃ x, x = inner ℝ (v1 - v0) (v2 - v0) := ⟨_, rfl⟩
  obtain ⟨gac, hgac⟩ : ∃ x, x = inner ℝ (v1 - v0) (v3 - v0) := ⟨_, rfl⟩
  obtain ⟨gbc, hgbc⟩ : ∃ x, x = inner ℝ (v2 - v0) (v3 - v0) := ⟨_, rfl⟩

  obtain ⟨n1, hn1⟩ : ∃ x, x = ga * gb * gc - ga * (gbc * gbc)
      - gb * (gab * gc) + gb * (gac * gbc) + gc * (gab * gbc)
      - gc * (gac * gb) := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ x, x = ga * gb * gc - ga * (gbc * gc)
      - ga * (gab * gc) + ga * (gbc * gac) + gc * (gab * gac)
      - gb * (gac * gac) := ⟨_, rfl⟩
  obtain ⟨n3, hn3⟩ : ∃ x, x = ga * gb * gc - ga * (gb * gbc)
      - ga * (gb * gac) + ga * (gab * gbc) + gb * (gab * gac)
      - gc * (gab * gab) := ⟨_, rfl⟩
  obtain ⟨dda, hdda⟩ : ∃ x, x = ga * gb * gc + 2 * (gbc * gac * gab)
      - ga * (gbc * gbc) - gb * (gac * gac) - gc * (gab * gab) := ⟨_, rfl⟩

  have hc1 : ga * n1 + gab * n2 + gac * n3 = ga * dda := by
    rw [hn1, hn2, hn3, hdda]
    ring
  have hc2 : gab * n1 + gb * n2 + gbc * n3 = gb * dda := by
    rw [hn1, hn2, hn3, hdda]
    ring
  have hc3 : gac * n1 + gbc * n2 + gc * n3 = gc * dda := by
    rw [hn1, hn2, hn3, hdda]
    ring
  have hdelt : deltaX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac)
      (ga + gb - 2 * gab) = 4 * dda := by
    simp only [deltaX]
    rw [hdda]
    ring
  have hrho : rhoX ga gb gc (gb + gc - 2 * gbc) (ga + gc - 2 * gac)
      (ga + gb - 2 * gab) = 4 * (ga * n1 + gb * n2 + gc * n3) := by
    simp only [rhoX]
    rw [hn1, hn2, hn3]
    ring

  have dA : dist v0 v1 ^ 2 = ga := by
    rw [hga, real_inner_self_eq_norm_sq, dist_eq_norm v0 v1,
      show (v0 : V3) - v1 = -(v1 - v0) from by abel, norm_neg]
  have dB : dist v0 v2 ^ 2 = gb := by
    rw [hgb, real_inner_self_eq_norm_sq, dist_eq_norm v0 v2,
      show (v0 : V3) - v2 = -(v2 - v0) from by abel, norm_neg]
  have dC : dist v0 v3 ^ 2 = gc := by
    rw [hgc, real_inner_self_eq_norm_sq, dist_eq_norm v0 v3,
      show (v0 : V3) - v3 = -(v3 - v0) from by abel, norm_neg]
  have d12 : dist v1 v2 ^ 2 = ga + gb - 2 * gab := by
    rw [dist_eq_norm v1 v2, show (v1 : V3) - v2 = (v1 - v0) - (v2 - v0) from by abel,
      ← real_inner_self_eq_norm_sq, hgram (v1 - v0) (v2 - v0), ← hga, ← hgb, ← hgab]
  have d13 : dist v1 v3 ^ 2 = ga + gc - 2 * gac := by
    rw [dist_eq_norm v1 v3, show (v1 : V3) - v3 = (v1 - v0) - (v3 - v0) from by abel,
      ← real_inner_self_eq_norm_sq, hgram (v1 - v0) (v3 - v0), ← hga, ← hgc, ← hgac]
  have d23 : dist v2 v3 ^ 2 = gb + gc - 2 * gbc := by
    rw [dist_eq_norm v2 v3, show (v2 : V3) - v3 = (v2 - v0) - (v3 - v0) from by abel,
      ← real_inner_self_eq_norm_sq, hgram (v2 - v0) (v3 - v0), ← hgb, ← hgc, ← hgbc]

  have hDpos : 0 < dda := by
    have hd : 0 < deltaX (dist v0 v1 ^ 2) (dist v0 v2 ^ 2) (dist v0 v3 ^ 2)
        (dist v2 v3 ^ 2) (dist v1 v3 ^ 2) (dist v1 v2 ^ 2) := by
      rw [← delta_delta_x]
      exact (POS_EQ_NOT_COPLANANR v0 v1 v2 v3).mpr
        (fun hca => hnc (coplanar_eq_coplanar_alt.mpr hca))
    rw [dA, dB, dC, d23, d13, d12, hdelt] at hd
    linarith

  obtain ⟨t1, ht1⟩ : ∃ x, x = n1 / (2 * dda) := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ x, x = n2 / (2 * dda) := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ x, x = n3 / (2 * dda) := ⟨_, rfl⟩

  have hdda0 : dda ≠ 0 := ne_of_gt hDpos
  have col1 : t1 * ga + t2 * gab + t3 * gac = ga / 2 := by
    rw [ht1, ht2, ht3]
    field_simp
    linear_combination hc1
  have col2 : t1 * gab + t2 * gb + t3 * gbc = gb / 2 := by
    rw [ht1, ht2, ht3]
    field_simp
    linear_combination hc2
  have col3 : t1 * gac + t2 * gbc + t3 * gc = gc / 2 := by
    rw [ht1, ht2, ht3]
    field_simp
    linear_combination hc3

  set q : V3 := (t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0)) +ᵥ v0 with hqdef
  have hx0 : (q : V3) - v0 = t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0) := by
    rw [hqdef, vadd_eq_add]
    abel

  have M1 : inner ℝ ((q : V3) - v0) (v1 - v0) = ga / 2 := by
    rw [hx0]
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v1 - v0) (v2 - v0), real_inner_comm (v1 - v0) (v3 - v0),
      ← hga, ← hgab, ← hgac]
    exact col1
  have M2 : inner ℝ ((q : V3) - v0) (v2 - v0) = gb / 2 := by
    rw [hx0]
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (v2 - v0) (v3 - v0), ← hgab, ← hgb, ← hgbc]
    exact col2
  have M3 : inner ℝ ((q : V3) - v0) (v3 - v0) = gc / 2 := by
    rw [hx0]
    simp only [inner_add_left, real_inner_smul_left, ← hgac, ← hgbc, ← hgc]
    exact col3

  have nA : ‖v1 - v0‖ ^ 2 = ga := by rw [hga, real_inner_self_eq_norm_sq]
  have nB : ‖v2 - v0‖ ^ 2 = gb := by rw [hgb, real_inner_self_eq_norm_sq]
  have nC : ‖v3 - v0‖ ^ 2 = gc := by rw [hgc, real_inner_self_eq_norm_sq]
  have nrm1 : ‖(q : V3) - v1‖ ^ 2 = ‖(q : V3) - v0‖ ^ 2 := by
    have e : ((q : V3) - v1) = ((q : V3) - v0) - (v1 - v0) := by abel
    have e2 : ‖((q : V3) - v0) - (v1 - v0)‖ ^ 2
        = ‖(q : V3) - v0‖ ^ 2 + ‖v1 - v0‖ ^ 2
          - 2 * inner ℝ ((q : V3) - v0) (v1 - v0) := by
      simp only [← real_inner_self_eq_norm_sq, hgram (q - v0) (v1 - v0)]
    rw [e, e2, M1, nA]
    ring
  have nrm2 : ‖(q : V3) - v2‖ ^ 2 = ‖(q : V3) - v0‖ ^ 2 := by
    have e : ((q : V3) - v2) = ((q : V3) - v0) - (v2 - v0) := by abel
    have e2 : ‖((q : V3) - v0) - (v2 - v0)‖ ^ 2
        = ‖(q : V3) - v0‖ ^ 2 + ‖v2 - v0‖ ^ 2
          - 2 * inner ℝ ((q : V3) - v0) (v2 - v0) := by
      simp only [← real_inner_self_eq_norm_sq, hgram (q - v0) (v2 - v0)]
    rw [e, e2, M2, nB]
    ring
  have nrm3 : ‖(q : V3) - v3‖ ^ 2 = ‖(q : V3) - v0‖ ^ 2 := by
    have e : ((q : V3) - v3) = ((q : V3) - v0) - (v3 - v0) := by abel
    have e2 : ‖((q : V3) - v0) - (v3 - v0)‖ ^ 2
        = ‖(q : V3) - v0‖ ^ 2 + ‖v3 - v0‖ ^ 2
          - 2 * inner ℝ ((q : V3) - v0) (v3 - v0) := by
      simp only [← real_inner_self_eq_norm_sq, hgram (q - v0) (v3 - v0)]
    rw [e, e2, M3, nC]
    ring
  have dd1 : dist (q : V3) v1 = dist (q : V3) v0 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp nrm1
  have dd2 : dist (q : V3) v2 = dist (q : V3) v0 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp nrm2
  have dd3 : dist (q : V3) v3 = dist (q : V3) v0 := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp nrm3
  have hcd : ∃ c : ℝ, ∀ w ∈ ({v0, v1, v2, v3} : Set V3), dist (q : V3) w = c := by
    refine ⟨dist (q : V3) v0, ?_⟩
    rintro w (rfl | rfl | rfl | rfl)
    · rfl
    · exact dd1
    · exact dd2
    · exact dd3

  have hdir : (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction
      = Submodule.span ℝ ({v1 - v0, v2 - v0, v3 - v0} : Set V3) := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (show v0 ∈ ({v0, v1, v2, v3} : Set V3) from by simp)]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro p ⟨z, hz, rfl⟩
      rcases hz with rfl | rfl | rfl | rfl
      · simp
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    · rw [Submodule.span_le]
      rintro p (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨v1, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v2, by simp, rfl⟩
      · exact Submodule.subset_span ⟨v3, by simp, rfl⟩
  have h1m : t1 • (v1 - v0) ∈ Submodule.span ℝ ({v1 - v0, v2 - v0, v3 - v0} : Set V3) :=
    Submodule.smul_mem _ t1 (Submodule.subset_span (by simp))
  have h2m : t2 • (v2 - v0) ∈ Submodule.span ℝ ({v1 - v0, v2 - v0, v3 - v0} : Set V3) :=
    Submodule.smul_mem _ t2 (Submodule.subset_span (by simp))
  have h3m : t3 • (v3 - v0) ∈ Submodule.span ℝ ({v1 - v0, v2 - v0, v3 - v0} : Set V3) :=
    Submodule.smul_mem _ t3 (Submodule.subset_span (by simp))
  have hxmem : t1 • (v1 - v0) + t2 • (v2 - v0) + t3 • (v3 - v0)
      ∈ (affineSpan ℝ ({v0, v1, v2, v3} : Set V3)).direction := by
    rw [hdir]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1m h2m) h3m
  have hqmem : (q : V3) ∈ (affineSpan ℝ ({v0, v1, v2, v3} : Set V3) : Set V3) :=
    AffineSubspace.vadd_mem_of_mem_direction hxmem
      (subset_affineSpan ℝ ({v0, v1, v2, v3} : Set V3) (by simp))

  have hqcc : (q : V3) = circumcenter ({v0, v1, v2, v3} : Set V3) :=
    OAPVION3_concl _ haff q hqmem hcd
  have hR := OAPVION2_concl ({v0, v1, v2, v3} : Set V3) haff v0 (by simp)
  rw [← hqcc] at hR

  have Xinner : ∀ y : V3, inner ℝ ((q : V3) - v0) y
      = t1 * inner ℝ (v1 - v0) y + t2 * inner ℝ (v2 - v0) y
        + t3 * inner ℝ (v3 - v0) y := by
    intro y
    rw [hx0]
    simp only [inner_add_left, real_inner_smul_left]
  have M1' : inner ℝ (v1 - v0) ((q : V3) - v0) = ga / 2 := by
    rw [real_inner_comm]
    exact M1
  have M2' : inner ℝ (v2 - v0) ((q : V3) - v0) = gb / 2 := by
    rw [real_inner_comm]
    exact M2
  have M3' : inner ℝ (v3 - v0) ((q : V3) - v0) = gc / 2 := by
    rw [real_inner_comm]
    exact M3
  have nfin : ‖(q : V3) - v0‖ ^ 2
      = (ga * n1 + gb * n2 + gc * n3) / (4 * dda) := by
    rw [← real_inner_self_eq_norm_sq, Xinner, M1', M2', M3', ht1, ht2, ht3]
    ring

  rw [hR, dist_eq_norm, nfin]
  simp only [rad2XP25, rad2X, dA, dB, dC, d23, d13, d12, hdelt, hrho]
  ring

theorem DIST_IMP_COLLINEAR (u0 u1 u2 : V3)
    (h1 : 2 ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) (h3 : 2 ≤ dist u1 u2)
    (h4 : dist u0 u1 < 4) (h5 : dist u0 u2 < 4) (h6 : dist u1 u2 < 4) :
    ¬ Collinear3 u0 u1 u2 := by
  intro hcol
  rcases eq_or_ne u1 u0 with heq | hne
  · rw [heq, dist_self] at h1
    linarith
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := u0) (w := u1) (w1 := u2) hne).mp hcol
  have hω1 : dist u0 u1 = ‖u1 - u0‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  have hω2 : dist u0 u2 = |c| * ‖u1 - u0‖ := by
    rw [dist_eq_norm, norm_sub_rev, hc, norm_smul, Real.norm_eq_abs]
  have hsub : (u1 - u2 : V3) = (1 - c) • (u1 - u0) := by
    rw [sub_smul, one_smul, ← hc]
    abel
  have hω3 : dist u1 u2 = |1 - c| * ‖u1 - u0‖ := by
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
  rcases lt_or_ge c 1 with hc1 | hc1
  · rcases lt_or_ge 0 c with hc0 | hc0
    · have e : dist u0 u1 = dist u0 u2 + dist u1 u2 := by
        rw [hω2, hω3, hω1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c),
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c)]
        ring
      linarith
    · have e : dist u1 u2 = dist u0 u1 + dist u0 u2 := by
        rw [hω2, hω3, hω1, abs_of_nonpos (by linarith : (c : ℝ) ≤ 0),
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c)]
        ring
      linarith
  · have e : dist u0 u2 = dist u0 u1 + dist u1 u2 := by
      rw [hω2, hω3, hω1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ c),
        abs_of_nonpos (by linarith : (1 - c : ℝ) ≤ 0)]
      ring
    linarith

theorem UPS_X8_POS {y5 y6 : ℝ} (h5 : 2 ≤ y5) (h5' : y5 < 4) (h6 : 2 ≤ y6)
    (h6' : y6 < 4) : 0 < upsX 8 (y5 * y5) (y6 * y6) := by
  have ha : 4 ≤ y5 * y5 := by nlinarith
  have hb : y5 * y5 < 16 := by nlinarith
  have hc : 4 ≤ y6 * y6 := by nlinarith
  have hd : y6 * y6 < 16 := by nlinarith
  have key : upsX 8 (y5 * y5) (y6 * y6) =
      64 + 16 * (y5 * y5 - 4) + 16 * (y6 * y6 - 4) +
        2 * (y5 * y5 - 4) * (y6 * y6 - 4) -
        (y5 * y5 - 4) ^ 2 - (y6 * y6 - 4) ^ 2 := by
    unfold upsX
    ring
  have p1 : 0 ≤ (y5 * y5 - 4) * (y6 * y6 - 4) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : (y5 * y5 - 4) ^ 2 ≤ 12 * (y5 * y5 - 4) :=
    by have t2 : 0 ≤ (y5 * y5 - 4) * (12 - (y5 * y5 - 4)) :=
         mul_nonneg (by linarith) (by linarith)
       linarith
  have p3 : (y6 * y6 - 4) ^ 2 ≤ 12 * (y6 * y6 - 4) :=
    by have t2 : 0 ≤ (y6 * y6 - 4) * (12 - (y6 * y6 - 4)) :=
         mul_nonneg (by linarith) (by linarith)
       linarith
  rw [key]
  nlinarith

theorem DIST_IMP_UPS_X_POS (u0 u1 u2 : V3)
    (h1 : 2 ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) (h3 : 2 ≤ dist u1 u2)
    (h4 : dist u0 u1 < 4) (h5 : dist u0 u2 < 4) (h6 : dist u1 u2 < 4) :
    0 < upsX (dist u0 u1 ^ 2) (dist u0 u2 ^ 2) (dist u1 u2 ^ 2) := by
  have hnc := DIST_IMP_COLLINEAR u0 u1 u2 h1 h2 h3 h4 h5 h6
  have hd01 : dist u0 u1 ≠ 0 := by
    intro hzz
    rw [hzz] at h1
    linarith
  have hd02 : dist u0 u2 ≠ 0 := by
    intro hzz
    rw [hzz] at h2
    linarith
  have hne : u1 ≠ u0 := by
    intro hzz
    exact hd01 (by rw [hzz]; simp)
  have hne2 : u2 ≠ u0 := by
    intro hzz
    exact hd02 (by rw [hzz]; simp)
  have hv1n : (u1 - u0 : V3) ≠ 0 := by
    intro hzz
    exact hne (sub_eq_zero.mp hzz)
  have hv2n : (u2 - u0 : V3) ≠ 0 := by
    intro hzz
    exact hne2 (sub_eq_zero.mp hzz)
  have hx1n : (‖u1 - u0‖ ^ 2 : ℝ) ≠ 0 :=
    ne_of_gt (sq_pos_iff.mpr (norm_pos_iff.mpr hv1n).ne')
  have hcol0 : ¬ Collinear3 (0 : V3) (u1 - u0) (u2 - u0) := by
    intro h0
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := (0 : V3)) (w := u1 - u0)
      (w1 := u2 - u0) hv1n).mp h0
    exact hnc ((collinear3_iff_smul (v := u0) (w := u1) (w1 := u2) hne).mpr
      ⟨c, by simpa using hc⟩)

  have hup : upsX (‖u1 - u0‖ ^ 2) (‖u2 - u0‖ ^ 2)
        (‖(u1 - u0) - (u2 - u0)‖ ^ 2) =
      4 * (‖u1 - u0‖ ^ 2 * ‖u2 - u0‖ ^ 2 -
        (inner ℝ (u1 - u0) (u2 - u0)) ^ 2) := by
    have hdsq : ‖(u1 - u0) - (u2 - u0)‖ ^ 2
        = ‖u1 - u0‖ ^ 2 + ‖u2 - u0‖ ^ 2 -
          2 * inner ℝ (u1 - u0) (u2 - u0) := by
      rw [norm_sub_sq_real]
      ring
    unfold upsX
    rw [hdsq]
    ring
  have e1 : dist u0 u1 ^ 2 = ‖u1 - u0‖ ^ 2 := by rw [dist_eq_norm, norm_sub_rev]
  have e2 : dist u0 u2 ^ 2 = ‖u2 - u0‖ ^ 2 := by rw [dist_eq_norm, norm_sub_rev]
  have hsub : ((u1 - u0) - (u2 - u0) : V3) = u1 - u2 := by abel
  have e3 : dist u1 u2 ^ 2 = ‖(u1 - u0) - (u2 - u0)‖ ^ 2 := by
    rw [dist_eq_norm, ← hsub]
  rw [e1, e2, e3, hup]

  have hcs : (inner ℝ (u1 - u0) (u2 - u0)) ^ 2 < ‖u1 - u0‖ ^ 2 * ‖u2 - u0‖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have hnorm0 : ‖(inner ℝ (u1 - u0) (u2 - u0)) • (u1 - u0) -
        ‖u1 - u0‖ ^ 2 • (u2 - u0)‖ ^ 2 =
        ‖u1 - u0‖ ^ 2 * (‖u1 - u0‖ ^ 2 * ‖u2 - u0‖ ^ 2 -
          (inner ℝ (u1 - u0) (u2 - u0)) ^ 2) := by
      rw [norm_sub_sq_real]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [mul_pow, mul_pow]
      rw [sq_abs (a := inner ℝ (u1 - u0) (u2 - u0)),
        sq_abs (a := (‖u1 - u0‖ ^ 2 : ℝ))]
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    have hsq0 : ‖(inner ℝ (u1 - u0) (u2 - u0)) • (u1 - u0) -
        ‖u1 - u0‖ ^ 2 • (u2 - u0)‖ ^ 2 = 0 := by
      have hge : 0 ≤ ‖(inner ℝ (u1 - u0) (u2 - u0)) • (u1 - u0) -
          ‖u1 - u0‖ ^ 2 • (u2 - u0)‖ ^ 2 := sq_nonneg _
      rw [hnorm0]
      have h1n : 0 ≤ ‖u1 - u0‖ ^ 2 := sq_nonneg _
      have h2n : ‖u1 - u0‖ ^ 2 * ‖u2 - u0‖ ^ 2 -
          (inner ℝ (u1 - u0) (u2 - u0)) ^ 2 ≤ 0 := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2n h1n
      rw [mul_zero] at h3
      exact le_antisymm h3 (by rw [← hnorm0]; exact hge)
    have hwz : (inner ℝ (u1 - u0) (u2 - u0)) • (u1 - u0) -
        ‖u1 - u0‖ ^ 2 • (u2 - u0) = 0 := by
      rw [← norm_eq_zero]
      exact sq_eq_zero_iff.mp hsq0
    have hcancel : ‖u1 - u0‖ ^ 2 • (u2 - u0) =
        ‖u1 - u0‖ ^ 2 •
          ((inner ℝ (u1 - u0) (u2 - u0) / ‖u1 - u0‖ ^ 2) • (u1 - u0)) := by
      rw [smul_smul]
      have hscale : (‖u1 - u0‖ ^ 2 : ℝ) *
          (inner ℝ (u1 - u0) (u2 - u0) / ‖u1 - u0‖ ^ 2)
          = inner ℝ (u1 - u0) (u2 - u0) := by field_simp
      rw [hscale, sub_eq_zero.mp hwz]
    have hv2eq : (u2 - u0 : V3) =
        (inner ℝ (u1 - u0) (u2 - u0) / ‖u1 - u0‖ ^ 2) • (u1 - u0) :=
      smul_right_injective _ hx1n hcancel
    exact hcol0 ((collinear3_iff_smul (v := (0 : V3)) (w := u1 - u0)
      (w1 := u2 - u0) hv1n).mpr ⟨_, by simpa using hv2eq⟩)
  linarith [hcs]

theorem DIH_X_LT_PI {x1 x2 x3 x4 x5 x6 : ℝ} (h1 : 0 < x1)
    (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 < Real.pi := by
  unfold dihXf
  have hx : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) hd)
  have harg : atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))
      (-(deltaX4 x1 x2 x3 x4 x5 x6)) < Real.pi / 2 := by
    unfold atn2
    split_ifs with hb hb2 hb3
    · have hfrac : -(deltaX4 x1 x2 x3 x4 x5 x6) /
          Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) < 1 := by
        rw [div_lt_one hx]
        have habs := abs_lt.mp hb
        linarith
      exact Real.arctan_lt_pi_div_two _
    · have hpos : 0 < Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
            -(deltaX4 x1 x2 x3 x4 x5 x6) := div_pos hx hb2
      have hap := Real.arctan_pos.mpr hpos
      linarith
    · exact by
        have hge := Real.neg_pi_div_two_lt_arctan
          (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) /
            -(deltaX4 x1 x2 x3 x4 x5 x6))
        have hpi : 0 < Real.pi := Real.pi_pos
        linarith
    · exact absurd hx (by
        have hy : -(deltaX4 x1 x2 x3 x4 x5 x6) = 0 := by linarith
        rw [hy] at hb
        simp at hb
        have hle : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6) = 0 :=
          Real.sqrt_eq_zero_of_nonpos hb
        linarith)
  linarith

theorem DIH_Y_LT_PI {y1 y2 y3 y4 y5 y6 : ℝ} (h1 : 0 < y1)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 < Real.pi := by
  refine DIH_X_LT_PI (by positivity) hd

/-- Nonnegativity `0 ≤ criticalWeight V X`. -/
theorem CRITICAL_WEIGHT_POS_LE (V X : Set V3) : 0 ≤ criticalWeight V X :=
  div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem GAMMAX_NO_BETA (V : Set V3) (ul : List V3) (X : Set V3) (e : Set V3) (k : ℕ)
    (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul) (hX : X = mcell k V ul)
    (hn : ¬ nullSet X) (hk : k < 4) (he : e ∈ criticalEdgeX V X)
    (hg : gammaX V X lmfun ≥ 0) :
    gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X ≥ 0 := by
  have hbb : betaBumpV1 V e X = 0 := by
    have hco : betaBumpV1 V e X = betaBump V e X := rfl
    have hnm : ¬ nullSet (mcell k V ul) := by rw [← hX]; exact hn
    rw [hco, hX]
    exact BumpP4.MCELL_BUMP_0 V ul e k hk hp hs hb hnm
  rw [hbb]
  exact add_nonneg (mul_nonneg hg (CRITICAL_WEIGHT_POS_LE V X)) (by simp)

private theorem p25w_dist_lt_sqrt8 {V : Set V3} {u0 u1 v : V3} (hp : Packing V)
    (hbar : barV V 2 [u0, u1, v]) (hlt : hl [u0, u1, v] < Real.sqrt 2) :
    dist u0 u1 < Real.sqrt 8 := by
  have hlen : 2 ≤ [u0, u1, v].length := by simp
  have hdec := HL_DECREASE V [u0, u1, v] 2 1 hp hbar (by omega)
  have htrL : truncateSimplex 1 [u0, u1, v] = [u0, u1] := by
    rw [truncateSimplex1_pair [u0, u1, v] hlen]
    rfl
  rw [htrL, HL_2] at hdec
  have h82 : (Real.sqrt 8 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 from by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  linarith

private theorem p25w_azim_ne_of_leaves {V : Set V3} {u0 u1 v1 v2 : V3}
    (hp : Packing V) (hs : saturated V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2]) (hv : v1 ≠ v2) :
    azim u0 u1 v1 v2 ≠ 0 := by
  intro h0
  have hnc1 := GBEWYFX (V := V) (ul := [u0, u1, v1]) hp hs hl1
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hnc1
  have hnc2 := GBEWYFX (V := V) (ul := [u0, u1, v2]) hp hs hl2
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hnc2
  have hmem : v2 ∈ affGt ({u0, u1} : Set V3) ({v1} : Set V3) :=
    (azim_eq_zero_iff_alt hnc1 hnc2).mp h0
  have hv0v1 : (u0 : V3) ≠ u1 := fun he => hnc1 (collinear3_of_eq he.symm)
  have hv10 : (v1 : V3) ≠ u0 := fun he => hnc1 (collinear3_pair_left he)
  have hv11 : (v1 : V3) ≠ u1 := fun he => hnc1 (collinear3_pair_right he)
  have hv20 : (v2 : V3) ≠ u0 := fun he => hnc2 (collinear3_pair_left he)
  have hv21 : (v2 : V3) ≠ u1 := fun he => hnc2 (collinear3_pair_right he)

  have hiffz : ∀ q : V3, q ∈ affGt ({u0, u1} : Set V3) ({v1} : Set V3) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ h : ℝ, q - u0 = c • (v1 - u0) + h • (u1 - u0) :=
    fun q => affGt_pair_iff hv0v1 hv10 hv11
  have hiffa : ∀ q : V3, q ∈ affGt ({u0, u1} : Set V3) ({v2} : Set V3) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ h : ℝ, q - u0 = c • (v2 - u0) + h • (u1 - u0) :=
    fun q => affGt_pair_iff hv0v1 hv20 hv21
  obtain ⟨c, hc, h, hray⟩ := (hiffz v2).mp hmem
  have hray' : c • (v1 - u0) = (v2 - u0) - h • (u1 - u0) := by
    rw [hray]; module
  have key : (v1 - u0 : V3) = (1 / c) • ((v2 - u0) - h • (u1 - u0)) := by
    have h1 : (v1 - u0 : V3) = (1 / c) • (c • (v1 - u0)) := by
      rw [smul_smul, show ((1 : ℝ) / c) * c = 1 from by field_simp, one_smul]
    rw [h1, hray']
  have hcone : affGt ({u0, u1} : Set V3) ({v1} : Set V3)
      = affGt ({u0, u1} : Set V3) ({v2} : Set V3) := by
    ext q
    constructor
    · intro hq
      obtain ⟨c2, hc2, h2, hq2⟩ := (hiffz q).mp hq
      refine (hiffa q).mpr ⟨c2 / c, by positivity, h2 - c2 * h / c, ?_⟩
      rw [hq2, key]
      module
    · intro hq
      obtain ⟨c3, hc3, h3, hq3⟩ := (hiffa q).mp hq
      refine (hiffz q).mpr ⟨c3 * c, by positivity, c3 * h + h3, ?_⟩
      rw [hq3, hray]
      module
  exact hv (FCHKUGT hs hp (show ccA0 [u0, u1, v1] = ccA0 [u0, u1, v2] from
    hcone) hl1 hl2)

/-- HOL `REUHADY`: sum of `dihX` over Marchal cells around edge `{u0, u1}` inside `wedgeGe u0 u1 v1 v2` equals `azim u0 u1 v1 v2`. -/
theorem REUHADY (V : Set V3) (u0 u1 v1 v2 : V3) (hs : saturated V) (hp : Packing V)
    (hl1 : leaf V [u0, u1, v1]) (hl2 : leaf V [u0, u1, v2]) (hv : v1 ≠ v2) :
    setSum {X | X ∈ mcellSet V ∧ {u0, u1} ∈ edgeX V X ∧ X ⊆ wedgeGe u0 u1 v1 v2}
        (fun t => dihX V t (u0, u1)) =
      azim u0 u1 v1 v2 := by

  have hbar1 : barV V 2 [u0, u1, v1] := hl1.1
  have hlt1 : hl [u0, u1, v1] < Real.sqrt 2 := hl1.2
  have hbar2 : barV V 2 [u0, u1, v2] := hl2.1
  have hlt2 : hl [u0, u1, v2] < Real.sqrt 2 := hl2.2

  have hd8 : dist u0 u1 < Real.sqrt 8 := p25w_dist_lt_sqrt8 hp hbar1 hlt1

  have hnz : azim u0 u1 v1 v2 ≠ 0 := p25w_azim_ne_of_leaves hp hs hl1 hl2 hv

  have htrL1 : truncateSimplex 1 [u0, u1, v1] = [u0, u1] := by
    rw [truncateSimplex1_pair [u0, u1, v1] (by simp)]
    rfl
  have htr1 : setOfList (truncateSimplex 1 [u0, u1, v1]) = ({u0, u1} : Set V3) := by
    rw [htrL1]
    ext q
    simp [setOfList]
  have htrL2 : truncateSimplex 1 [u0, u1, v2] = [u0, u1] := by
    rw [truncateSimplex1_pair [u0, u1, v2] (by simp)]
    rfl
  have htr2 : setOfList (truncateSimplex 1 [u0, u1, v2]) = ({u0, u1} : Set V3) := by
    rw [htrL2]
    ext q
    simp [setOfList]
  refine REUHADY_p24 V u0 u1 [u0, u1, v1] [u0, u1, v2] v1 v2 {u0, u1} v1 v2 hs hp
    hd8 rfl hnz ⟨hlt1, hlt2⟩ ⟨hbar1, hbar2⟩ ⟨htr1, htr2, rfl, rfl,
    fun X hX => EWYBJUA hs hp hl1 hl2 hX.1 hX.2 hnz⟩

theorem s_leaf_leaf (V : Set V3) (ul : List V3) (x : V3) (hx : x ∈ s_leaf V ul) :
    leaf V [elV ul 0, elV ul 1, x] := hx.1

private theorem p25_collinear3_eq_dist {a b x p : V3} (hcol : Collinear3 a b x)
    (hab : a ≠ b) (h1 : dist p a = dist p b) (h2 : dist p a = dist p x) :
    x = a ∨ x = b := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := a) (w := b) (w1 := x) (Ne.symm hab)).mp hcol
  have hd : (b - a : V3) ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hab h.symm
  have heq1 : ‖p - b‖ ^ 2 = ‖p - a‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h1]
  have e1 : 2 * (inner ℝ (p - a) (b - a)) = ‖(b - a : V3)‖ ^ 2 := by
    have hsq : ‖p - b‖ ^ 2 =
        ‖p - a‖ ^ 2 - 2 * inner ℝ (p - a) (b - a) + ‖(b - a : V3)‖ ^ 2 := by
      rw [show (p - b : V3) = (p - a) - (b - a) from by abel, norm_sub_sq_real]
    linarith
  have heq2 : ‖p - x‖ ^ 2 = ‖p - a‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h2]
  have e2 : 2 * (c * inner ℝ (p - a) (b - a)) = c ^ 2 * ‖(b - a : V3)‖ ^ 2 := by
    have hx' : x = c • (b - a) + a := sub_eq_iff_eq_add.mp hc
    have hpx : (p - x : V3) = (p - a) - c • (b - a) := by
      rw [hx']; abel
    have hsq : ‖p - x‖ ^ 2 =
        ‖p - a‖ ^ 2 - 2 * inner ℝ (p - a) (c • (b - a : V3)) +
          ‖c • (b - a : V3)‖ ^ 2 := by
      rw [hpx, norm_sub_sq_real]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at hsq
    linarith
  by_cases hc0 : c = 0
  · left
    rw [hc0] at hc
    have hza : x - a = 0 := by simpa using hc
    exact sub_eq_zero.mp hza
  · right
    have hY : ‖(b - a : V3)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    have hz : c * (1 - c) * ‖(b - a : V3)‖ ^ 2 = 0 := by
      linear_combination (norm := ring_nf) (e2 - c * e1)
    rcases mul_eq_zero.mp hz with hz1 | hz1
    · rcases mul_eq_zero.mp hz1 with hz2 | hz2
      · exact absurd hz2 hc0
      · have hc1 : c = 1 := by linarith
        have hcs : x - a = b - a := by rw [hc1] at hc; simpa using hc
        calc x = x - a + a := by abel
          _ = b - a + a := by rw [hcs]
          _ = b := by abel
    · exact absurd hz1 hY

theorem s_leaf_collinear (V : Set V3) (ul : List V3) (x : V3) (hp : Packing V)
    (hs : saturated V) (hx : x ∈ s_leaf V ul) : ¬ Collinear3 (elV ul 0) (elV ul 1) x := by
  have hleaf : leaf V [elV ul 0, elV ul 1, x] := hx.1
  have hfull := hleaf.1.2 [elV ul 0, elV ul 1, x] ⟨⟨[], rfl⟩, by simp⟩
  have hpair := hleaf.1.2 [elV ul 0, elV ul 1] ⟨⟨[x], rfl⟩, by simp⟩
  have hsingle := hleaf.1.2 [elV ul 0] ⟨⟨[elV ul 1, x], rfl⟩, by simp⟩
  have hdim1 : affDim (voronoiList V [elV ul 0, elV ul 1, x]) = 1 := by
    have h := hfull.2.2
    rw [show ((([elV ul 0, elV ul 1, x] : List V3).length : ℤ)) = 3 from by simp] at h
    omega
  have hdim2 : affDim (voronoiList V [elV ul 0, elV ul 1]) = 2 := by
    have h := hpair.2.2
    rw [show ((([elV ul 0, elV ul 1] : List V3).length : ℤ)) = 2 from by simp] at h
    omega
  have hdim3 : affDim (voronoiList V [elV ul 0]) = 3 := by
    have h := hsingle.2.2
    rw [show ((([elV ul 0] : List V3).length : ℤ)) = 1 from by simp] at h
    omega
  intro hcol
  have vlist_eq : ∀ l1 l2 : List V3, setOfList l1 = setOfList l2 →
      voronoiList V l1 = voronoiList V l2 := by
    intro l1 l2 h
    show voronoiSet V (setOfList l1) = voronoiSet V (setOfList l2)
    rw [h]
  by_cases hab : elV ul 0 = elV ul 1
  · rw [hab] at hdim2 hdim3
    have hset := vlist_eq [elV ul 1, elV ul 1] [elV ul 1] (by
      ext q; simp [setOfList])
    rw [hset] at hdim2
    omega
  by_cases hax : elV ul 0 = x
  · rw [← hax] at hdim1
    have hset := vlist_eq [elV ul 0, elV ul 1, elV ul 0] [elV ul 0, elV ul 1] (by
      ext q
      simp only [setOfList, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil]
      tauto)
    rw [hset] at hdim1
    omega
  by_cases hbx : elV ul 1 = x
  · rw [← hbx] at hdim1
    have hset := vlist_eq [elV ul 0, elV ul 1, elV ul 1] [elV ul 0, elV ul 1] (by
      ext q; simp [setOfList])
    rw [hset] at hdim1
    omega
  ·
    obtain ⟨p, hpmem⟩ : (voronoiList V [elV ul 0, elV ul 1, x] : Set V3).Nonempty := by
      by_contra hcon
      push_neg at hcon
      rw [hcon] at hdim1
      rw [affDim_empty] at hdim1
      omega
    simp only [voronoiList, voronoiSet, Set.mem_sInter] at hpmem
    have hmem : ∀ w ∈ (setOfList [elV ul 0, elV ul 1, x] : Set V3),
        ∀ z ∈ (setOfList [elV ul 0, elV ul 1, x] : Set V3), dist p w ≤ dist p z := by
      intro w hw z hz
      have hw' : p ∈ voronoiClosed V w :=
        hpmem (voronoiClosed V w) ⟨w, hw, rfl⟩
      exact hw' z (hfull.2.1 hz)
    have hab' : dist p (elV ul 0) = dist p (elV ul 1) :=
      le_antisymm (hmem _ (by simp [setOfList]) _ (by simp [setOfList]))
        (hmem _ (by simp [setOfList]) _ (by simp [setOfList]))
    have hax' : dist p (elV ul 0) = dist p x :=
      le_antisymm (hmem _ (by simp [setOfList]) _ (by simp [setOfList]))
        (hmem _ (by simp [setOfList]) _ (by simp [setOfList]))
    rcases p25_collinear3_eq_dist hcol hab hab' hax' with he | he
    · exact hax he.symm
    · exact hbx he.symm

private theorem p25_affGt_eq_of_mem {v0 v1 z a : V3}
    (hv0v1 : v0 ≠ v1) (hz0 : z ≠ v0) (hz1 : z ≠ v1) (ha0 : a ≠ v0) (ha1 : a ≠ v1)
    (ha : a ∈ affGt {v0, v1} {z}) :
    affGt {v0, v1} {z} = affGt {v0, v1} {a} := by
  obtain ⟨c, hc, h, hray⟩ := (affGt_pair_iff hv0v1 hz0 hz1).mp ha
  have hiffz : ∀ q : V3, q ∈ affGt {v0, v1} {z} ↔
      ∃ c : ℝ, 0 < c ∧ ∃ h : ℝ, q - v0 = c • (z - v0) + h • (v1 - v0) :=
    fun q => affGt_pair_iff hv0v1 hz0 hz1
  have hiffa : ∀ q : V3, q ∈ affGt {v0, v1} {a} ↔
      ∃ c : ℝ, 0 < c ∧ ∃ h : ℝ, q - v0 = c • (a - v0) + h • (v1 - v0) :=
    fun q => affGt_pair_iff hv0v1 ha0 ha1

  have hray' : c • (z - v0) = (a - v0) - h • (v1 - v0) := by
    rw [hray]; module
  have key : (z - v0 : V3) = (1 / c) • ((a - v0) - h • (v1 - v0)) := by
    have h1 : (z - v0 : V3) = (1 / c) • (c • (z - v0)) := by
      rw [smul_smul, show ((1 : ℝ) / c) * c = 1 from by field_simp, one_smul]
    rw [h1, hray']
  ext q
  constructor
  · intro hq
    obtain ⟨c2, hc2, h2, hq2⟩ := (hiffz q).mp hq
    refine (hiffa q).mpr ⟨c2 / c, by positivity, h2 - c2 * h / c, ?_⟩
    rw [hq2, key]
    module
  · intro hq
    obtain ⟨c3, hc3, h3, hq3⟩ := (hiffa q).mp hq
    refine (hiffz q).mpr ⟨c3 * c, by positivity, c3 * h + h3, ?_⟩
    rw [hq3, hray]
    module

theorem p25_leaf_azim_inj (V : Set V3) (ul : List V3) (w0 x y : V3)
    (hp : Packing V) (hs : saturated V) (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hx : x ∈ s_leaf V ul) (hy : y ∈ s_leaf V ul)
    (haz : azim (elV ul 0) (elV ul 1) w0 x = azim (elV ul 0) (elV ul 1) w0 y) :
    x = y := by
  have hcolx : ¬ Collinear3 (elV ul 0) (elV ul 1) x := s_leaf_collinear V ul x hp hs hx
  have hcoly : ¬ Collinear3 (elV ul 0) (elV ul 1) y := s_leaf_collinear V ul y hp hs hy
  have hxy : x ∈ affGt {elV ul 0, elV ul 1} {y} :=
    (azim_eq_azim_iff_alt hnc hcolx hcoly).mp haz
  have hv0v1 : (elV ul 0 : V3) ≠ elV ul 1 := fun he =>
    hcoly (collinear3_of_eq he.symm)
  have hy0 : (y : V3) ≠ elV ul 0 := fun he => hcoly (collinear3_pair_left he)
  have hy1 : (y : V3) ≠ elV ul 1 := fun he => hcoly (collinear3_pair_right he)
  have hx0 : (x : V3) ≠ elV ul 0 := fun he => hcolx (collinear3_pair_left he)
  have hx1 : (x : V3) ≠ elV ul 1 := fun he => hcolx (collinear3_pair_right he)
  have hcone : affGt {elV ul 0, elV ul 1} {y} = affGt {elV ul 0, elV ul 1} {x} :=
    p25_affGt_eq_of_mem hv0v1 hy0 hy1 hx0 hx1 hxy
  exact FCHKUGT hs hp (show ccA0 [elV ul 0, elV ul 1, x] = ccA0 [elV ul 0, elV ul 1, y] from
    hcone.symm) hx.1 hy.1


end Kepler.Text
