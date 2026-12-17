/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Master Lemma: every connected component of `yfan 0 V E` for a fully surrounded
fan is convex (`isConvex_component_yfan`).
-/
module

public import Kepler.Text.Fan.GaussBonnet.VectorBridge
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical
open scoped Topology BigOperators

/-! ## Section 3: The Master Lemma (`Convex ℝ U` for every connected component of `yfan`) -/

/-- Any two points in an open preconnected set in `V3` can be joined by a polygonal chain in `U`. -/
theorem polygonal_connected_of_isOpen {U : Set V3} (hopen : IsOpen U) (hconn : IsPreconnected U)
    {a b : V3} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ (m : ℕ) (p : ℕ → V3), p 0 = a ∧ p m = b ∧
      ∀ i < m, segment ℝ (p i) (p (i + 1)) ⊆ U := by
  set R : Set V3 := {x ∈ U | ∃ (m : ℕ) (p : ℕ → V3), p 0 = a ∧ p m = x ∧
    ∀ i < m, segment ℝ (p i) (p (i + 1)) ⊆ U}
  have haR : a ∈ R := ⟨ha, 0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hR_open : IsOpen R := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, m, p, hp0, hpm, hseg⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxU
    refine ⟨ε, hε, fun y hy => ⟨hball hy, m + 1, fun k => if k ≤ m then p k else y, ?_, ?_, ?_⟩⟩
    · simp [hp0]
    · simp [show ¬ (m + 1 ≤ m) by omega]
    · intro i hi
      by_cases him : i < m
      · have h1 : i ≤ m := him.le
        have h2 : i + 1 ≤ m := him
        simp only [if_pos h1, if_pos h2]
        exact hseg i him
      · have him_eq : i = m := by omega
        rw [him_eq]; simp only [le_rfl, ↓reduceIte, show ¬ (m + 1 ≤ m) by omega, hpm]
        exact ((convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy).trans hball
  have hNR_open : IsOpen (U \ R) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxU, hxNR⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hxU
    refine ⟨ε, hε, fun y hy => ⟨hball hy, fun hyR => hxNR ?_⟩⟩
    obtain ⟨_, m, p, hp0, hpm, hseg⟩ := hyR
    refine ⟨hxU, m + 1, fun k => if k ≤ m then p k else x, by simp [hp0],
      by simp [show ¬ (m + 1 ≤ m) by omega], fun i hi => ?_⟩
    by_cases him : i < m
    · simp only [if_pos him.le, if_pos (show i + 1 ≤ m by omega)]
      exact hseg i him
    · have him_eq : i = m := by omega
      rw [him_eq]; simp only [le_rfl, ↓reduceIte, show ¬ (m + 1 ≤ m) by omega, hpm]
      exact ((convex_ball x ε).segment_subset hy (Metric.mem_ball_self hε)).trans hball
  by_contra hnot
  have hbNR : b ∈ U \ R := ⟨hb, fun hbR => hnot hbR.2⟩
  have hsub : U ⊆ R ∪ (U \ R) := fun x hx => by by_cases h : x ∈ R <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
  obtain ⟨z, _, hzR, _, hzNR⟩ := hconn R (U \ R) hR_open hNR_open hsub ⟨a, ha, haR⟩ ⟨b, hb, hbNR⟩
  exact hzNR hzR

/-- Compact tube lemma on `[0, 1]`: if `F s t ∈ U` (open) for all `t ∈ [0, 1]`,
then `F r t ∈ U` for all `r` in a neighborhood of `s` and all `t ∈ [0, 1]`. -/
theorem tube_Icc_of_isOpen {U : Set V3} (hopen : IsOpen U) {F : ℝ → ℝ → V3}
    (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) {s : ℝ}
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) 1, F s t ∈ U) :
    ∃ δ > 0, ∀ r : ℝ, |r - s| < δ → ∀ t ∈ Set.Icc (0 : ℝ) 1, F r t ∈ U := by
  have hpre : IsOpen {p : ℝ × ℝ | F p.1 p.2 ∈ U} := hopen.preimage hcont
  have hcover : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0,
      ∀ r u : ℝ, |r - s| < δ → |u - t| < δ → F r u ∈ U := by
    intro t ht
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre (s, t) (hs t ht)
    refine ⟨δ, hδ, fun r u hr hu => ?_⟩
    have hmem : (r, u) ∈ {p : ℝ × ℝ | F p.1 p.2 ∈ U} := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hr, by simpa [Real.dist_eq] using hu⟩)
    exact hmem
  choose δ hδ_pos hδ_mem using fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) => hcover t ht
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball t.1 (δ t.1 t.2) := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t ht)⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (δ t.1 t.2))
    (fun _ => Metric.isOpen_ball) hsub
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := hS (Set.left_mem_Icc.mpr zero_le_one)
    simp [h] at h0
  obtain ⟨t0, ht0S, hmin⟩ := Finset.exists_min_image S (fun t : Set.Icc (0 : ℝ) 1 => δ t.1 t.2) hSne
  refine ⟨δ t0.1 t0.2, hδ_pos t0.1 t0.2, fun r hr u hu => ?_⟩
  have hu_mem := hS hu
  simp only [Set.mem_iUnion] at hu_mem
  obtain ⟨t, htS, hub⟩ := hu_mem
  have hle : δ t0.1 t0.2 ≤ δ t.1 t.2 := hmin t htS
  rw [Metric.mem_ball, Real.dist_eq] at hub
  exact hδ_mem t.1 t.2 r u (lt_of_lt_of_le hr hle) hub

/-- Case A of the Master Lemma (Triangle Sweep): if `[a, c] ⊆ U`, `[c, b] ⊆ U`,
and `(a × b) · c ≠ 0`, then `[a, b] ⊆ U`. -/
theorem segment_subset_of_noncoplanar_wedge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c b : V3} (ha : a ∈ U) (hac : segment ℝ a c ⊆ U) (hcb : segment ℝ c b ⊆ U)
    (hnc : dotV (crossV a b) c ≠ 0) :
    segment ℝ a b ⊆ U := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact connectedComponentIn_subset (yfan 0 V E) b0
  set x : ℝ → V3 := fun r => (1 - r) • c + r • b
  have hx_mem : ∀ r ∈ Set.Icc (0 : ℝ) 1, x r ∈ U := fun r hr =>
    hcb ⟨1 - r, r, by linarith [hr.2], hr.1, by ring, rfl⟩
  have hseg_eq : ∀ r : ℝ, segment ℝ a (x r) = (fun t : ℝ => (1 - t) • a + t • x r) '' Set.Icc 0 1 := by
    intro r
    ext y
    constructor
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      exact ⟨t, ⟨ht, by linarith⟩, by rw [show s = 1 - t by linarith]⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
  set T : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | ∀ r ∈ Set.Icc (0 : ℝ) s, segment ℝ a (x r) ⊆ U}
  have h0T : (0 : ℝ) ∈ T := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun r hr => ?_⟩
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    rw [hr0]; simpa [x] using hac
  have hT_ne : T.Nonempty := ⟨0, h0T⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ hs => hs.1.2⟩
  set sstar := sSup T
  have hs_le : sstar ≤ 1 := csSup_le hT_ne fun _ hs => hs.1.2
  have hs_ge : 0 ≤ sstar := le_csSup hT_bdd h0T
  have hF_cont : Continuous (fun p : ℝ × ℝ => (1 - p.2) • a + p.2 • x p.1) := by
    have hx_cont : Continuous (fun p : ℝ × ℝ => x p.1) :=
      ((continuous_const.sub continuous_fst).smul continuous_const).add
        (continuous_fst.smul continuous_const)
    exact ((continuous_const.sub continuous_snd).smul continuous_const).add
      (continuous_snd.smul hx_cont)
  -- `0 < sstar` via tube lemma at `0`.
  have hs_pos : 0 < sstar := by
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open
      (F := fun r t => (1 - t) • a + t • x r) hF_cont (s := 0) (fun t ht => by
      have hmem : (1 - t) • a + t • x 0 ∈ segment ℝ a (x 0) := by
        rw [hseg_eq 0]; exact ⟨t, ht, rfl⟩
      exact hac (by simpa [x] using hmem))
    set s1 := min (δ / 2) 1
    have hs1_pos : 0 < s1 := lt_min (half_pos hδ) zero_lt_one
    have hs1_T : s1 ∈ T := by
      refine ⟨⟨hs1_pos.le, min_le_right _ _⟩, fun r hr => ?_⟩
      rw [hseg_eq r]
      rintro _ ⟨t, ht, rfl⟩
      have hdist : |r - 0| < δ := by
        rw [sub_zero, abs_of_nonneg hr.1]
        exact lt_of_le_of_lt hr.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      exact htube r hdist t ht
    exact lt_of_lt_of_le hs1_pos (le_csSup hT_bdd hs1_T)
  -- Helper: every `r ∈ [0, sstar)` satisfies `segment ℝ a (x r) ⊆ U`.
  have hseg_lt : ∀ r ∈ Set.Ico (0 : ℝ) sstar, segment ℝ a (x r) ⊆ U := by
    intro r hr
    obtain ⟨s', hs'T, hrs'⟩ := exists_lt_of_lt_csSup hT_ne hr.2
    exact hs'T.2 r ⟨hr.1, hrs'.le⟩
  -- Prove `segment ℝ a (x sstar) ⊆ U` via `no_xfan_on_arc_with_empty_side`.
  have hseg_star : segment ℝ a (x sstar) ⊆ U := by
    set σ : ℝ := if 0 < dotV (crossV a b) c then 1 else -1
    have hσ_ne : σ ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
    set n : V3 := σ • crossV a (x sstar)
    have hdot_axc : dotV (crossV a (x sstar)) c = sstar * dotV (crossV a b) c := by
      simp only [x, crossV_add_right, crossV_smul_right, dotV_add_left, dotV_smul_left,
        crossV_dot_self_right, mul_zero, zero_add]
    have hD_pos : 0 < dotV n c := by
      simp only [n, dotV_smul_left, hdot_axc]
      by_cases hpos : 0 < dotV (crossV a b) c
      · simp only [σ, if_pos hpos, one_mul]; exact mul_pos hs_pos hpos
      · simp only [σ, if_neg hpos]
        have hneg : dotV (crossV a b) c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hnc
        nlinarith [mul_neg_of_pos_of_neg hs_pos hneg]
    have hn_ne : n ≠ 0 := fun h => hD_pos.ne' (by rw [h, dotV_zero_left])
    set γ : ℝ → V3 := fun t => (1 - t) • a + t • x sstar
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
    have hγ_plane : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV n (γ t) = 0 := by
      intro t _
      simp only [n, γ, dotV_smul_left, dotV_add_right, dotV_smul_right,
        crossV_dot_self_left, crossV_dot_self_right]; ring
    have hγ_ne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := by
      intro t ht h0
      have hcross_ne : crossV a (x sstar) ≠ 0 := fun h => hn_ne (by simp [n, h])
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [γ, sub_zero, one_smul, zero_smul, add_zero] at h0
        exact hcross_ne (by rw [h0]; ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2])
      · have hca := congrArg (crossV a) h0
        simp only [γ, crossV_add_right, crossV_smul_right, crossV_self, smul_zero, zero_add] at hca
        have hzero : crossV a 0 = 0 := by
          ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
        rw [hzero] at hca
        exact hcross_ne ((smul_eq_zero.mp hca).resolve_left ht_pos.ne')
    have hγ_empty : ∀ t0 ∈ Set.Ioo (0 : ℝ) 1,
        ∃ W : Set V3, IsOpen W ∧ γ t0 ∈ W ∧ ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E := by
      intro t0 ht0
      set μ1 : V3 → ℝ := fun y => σ * dotV (crossV (x sstar) c) y
      set μ2 : V3 → ℝ := fun y => σ * dotV (crossV c a) y
      set μ3 : V3 → ℝ := fun y => dotV n y
      set D : ℝ := dotV n c
      have hdecomp : ∀ y : V3, D • y = μ1 y • a + μ2 y • x sstar + μ3 y • c := by
        intro y
        have hcr := cramer_3d a (x sstar) c y
        have hmul := congrArg (σ • ·) hcr
        simp only [smul_add, smul_smul] at hmul
        simpa only [D, n, μ1, μ2, μ3, dotV_smul_left] using hmul
      have hμ1_val : μ1 (γ t0) = (1 - t0) * D := by
        simp only [μ1, γ, dotV_add_right, dotV_smul_right, crossV_dot_self_left, mul_zero,
          add_zero, D, n, dotV_smul_left, crossV_dot_cycle (x sstar) c a,
          crossV_dot_cycle c a (x sstar)]
        ring
      have hμ2_val : μ2 (γ t0) = t0 * D := by
        simp only [μ2, γ, dotV_add_right, dotV_smul_right, crossV_dot_self_right, mul_zero,
          zero_add, D, n, dotV_smul_left, crossV_dot_cycle c a (x sstar)]
        ring
      have hW_open : IsOpen {y : V3 | 0 < μ1 y ∧ 0 < μ2 y} :=
        (isOpen_lt continuous_const (continuous_const.mul (dotV_continuous_right _))).inter
          (isOpen_lt continuous_const (continuous_const.mul (dotV_continuous_right _)))
      refine ⟨{y : V3 | 0 < μ1 y ∧ 0 < μ2 y}, hW_open,
        ⟨by rw [hμ1_val]; exact mul_pos (sub_pos.mpr ht0.2) hD_pos,
         by rw [hμ2_val]; exact mul_pos ht0.1 hD_pos⟩,
        fun y ⟨h1, h2⟩ h3 => ?_⟩
      set S23 := μ2 y + μ3 y
      set S123 := μ1 y + S23
      have hS23 : 0 < S23 := add_pos h2 h3
      have hS123 : 0 < S123 := add_pos h1 hS23
      set r : ℝ := sstar * (μ2 y / S23)
      have hr_pos : 0 < r := mul_pos hs_pos (div_pos h2 hS23)
      have hr_lt : r < sstar := by
        have hfrac : μ2 y / S23 < 1 := (div_lt_one hS23).mpr (by linarith)
        nlinarith
      set t : ℝ := S23 / S123
      have ht_pos : 0 < t := div_pos hS23 hS123
      have ht_lt : t < 1 := (div_lt_one hS123).mpr (by linarith)
      set lam : ℝ := S123 / D
      have hlam : 0 < lam := div_pos hS123 hD_pos
      have hxr : S23 • x r = μ2 y • x sstar + μ3 y • c := by
        have hcoeff : r / sstar = μ2 y / S23 := by simp only [r]; field_simp
        have h1mr : 1 - r = (1 - sstar) * (μ2 y / S23) + μ3 y / S23 := by
          simp only [r]; field_simp; ring
        have hxr_eq : x r = (μ2 y / S23) • x sstar + (μ3 y / S23) • c := by
          simp only [x]
          rw [smul_add, smul_smul, smul_smul, add_assoc, add_comm ((μ2 y / S23 * sstar) • b),
            ← add_assoc, ← add_smul]
          congr 1
          · congr 1; simp only [r]; field_simp; ring
          · congr 1; simp only [r]; field_simp
        rw [hxr_eq, smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hS23.ne', mul_div_cancel₀ _ hS23.ne']
      have hy_eq : y = lam • ((1 - t) • a + t • x r) := by
        have hDy : D • y = S123 • ((1 - t) • a + t • x r) := by
          rw [smul_add, smul_smul, smul_smul]
          have h1mt : S123 * (1 - t) = μ1 y := by simp only [t, S123]; field_simp; ring
          have ht_mul : S123 * t = S23 := by simp only [t]; field_simp
          rw [h1mt, ht_mul, hxr, ← add_assoc]
          exact hdecomp y
        have hinv := congrArg (D⁻¹ • ·) hDy
        simp only [smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul] at hinv
        simpa only [lam, div_eq_inv_mul, mul_comm D⁻¹ S123] using hinv
      have hpt_U : (1 - t) • a + t • x r ∈ U :=
        hseg_lt r ⟨hr_pos.le, hr_lt⟩ ((hseg_eq r).symm ▸ ⟨t, ⟨ht_pos.le, ht_lt.le⟩, rfl⟩)
      exact hU_sub (hy_eq ▸ smul_mem_component_yfan hfan hU hpt_U hlam)
    have hγ_yfan := no_xfan_on_arc_with_empty_side hfan hcard h80 hn_ne hγ_cont hγ_plane
      hγ_ne0 (hU_sub (by simpa [γ] using ha)) (hU_sub (by simpa [γ] using hx_mem sstar ⟨hs_ge, hs_le⟩))
      hγ_empty
    have hseg_yfan : segment ℝ a (x sstar) ⊆ yfan 0 V E := by
      rw [hseg_eq sstar]
      rintro _ ⟨t, ht, rfl⟩
      exact hγ_yfan t ht
    obtain ⟨b0, _, hUb0⟩ := hU
    rw [← hUb0] at ha ⊢
    have hEq : connectedComponentIn (yfan 0 V E) a = connectedComponentIn (yfan 0 V E) b0 :=
      (connectedComponentIn_eq ha).symm
    rw [← hEq]
    exact (convex_segment a (x sstar)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ a (x sstar)) hseg_yfan
  -- Show `sstar = 1`: otherwise tube lemma at `sstar` pushes strictly past `sstar`.
  have hs_eq1 : sstar = 1 := by
    by_contra hne1
    have hs_lt1 : sstar < 1 := lt_of_le_of_ne hs_le hne1
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open
      (F := fun r t => (1 - t) • a + t • x r) hF_cont (s := sstar) (fun t ht => by
      have hmem : (1 - t) • a + t • x sstar ∈ segment ℝ a (x sstar) := by
        rw [hseg_eq sstar]; exact ⟨t, ht, rfl⟩
      exact hseg_star hmem)
    set s2 := min (sstar + δ / 2) 1
    have hs2_gt : sstar < s2 := lt_min (by linarith) hs_lt1
    have hs2_T : s2 ∈ T := by
      refine ⟨⟨hs_ge.trans hs2_gt.le, min_le_right _ _⟩, fun r hr => ?_⟩
      by_cases hr_lt : r < sstar
      · exact hseg_lt r ⟨hr.1, hr_lt⟩
      · rw [hseg_eq r]
        rintro _ ⟨t, ht, rfl⟩
        have hdist : |r - sstar| < δ := by
          rw [abs_of_nonneg (by linarith)]
          have : s2 ≤ sstar + δ / 2 := min_le_left _ _
          linarith [hr.2]
        exact htube r hdist t ht
    have := le_csSup hT_bdd hs2_T
    linarith
  simpa [x, hs_eq1] using hseg_star

/-- Subcase B3 of the Master Lemma (Semicircle Sweep): a connected component `U` of `yfan`
cannot contain a point `a` and its antipode `-a` joined via a non-collinear midpoint `c`. -/
theorem not_neg_mem_of_two_segments {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c : V3} (ha : a ∈ U) (hneg : -a ∈ U)
    (hac : segment ℝ a c ⊆ U) (hcna : segment ℝ c (-a) ⊆ U)
    (hnc : ¬ Collinear3 0 a c) : False := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0]; exact connectedComponentIn_subset (yfan 0 V E) b0
  have ha0 : a ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub ha)
  have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  set e3 : V3 := (‖a‖)⁻¹ • a
  have de3 : dotV e3 e3 = 1 := by
    rw [show e3 = (‖a‖)⁻¹ • a from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
    field_simp
  set αc : ℝ := dotV c e3
  set cperp : V3 := c - αc • e3
  have hcperp0 : cperp ≠ 0 := by
    intro h0
    apply hnc
    rw [collinear3_iff_smul ha0]
    refine ⟨αc * (‖a‖)⁻¹, ?_⟩
    have hc_eq : c = αc • e3 := sub_eq_zero.mp h0
    simp only [sub_zero, hc_eq, e3, smul_smul]
  have hcp_norm : 0 < ‖cperp‖ := norm_pos_iff.mpr hcperp0
  set e1 : V3 := (‖cperp‖)⁻¹ • cperp
  set e2 : V3 := crossV e3 e1
  have de1 : dotV e1 e1 = 1 := by
    rw [show e1 = (‖cperp‖)⁻¹ • cperp from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
    field_simp
  have de13 : dotV e1 e3 = 0 := by
    simp only [e1, cperp, dotV_smul_left, dotV_sub_left, dotV_smul_left, de3, αc]; ring
  have de31 : dotV e3 e1 = 0 := by rw [dotV_comm]; exact de13
  have de2 : dotV e2 e2 = 1 := by
    simp only [e2, crossV_dot_lagrange, de3, de1, de31, de13]; ring
  have de12 : dotV e1 e2 = 0 := by
    simp only [e2, dotV_comm e1 (crossV e3 e1), crossV_dot_self_right]
  have de23 : dotV e2 e3 = 0 := by simp only [e2, crossV_dot_self_left]
  have de21 : dotV e2 e1 = 0 := by rw [dotV_comm]; exact de12
  have de32 : dotV e3 e2 = 0 := by rw [dotV_comm]; exact de23
  have hc_expand : c = αc • e3 + ‖cperp‖ • e1 := by
    simp only [e1, smul_smul, mul_inv_cancel₀ hcp_norm.ne', one_smul, cperp]; abel
  have ha_expand : a = ‖a‖ • e3 := by
    simp only [e3, smul_smul, mul_inv_cancel₀ ha_norm.ne', one_smul]
  -- Parameterized great semicircle `Γ θ t` from `e3` to `-e3`.
  set Γ : ℝ → ℝ → V3 := fun θ t =>
    Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • (Real.cos θ • e1 + Real.sin θ • e2)
  have hΓ_cont : Continuous (fun p : ℝ × ℝ => Γ p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => Real.cos (Real.pi * p.2) • e3) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).smul continuous_const
    have h2 : Continuous (fun p : ℝ × ℝ => Real.cos p.1 • e1 + Real.sin p.1 • e2) :=
      ((Real.continuous_cos.comp continuous_fst).smul continuous_const).add
        ((Real.continuous_sin.comp continuous_fst).smul continuous_const)
    exact h1.add ((Real.continuous_sin.comp (continuous_const.mul continuous_snd)).smul h2)
  -- Initial semicircle `Γ 0 [0, 1] ⊆ U`.
  have hΓ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ 0 t ∈ U := by
    intro t ht
    have hΓ0_eq : Γ 0 t = Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 := by
      simp [Γ]
    rw [hΓ0_eq]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa [e3] using smul_mem_component_yfan hfan hU ha (inv_pos.mpr ha_norm)
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · have hnege3 : (-1 : ℝ) • e3 = (‖a‖)⁻¹ • (-a) := by simp [e3]
      simpa [hnege3] using smul_mem_component_yfan hfan hU hneg (inv_pos.mpr ha_norm)
    have hsin_pos : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos) (by nlinarith [Real.pi_pos])
    set k2 : ℝ := Real.sin (Real.pi * t) / ‖cperp‖
    have hk2 : 0 < k2 := div_pos hsin_pos hcp_norm
    set rem : ℝ := Real.cos (Real.pi * t) - k2 * αc
    by_cases hrem : 0 ≤ rem
    · set k1 : ℝ := rem / ‖a‖
      have hk1 : 0 ≤ k1 := div_nonneg hrem ha_norm.le
      have hsum : 0 < k1 + k2 := by linarith
      have hpt : (k1 / (k1 + k2)) • a + (k2 / (k1 + k2)) • c ∈ U :=
        hac ⟨k1 / (k1 + k2), k2 / (k1 + k2), div_nonneg hk1 hsum.le, div_nonneg hk2.le hsum.le,
          by field_simp, rfl⟩
      have hsc : Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 =
          (k1 + k2) • ((k1 / (k1 + k2)) • a + (k2 / (k1 + k2)) • c) := by
        have h1 : k1 * ‖a‖ + k2 * αc = Real.cos (Real.pi * t) := by simp only [k1, rem]; field_simp; ring
        have h2 : k2 * ‖cperp‖ = Real.sin (Real.pi * t) := by simp only [k2]; field_simp
        symm
        calc (k1 + k2) • ((k1 / (k1 + k2)) • a + (k2 / (k1 + k2)) • c)
            = k1 • a + k2 • c := by
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_div_cancel₀ _ hsum.ne']
          _ = k1 • (‖a‖ • e3) + k2 • (αc • e3 + ‖cperp‖ • e1) := by rw [← ha_expand, ← hc_expand]
          _ = (k1 * ‖a‖ + k2 * αc) • e3 + (k2 * ‖cperp‖) • e1 := by module
          _ = Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 := by rw [h1, h2]
      rw [hsc]
      exact smul_mem_component_yfan hfan hU hpt hsum
    · push Not at hrem
      set k1 : ℝ := (-rem) / ‖a‖
      have hk1 : 0 < k1 := div_pos (by linarith) ha_norm
      have hsum : 0 < k2 + k1 := add_pos hk2 hk1
      have hpt : (k2 / (k2 + k1)) • c + (k1 / (k2 + k1)) • (-a) ∈ U :=
        hcna ⟨k2 / (k2 + k1), k1 / (k2 + k1), div_nonneg hk2.le hsum.le, div_nonneg hk1.le hsum.le,
          by field_simp, rfl⟩
      have hsc : Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 =
          (k2 + k1) • ((k2 / (k2 + k1)) • c + (k1 / (k2 + k1)) • (-a)) := by
        have h1 : k2 * αc - k1 * ‖a‖ = Real.cos (Real.pi * t) := by simp only [k1, rem]; field_simp; ring
        have h2 : k2 * ‖cperp‖ = Real.sin (Real.pi * t) := by simp only [k2]; field_simp
        symm
        calc (k2 + k1) • ((k2 / (k2 + k1)) • c + (k1 / (k2 + k1)) • (-a))
            = k2 • c + k1 • (-a) := by
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_div_cancel₀ _ hsum.ne']
          _ = k2 • (αc • e3 + ‖cperp‖ • e1) + k1 • (-(‖a‖ • e3)) := by rw [← ha_expand, ← hc_expand]
          _ = (k2 * αc - k1 * ‖a‖) • e3 + (k2 * ‖cperp‖) • e1 := by module
          _ = Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • e1 := by rw [h1, h2]
      rw [hsc]
      exact smul_mem_component_yfan hfan hU hpt hsum
  -- Sweep angle `θ` from `0` to `2π`.
  set Θ : Set ℝ := {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
    ∀ φ ∈ Set.Icc (0 : ℝ) θ, ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ φ t ∈ U}
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h0Θ : (0 : ℝ) ∈ Θ := by
    refine ⟨⟨le_rfl, h2pi_pos.le⟩, fun φ hφ t ht => ?_⟩
    rw [le_antisymm hφ.2 hφ.1]; exact hΓ0 t ht
  have hΘ_ne : Θ.Nonempty := ⟨0, h0Θ⟩
  have hΘ_bdd : BddAbove Θ := ⟨2 * Real.pi, fun _ h => h.1.2⟩
  set θstar := sSup Θ
  have hθ_le : θstar ≤ 2 * Real.pi := csSup_le hΘ_ne fun _ h => h.1.2
  have hθ_ge : 0 ≤ θstar := le_csSup hΘ_bdd h0Θ
  have hθ_pos : 0 < θstar := by
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open hΓ_cont (s := 0) hΓ0
    set θ1 := min (δ / 2) (2 * Real.pi)
    have hθ1_pos : 0 < θ1 := lt_min (half_pos hδ) h2pi_pos
    have hθ1_Θ : θ1 ∈ Θ := by
      refine ⟨⟨hθ1_pos.le, min_le_right _ _⟩, fun φ hφ t ht => ?_⟩
      have hdist : |φ - 0| < δ := by
        rw [sub_zero, abs_of_nonneg hφ.1]
        exact lt_of_le_of_lt hφ.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
      exact htube φ hdist t ht
    exact lt_of_lt_of_le hθ1_pos (le_csSup hΘ_bdd hθ1_Θ)
  have hΓ_lt : ∀ φ ∈ Set.Ico (0 : ℝ) θstar, ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ φ t ∈ U := by
    intro φ hφ t ht
    obtain ⟨θ', hθ'Θ, hφθ'⟩ := exists_lt_of_lt_csSup hΘ_ne hφ.2
    exact hθ'Θ.2 φ ⟨hφ.1, hφθ'.le⟩ t ht
  -- Show `Γ θstar [0, 1] ⊆ U` via `no_xfan_on_arc_with_empty_side`!
  have hΓ_star : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ θstar t ∈ U := by
    set uθ : V3 := Real.cos θstar • e1 + Real.sin θstar • e2
    set n : V3 := Real.sin θstar • e1 - Real.cos θstar • e2
    have hduθ : dotV uθ uθ = 1 := by
      simp only [uθ, dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        de1, de2, de12, de21]
      nlinarith [Real.sin_sq_add_cos_sq θstar]
    have hdn : dotV n n = 1 := by
      simp only [n, dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
        de1, de2, de12, de21]
      nlinarith [Real.sin_sq_add_cos_sq θstar]
    have hdn_ne : n ≠ 0 := fun h => by rw [h, dotV_zero_left] at hdn; norm_num at hdn
    have hduθ3 : dotV uθ e3 = 0 := by
      simp only [uθ, dotV_add_left, dotV_smul_left, de13, de23]; ring
    have hdn3 : dotV n e3 = 0 := by
      simp only [n, dotV_sub_left, dotV_smul_left, de13, de23]; ring
    have hdnuθ : dotV n uθ = 0 := by
      simp only [n, uθ, dotV_sub_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        de1, de2, de12, de21]; ring
    have hγ_cont : ContinuousOn (Γ θstar) (Set.Icc 0 1) :=
      (hΓ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hγ_plane : ∀ t ∈ Set.Icc (0 : ℝ) 1, dotV n (Γ θstar t) = 0 := by
      intro t _
      change dotV n (Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • uθ) = 0
      rw [dotV_add_right, dotV_smul_right n (Real.cos (Real.pi * t)) e3,
        dotV_smul_right n (Real.sin (Real.pi * t)) uθ, hdn3, hdnuθ]; ring
    have hγ_ne0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, Γ θstar t ≠ 0 := by
      intro t _ h0
      have hd : dotV (Γ θstar t) (Γ θstar t) = 1 := by
        change dotV (Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • uθ)
          (Real.cos (Real.pi * t) • e3 + Real.sin (Real.pi * t) • uθ) = 1
        simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
          de3, hduθ, hduθ3, dotV_comm e3 uθ]
        nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
      rw [h0, dotV_zero_left] at hd; norm_num at hd
    have hγ0_mem : Γ θstar 0 ∈ yfan 0 V E :=
      hU_sub (by simpa [Γ, e3] using smul_mem_component_yfan hfan hU ha (inv_pos.mpr ha_norm))
    have hγ1_mem : Γ θstar 1 ∈ yfan 0 V E :=
      hU_sub (by
        have hnege3 : (-1 : ℝ) • e3 = (‖a‖)⁻¹ • (-a) := by simp [e3]
        simpa [Γ, hnege3] using smul_mem_component_yfan hfan hU hneg (inv_pos.mpr ha_norm))
    -- For every `t0 ∈ (0, 1)`, build the open half-ball on the `dotV n y > 0` side inside `U`.
    have hγ_empty : ∀ t0 ∈ Set.Ioo (0 : ℝ) 1,
        ∃ W : Set V3, IsOpen W ∧ Γ θstar t0 ∈ W ∧ ∀ y ∈ W, 0 < dotV n y → y ∈ yfan 0 V E := by
      intro t0 ht0
      set κ : ℝ := Real.tan (min (θstar / 2) (Real.pi / 4))
      have hα_pos : 0 < min (θstar / 2) (Real.pi / 4) :=
        lt_min (half_pos hθ_pos) (by positivity)
      have hα_lt : min (θstar / 2) (Real.pi / 4) < Real.pi / 2 :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
      have hκ_pos : 0 < κ := Real.tan_pos_of_pos_of_lt_pi_div_two hα_pos hα_lt
      set W : Set V3 := {y : V3 | 0 < dotV uθ y ∧ dotV n y < dotV uθ y * κ}
      have hW_open : IsOpen W :=
        (isOpen_lt continuous_const (dotV_continuous_right uθ)).inter
          (isOpen_lt (dotV_continuous_right n) ((dotV_continuous_right uθ).mul continuous_const))
      have hsin0 : 0 < Real.sin (Real.pi * t0) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0.1) (by nlinarith [Real.pi_pos, ht0.2])
      have hduθ_γ : dotV uθ (Γ θstar t0) = Real.sin (Real.pi * t0) := by
        change dotV uθ (Real.cos (Real.pi * t0) • e3 + Real.sin (Real.pi * t0) • uθ) = _
        rw [dotV_add_right, dotV_smul_right uθ (Real.cos (Real.pi * t0)) e3,
          dotV_smul_right uθ (Real.sin (Real.pi * t0)) uθ, hduθ3, hduθ]; ring
      have hdn_γ : dotV n (Γ θstar t0) = 0 := hγ_plane t0 ⟨ht0.1.le, ht0.2.le⟩
      refine ⟨W, hW_open, ⟨by rw [hduθ_γ]; exact hsin0,
        by rw [hdn_γ, hduθ_γ]; exact mul_pos hsin0 hκ_pos⟩,
        fun y ⟨hβ_pos, hγ_lt⟩ hγ_pos => ?_⟩
      set α := dotV e3 y
      set β := dotV uθ y
      set g := dotV n y
      -- Expand `y` in the orthonormal basis `(e3, uθ, n)`.
      have hy_expand : y = α • e3 + β • uθ + g • n := by
        have hcross_e1e2 : crossV e1 e2 = e3 := by
          simp only [e2, crossV_anticomm e3 e1]
          rw [crossV_anticomm e1 (-crossV e1 e3)]
          have : crossV (-crossV e1 e3) e1 = -crossV (crossV e1 e3) e1 := by
            rw [show -crossV e1 e3 = (-1 : ℝ) • crossV e1 e3 by simp, crossV_smul_left]; simp
          rw [this, crossV_crossV_left, de1, de31, zero_smul, one_smul]; simp
        have hon : Orthonormal3 e1 e2 e3 := by
          refine ⟨by rw [dotV_eq_dotProduct]; exact de1,
            by rw [dotV_eq_dotProduct]; exact de2,
            by rw [dotV_eq_dotProduct]; exact de3,
            by rw [dotV_eq_dotProduct]; exact de12,
            by rw [dotV_eq_dotProduct]; exact de13,
            by rw [dotV_eq_dotProduct]; exact de23,
            by rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hcross_e1e2, de3]; norm_num⟩
        have h123 := on3_expand hon y
        simp only [dotV_eq_dotProduct, dotV_comm y] at h123
        have hβ_eq : β = Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y := by
          simp only [β, uθ, dotV_add_left, dotV_smul_left]
        have hg_eq : g = Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y := by
          simp only [g, n, dotV_sub_left, dotV_smul_left]
        have hcs := Real.sin_sq_add_cos_sq θstar
        conv_lhs => rw [h123]
        simp only [uθ, n, smul_add, smul_sub, smul_smul, hβ_eq, hg_eq]
        -- Compare coefficients of `e1, e2, e3` via `ext i; ring`-style module algebra.
        have hcomb : (Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.cos θstar +
            (Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.sin θstar = dotV e1 y := by
          calc _ = dotV e1 y * (Real.sin θstar ^ 2 + Real.cos θstar ^ 2) := by ring
            _ = dotV e1 y := by rw [hcs, mul_one]
        have hcomb2 : (Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.sin θstar -
            (Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.cos θstar = dotV e2 y := by
          calc _ = dotV e2 y * (Real.sin θstar ^ 2 + Real.cos θstar ^ 2) := by ring
            _ = dotV e2 y := by rw [hcs, mul_one]
        have htarget : α • e3 +
            (((Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.cos θstar) • e1 +
              ((Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.sin θstar) • e2) +
            (((Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.sin θstar) • e1 -
              ((Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.cos θstar) • e2) =
            ((Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.cos θstar +
              (Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.sin θstar) • e1 +
            ((Real.cos θstar * dotV e1 y + Real.sin θstar * dotV e2 y) * Real.sin θstar -
              (Real.sin θstar * dotV e1 y - Real.cos θstar * dotV e2 y) * Real.cos θstar) • e2 +
            α • e3 := by module
        rw [htarget, hcomb, hcomb2]
      set ψ : ℝ := Real.arctan (g / β)
      have hψ_pos : 0 < ψ := Real.arctan_pos.mpr (div_pos hγ_pos hβ_pos)
      have hψ_lt : ψ < θstar := by
        have hdiv : g / β < κ := (div_lt_iff₀ hβ_pos).mpr (by simpa [mul_comm] using hγ_lt)
        have hlt1 : ψ < min (θstar / 2) (Real.pi / 4) := by
          rw [show min (θstar / 2) (Real.pi / 4) = Real.arctan κ from
            (Real.arctan_tan (by linarith) hα_lt).symm]
          exact Real.arctan_strictMono hdiv
        exact lt_of_lt_of_le hlt1 (le_trans (min_le_left _ _) (by linarith))
      set φ : ℝ := θstar - ψ
      have hφ_mem : φ ∈ Set.Ico (0 : ℝ) θstar := ⟨by linarith, by linarith⟩
      set ρ : ℝ := Real.sqrt (β ^ 2 + g ^ 2)
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
      set r : ℝ := Real.sqrt (α ^ 2 + ρ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = α ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
      have hρ_sq : ρ ^ 2 = β ^ 2 + g ^ 2 := Real.sq_sqrt (by positivity)
      have hα_bd : |α / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
        have : |α| ^ 2 ≤ r ^ 2 := by rw [sq_abs, hr_sq]; nlinarith [sq_nonneg ρ]
        nlinarith [abs_nonneg α]
      set t : ℝ := Real.arccos (α / r) / Real.pi
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
          (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
      have hcos_t : Real.cos (Real.pi * t) = α / r := by
        rw [show Real.pi * t = Real.arccos (α / r) by simp only [t]; field_simp]
        exact Real.cos_arccos (neg_le_of_abs_le hα_bd) (le_of_abs_le hα_bd)
      have hsin_t : Real.sin (Real.pi * t) = ρ / r := by
        rw [show Real.pi * t = Real.arccos (α / r) by simp only [t]; field_simp, Real.sin_arccos]
        have h1 : 1 - (α / r) ^ 2 = (ρ / r) ^ 2 := by
          field_simp; nlinarith [hr_sq]
        rw [h1, Real.sqrt_sq (div_pos hρ_pos hr_pos).le]
      have hcos_ψ : Real.cos ψ = β / ρ := by
        rw [Real.cos_arctan]
        have h1 : 1 + (g / β) ^ 2 = (ρ / β) ^ 2 := by field_simp; nlinarith [hρ_sq]
        rw [h1, Real.sqrt_sq (div_pos hρ_pos hβ_pos).le]
        field_simp
      have hsin_ψ : Real.sin ψ = g / ρ := by
        rw [Real.sin_arctan]
        have h1 : 1 + (g / β) ^ 2 = (ρ / β) ^ 2 := by field_simp; nlinarith [hρ_sq]
        rw [h1, Real.sqrt_sq (div_pos hρ_pos hβ_pos).le]
        field_simp
      have hrot : Real.cos φ • e1 + Real.sin φ • e2 = (β / ρ) • uθ + (g / ρ) • n := by
        simp only [φ, Real.cos_sub, Real.sin_sub, hcos_ψ, hsin_ψ, uθ, n]
        module
      have hy_Γ : y = r • Γ φ t := by
        rw [hy_expand]
        symm
        calc r • Γ φ t
            = r • ((α / r) • e3 + (ρ / r) • ((β / ρ) • uθ + (g / ρ) • n)) := by
                change r • (Real.cos (Real.pi * t) • e3 +
                  Real.sin (Real.pi * t) • (Real.cos φ • e1 + Real.sin φ • e2)) = _
                rw [hcos_t, hsin_t, hrot]
          _ = (r * (α / r)) • e3 + (r * (ρ / r)) • ((β / ρ) • uθ + (g / ρ) • n) := by module
          _ = α • e3 + ρ • ((β / ρ) • uθ + (g / ρ) • n) := by
                rw [mul_div_cancel₀ _ hr_pos.ne', mul_div_cancel₀ _ hr_pos.ne']
          _ = α • e3 + ((ρ * (β / ρ)) • uθ + (ρ * (g / ρ)) • n) := by module
          _ = α • e3 + β • uθ + g • n := by
                rw [mul_div_cancel₀ _ hρ_pos.ne', mul_div_cancel₀ _ hρ_pos.ne', add_assoc]
      exact hU_sub (hy_Γ ▸ smul_mem_component_yfan hfan hU (hΓ_lt φ hφ_mem t ht_mem) hr_pos)
    have hγ_yfan := no_xfan_on_arc_with_empty_side hfan hcard h80 hdn_ne hγ_cont hγ_plane
      hγ_ne0 hγ0_mem hγ1_mem hγ_empty
    have hU_copy := hU
    obtain ⟨b0, _, hUb0⟩ := hU_copy
    rw [← hUb0]
    have h0U : Γ θstar 0 ∈ connectedComponentIn (yfan 0 V E) b0 := by
      rw [hUb0]; simpa [Γ, e3] using smul_mem_component_yfan hfan hU ha (inv_pos.mpr ha_norm)
    have hEq : connectedComponentIn (yfan 0 V E) (Γ θstar 0) = connectedComponentIn (yfan 0 V E) b0 :=
      (connectedComponentIn_eq h0U).symm
    rw [← hEq]
    have hpre : IsPreconnected (Γ θstar '' Set.Icc 0 1) :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image _ hγ_cont
    have hsub_yfan : Γ θstar '' Set.Icc 0 1 ⊆ yfan 0 V E := by
      rintro _ ⟨t, ht, rfl⟩; exact hγ_yfan t ht
    intro t ht
    exact hpre.subset_connectedComponentIn ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ hsub_yfan
      ⟨t, ht, rfl⟩
  -- Hence `θstar = 2π`!
  have hθ_eq : θstar = 2 * Real.pi := by
    by_contra hne
    have hlt : θstar < 2 * Real.pi := lt_of_le_of_ne hθ_le hne
    obtain ⟨δ, hδ, htube⟩ := tube_Icc_of_isOpen hU_open hΓ_cont (s := θstar) hΓ_star
    set θ2 := min (θstar + δ / 2) (2 * Real.pi)
    have hθ2_gt : θstar < θ2 := lt_min (by linarith) hlt
    have hθ2_Θ : θ2 ∈ Θ := by
      refine ⟨⟨hθ_ge.trans hθ2_gt.le, min_le_right _ _⟩, fun φ hφ t ht => ?_⟩
      by_cases hφ_lt : φ < θstar
      · exact hΓ_lt φ ⟨hφ.1, hφ_lt⟩ t ht
      · have hdist : |φ - θstar| < δ := by
          rw [abs_of_nonneg (by linarith)]
          have : θ2 ≤ θstar + δ / 2 := min_le_left _ _
          linarith [hφ.2]
        exact htube φ hdist t ht
    have := le_csSup hΘ_bdd hθ2_Θ
    linarith
  -- Contradiction: pick any `v ∈ V` (`v ≠ 0`); `v ∈ xfan`, yet `v / ‖v‖ = Γ φ t ∈ U ⊆ yfan`!
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hfan.2.2.1.2
  have hv0 : v ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv)
  have hfin_v : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
  obtain ⟨w, hw⟩ := (Set.ncard_pos hfin_v).mp (by have := hcard v hv; omega)
  have he : {v, w} ∈ E := (properties_of_setOfEdge_fan 0 V E v w hfan).mpr hw
  have hv_xfan : v ∈ xfan 0 V E :=
    ⟨{v, w}, he, (mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ he)).mpr ⟨1, 0, zero_le_one, le_rfl, by simp⟩⟩
  set vhat : V3 := (‖v‖)⁻¹ • v
  have hvhat_xfan : vhat ∈ xfan 0 V E :=
    smul_mem_xfan hfan hv_xfan (inv_pos.mpr (norm_pos_iff.mpr hv0)).le
  -- Write `vhat = c1 e1 + c2 e2 + c3 e3` with `c1^2 + c2^2 + c3^2 = 1`.
  have hcross_e1e2 : crossV e1 e2 = e3 := by
    simp only [e2, crossV_anticomm e3 e1]
    rw [crossV_anticomm e1 (-crossV e1 e3)]
    have : crossV (-crossV e1 e3) e1 = -crossV (crossV e1 e3) e1 := by
      rw [show -crossV e1 e3 = (-1 : ℝ) • crossV e1 e3 by simp, crossV_smul_left]; simp
    rw [this, crossV_crossV_left, de1, de31, zero_smul, one_smul]; simp
  have hon : Orthonormal3 e1 e2 e3 := by
    refine ⟨by rw [dotV_eq_dotProduct]; exact de1,
      by rw [dotV_eq_dotProduct]; exact de2,
      by rw [dotV_eq_dotProduct]; exact de3,
      by rw [dotV_eq_dotProduct]; exact de12,
      by rw [dotV_eq_dotProduct]; exact de13,
      by rw [dotV_eq_dotProduct]; exact de23,
      by rw [← crossV_eq_crossProduct, dotV_eq_dotProduct, hcross_e1e2, de3]; norm_num⟩
  have hvhat_exp := on3_expand hon vhat
  simp only [dotV_eq_dotProduct, dotV_comm vhat] at hvhat_exp
  set c1 := dotV e1 vhat
  set c2 := dotV e2 vhat
  set c3 := dotV e3 vhat
  have hvhat_norm1 : dotV vhat vhat = 1 := by
    rw [show vhat = (‖v‖)⁻¹ • v from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    field_simp
  have hsum_sq : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1 := by
    have := hvhat_norm1
    conv_lhs at this => rw [hvhat_exp]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      de1, de2, de3, de12, de21, de13, de31, de23, de32] at this
    nlinarith
  have hc3_bd : |c3| ≤ 1 := by
    have : c3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  set t : ℝ := Real.arccos c3 / Real.pi
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le, (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
  have hcos_t : Real.cos (Real.pi * t) = c3 := by
    rw [show Real.pi * t = Real.arccos c3 by simp only [t]; field_simp]
    exact Real.cos_arccos (neg_le_of_abs_le hc3_bd) (le_of_abs_le hc3_bd)
  have hsin_t : Real.sin (Real.pi * t) = Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
    rw [show Real.pi * t = Real.arccos c3 by simp only [t]; field_simp, Real.sin_arccos]
    congr 1; linarith
  by_cases hρ0 : c1 ^ 2 + c2 ^ 2 = 0
  · have hc1 : c1 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
    have hc2 : c2 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
    have hvhat_eq : vhat = Γ 0 t := by
      rw [hvhat_exp, hc1, hc2, zero_smul, zero_smul, add_zero, zero_add]
      simp only [Γ, hcos_t, hsin_t, hρ0, Real.sqrt_zero, zero_smul, add_zero]
    exact (hU_sub (hvhat_eq ▸ hΓ0 t ht_mem)).2 hvhat_xfan
  · have hρ_pos : 0 < Real.sqrt (c1 ^ 2 + c2 ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hρ0))
    set z : ℂ := ⟨c1, c2⟩
    have hz_ne : z ≠ 0 := by
      intro h
      have h1 : c1 = 0 := congrArg Complex.re h
      have h2 : c2 = 0 := congrArg Complex.im h
      exact hρ0 (by simp [h1, h2])
    set φ0 : ℝ := Complex.arg z
    set φ : ℝ := if 0 ≤ φ0 then φ0 else φ0 + 2 * Real.pi
    have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have hlb := Complex.neg_pi_lt_arg z
      have hub := Complex.arg_le_pi z
      by_cases h0 : 0 ≤ φ0
      · simp only [φ, if_pos h0]; exact ⟨h0, by linarith [Real.pi_pos]⟩
      · simp only [φ, if_neg h0]; exact ⟨by linarith, by linarith⟩
    have hnorm_z : ‖z‖ = Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [z, sq]
    have hcos_φ : Real.cos φ = c1 / Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
      have h := Complex.cos_arg hz_ne
      rw [hnorm_z] at h
      by_cases h0 : 0 ≤ φ0
      · simp only [φ, if_pos h0]; exact h
      · simp only [φ, if_neg h0, Real.cos_add_two_pi]; exact h
    have hsin_φ : Real.sin φ = c2 / Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
      have h := Complex.sin_arg z
      rw [hnorm_z] at h
      by_cases h0 : 0 ≤ φ0
      · simp only [φ, if_pos h0]; exact h
      · simp only [φ, if_neg h0, Real.sin_add_two_pi]; exact h
    have hvhat_eq : vhat = Γ φ t := by
      rw [hvhat_exp]
      simp only [Γ, hcos_t, hsin_t, hcos_φ, hsin_φ, smul_add, smul_smul,
        mul_div_cancel₀ _ hρ_pos.ne']
      abel
    have hΓ_mem : Γ φ t ∈ U := by
      rcases eq_or_lt_of_le hφ_mem.2 with hφ_eq | hlt
      · rw [hφ_eq, ← hθ_eq]; exact hΓ_star t ht_mem
      · exact hΓ_lt φ ⟨hφ_mem.1, hθ_eq.symm ▸ hlt⟩ t ht_mem
    exact (hU_sub (hvhat_eq ▸ hΓ_mem)).2 hvhat_xfan

/-- Two-segment shortcut lemma: if `[a, c] ⊆ U` and `[c, b] ⊆ U` in a component `U` of `yfan`,
then `[a, b] ⊆ U` (covers all four cases: non-coplanar, coplanar non-collinear, ray, antipodal). -/
theorem segment_subset_of_two_segments {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E)
    {a c b : V3} (ha : a ∈ U) (_hc : c ∈ U) (hb : b ∈ U)
    (hac : segment ℝ a c ⊆ U) (hcb : segment ℝ c b ⊆ U) :
    segment ℝ a b ⊆ U := by
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0]; exact connectedComponentIn_subset (yfan 0 V E) b0
  by_cases hnc : dotV (crossV a b) c ≠ 0
  · exact segment_subset_of_noncoplanar_wedge hfan hcard h80 hU ha hac hcb hnc
  push Not at hnc
  by_cases hab_cross : crossV a b ≠ 0
  · -- Subcase B1: `a, b` not collinear with `0`; perturb `c` in direction `crossV a b`.
    have hF1 : Continuous (fun p : ℝ × ℝ => (1 - p.2) • a + p.2 • (c + p.1 • crossV a b)) :=
      ((continuous_const.sub continuous_snd).smul continuous_const).add
        (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const)))
    have hF2 : Continuous (fun p : ℝ × ℝ => (1 - p.2) • (c + p.1 • crossV a b) + p.2 • b) :=
      ((continuous_const.sub continuous_snd).smul
        (continuous_const.add (continuous_fst.smul continuous_const))).add
        (continuous_snd.smul continuous_const)
    obtain ⟨δ1, hδ1, ht1⟩ := tube_Icc_of_isOpen hU_open
      (F := fun r t => (1 - t) • a + t • (c + r • crossV a b)) hF1 (s := 0) (fun t ht => by
      simpa using hac ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩)
    obtain ⟨δ2, hδ2, ht2⟩ := tube_Icc_of_isOpen hU_open
      (F := fun r t => (1 - t) • (c + r • crossV a b) + t • b) hF2 (s := 0) (fun t ht => by
      simpa using hcb ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩)
    set ε : ℝ := min (δ1 / 2) (δ2 / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ1) (half_pos hδ2)
    set c' : V3 := c + ε • crossV a b
    have hac' : segment ℝ a c' ⊆ U := by
      rintro y ⟨s, t, hs, ht, hst, rfl⟩
      have hs_eq : s = 1 - t := by linarith
      rw [hs_eq]
      exact ht1 ε (by rw [sub_zero, abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1))
        t ⟨ht, by linarith⟩
    have hc'b : segment ℝ c' b ⊆ U := by
      rintro y ⟨s, t, hs, ht, hst, rfl⟩
      have hs_eq : s = 1 - t := by linarith
      rw [hs_eq]
      exact ht2 ε (by rw [sub_zero, abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ2))
        t ⟨ht, by linarith⟩
    have hnc' : dotV (crossV a b) c' ≠ 0 := by
      simp only [c', dotV_add_right, dotV_smul_right, hnc, zero_add]
      exact (mul_pos hε_pos (dotV_self_pos hab_cross)).ne'
    exact segment_subset_of_noncoplanar_wedge hfan hcard h80 hU ha hac' hc'b hnc'
  · -- `crossV a b = 0`: `b = λ • a` with `λ ≠ 0`.
    push Not at hab_cross
    have ha0 : a ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub ha)
    have hb0 : b ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub hb)
    have hcol : Collinear3 0 a b := by
      by_contra h; exact (crossV_ne_zero_iff_not_collinear3.mpr h) hab_cross
    obtain ⟨lam, hlam_eq⟩ := (collinear3_iff_smul ha0).mp hcol
    simp only [sub_zero] at hlam_eq
    have hlam_ne : lam ≠ 0 := fun h => hb0 (by simp [hlam_eq, h])
    rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
    · -- Subcase B3: `lam < 0` (`-a ∈ U`); perturb `c` off `ℝ a` if needed and invoke semicircle sweep!
      have hneg_a : -a ∈ U := by
        have h : -a = (-lam)⁻¹ • b := by
          rw [hlam_eq, smul_smul]
          have : (-lam)⁻¹ * lam = -1 := by field_simp
          rw [this, neg_one_smul]
        exact h ▸ smul_mem_component_yfan hfan hU hb (inv_pos.mpr (neg_pos.mpr hlam_neg))
      -- Scale `segment ℝ c b ⊆ U` into `segment ℝ c' (-a) ⊆ U` or use `c_s = c` directly?
      -- Notice `c` and `-a = (-lam)⁻¹ • b`: every point `(1-t) c + t (-a)` is a positive scaling of
      -- a point on `[c, b]`!!
      have hcna : segment ℝ c (-a) ⊆ U := by
        rintro y ⟨s, t, hs, ht, hst, rfl⟩
        have hpos_den : 0 < s + t * (-lam)⁻¹ := by
          have : 0 < (-lam)⁻¹ := inv_pos.mpr (neg_pos.mpr hlam_neg)
          rcases eq_or_lt_of_le ht with rfl | ht_pos
          · linarith
          · nlinarith
        have hpt : (s / (s + t * (-lam)⁻¹)) • c + ((t * (-lam)⁻¹) / (s + t * (-lam)⁻¹)) • b ∈ U :=
          hcb ⟨s / (s + t * (-lam)⁻¹), (t * (-lam)⁻¹) / (s + t * (-lam)⁻¹),
            div_nonneg hs hpos_den.le,
            div_nonneg (mul_nonneg ht (inv_pos.mpr (neg_pos.mpr hlam_neg)).le) hpos_den.le,
            by rw [← add_div, div_self hpos_den.ne'], rfl⟩
        have hy_eq : s • c + t • (-a) =
            (s + t * (-lam)⁻¹) • ((s / (s + t * (-lam)⁻¹)) • c +
              ((t * (-lam)⁻¹) / (s + t * (-lam)⁻¹)) • b) := by
          rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hpos_den.ne', mul_div_cancel₀ _ hpos_den.ne',
            hlam_eq, smul_smul]
          congr 1
          have : t * (-lam)⁻¹ * lam = -t := by field_simp
          rw [this, smul_neg, neg_smul]
        rw [hy_eq]
        exact smul_mem_component_yfan hfan hU hpt hpos_den
      -- Perturb `c` slightly off line `ℝ a` if collinear.
      obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (a - 0) (by simpa using ha0)
      have he1_nc : ¬ Collinear3 0 a e1 := by
        intro hcol1
        obtain ⟨k, hk⟩ := (collinear3_iff_smul ha0).mp hcol1
        simp only [sub_zero] at hk halign
        have h13 : dotV e1 e3 = 0 := by rw [← dotV_eq_dotProduct]; exact hon.2.2.2.2.1
        have h11 : dotV e1 e1 = 1 := by rw [← dotV_eq_dotProduct]; exact hon.1
        have hd := congrArg (dotV e1) hk
        rw [h11, halign, smul_smul, dotV_smul_right, h13, mul_zero] at hd
        norm_num at hd
      have hF1 : Continuous (fun p : ℝ × ℝ => (1 - p.2) • a + p.2 • (c + p.1 • e1)) :=
        ((continuous_const.sub continuous_snd).smul continuous_const).add
          (continuous_snd.smul (continuous_const.add (continuous_fst.smul continuous_const)))
      have hF2 : Continuous (fun p : ℝ × ℝ => (1 - p.2) • (c + p.1 • e1) + p.2 • (-a)) :=
        ((continuous_const.sub continuous_snd).smul
          (continuous_const.add (continuous_fst.smul continuous_const))).add
          (continuous_snd.smul continuous_const)
      obtain ⟨δ1, hδ1, ht1⟩ := tube_Icc_of_isOpen hU_open
        (F := fun r t => (1 - t) • a + t • (c + r • e1)) hF1 (s := 0) (fun t ht => by
        simpa using hac ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩)
      obtain ⟨δ2, hδ2, ht2⟩ := tube_Icc_of_isOpen hU_open
        (F := fun r t => (1 - t) • (c + r • e1) + t • (-a)) hF2 (s := 0) (fun t ht => by
        simpa using hcna ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩)
      set ε : ℝ := min (δ1 / 2) (δ2 / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ1) (half_pos hδ2)
      -- At least one of `c` or `c + ε • e1` is not collinear with `0, a`!
      by_cases hca : ¬ Collinear3 0 a c
      · exact absurd (not_neg_mem_of_two_segments hfan hcard h80 hU ha hneg_a hac hcna hca) id
      · push Not at hca
        set c' : V3 := c + ε • e1
        have hca' : ¬ Collinear3 0 a c' := by
          intro hcol'
          obtain ⟨k1, hk1⟩ := (collinear3_iff_smul ha0).mp hca
          obtain ⟨k2, hk2⟩ := (collinear3_iff_smul ha0).mp hcol'
          simp only [sub_zero, c'] at hk1 hk2
          apply he1_nc
          rw [collinear3_iff_smul ha0]
          refine ⟨(k2 - k1) / ε, ?_⟩
          simp only [sub_zero]
          have hdiff : ε • e1 = (k2 - k1) • a := by
            calc ε • e1 = (c + ε • e1) - c := by abel
              _ = k2 • a - k1 • a := by rw [hk2, hk1]
              _ = (k2 - k1) • a := by module
          have hinv := congrArg (ε⁻¹ • ·) hdiff
          simp only [smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul] at hinv
          exact hinv.trans (by rw [div_eq_inv_mul])
        have hac' : segment ℝ a c' ⊆ U := by
          rintro y ⟨s, t, hs, ht, hst, rfl⟩
          rw [show s = 1 - t by linarith]
          exact ht1 ε (by rw [sub_zero, abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ1))
            t ⟨ht, by linarith⟩
        have hc'na : segment ℝ c' (-a) ⊆ U := by
          rintro y ⟨s, t, hs, ht, hst, rfl⟩
          rw [show s = 1 - t by linarith]
          exact ht2 ε (by rw [sub_zero, abs_of_pos hε_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ2))
            t ⟨ht, by linarith⟩
        exact absurd (not_neg_mem_of_two_segments hfan hcard h80 hU ha hneg_a hac' hc'na hca') id
    · -- Subcase B2: `lam > 0`, so `segment ℝ a b` lies along the positive ray `ℝ>0 • a ⊆ U`!
      rintro y ⟨s, t, hs, ht, hst, rfl⟩
      rw [hlam_eq, smul_smul, ← add_smul]
      have hpos : 0 < s + t * lam := by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · linarith
        · nlinarith
      exact smul_mem_component_yfan hfan hU ha hpos

/-- **THE MASTER LEMMA (B5 Core Breakthrough)**:
For any fully-surrounded fan `(V, E)`, every connected component `U` of `yfan 0 V E` is CONVEX!
Proved directly via polygonal path shortening + triangle sweep + semicircle sweep —
ZERO Jordan Curve Theorem, ZERO `Planarity*`, ZERO `Conforming*`, ZERO `FANADD`! -/
theorem isConvex_component_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    Convex ℝ U := by
  rw [convex_iff_segment_subset]
  intro a ha b hb
  have hU_open : IsOpen U := isOpen_component_yfan hfan hU
  have hU_conn : IsPreconnected U := by
    obtain ⟨b0, _, rfl⟩ := hU
    exact isPreconnected_connectedComponentIn
  obtain ⟨m, p, hp0, hpm, hseg⟩ := polygonal_connected_of_isOpen hU_open hU_conn ha hb
  have hind : ∀ k ≤ m, segment ℝ (p 0) (p k) ⊆ U := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [segment_same, Set.singleton_subset_iff, hp0]; exact ha
    | succ k ih =>
      intro hk
      have h0k : segment ℝ (p 0) (p k) ⊆ U := ih (Nat.le_of_succ_le hk)
      have hks : segment ℝ (p k) (p (k + 1)) ⊆ U := hseg k hk
      have hp0U : p 0 ∈ U := hp0 ▸ ha
      have hpkU : p k ∈ U := h0k (right_mem_segment ℝ (p 0) (p k))
      have hpksU : p (k + 1) ∈ U := hks (right_mem_segment ℝ (p k) (p (k + 1)))
      exact segment_subset_of_two_segments hfan hcard h80 hU hp0U hpkU hpksU h0k hks
  rw [← hp0, ← hpm]
  exact hind m le_rfl

/-- Immediate corollary: no connected component `U` of `yfan 0 V E` contains antipodal points. -/
theorem not_neg_mem_component_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) {a : V3} (ha : a ∈ U) : -a ∉ U := by
  intro hneg
  have hconv := isConvex_component_yfan hfan hcard h80 hU
  have h0U : (0 : V3) ∈ U := by
    have h := hconv ha hneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_neg] using h
  obtain ⟨b0, _, rfl⟩ := hU
  exact ne_zero_of_mem_yfan hfan hcard (connectedComponentIn_subset (yfan 0 V E) b0 h0U) rfl

end Kepler.Text.Fan.GaussBonnet
