module

public import Kepler.Text.Fan.Polytope
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Polytope Edges (`EXPAND_EDGE_POLYTOPE`)

This module proves Flyspeck `EXPAND_EDGE_POLYTOPE` (`polyhedron.hl:1893`):
every 1-dimensional face of a polytope in `ℝ³` is a closed line segment.

Absorbed from the legacy `Kepler.Text.Fan.PolyAuto7` slice; `affDim_p7` and
`FaceOf_p7` are retained as definitional aliases of `affDim` and `FaceOf`
for backwards compatibility with `Kepler.Text.Packing.PackingAuto18`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text

open Kepler.Geom Classical

/-- HOL `aff_dim` alias (definitionally equal to `Kepler.Text.affDim`). -/
noncomputable def affDim_p7 (s : Set V3) : ℤ :=
  if s = ∅ then -1 else (Module.finrank ℝ (vectorSpan ℝ s) : ℤ)

/-- HOL `t face_of s` alias (definitionally equal to `Kepler.Text.FaceOf`). -/
def FaceOf_p7 (t s : Set V3) : Prop :=
  t ⊆ s ∧ Convex ℝ t ∧
    ∀ a b x : V3, a ∈ s → b ∈ s → x ∈ t → x ∈ openSegment ℝ a b → a ∈ t ∧ b ∈ t

private theorem vectorSpan_pair_p7 (a b : V3) :
    vectorSpan ℝ {a, b} = ℝ ∙ (b - a) := by
  apply le_antisymm
  · rw [vectorSpan_def, Submodule.span_le]
    intro z hz
    rw [Set.mem_vsub] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [vsub_self]; exact Submodule.zero_mem _
    · refine Submodule.mem_span_singleton.2 ⟨-1, ?_⟩
      rw [neg_one_smul, vsub_eq_sub]; module
    · refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
      rw [one_smul, vsub_eq_sub]
    · rw [vsub_self]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    intro z hz
    simp only [Set.mem_singleton_iff] at hz; subst hz
    have h := vsub_rev_mem_vectorSpan_pair ℝ a b
    rw [vsub_eq_sub] at h; exact SetLike.mem_coe.2 h

private theorem mem_affineSpan_pair_p7 {a b x : V3} :
    x ∈ (affineSpan ℝ {a, b} : Set V3) ↔ ∃ t : ℝ, x = a + t • (b - a) := by
  constructor
  · intro hx
    have ha : a ∈ (affineSpan ℝ {a, b} : Set V3) :=
      subset_affineSpan ℝ {a, b} (Set.mem_insert a {b})
    have hxa : (x - a) + a ∈ (affineSpan ℝ {a, b} : Set V3) := by
      rw [show (x - a) + a = x from by abel]; exact hx
    have hx2 : x - a ∈ (affineSpan ℝ {a, b}).direction :=
      (AffineSubspace.vadd_mem_iff_mem_direction (v := x - a) (p := a) ha).1 hxa
    rw [direction_affineSpan, vectorSpan_pair_p7] at hx2
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hx2
    refine ⟨t, ?_⟩
    rw [show x = (x - a) + a from by abel, ht]; abel
  · rintro ⟨t, rfl⟩
    have ha : a ∈ (affineSpan ℝ {a, b} : Set V3) :=
      subset_affineSpan ℝ {a, b} (Set.mem_insert a {b})
    have h2 : t • (b - a) ∈ (affineSpan ℝ {a, b}).direction := by
      rw [direction_affineSpan, vectorSpan_pair_p7]
      exact Submodule.mem_span_singleton.2 ⟨t, rfl⟩
    have hmem : t • (b - a) + a ∈ (affineSpan ℝ {a, b} : Set V3) :=
      (AffineSubspace.vadd_mem_iff_mem_direction (v := t • (b - a)) (p := a) ha).2 h2
    rwa [add_comm] at hmem

private theorem image_Icc_eq_segment_p7 (a e : V3) {t1 t2 : ℝ} (hle : t1 ≤ t2) :
    (fun t : ℝ => a + t • e) '' Set.Icc t1 t2 =
      segment ℝ (a + t1 • e) (a + t2 • e) := by
  rw [segment_eq_image_lineMap]
  refine Set.ext fun x => ?_
  by_cases h12 : t1 = t2
  · subst h12
    rw [Set.Icc_self, Set.image_singleton]
    constructor
    · intro hx
      refine ⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
      rw [AffineMap.lineMap_same_apply]; exact hx.symm
    · intro hx
      obtain ⟨lam, -, hlx⟩ := hx
      rw [AffineMap.lineMap_same_apply] at hlx
      rw [Set.mem_singleton_iff.2 hlx.symm]; exact Set.mem_singleton _
  · have hpos : 0 < t2 - t1 := sub_pos.mpr (lt_of_le_of_ne hle h12)
    have hlamIcc : ∀ t ∈ Set.Icc t1 t2, (t - t1) / (t2 - t1) ∈ Set.Icc (0 : ℝ) 1 := by
      intro t ⟨ht1, ht2⟩
      exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩
    have hlammul : ∀ t : ℝ, (t - t1) / (t2 - t1) * (t2 - t1) = t - t1 :=
      fun t => by field_simp
    have hsub2 : a + t2 • e - (a + t1 • e) = (t2 - t1) • e := by module
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(t - t1) / (t2 - t1), hlamIcc t ht, ?_⟩
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hsub2, smul_smul, hlammul t]; module
    · rintro ⟨lam, hlamI, rfl⟩
      refine ⟨t1 + lam * (t2 - t1),
        ⟨by nlinarith [(Set.mem_Icc.mp hlamI).1, hle],
         by nlinarith [(Set.mem_Icc.mp hlamI).2, hle]⟩, ?_⟩
      rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, hsub2, smul_smul]; module

private theorem compact_convex_subset_line {s : Set V3} (hcomp : IsCompact s)
    (hconv : Convex ℝ s) (hne : s.Nonempty) {a b : V3} (hab : a ≠ b)
    (hsub : s ⊆ affineSpan ℝ {a, b}) : ∃ c d, s = segment ℝ c d := by
  classical
  set e : V3 := b - a
  set F : ℝ → V3 := fun t => a + t • e
  have he0 : e ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hFcont : Continuous F := by fun_prop
  set T : Set ℝ := F ⁻¹' s
  have hpre : ∀ x ∈ s, ∃ t : ℝ, F t = x ∧ t ∈ T := by
    intro x hx
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_p7.1 (hsub hx)
    refine ⟨t, ht.symm, ?_⟩
    show a + t • (b - a) ∈ s; rwa [← ht]
  have hsFT : s = F '' T := Set.ext fun x =>
    ⟨fun hx => let ⟨t, ht1, ht2⟩ := hpre x hx; ⟨t, ht2, ht1⟩, fun ⟨_, ht, hfx⟩ => hfx ▸ ht⟩
  have hTne : T.Nonempty := let ⟨x, hx⟩ := hne; let ⟨t, _, ht2⟩ := hpre x hx; ⟨t, ht2⟩
  have hTconv : Convex ℝ T := by
    intro u hu v hv α β hα hβ hab'
    show F (α * u + β * v) ∈ s
    have key : α • F u + β • F v = F (α * u + β * v) := by
      simp only [F, smul_add, smul_smul, add_assoc, add_left_comm, ← add_smul]
      rw [← add_assoc, ← add_smul, hab', one_smul]
    rw [← key]; exact hconv hu hv hα hβ hab'
  have hTclosed : IsClosed T := hcomp.isClosed.preimage hFcont
  have hTbd : Bornology.IsBounded T := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : V3)).mp hcomp.isBounded
    rw [Metric.isBounded_iff_subset_ball (0 : ℝ)]
    refine ⟨(R + ‖a‖) / ‖e‖ + 1, fun t ht => ?_⟩
    have h1 : ‖F t‖ < R := by
      have h1' := Metric.mem_ball.1 (hR ht); rwa [dist_zero_right] at h1'
    have hpos' : 0 < ‖e‖ := norm_pos_iff.mpr he0
    have h2 : ‖F t - a‖ ≤ ‖F t‖ + ‖a‖ := norm_sub_le _ _
    have h3 : ‖F t - a‖ = |t| * ‖e‖ := by
      simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    have h6 : |t| ≤ (R + ‖a‖) / ‖e‖ := (le_div_iff₀ hpos').2 (by linarith)
    linarith
  have hTcomp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hTclosed hTbd
  obtain ⟨t1, h1T, h1min⟩ := hTcomp.exists_isMinOn hTne continuousOn_id
  obtain ⟨t2, h2T, h2max⟩ := hTcomp.exists_isMaxOn hTne continuousOn_id
  have hle : t1 ≤ t2 := h1min h2T
  have hTeq : T = Set.Icc t1 t2 := Set.ext fun t =>
    ⟨fun ht => ⟨h1min ht, h2max ht⟩, fun ht => by
      rw [← segment_eq_Icc hle, segment_eq_image_lineMap] at ht
      obtain ⟨lam, hlamI, rfl⟩ := ht; exact hTconv.lineMap_mem h1T h2T hlamI⟩
  exact ⟨F t1, F t2, by rw [hsFT, hTeq, image_Icc_eq_segment_p7 a e hle]⟩

/-- HOL `EXPAND_EDGE_POLYTOPE` (`polyhedron.hl:1893`): every 1-dimensional face
of a polytope is a closed segment. -/
theorem EXPAND_EDGE_POLYTOPE {f p : Set V3}
    (hp : ∃ t : Set V3, t.Finite ∧ p = convexHull ℝ t)
    (hf : FaceOf_p7 f p) (hdim : affDim_p7 f = 1) :
    ∃ a b : V3, f = segment ℝ a b := by
  classical
  obtain ⟨t, htfin, hpt⟩ := hp
  have hfconv : Convex ℝ f := hf.2.1
  have hpconv : Convex ℝ p := by rw [hpt]; exact convex_convexHull ℝ t
  have hpcomp : IsCompact p := by rw [hpt]; exact htfin.isCompact_convexHull ℝ
  have hfne : f ≠ ∅ := by
    intro h; have h1 : affDim f = 1 := hdim; rw [h, affDim_empty] at h1; omega
  have hfvr : Module.finrank ℝ (vectorSpan ℝ f) = 1 := by
    have h1 : affDim f = 1 := hdim; simp only [affDim, if_neg hfne] at h1; exact_mod_cast h1
  have hnebot : vectorSpan ℝ f ≠ ⊥ := fun h => by rw [h, finrank_bot] at hfvr; omega
  obtain ⟨d, hd, hd0⟩ : ∃ d : V3, d ∈ vectorSpan ℝ f ∧ d ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hnebot ((Submodule.eq_bot_iff _).2 hcon)
  have hspan : (ℝ ∙ d : Submodule ℝ V3) = vectorSpan ℝ f :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd))
      (by rw [finrank_span_singleton hd0, hfvr])
  have haffclosed : IsClosed (affineSpan ℝ f : Set V3) := by
    obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hfne
    have hqaff : q ∈ (affineSpan ℝ f : Set V3) := subset_affineSpan ℝ f hq
    have hsetEq : (affineSpan ℝ f : Set V3) =
        (fun w : V3 => w - q) ⁻¹' ((affineSpan ℝ f).direction : Set V3) := by
      ext w; rw [Set.mem_preimage]
      refine ⟨fun hw => (AffineSubspace.vadd_mem_iff_mem_direction (v := w - q) (p := q) hqaff).1
        (by rw [vadd_eq_add, sub_add_cancel]; exact hw), fun hd' => ?_⟩
      rw [SetLike.mem_coe, ← AffineSubspace.vadd_mem_iff_mem_direction (v := w - q) (p := q) hqaff,
        vadd_eq_add, sub_add_cancel] at hd'
      exact hd'
    rw [hsetEq]
    exact IsClosed.preimage (continuous_sub_right q) (Submodule.closed_of_finiteDimensional _)
  have hfclosed : IsClosed f := by
    have hfeq : f = (affineSpan ℝ f : Set V3) ∩ p := Set.ext fun x =>
      ⟨fun hx => ⟨subset_affineSpan ℝ f hx, hf.1 hx⟩,
       fun ⟨hxaff, hxp⟩ => faceOf_eq_affineInter hpconv hf ⟨hxaff, hxp⟩⟩
    rw [hfeq]; exact haffclosed.inter hpcomp.isClosed
  have hfcomp : IsCompact f :=
    Metric.isCompact_of_isClosed_isBounded hfclosed (hpcomp.isBounded.subset hf.1)
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hfne
  have hab : a ≠ a + d := fun h => hd0 (by
    have h3 := congrArg (fun z : V3 => z - a) h
    rw [sub_self, add_sub_cancel_left] at h3; exact h3.symm)
  have hsubline : f ⊆ affineSpan ℝ {a, a + d} := by
    intro x hx
    have hxv : x - a ∈ vectorSpan ℝ f := vsub_mem_vectorSpan ℝ hx ha
    rw [← hspan] at hxv
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hxv
    rw [mem_affineSpan_pair_p7]
    exact ⟨s, by rw [show (a + d) - a = d from by rw [add_sub_cancel_left], hs]; abel⟩
  exact compact_convex_subset_line hfcomp hfconv
    (Set.nonempty_iff_ne_empty.mpr hfne) hab hsubline

end Kepler.Text
