/-
Kepler.Text.Packing.Grutoti.CapWedgeVol — Conic-cap / wedge / affine-hull volume
identities for `GRUTOTI`.
-/

module

public import Kepler.Text.Packing.Grutoti.RegionCover

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Conic-Cap Wedge Arm Kit (HOL `GRUTOTI` Volume Positivity) -/

/-- SF 项 28/29 (GT-3e): `truncateSimplex 1` of a list that begins with the
edge `[u0,u1]` is the edge itself. The `cellParamsD` witnesses carry
`initialSublist [u0,u1] ul` (epsilon predicate) while the SF-28 narrowness
premises and the region block are phrased with
`truncateSimplex 1 vl = [u0,u1]`; this bridges the two shapes (prefix
uniqueness at equal length, via `p23_trunc_init_len`). -/
theorem p23_trunc1_of_init {u0 u1 : V3} {zl : List V3}
    (h : initialSublist [u0, u1] zl) : truncateSimplex 1 zl = [u0, u1] := by
  obtain ⟨yl, hy⟩ := h
  have hlen : 1 + 1 ≤ zl.length := by rw [hy]; simp
  have htr := p23_trunc_init_len 1 zl hlen
  obtain ⟨y1, hy1⟩ := htr.1
  have e1 : (truncateSimplex 1 zl ++ y1).take 2 = truncateSimplex 1 zl := by
    rw [List.take_append_of_le_length (by omega), show (2:ℕ) = (truncateSimplex 1 zl).length from by omega,
      List.take_length]
  have e2 : ([u0, u1] ++ yl).take 2 = [u0, u1] := by
    rw [List.take_append_of_le_length (by norm_num), show (2:ℕ) = [u0, u1].length from rfl,
      List.take_length]
  have h1 : zl.take 2 = truncateSimplex 1 zl := by
    conv_lhs => rw [hy1]
    exact e1
  have h2 : zl.take 2 = [u0, u1] := by
    conv_lhs => rw [hy]
    exact e2
  rw [← h1, h2]

/-- GT-3e: `affGe {u0,u1} {w}` sits in the plane `affineSpan ℝ {u0,u1,w}`
(the HL `AFF_GE_SUBSET_AFFINE_HULL` pattern, one concrete instance; the
Affsign witness re-enters as a direction sum around `u0`). -/
theorem p23_mem_affineSpan_of_affGe {u0 u1 w v : V3}
    (hv : v ∈ affGe {u0, u1} {w}) : v ∈ (affineSpan ℝ ({u0, u1, w} : Set V3)) := by
  obtain ⟨f, hfin, hsum, -, hone⟩ := hv
  have hS : ∀ z ∈ hfin.toFinset, z ∈ ({u0, u1, w} : Set V3) := by
    intro z hz
    rcases hfin.mem_toFinset.mp hz with hz' | hz'
    · rcases (Set.mem_insert_iff).mp hz' with h1 | h1
      · simp only [Set.mem_insert_iff]; exact Or.inl h1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inl h1)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inr hz')
  have h0 : u0 ∈ (affineSpan ℝ ({u0, u1, w} : Set V3)) := mem_affineSpan (k := ℝ) (by simp)
  have hd : ∀ z ∈ ({u0, u1, w} : Set V3), (z - u0 : V3) ∈
      (affineSpan ℝ ({u0, u1, w} : Set V3)).direction :=
    fun z hz => AffineSubspace.vsub_mem_direction (mem_affineSpan (k := ℝ) hz) h0
  have key0 : ∑ z ∈ hfin.toFinset, f z • (z - u0)
      = ∑ z ∈ hfin.toFinset, (f z • z - f z • u0) := by
    exact Finset.sum_congr rfl fun z _ => smul_sub (f z) z u0
  have key : v - u0 = ∑ z ∈ hfin.toFinset, f z • (z - u0) := by
    calc v - u0 = (∑ z ∈ hfin.toFinset, f z • z) - (∑ z ∈ hfin.toFinset, f z) • u0 := by
          rw [← hsum, hone, one_smul]
        _ = ∑ z ∈ hfin.toFinset, (f z • z - f z • u0) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        _ = ∑ z ∈ hfin.toFinset, f z • (z - u0) := by
          exact Finset.sum_congr rfl fun z _ => (smul_sub (f z) z u0).symm
  have hv2 : ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) ∈
      (affineSpan ℝ ({u0, u1, w} : Set V3)) :=
    AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hd z (hS z hz))) h0
  rw [show ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) = v from by
    rw [vadd_eq_add, add_comm, ← key]; simp] at hv2
  exact hv2

/-- GT-3e: the polar-coordinate rigidity behind the wedge helper — with both
`w1, w2` off the axis, `azim u0 u1 w1 w2 ∈ {0, π}` forces `w2` into the plane
`affineSpan ℝ {u0,u1,w1}` (same/opposite azimuthal ray). Read off
`azim_master`'s frame representation with `cos/sin (ψ+θ) = ±(cos ψ, sin ψ)`. -/
theorem p23_mem_plane_of_azim_eq {u0 u1 w1 w2 : V3} (hne : u0 ≠ u1)
    (hc1 : ¬ Collinear3 u0 u1 w1) (hc2 : ¬ Collinear3 u0 u1 w2)
    (hz : azim u0 u1 w1 w2 = 0 ∨ azim u0 u1 w1 w2 = Real.pi) :
    w2 ∈ (affineSpan ℝ ({u0, u1, w1} : Set V3)) := by
  obtain ⟨f1, f2, f3, hf, halign⟩ :=
    exists_on3_eq_smul (u1 - u0) (sub_ne_zero_of_ne (Ne.symm hne))
  have hax : (u1 - u0 : V3) = dist u1 u0 • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨h1c, h2c, hframe⟩ := (azim_master u0 u1 w1 w2).2.2
  obtain ⟨psi, r1, r2, h1v, h2v, hr1p, hr2p⟩ := hframe f1 f2 f3 hf hax (Ne.symm hne)
  have hr1p' : (0:ℝ) < r1 := hr1p hc1
  have hr1ne : r1 ≠ 0 := ne_of_gt hr1p'
  rcases hz with hz | hz
  · rw [hz, add_zero] at h2v
    have h3 : w2 - u0 = (h2c - (r2 / r1) * h1c) • (u1 - u0)
        + (r2 / r1) • (w1 - u0) := by
      rw [h2v, h1v, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        ← mul_assoc, ← mul_assoc, show (r2 / r1) * r1 = r2 from by field_simp [hr1ne]]
      module
    have hkey : w2 = u0 + (h2c - (r2 / r1) * h1c) • (u1 - u0)
        + (r2 / r1) • (w1 - u0) := by
      rw [show w2 = w2 - u0 + u0 from (sub_add_cancel w2 u0).symm, h3]
      abel
    exact p23_mem_affineSpan_triple u0 u1 w1 w2 (h2c - (r2 / r1) * h1c) (r2 / r1) hkey
  · rw [hz, Real.cos_add_pi, Real.sin_add_pi] at h2v
    have h3 : w2 - u0 = (h2c + (r2 / r1) * h1c) • (u1 - u0)
        + (-(r2 / r1)) • (w1 - u0) := by
      rw [h2v, h1v, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
        ← mul_assoc, ← mul_assoc, show (-(r2 / r1)) * r1 = -r2 from by field_simp [hr1ne]]
      module
    have hkey : w2 = u0 + (h2c + (r2 / r1) * h1c) • (u1 - u0)
        + (-(r2 / r1)) • (w1 - u0) := by
      rw [show w2 = w2 - u0 + u0 from (sub_add_cancel w2 u0).symm, h3]
      abel
    exact p23_mem_affineSpan_triple u0 u1 w1 w2 (h2c + (r2 / r1) * h1c) (-(r2 / r1)) hkey

/-- GT-3e: `affGt` over a two-point base is symmetric in the base pair
(the `{w1, w2}` / `{w2, w1}` sets coincide; the Affsign finiteness and sum
witnesses transport along the set equality). -/
private theorem p23_affGt_pair_symm {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGt {u0, u1} {w1, w2}) : v ∈ affGt {u0, u1} {w2, w1} := by
  obtain ⟨f, hfin, hsum, hpos, hone⟩ := hv
  have hset : (({u0, u1} : Set V3) ∪ {w2, w1} : Set V3)
      = (({u0, u1} : Set V3) ∪ {w1, w2} : Set V3) := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hfin2 : (({u0, u1} : Set V3) ∪ {w2, w1}).Finite := by
    rw [hset]; exact hfin
  have hFeq : hfin2.toFinset = hfin.toFinset := Finset.coe_injective
    (by rw [Set.Finite.coe_toFinset, Set.Finite.coe_toFinset hfin, hset])
  refine ⟨f, hfin2, ?_, ?_, ?_⟩
  · rw [hFeq]; exact hsum
  · intro w hw
    rcases (Set.mem_insert_iff).mp hw with h | h
    · rw [h]; exact hpos w2 (by simp)
    · rw [Set.mem_singleton_iff.mp h]; exact hpos w1 (by simp)
  · rw [hFeq]; exact hone

/-- GT-3e: `affGt ⊆ affGe` (same Affsign witness; only the sign condition
weakens). -/
theorem p23_affGt_sub_affGe (s t : Set V3) : affGt s t ⊆ affGe s t := by
  intro x hx
  obtain ⟨f, hfin, hsum, hpos, hone⟩ := hx
  exact ⟨f, hfin, hsum, fun w hw => le_of_lt (hpos w hw), hone⟩

/-- GT-3e: the `affGe`-face split — a fan point whose two base coefficients
are not BOTH strictly positive drops into one of the two one-base fans (the
set-level content of HL's `AFF_GE_AFF_GT_DECOMP` applications,
GRUTOTI.hl:3110-3200; the faces sit in 3-point planes by
`p23_mem_affineSpan_of_affGe`). The dropped base point carries a zero
coefficient in the branch taken, so the 3-point Affsign sums agree with the
4-point ones (`Finset.sum_subset`). -/
private theorem p23_affGe_split {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGe {u0, u1} {w1, w2})
    (h0 : ¬ (v ∈ affGt {u0, u1} {w1, w2})) :
    v ∈ affGe {u0, u1} {w1} ∨ v ∈ affGe {u0, u1} {w2} := by
  obtain ⟨f, hfin, hsum, hpos, hone⟩ := hv
  by_cases hp1 : 0 < f w1
  · by_cases hp2 : 0 < f w2
    · exfalso
      refine h0 ⟨f, hfin, hsum, ?_, hone⟩
      intro w hw
      rcases (Set.mem_insert_iff).mp hw with hw' | hw'
      · rw [hw']; exact hp1
      · rw [Set.mem_singleton_iff.mp hw']; exact hp2
    · -- f w2 = 0: the fan degenerates onto the {w1}-sheet
      left
      have hw2z : f w2 = 0 := le_antisymm (le_of_not_gt hp2) (hpos w2 (by simp))
      have hsub : (({u0, u1} : Set V3) ∪ {w1}) ⊆ ({u0, u1} : Set V3) ∪ {w1, w2} := by
        intro z hz
        rcases (Set.mem_union _ _ _).mp hz with hz | hz
        · exact Set.mem_union_left _ hz
        · refine Set.mem_union_right _ ?_
          rw [Set.mem_insert_iff]; exact Or.inl (Set.mem_singleton_iff.mp hz)
      have hdif : ∀ z ∈ hfin.toFinset \ ((Set.toFinite (({u0, u1} : Set V3) ∪ {w1})).toFinset),
          z = w2 := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
        have h1 : z ∈ ({u0, u1} : Set V3) ∪ {w1, w2} := hfin.mem_toFinset.mp hz1
        have h2 : z ∉ ({u0, u1} : Set V3) ∪ {w1} :=
          fun hh => hz2 ((Set.Finite.mem_toFinset _).mpr hh)
        rcases (Set.mem_union _ _ _).mp h1 with h3 | h3
        · exact absurd (Set.mem_union_left _ h3) h2
        · rcases (Set.mem_insert_iff).mp h3 with h4 | h4
          · exact absurd (Set.mem_union_right _ (by simpa using h4)) h2
          · exact Set.mem_singleton_iff.mp h4
      have hsubF : ((Set.toFinite (({u0, u1} : Set V3) ∪ {w1})).toFinset) ⊆ hfin.toFinset := by
        intro z hz
        refine hfin.mem_toFinset.mpr ?_
        rcases (Set.mem_union _ _ _).mp (Set.Finite.mem_toFinset _ |>.mp hz) with h | h
        · exact Set.mem_union_left _ h
        · refine Set.mem_union_right _ ?_
          rw [Set.mem_insert_iff]; exact Or.inl (Set.mem_singleton_iff.mp h)
      have hsum1 : v = ∑ z ∈ (Set.toFinite (({u0, u1} : Set V3) ∪ {w1})).toFinset, f z • z := by
        rw [hsum, ← Finset.sum_subset hsubF (fun z hz1 hz2 => by
          rw [hdif z (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩)]; simp [hw2z])]
      have hone1 : ∑ z ∈ (Set.toFinite (({u0, u1} : Set V3) ∪ {w1})).toFinset, f z = 1 := by
        rw [← hone]
        exact Finset.sum_subset hsubF (fun z hz1 hz2 => by
          rw [hdif z (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩)]; exact hw2z)

      refine ⟨f, Set.toFinite (({u0, u1} : Set V3) ∪ {w1}), hsum1,
        fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact le_of_lt hp1, hone1⟩
  · -- symmetric branch: f w1 = 0, keep w2
    right
    have hw1z : f w1 = 0 := le_antisymm (le_of_not_gt hp1) (hpos w1 (by simp))
    have hsub : (({u0, u1} : Set V3) ∪ {w2}) ⊆ ({u0, u1} : Set V3) ∪ {w1, w2} := by
      intro z hz
      rcases (Set.mem_union _ _ _).mp hz with hz | hz
      · exact Set.mem_union_left _ hz
      · refine Set.mem_union_right _ ?_
        rw [Set.mem_insert_iff]; exact Or.inr (Set.mem_singleton_iff.mp hz)
    have hdif : ∀ z ∈ hfin.toFinset \ ((Set.toFinite (({u0, u1} : Set V3) ∪ {w2})).toFinset),
        z = w1 := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
      have h1 : z ∈ ({u0, u1} : Set V3) ∪ {w1, w2} := hfin.mem_toFinset.mp hz1
      have h2 : z ∉ ({u0, u1} : Set V3) ∪ {w2} :=
        fun hh => hz2 ((Set.Finite.mem_toFinset _).mpr hh)
      rcases (Set.mem_union _ _ _).mp h1 with h3 | h3
      · exact absurd (Set.mem_union_left _ h3) h2
      · rcases (Set.mem_insert_iff).mp h3 with h4 | h4
        · exact h4
        · exact absurd (Set.mem_union_right _ (by rw [Set.mem_singleton_iff.mp h4]; simp)) h2
    have hsubF : ((Set.toFinite (({u0, u1} : Set V3) ∪ {w2})).toFinset) ⊆ hfin.toFinset := by
      intro z hz
      refine hfin.mem_toFinset.mpr ?_
      rcases (Set.mem_union _ _ _).mp (Set.Finite.mem_toFinset _ |>.mp hz) with h | h
      · exact Set.mem_union_left _ h
      · refine Set.mem_union_right _ ?_
        rw [Set.mem_insert_iff]; exact Or.inr (Set.mem_singleton_iff.mp h)
    refine ⟨f, Set.toFinite (({u0, u1} : Set V3) ∪ {w2}), ?_,
      fun w hw => by rw [Set.mem_singleton_iff.mp hw]; exact hpos w2 (by simp), ?_⟩
    · rw [hsum, ← Finset.sum_subset hsubF (fun z hz1 hz2 => by
        rw [hdif z (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩)]; simp [hw1z])]
    · rw [← hone]
      exact Finset.sum_subset hsubF (fun z hz1 hz2 => by
        rw [hdif z (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩)]; exact hw1z)

/-- GT-3e (HL §D projection/pythagoras argument, GRUTOTI.hl:2669-3090): the
SF-28-narrowed cap sits inside the double `rconeGe` of `mcell2`'s cut. The
forward cone is the monotonicity `d ≥ a`; the reverse cone decomposes `x`
into its axial projection `y = u0 + t•(u1-u0)` and orthogonal remainder —
pythagoras twice, the packing distance `2 ≤ dist u0 u1`, and the forward
condition give `‖y-u1‖ ≥ a·‖x-u1‖`. -/
theorem p23_cap_sub_rconeGe2 {u0 u1 : V3} {r d a : ℝ}
    (h2 : 2 ≤ dist u0 u1) (hr1 : r ≤ 1) (hd : 0 < d) (hda : a ≤ d)
    (ha0 : 0 ≤ a) (ha1 : a < 1) :
    grutotiConicCap u0 u1 r d ⊆ rconeGe u0 u1 a ∩ rconeGe u1 u0 a := by
  intro x hx
  simp only [grutotiConicCap, Set.mem_inter_iff, Metric.mem_closedBall,
    rconeGt, Set.mem_setOf_eq] at hx
  obtain ⟨hxb, hxc⟩ := hx
  have hwn : ‖u1 - u0‖ = dist u0 u1 :=
    (norm_sub_rev u1 u0).trans (dist_eq_norm u0 u1).symm
  have hwn' : ‖u1 - u0‖ = dist u1 u0 := by rw [hwn, dist_comm]
  have hpos : (0:ℝ) < ‖u1 - u0‖ := by rw [hwn]; linarith
  have hX : ‖x - u0‖ ≤ 1 := by
    have h1 : dist x u0 ≤ 1 := le_trans hxb hr1
    rwa [dist_eq_norm] at h1
  refine ⟨?_, ?_⟩
  · -- forward cone: the SF-28 narrowness d ≥ a
    simp only [rconeGe, Set.mem_setOf_eq]
    exact le_trans (mul_le_mul_of_nonneg_left hda
      (mul_nonneg dist_nonneg dist_nonneg)) (le_of_lt hxc)
  · -- reverse cone: the projection/pythagoras argument
    simp only [rconeGe, Set.mem_setOf_eq]
    rw [← inner_eq_dot]
    have hxcw : (0:ℝ) < inner ℝ (x - u0) (u1 - u0) := by
      calc inner ℝ (x - u0) (u1 - u0) = (x - u0) ⬝ᵥ (u1 - u0) := inner_eq_dot _ _
        _ > dist x u0 * dist u1 u0 * d := hxc
        _ ≥ 0 := mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) hd.le
    have hwW : inner ℝ (u1 - u0) (u1 - u0) = ‖u1 - u0‖ * ‖u1 - u0‖ :=
      real_inner_self_eq_norm_mul_norm _
    have hwWpos : (0:ℝ) < inner ℝ (u1 - u0) (u1 - u0) := by rw [hwW]; positivity
    set t : ℝ := inner ℝ (x - u0) (u1 - u0) / inner ℝ (u1 - u0) (u1 - u0) with htdef
    set y : V3 := u0 + t • (u1 - u0) with hydef
    have hdot : inner ℝ (x - y) (u1 - u0) = 0 := by
      have hsub : x - y = (x - u0) - t • (u1 - u0) := by rw [hydef]; abel
      rw [hsub, inner_sub_left, real_inner_smul_left, htdef,
        div_mul_cancel₀ _ hwWpos.ne', sub_self]
    have hAeq : inner ℝ (x - u0) (u1 - u0) = t * (inner ℝ (u1 - u0) (u1 - u0)) := by
      rw [htdef, div_mul_cancel₀ _ hwWpos.ne']
    have htpos : 0 < t := div_pos hxcw hwWpos
    have hny0 : ‖y - u0‖ = t * ‖u1 - u0‖ := by
      rw [hydef, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    have hC : inner ℝ (y - u0) (x - y) = 0 := by
      have hy0 : y - u0 = t • (u1 - u0) := by rw [hydef]; abel
      rw [hy0, real_inner_smul_left, real_inner_comm, hdot, mul_zero]
    have py1 : ‖x - u0‖ ^ 2 = ‖y - u0‖ ^ 2 + ‖x - y‖ ^ 2 := by
      have hsplit : x - u0 = (y - u0) + (x - y) := by rw [hydef]; abel
      rw [hsplit, norm_add_pow_two_real, hC]; ring
    have htu1 : t ≤ 1 := by
      have hcs : inner ℝ (x - u0) (u1 - u0) ≤ ‖x - u0‖ * ‖u1 - u0‖ := by
        have h2 := norm_inner_le_norm (𝕜 := ℝ) (x - u0) (u1 - u0)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt hxcw)] at h2
        exact h2
      have h1 : t * (inner ℝ (u1 - u0) (u1 - u0)) ≤ ‖x - u0‖ * ‖u1 - u0‖ := by
        rwa [hAeq] at hcs
      rw [hwW] at h1
      nlinarith
    have hYge : ‖x - u0‖ ≤ ‖x - u1‖ := by
      have hdx : dist u0 x ≤ 1 := by rw [dist_comm u0 x]; exact le_trans hxb hr1
      have hd1 : (1:ℝ) ≤ dist x u1 := by
        have htri : dist u0 u1 ≤ dist u0 x + dist x u1 := dist_triangle u0 x u1
        linarith [h2, htri, hdx]
      rw [show ‖x - u1‖ = dist x u1 from dist_eq_norm x u1]
      exact le_trans hX hd1
    have hC2 : inner ℝ (y - u1) (x - y) = 0 := by
      have hy1 : y - u1 = (t - 1) • (u1 - u0) := by rw [hydef]; module
      rw [hy1, real_inner_smul_left, real_inner_comm, hdot, mul_zero]
    have py2 : ‖x - u1‖ ^ 2 = ‖y - u1‖ ^ 2 + ‖x - y‖ ^ 2 := by
      have hsplit : x - u1 = (y - u1) + (x - y) := by abel
      rw [hsplit, norm_add_pow_two_real, hC2]; ring
    have hYge' : ‖y - u0‖ ≤ ‖y - u1‖ := by
      have h3 : ‖y - u1‖ ^ 2 - ‖y - u0‖ ^ 2 = ‖x - u1‖ ^ 2 - ‖x - u0‖ ^ 2 := by
        rw [py2, py1]; ring
      have hD : (0:ℝ) ≤ ‖y - u1‖ - ‖y - u0‖ := by
        have e5 : (‖y - u1‖ - ‖y - u0‖) * (‖y - u1‖ + ‖y - u0‖)
            = ‖y - u1‖ ^ 2 - ‖y - u0‖ ^ 2 := by ring
        have hX2 : ‖x - u0‖ ^ 2 ≤ ‖x - u1‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (x - u0), norm_nonneg (x - u1)]) hYge
        nlinarith [e5, h3, hX2, sq_nonneg (‖y - u1‖ - ‖y - u0‖),
          norm_nonneg (y - u0), norm_nonneg (y - u1)]
      linarith
    have ha21 : 0 < 1 - a * a := by nlinarith
    -- forward condition sharpened through the projection: ‖y-u0‖ > a‖x-u0‖
    have hsharp : a * ‖x - u0‖ < ‖y - u0‖ := by
      have h1 : dist x u0 * dist u1 u0 * a < inner ℝ (x - u0) (u1 - u0) := by
        calc dist x u0 * dist u1 u0 * a
            ≤ dist x u0 * dist u1 u0 * d :=
              mul_le_mul_of_nonneg_left hda (mul_nonneg dist_nonneg dist_nonneg)
          _ < inner ℝ (x - u0) (u1 - u0) := by
              rw [inner_eq_dot]; exact hxc
      rw [← hwn', hAeq] at h1
      rw [hwW] at h1
      have hxid : ‖x - u0‖ = dist x u0 := dist_eq_norm x u0
      have hdiv : dist x u0 * a < t * ‖u1 - u0‖ := by
        have e7 : dist x u0 * a * ‖u1 - u0‖ = dist x u0 * ‖u1 - u0‖ * a := by ring
        refine lt_of_mul_lt_mul_right (h := ?_) hpos.le
        rw [e7, mul_assoc t]
        exact h1
      rw [hny0]
      calc a * ‖x - u0‖ = dist x u0 * a := by rw [hxid]; ring
        _ < t * ‖u1 - u0‖ := hdiv
    -- the chain down to a‖x-u1‖ ≤ ‖y-u1‖
    have hchain : a * ‖x - u1‖ ≤ ‖y - u1‖ := by
      have hsq1 : a * a * ‖x - u0‖ ^ 2 < ‖y - u0‖ ^ 2 := by
        have hneg : -‖y - u0‖ < -(a * ‖x - u0‖) := by linarith [hsharp]
        have hnn : (0:ℝ) ≤ a * ‖x - u0‖ := mul_nonneg ha0 (norm_nonneg _)
        have h0 : (a * ‖x - u0‖) ^ 2 < ‖y - u0‖ ^ 2 :=
          sq_lt_sq' (by linarith [hsharp, hnn]) hsharp
        have h1 : (a * ‖x - u0‖) ^ 2 = a * a * ‖x - u0‖ ^ 2 := by ring
        linarith
      have hYge2 : ‖y - u0‖ ^ 2 ≤ ‖y - u1‖ ^ 2 :=
        sq_le_sq' (by exact le_trans (neg_nonpos.mpr (norm_nonneg (y - u1))) (norm_nonneg (y - u0))) hYge'
      have hsub : a * a * ‖x - y‖ ^ 2 < (1 - a * a) * ‖y - u1‖ ^ 2 := by
        have e1 : a * a * ‖x - u0‖ ^ 2
            = a * a * ‖y - u0‖ ^ 2 + a * a * ‖x - y‖ ^ 2 := by rw [py1]; ring
        have e4 : (1 - a * a) * ‖y - u0‖ ^ 2 ≤ (1 - a * a) * ‖y - u1‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hYge2 ha21.le
        have e2 : (1 - a * a) * ‖y - u0‖ ^ 2 = ‖y - u0‖ ^ 2 - a * a * ‖y - u0‖ ^ 2 := by ring
        have e3 : (1 - a * a) * ‖y - u1‖ ^ 2 = ‖y - u1‖ ^ 2 - a * a * ‖y - u1‖ ^ 2 := by ring
        linarith
      have hfin : (a * ‖x - u1‖) ^ 2 < ‖y - u1‖ ^ 2 := by
        have e5 : a * a * ‖x - u1‖ ^ 2
            = a * a * ‖y - u1‖ ^ 2 + a * a * ‖x - y‖ ^ 2 := by rw [py2]; ring
        have e6 : a * a * ‖y - u1‖ ^ 2 + (1 - a * a) * ‖y - u1‖ ^ 2 = ‖y - u1‖ ^ 2 := by ring
        have h7 : (a * ‖x - u1‖) ^ 2 = a * a * ‖x - u1‖ ^ 2 := by ring
        linarith
      by_contra hcc
      have hlt : ‖y - u1‖ < a * ‖x - u1‖ := lt_of_not_ge hcc
      refine absurd hfin (not_lt.mpr (le_of_lt (sq_lt_sq'
        (by linarith [norm_nonneg (a * ‖x - u1‖), norm_nonneg (y - u1), hlt]) hlt)))
    -- assemble: inner (x-u1) (u0-u1) = ‖y-u1‖·‖u1-u0‖ ≥ a‖x-u1‖·‖u1-u0‖
    have hdott : inner ℝ (x - u1) (u0 - u1) = ‖y - u1‖ * ‖u1 - u0‖ := by
      have hsplit : x - u1 = (y - u1) + (x - y) := by abel
      have hC3 : inner ℝ (x - y) (u0 - u1) = 0 := by
        rw [show (u0 - u1) = -(u1 - u0) from by abel, inner_neg_right, hdot, neg_zero]
      have hy1 : y - u1 = (t - 1) • (u1 - u0) := by rw [hydef]; module
      rw [hsplit, inner_add_left, hC3, add_zero, hy1, real_inner_smul_left,
        show (u0 - u1) = -(u1 - u0) from by abel, inner_neg_right, hwW,
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : (t:ℝ) - 1 ≤ 0)]
      ring
    have hfin2 : ‖x - u1‖ * ‖u1 - u0‖ * a ≤ ‖y - u1‖ * ‖u1 - u0‖ := by
      calc ‖x - u1‖ * ‖u1 - u0‖ * a = a * ‖x - u1‖ * ‖u1 - u0‖ := by ring
        _ ≤ ‖y - u1‖ * ‖u1 - u0‖ := mul_le_mul_of_nonneg_right hchain (norm_nonneg _)
    show inner ℝ (x - u1) (u0 - u1) ≥ dist x u1 * dist u0 u1 * a
    rw [← hwn, hdott, show dist x u1 = ‖x - u1‖ from dist_eq_norm x u1]
    exact hfin2
/-- GT-3e: the wedge-volume identity in the exact shape the k = 2/3/4 arms
consume — the `affGe` fan over two off-axis points intersected with the
region cap measures `vol D · dihV/2π`. Bridge (HL WEDGE_LUNE +
VOLUME_CONIC_CAP_WEDGE, GRUTOTI.hl:3091-3208/3356-3420): `wedge = affGt`
(LuneVolume `wedge_eq_affGt`), the `affGe`-faces drop into 3-point planes
(`p23_affGe_split` + `p23_mem_affineSpan_of_affGe`, null by
`p23_coplanar_affineSpan_null`), the boundary cases `azim ∈ {0, π}` put `w2`
in the `w1`-plane (`p23_mem_plane_of_azim_eq`), and the two open azimuth
ranges split on `azim_dihv_same` / `AZIM_COMPL_EXT` + `azim_dihv_compl`
against `volumeConicCapWedge`; the outer-measure sandwich needs no
measurability of the `Affsign` fan. -/
theorem p23_vol_D_inter_affGe (u0 u1 w1 w2 : V3) (r d : ℝ)
    (hr : 0 < r) (hd : 0 < d) (hd1 : d < 1)
    (hc1 : ¬ Collinear3 u0 u1 w1) (hc2 : ¬ Collinear3 u0 u1 w2)
    (hpl : w2 ∉ (affineSpan ℝ ({u0, u1, w1} : Set V3))) :
    volume.real ((affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d)
      = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
  have hne : u0 ≠ u1 := fun hcc => hc1 (by rw [hcc]; exact collinear3_of_eq rfl)
  have hθ0 : azim u0 u1 w1 w2 ≠ 0 :=
    fun hcc => hpl (p23_mem_plane_of_azim_eq hne hc1 hc2 (Or.inl hcc))
  have hθπ : azim u0 u1 w1 w2 ≠ Real.pi :=
    fun hcc => hpl (p23_mem_plane_of_azim_eq hne hc1 hc2 (Or.inr hcc))
  -- the two face planes are null (3-point spans; the triple is coplanar)
  have hP1 : volume ((grutotiConicCap u0 u1 r d) ∩
      ((affineSpan ℝ ({u0, u1, w1} : Set V3)) : Set V3)) = 0 :=
    p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 w1) Set.inter_subset_right
  have hP2 : volume ((grutotiConicCap u0 u1 r d) ∩
      ((affineSpan ℝ ({u0, u1, w2} : Set V3)) : Set V3)) = 0 :=
    p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 w2) Set.inter_subset_right
  -- D is finitely volumed (closedBall of radius r)
  have hDfin : volume (grutotiConicCap u0 u1 r d ∩
      (affGe {u0, u1} {w1, w2} : Set V3)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun z hz =>
      grutoti_cap_subset_closedBall u0 u1 r d hz.1) measure_closedBall_lt_top
  have hDfin' : volume (grutotiConicCap u0 u1 r d ∩ (wedge u0 u1 w1 w2)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun z hz =>
      grutoti_cap_subset_closedBall u0 u1 r d hz.1) measure_closedBall_lt_top
  have hDfin2 : volume (grutotiConicCap u0 u1 r d ∩ (wedge u0 u1 w2 w1)) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun z hz =>
      grutoti_cap_subset_closedBall u0 u1 r d hz.1) measure_closedBall_lt_top
  rcases lt_or_ge (azim u0 u1 w1 w2) Real.pi with hθ | hθ
  · -- 0 < azim < π: the fan IS the open wedge up to the two null faces
    have hθpos : 0 < azim u0 u1 w1 w2 :=
      lt_of_le_of_ne (azim_nonneg u0 u1 w1 w2) (Ne.symm hθ0)
    have hwmem : ∀ z : V3, z ∈ affGt {u0, u1} {w1, w2} → z ∈ wedge u0 u1 w1 w2 :=
      fun z hz => Eq.subset (wedge_eq_affGt hc1 hc2 hθpos hθ).symm hz
    have hsub : (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3)) ⊆
        (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w1 w2) ∪
        ((grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪
        (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3)))) := by
      rintro z ⟨hzD, hzL⟩
      by_cases hzgt : z ∈ affGt {u0, u1} {w1, w2}
      · exact Set.mem_union_left _ (Set.mem_inter hzD (hwmem z hzgt))
      · rcases p23_affGe_split hzL hzgt with h | h
        · exact Set.mem_union_right _ (Set.mem_union_left _
            (Set.mem_inter hzD (p23_mem_affineSpan_of_affGe h)))
        · exact Set.mem_union_right _ (Set.mem_union_right _
            (Set.mem_inter hzD (p23_mem_affineSpan_of_affGe h)))
    have hAB : volume (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3))
        ≤ volume (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w1 w2) := by
      have hBC0 : volume ((grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪
          (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3)))) = 0 := by
        have hle := measure_union_le (μ := volume)
          (s := (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))))
          (t := (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3))))
        rw [hP1, hP2, add_zero] at hle
        exact le_antisymm hle (by simp)
      refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
      rw [hBC0, add_zero]
    have hBA : volume (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w1 w2)
        ≤ volume (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3)) := by
      have hsub2 : (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w1 w2) ⊆
          (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3)) := by
        rintro z ⟨hzD, hzw⟩
        refine Set.mem_inter hzD (p23_affGt_sub_affGe {u0, u1} {w1, w2} ?_)
        rw [← wedge_eq_affGt hc1 hc2 hθpos hθ]
        exact hzw
      exact measure_mono hsub2
    have hsame : volume.real (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w1 w2)
        = volume.real (grutotiConicCap u0 u1 r d) * azim u0 u1 w1 w2 / (2 * Real.pi) :=
      volumeConicCapWedge u0 u1 w1 w2 r d hd hc1 hc2
    have hdihv : azim u0 u1 w1 w2 = dihV u0 u1 w1 w2 := azim_dihv_same hc1 hc2 hθ
    have hvolL : volume.real ((affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d)
        = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
      have e1 := ENNReal.toReal_le_toReal (ne_of_lt hDfin) (ne_of_lt hDfin') |>.2 hAB
      have e2 := ENNReal.toReal_le_toReal (ne_of_lt hDfin') (ne_of_lt hDfin) |>.2 hBA
      have e3 := hsame
      rw [hdihv] at e3
      rw [Set.inter_comm]
      rw [Measure.real_def] at e3 ⊢
      linarith
    exact hvolL
  · -- π < azim < 2π: the complementary wedge (w2, w1)
    have hθ' : azim u0 u1 w2 w1 = 2 * Real.pi - azim u0 u1 w1 w2 := by
      rw [AZIM_COMPL_EXT u0 u1 w1 w2, if_neg hθ0]
    have hθ'pos : 0 < azim u0 u1 w2 w1 := by
      have h1 := azim_lt_two_pi u0 u1 w1 w2
      rw [hθ']; linarith
    have hθgt : Real.pi < azim u0 u1 w1 w2 := lt_of_le_of_ne hθ (Ne.symm hθπ)
    have hθ'lt : azim u0 u1 w2 w1 < Real.pi := by
      rw [hθ']; linarith [hθgt]
    have hwmem : ∀ z : V3, z ∈ affGt {u0, u1} {w1, w2} → z ∈ wedge u0 u1 w2 w1 := by
      intro z hz
      have h2' : z ∈ affGt {u0, u1} {w2, w1} := p23_affGt_pair_symm hz
      exact Eq.subset (wedge_eq_affGt hc2 hc1 hθ'pos hθ'lt).symm h2'
    have hsub : (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3)) ⊆
        (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w2 w1) ∪
        ((grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪
        (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3)))) := by
      rintro z ⟨hzD, hzL⟩
      by_cases hzgt : z ∈ affGt {u0, u1} {w1, w2}
      · exact Set.mem_union_left _ (Set.mem_inter hzD (hwmem z hzgt))
      · rcases p23_affGe_split hzL hzgt with h | h
        · exact Set.mem_union_right _ (Set.mem_union_left _
            (Set.mem_inter hzD (p23_mem_affineSpan_of_affGe h)))
        · exact Set.mem_union_right _ (Set.mem_union_right _
            (Set.mem_inter hzD (p23_mem_affineSpan_of_affGe h)))
    have hAB : volume (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3))
        ≤ volume (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w2 w1) := by
      have hBC0 : volume ((grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))) ∪
          (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3)))) = 0 := by
        have hle := measure_union_le (μ := volume)
          (s := (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w1} : Set V3))))
          (t := (grutotiConicCap u0 u1 r d ∩ (affineSpan ℝ ({u0, u1, w2} : Set V3))))
        rw [hP1, hP2, add_zero] at hle
        exact le_antisymm hle (by simp)
      refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
      rw [hBC0, add_zero]
    have hBA : volume (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w2 w1)
        ≤ volume (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3)) := by
      have hsub2 : (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w2 w1) ⊆
          (grutotiConicCap u0 u1 r d ∩ (affGe {u0, u1} {w1, w2} : Set V3)) := by
        rintro z ⟨hzD, hzw⟩
        refine Set.mem_inter hzD (p23_affGt_sub_affGe {u0, u1} {w1, w2}
          (@p23_affGt_pair_symm u0 u1 w2 w1 z
            (Eq.subset (wedge_eq_affGt hc2 hc1 hθ'pos hθ'lt) hzw)))
      exact measure_mono hsub2
    have hsame : volume.real (grutotiConicCap u0 u1 r d ∩ wedge u0 u1 w2 w1)
        = volume.real (grutotiConicCap u0 u1 r d) * azim u0 u1 w2 w1 / (2 * Real.pi) :=
      volumeConicCapWedge u0 u1 w2 w1 r d hd hc2 hc1
    have hdihv : dihV u0 u1 w1 w2 = 2 * Real.pi - azim u0 u1 w1 w2 := by
      linarith [azim_dihv_compl hc1 hc2 hθ]
    have hvolL : volume.real ((affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d)
        = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
      have e1 := ENNReal.toReal_le_toReal (ne_of_lt hDfin) (ne_of_lt hDfin2) |>.2 hAB
      have e2 := ENNReal.toReal_le_toReal (ne_of_lt hDfin2) (ne_of_lt hDfin) |>.2 hBA
      have e3 := hsame
      rw [hθ', ← hdihv] at e3
      rw [Set.inter_comm]
      rw [Measure.real_def] at e3 ⊢
      linarith
    exact hvolL

/-! ## GT-3f lane: the k = 2/3/4 arm-closing kit (2026-10-08) -/

/-- GT-3f: the two-tip fan sits in the four-point affine span (the `affGe ⊆
affine hull` pattern for `mcell2`'s cut, feeding the coplanarity chase). -/
theorem p23_affGe_mem_affineSpan2 {u0 u1 w1 w2 v : V3}
    (hv : v ∈ affGe {u0, u1} {w1, w2}) :
    v ∈ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) := by
  obtain ⟨f, hfin, hsum, -, hone⟩ := hv
  have hS : ∀ z ∈ hfin.toFinset, z ∈ ({u0, u1, w1, w2} : Set V3) := by
    intro z hz
    rcases hfin.mem_toFinset.mp hz with hz' | hz'
    · rcases (Set.mem_insert_iff).mp hz' with h1 | h1
      · simp only [Set.mem_insert_iff]; exact Or.inl h1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inl h1)
    · rcases (Set.mem_insert_iff).mp hz' with h1 | h1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inr (Or.inl h1))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inr (Or.inr h1))
  have h0 : u0 ∈ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) := mem_affineSpan (k := ℝ) (by simp)
  have hd : ∀ z ∈ ({u0, u1, w1, w2} : Set V3), (z - u0 : V3) ∈
      (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)).direction :=
    fun z hz => AffineSubspace.vsub_mem_direction (mem_affineSpan (k := ℝ) hz) h0
  have key : v - u0 = ∑ z ∈ hfin.toFinset, f z • (z - u0) := by
    calc v - u0 = (∑ z ∈ hfin.toFinset, f z • z) - (∑ z ∈ hfin.toFinset, f z) • u0 := by
          rw [← hsum, hone, one_smul]
        _ = ∑ z ∈ hfin.toFinset, (f z • z - f z • u0) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        _ = ∑ z ∈ hfin.toFinset, f z • (z - u0) := by
          exact Finset.sum_congr rfl fun z _ => (smul_sub (f z) z u0).symm
  have hv2 : ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) ∈
      (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) :=
    AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.sum_mem _ fun z hz => Submodule.smul_mem _ _ (hd z (hS z hz))) h0
  rw [show ((∑ z ∈ hfin.toFinset, f z • (z - u0)) +ᵥ u0) = v from by
    rw [vadd_eq_add, add_comm, ← key]; simp] at hv2
  exact hv2

/-- GT-3f: non-nullness of a set inside the four-point hull forces the
quartet's non-degeneracy facts consumed by the wedge helper — the three
coplanar collapses (w1 on the axis, w2 on the axis, w2 in the w1-plane) all
trap the hull in a three-point affine span, hence null. -/
theorem p23_quartet_nondeg {u0 u1 w1 w2 : V3} {T : Set V3} (hu01 : u0 ≠ u1)
    (hT : T ⊆ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3))) (hne : volume T ≠ 0) :
    ¬Collinear3 u0 u1 w1 ∧ ¬Collinear3 u0 u1 w2 ∧ w1 ≠ w2 ∧
      w2 ∉ (affineSpan ℝ ({u0, u1, w1} : Set V3)) := by
  have hcop : ¬ Coplanar ℝ ({u0, u1, w1, w2} : Set V3) := fun hcp =>
    hne (p23_coplanar_affineSpan_null hcp hT)
  have hsubW2 : Collinear3 u0 u1 w1 → ({u0, u1, w1, w2} : Set V3) ⊆
      ((affineSpan ℝ ({u0, u1, w2} : Set V3) : Set V3)) := by
    intro hcl z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact mem_affineSpan (k := ℝ) (by simp)
    · exact mem_affineSpan (k := ℝ) (by simp)
    · obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hu01)).mp hcl
      exact p23_mem_affineSpan_triple u0 u1 w2 z c 0 (by
        rw [show z = u0 + (z - u0) from by abel, hc]; module)
    · exact mem_affineSpan (k := ℝ) (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcl
    exact hcop (Coplanar.subset (hsubW2 hcl) (p23_coplanar_affineSpan_triple u0 u1 w2))
  · intro hcl
    have hsub : ({u0, u1, w1, w2} : Set V3) ⊆
        ((affineSpan ℝ ({u0, u1, w1} : Set V3) : Set V3)) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hu01)).mp hcl
        exact p23_mem_affineSpan_triple u0 u1 w1 z c 0 (by
          rw [show z = u0 + (z - u0) from by abel, hc]; module)
    exact hcop (Coplanar.subset hsub (p23_coplanar_affineSpan_triple u0 u1 w1))
  · intro hww
    have hsub : ({u0, u1, w1, w2} : Set V3) ⊆
        ((affineSpan ℝ ({u0, u1, w1} : Set V3) : Set V3)) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · rw [hww]; exact mem_affineSpan (k := ℝ) (by simp)
    exact hcop (Coplanar.subset hsub (p23_coplanar_affineSpan_triple u0 u1 w1))
  · intro hmem
    have hsub : ({u0, u1, w1, w2} : Set V3) ⊆
        ((affineSpan ℝ ({u0, u1, w1} : Set V3) : Set V3)) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact mem_affineSpan (k := ℝ) (by simp)
      · exact hmem
    exact hcop (Coplanar.subset hsub (p23_coplanar_affineSpan_triple u0 u1 w1))

/-- GT-3f: the angle monotonicity behind HL §E/§F's cone case — for `t ≤ 0`
(the negative `u1`-coefficient of a fan point), `t • e + v` makes a wider
angle with the axis `e` than `v` itself: the normalized projection
`(w · e)/‖w‖` can only drop. The identity
`(v·e)²‖t e + v‖² − (v·e + t(e·e))²‖v‖² = (−t)(2v·e + t(e·e))((e·e)‖v‖² − (v·e)²)`
(Cauchy–Schwarz on the last factor) does the work. -/
private theorem p23_angleMono {e v : V3} {t : ℝ} (hve : 0 < inner ℝ v e)
    (hu : t • e + v ≠ 0) (ht : t ≤ 0) :
    inner ℝ (t • e + v) e / ‖t • e + v‖ ≤ inner ℝ v e / ‖v‖ := by
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0] at hve
    simp at hve
  have hvp : (0:ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
  have hup : (0:ℝ) < ‖t • e + v‖ := norm_pos_iff.mpr hu
  have hB0 : 0 ≤ inner ℝ e e := real_inner_self_nonneg
  have hue : inner ℝ (t • e + v) e = inner ℝ v e + t * inner ℝ e e := by
    rw [inner_add_left, real_inner_smul_left]; ring
  have hDu : inner ℝ (t • e + v) (t • e + v)
      = inner ℝ v v + 2 * t * inner ℝ v e + t * t * inner ℝ e e := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm e v]
    ring
  by_cases huepos : 0 < inner ℝ (t • e + v) e
  · -- cross-multiply route
    have hcs : 0 ≤ inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e := by
      have h1 := norm_inner_le_norm (𝕜 := ℝ) v e
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      have hee : inner ℝ e e = ‖e‖ * ‖e‖ := real_inner_self_eq_norm_mul_norm e
      have hsq2 : inner ℝ v e * inner ℝ v e ≤ (‖v‖ * ‖e‖) * (‖v‖ * ‖e‖) := by
        nlinarith [h1a, h1b]
      rw [hee]
      nlinarith [hsq2, norm_nonneg v, norm_nonneg e]
    have h2p : (0:ℝ) < 2 * inner ℝ v e + t * inner ℝ e e := by
      rw [hue] at huepos; linarith
    have hrhs : (0:ℝ) ≤ (-t) * (2 * inner ℝ v e + t * inner ℝ e e)
        * (inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr ht) (le_of_lt h2p)) hcs
    have hkey : (inner ℝ v e * inner ℝ v e) * (‖t • e + v‖ * ‖t • e + v‖)
        - (inner ℝ v e + t * inner ℝ e e) * (inner ℝ v e + t * inner ℝ e e) * (‖v‖ * ‖v‖)
        = (-t) * (2 * inner ℝ v e + t * inner ℝ e e)
          * (inner ℝ e e * (‖v‖ * ‖v‖) - inner ℝ v e * inner ℝ v e) := by
      nlinarith [hDu, real_inner_self_eq_norm_mul_norm (t • e + v),
        real_inner_self_eq_norm_mul_norm v, hue]
    have hs2 : (inner ℝ v e + t * inner ℝ e e) * (inner ℝ v e + t * inner ℝ e e)
        * (‖v‖ * ‖v‖) ≤ (inner ℝ v e * inner ℝ v e) * (‖t • e + v‖ * ‖t • e + v‖) := by
      linarith [hkey, hrhs]
    have hfinal : (inner ℝ v e + t * inner ℝ e e) * ‖v‖
        ≤ inner ℝ v e * ‖t • e + v‖ := by
      by_contra hcon
      have hlt2 : inner ℝ v e * ‖t • e + v‖
          < (inner ℝ v e + t * inner ℝ e e) * ‖v‖ := lt_of_not_ge hcon
      have hp1 : 0 ≤ inner ℝ v e * ‖t • e + v‖ :=
        mul_nonneg hve.le (norm_nonneg _)
      have hp2 : 0 < (inner ℝ v e + t * inner ℝ e e) * ‖v‖ := by
        have := huepos; rw [hue] at this; exact mul_pos this hvp
      have hsq := sq_lt_sq' (by linarith) hlt2
      rw [sq, sq] at hsq
      have e1 : (inner ℝ v e * ‖t • e + v‖) * (inner ℝ v e * ‖t • e + v‖)
          = (inner ℝ v e * inner ℝ v e) * (‖t • e + v‖ * ‖t • e + v‖) := by ring
      have e2 : ((inner ℝ v e + t * inner ℝ e e) * ‖v‖)
          * ((inner ℝ v e + t * inner ℝ e e) * ‖v‖)
          = ((inner ℝ v e + t * inner ℝ e e) * (inner ℝ v e + t * inner ℝ e e))
            * (‖v‖ * ‖v‖) := by ring
      rw [e1, e2] at hsq
      linarith [hkey, hrhs, hsq]
    rw [hue]
    refine (div_le_iff₀ hup).mpr ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hvp]
    exact hfinal
  · -- the killed branch: the projection is nonpositive, the target positive
    refine le_trans ?_ (le_of_lt (div_pos hve hvp))
    rw [div_le_iff₀ hup]
    linarith [hue]

/-- GT-3f (HL §E/§F fan∩cap ⊆ hull): a point of the `affGe {u0,u1} {w1,w2}`
fan that lies in the cap `D` lies in the hull of the four points, given the
SF-28 narrowness pair — the far-face plane `{u1,w1,w2}` stays at distance
≥ r from `u0` (face-距离径向排除), and the cut segment `conv {w1,w2}` sits
outside the strict cone `rconeGt u0 u1 d` (Cauchy–Schwarz 锥单调 via
`p23_angleMono`). The Affsign coefficients split on the signs of the two
base coefficients: nonnegative both — a convex combination outright;
negative `u0`-coefficient — the rescaled point lands on the far-face plane
so the cap's `dist ≤ r` dies; negative `u1`-coefficient — the angle chain
`g(x) ≤ g(scaled tip) = g(tip) ≤ d` dies against the cap's `g(x) > d`. -/
private theorem p23_fan_cap_sub_hull4 {u0 u1 w1 w2 : V3} {r d : ℝ}
    (hr : 0 < r) (hd : 0 < d)
    (hc1 : ¬ Collinear3 u0 u1 w1) (hc2 : ¬ Collinear3 u0 u1 w2) (hw12 : w1 ≠ w2)
    (hface : ∀ z ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)), r ≤ dist u0 z)
    (hcone : ∀ z ∈ convexHull ℝ ({w1, w2} : Set V3), z ∉ rconeGt u0 u1 d)
    {x : V3} (hxfan : x ∈ affGe {u0, u1} {w1, w2})
    (hxcap : x ∈ grutotiConicCap u0 u1 r d) :
    x ∈ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
  have hu01 : u0 ≠ u1 := fun h => hc1 (by rw [h]; exact collinear3_of_eq rfl)
  have hplane : u0 ∉ (affineSpan ℝ ({u1, w1, w2} : Set V3)) := by
    intro hm
    have h0 := hface u0 hm
    rw [dist_self] at h0
    exact absurd h0 (not_le.mpr hr)
  have hu0w1 : u0 ≠ w1 := fun h =>
    hplane (by rw [h]; exact mem_affineSpan (k := ℝ) (by simp))
  have hu0w2 : u0 ≠ w2 := fun h =>
    hplane (by rw [h]; exact mem_affineSpan (k := ℝ) (by simp))
  have hu1w1 : u1 ≠ w1 := by
    intro h
    refine hc1 ?_
    rw [h]
    exact (collinear3_iff_smul (v := u0) (w := w1) (w1 := w1)
      (Ne.symm hu0w1)).mpr ⟨1, (one_smul ℝ (w1 - u0)).symm⟩
  have hu1w2 : u1 ≠ w2 := by
    intro h
    refine hc2 ?_
    rw [h]
    exact (collinear3_iff_smul (v := u0) (w := w2) (w1 := w2)
      (Ne.symm hu0w2)).mpr ⟨1, (one_smul ℝ (w2 - u0)).symm⟩
  obtain ⟨f, hfin, hsum, hfpos, hone⟩ := hxfan
  have hFeq : hfin.toFinset = ({u0, u1, w1, w2} : Finset V3) := by
    refine Finset.ext fun z => ?_
    rw [Set.Finite.mem_toFinset]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [hFeq] at hsum hone
  have hxv : x = f u0 • u0 + f u1 • u1 + f w1 • w1 + f w2 • w2 := by
    rw [hsum, show ({u0, u1, w1, w2} : Finset V3)
      = insert u0 (insert u1 (insert w1 ({w2} : Finset V3))) from rfl,
      Finset.sum_insert (by simp [hu01, hu0w1, hu0w2]),
      Finset.sum_insert (by simp [hu1w1, hu1w2]),
      Finset.sum_insert (by simp [hw12]), Finset.sum_singleton]
    abel
  have hone4 : f u0 + f u1 + f w1 + f w2 = 1 := by
    rw [← hone, show ({u0, u1, w1, w2} : Finset V3)
      = insert u0 (insert u1 (insert w1 ({w2} : Finset V3))) from rfl,
      Finset.sum_insert (by simp [hu01, hu0w1, hu0w2]),
      Finset.sum_insert (by simp [hu1w1, hu1w2]),
      Finset.sum_insert (by simp [hw12]), Finset.sum_singleton]
    ring
  have hs2p : 0 ≤ f w1 := hfpos w1 (by simp)
  have hs3p : 0 ≤ f w2 := hfpos w2 (by simp)
  by_cases ht0 : 0 ≤ f u0
  · by_cases ht1 : 0 ≤ f u1
    · -- both base coefficients nonnegative: outright convex combination
      have hxc : f u0 • u0 + f u1 • u1 + f w1 • w1 + f w2 • w2
          ∈ convexHull ℝ ({u0, u1, w1, w2} : Set V3) := by
        rw [CONVEX_HULL_4 u0 u1 w1 w2]
        simp only [Set.mem_setOf_eq]
        exact ⟨f u0, f u1, f w1, f w2, ht0, ht1, hs2p, hs3p, hone4, rfl⟩
      rwa [← hxv] at hxc
    · -- u1-coefficient negative: the cone-monotonicity case
      have hxball : dist x u0 ≤ r := by
        simp only [grutotiConicCap, Set.mem_inter_iff, Metric.mem_closedBall,
          rconeGt, Set.mem_setOf_eq] at hxcap
        exact hxcap.1
      have hcgt : dist x u0 * dist u1 u0 * d < inner ℝ (x - u0) (u1 - u0) := by
        simp only [grutotiConicCap, Set.mem_inter_iff, Metric.mem_closedBall,
          rconeGt, Set.mem_setOf_eq] at hxcap
        rw [← inner_eq_dot] at hxcap
        exact hxcap.2
      have hdotpos : (0:ℝ) < inner ℝ (x - u0) (u1 - u0) :=
        lt_of_le_of_lt (mul_nonneg (mul_nonneg dist_nonneg dist_nonneg) hd.le) hcgt
      have hxu0ne : x - u0 ≠ 0 := by
        intro h0
        rw [h0] at hdotpos
        simp at hdotpos
      have hsub : x - u0
          = f u1 • (u1 - u0) + f w1 • (w1 - u0) + f w2 • (w2 - u0) := by
        rw [hxv, show f u0 = 1 - (f u1 + f w1 + f w2) from by linarith]
        module
      by_cases hl0 : f w1 + f w2 = 0
      · -- both tips zero: x sits behind u0 on the axis, cone condition dies
        have hs2z : f w1 = 0 := by have := hs2p; linarith
        have hs3z : f w2 = 0 := by have := hs3p; linarith
        have hsub0 : x - u0 = f u1 • (u1 - u0) := by rw [hsub, hs2z, hs3z]; simp
        have hB0 : 0 ≤ inner ℝ (u1 - u0) (u1 - u0) := real_inner_self_nonneg
        have hnB : (0:ℝ) ≤ -(f u1) * inner ℝ (u1 - u0) (u1 - u0) := by
          nlinarith [hB0, lt_of_not_ge ht1]
        have h1 : inner ℝ (x - u0) (u1 - u0)
            = f u1 * inner ℝ (u1 - u0) (u1 - u0) := by
          rw [hsub0, real_inner_smul_left]
        have hcontra : (0:ℝ) < 0 := by linarith [h1, hdotpos, hnB]
        exact absurd hcontra (by norm_num)
      · have hlam : (0:ℝ) < f w1 + f w2 := lt_of_le_of_ne
          (add_nonneg hs2p hs3p) (Ne.symm hl0)
        obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = f w1 + f w2 := ⟨_, rfl⟩
        have hlampos : (0:ℝ) < lam := hlamdef ▸ hlam
        have hl0' : lam ≠ 0 := ne_of_gt hlampos
        set z : V3 := (f w1 / lam) • w1 + (f w2 / lam) • w2 with hzdef
        -- z on the cut segment
        have hab : f w1 / lam + f w2 / lam = 1 := by
          have hl2 : f w1 + f w2 ≠ 0 := by rw [← hlamdef]; exact hl0'
          rw [hlamdef]
          field_simp [hl2]
        have hpt : (f w1 / lam) • w1 + (f w2 / lam) • w2 = z := by
          rw [hzdef]
        have hzconv : z ∈ convexHull ℝ ({w1, w2} : Set V3) := by
          rw [convexHull_pair]
          exact ⟨f w1 / lam, f w2 / lam, div_nonneg hs2p (le_of_lt hlampos),
            div_nonneg hs3p (le_of_lt hlampos), hab, hpt⟩
        -- x - u0 = f u1 • e + lam • (z - u0)
        have hR : lam • (z - u0) = f w1 • (w1 - u0) + f w2 • (w2 - u0) := by
          rw [hzdef, smul_sub, smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ (f w1) hl0', mul_div_cancel₀ (f w2) hl0', hlamdef]
          module
        have hsubz : x - u0 = f u1 • (u1 - u0) + lam • (z - u0) := by
          rw [hsub, hR]
          abel
        -- the angle chain
        have h2 : inner ℝ (lam • (z - u0)) (u1 - u0)
            = inner ℝ (x - u0) (u1 - u0)
              - f u1 * inner ℝ (u1 - u0) (u1 - u0) := by
          simp only [hsubz, real_inner_smul_left, inner_add_left]
          ring
        have hB0 : 0 ≤ inner ℝ (u1 - u0) (u1 - u0) := real_inner_self_nonneg
        have hnB : (0:ℝ) ≤ -(f u1) * inner ℝ (u1 - u0) (u1 - u0) := by
          nlinarith [hB0, lt_of_not_ge ht1]
        have hvdot : (0:ℝ) < inner ℝ (lam • (z - u0)) (u1 - u0) := by
          rw [h2]; linarith
        have hvne : f u1 • (u1 - u0) + lam • (z - u0) ≠ 0 := by
          intro h0
          rw [← hsubz] at h0
          exact hxu0ne h0
        have hmono := p23_angleMono (e := u1 - u0) (v := lam • (z - u0))
          (t := f u1) hvdot hvne (le_of_lt (lt_of_not_ge ht1))
        -- scale invariance: g(scaled tip direction) = g(tip direction)
        have hscale : inner ℝ (lam • (z - u0)) (u1 - u0) / ‖lam • (z - u0)‖
            = inner ℝ (z - u0) (u1 - u0) / ‖z - u0‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlampos,
            real_inner_smul_left, mul_div_mul_left _ _ hl0']
        -- the cap's strict cone condition, divided by ‖x - u0‖
        have hxu0p : (0:ℝ) < ‖x - u0‖ := norm_pos_iff.mpr hxu0ne
        have hcapdiv : dist u1 u0 * d
            < inner ℝ (x - u0) (u1 - u0) / ‖x - u0‖ := by
          have hdx : dist x u0 = ‖x - u0‖ := dist_eq_norm x u0
          have hdu : dist u1 u0 = ‖u1 - u0‖ := dist_eq_norm u1 u0
          rw [hdx, hdu] at hcgt
          rw [lt_div_iff₀ hxu0p, hdu]
          nlinarith [hcgt, norm_nonneg (x - u0)]
        -- the cut segment sits outside the strict cone
        have hznd : z ∉ rconeGt u0 u1 d := hcone z hzconv
        by_cases hz0 : ‖z - u0‖ = 0
        · -- z = u0: x on the axis behind u0 again
          have hz0' : z - u0 = 0 := norm_eq_zero.mp hz0
          have hsub0 : x - u0 = f u1 • (u1 - u0) := by rw [hsubz, hz0']; simp
          have h1 : inner ℝ (x - u0) (u1 - u0)
              = f u1 * inner ℝ (u1 - u0) (u1 - u0) := by
            rw [hsub0, real_inner_smul_left]
          have hcontra : (0:ℝ) < 0 := by linarith [h1, hdotpos, hnB]
          exact absurd hcontra (by norm_num)
        · have hzup : (0:ℝ) < ‖z - u0‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
          have hzconed : (z - u0) ⬝ᵥ (u1 - u0) ≤ dist z u0 * dist u1 u0 * d := by
            simp only [rconeGt, Set.mem_setOf_eq] at hznd
            exact le_of_not_gt hznd
          have hzdiv : inner ℝ (z - u0) (u1 - u0) / ‖z - u0‖ ≤ dist u1 u0 * d := by
            have hdz : dist z u0 = ‖z - u0‖ := dist_eq_norm z u0
            rw [inner_eq_dot, div_le_iff₀ hzup]
            rw [hdz, mul_assoc] at hzconed
            calc (z - u0) ⬝ᵥ (u1 - u0) ≤ ‖z - u0‖ * (dist u1 u0 * d) := hzconed
              _ = (dist u1 u0 * d) * ‖z - u0‖ := by ring
          rw [← hsubz, hscale] at hmono
          linarith
  · -- u0-coefficient negative: the far-face case
    have hs : (0:ℝ) < 1 - f u0 := by linarith
    have hs2' : (1:ℝ) < 1 - f u0 := by linarith
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 1 - f u0 := ⟨_, rfl⟩
    have hspos : (0:ℝ) < s := hsdef ▸ hs
    set y : V3 := (f u1 / s) • u1 + (f w1 / s) • w1 + (f w2 / s) • w2 with hydef
    have hcoef2 : (1:ℝ) - f w1 / s - f w2 / s = f u1 / s := by
      have hsum' : f u1 + f w1 + f w2 = s := by linarith
      have hs0 : s ≠ 0 := ne_of_gt hspos
      field_simp [hsdef]
      linarith
    have hy3 : y = u1 + (f w1 / s) • (w1 - u1) + (f w2 / s) • (w2 - u1) := by
      rw [hydef]
      have hsplit : u1 + (f w1 / s) • (w1 - u1) + (f w2 / s) • (w2 - u1)
          = (f u1 / s) • u1 + (f w1 / s) • w1 + (f w2 / s) • w2 := by
        have hcoef3 : (1:ℝ) - f w1 / s - f w2 / s = f u1 / s := hcoef2
        have hsplit2 : u1 + (f w1 / s) • (w1 - u1) + (f w2 / s) • (w2 - u1)
            = (1 - f w1 / s - f w2 / s) • u1 + (f w1 / s) • w1
              + (f w2 / s) • w2 := by
          module
        rw [hsplit2, hcoef3]
      rw [hsplit]
    have hyspan : y ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)) :=
      p23_mem_affineSpan_triple u1 w1 w2 y (f w1 / s) (f w2 / s) hy3
    have hydist : r ≤ dist u0 y := hface y hyspan
    have hsne : s ≠ 0 := ne_of_gt hspos
    have hsmul : s • ((f u1 / s) • u1 + (f w1 / s) • w1 + (f w2 / s) • w2 - u0)
        = f u1 • u1 + f w1 • w1 + f w2 • w2 - s • u0 := by
      simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hsne]
    have hyx : x - u0 = s • (y - u0) := by
      have hfu0 : f u0 = 1 - s := by rw [hsdef]; ring
      rw [hydef, hxv, hfu0, hsmul]
      module
    have hdistxy : dist x u0 = s * dist u0 y := by
      have h1 : dist x u0 = ‖x - u0‖ := dist_eq_norm x u0
      have h2 : dist u0 y = ‖y - u0‖ :=
        (dist_eq_norm u0 y).trans (norm_sub_rev y u0).symm
      rw [h1, hyx, norm_smul, Real.norm_eq_abs, abs_of_pos hspos, h2]
    have hball : dist x u0 ≤ r := by
      simp only [grutotiConicCap, Set.mem_inter_iff, Metric.mem_closedBall,
        rconeGt, Set.mem_setOf_eq] at hxcap
      exact hxcap.1
    have hyr : (0:ℝ) < dist u0 y := lt_of_lt_of_le hr hydist
    nlinarith [hball, hdistxy, hydist, hyr, hs2']

/-- GT-3f: the k = 3/4 hull-arm combiner — from `T = hull {u0,u1,w1,w2}`,
non-nullness of `T ∩ D` and the SF-28 narrowness pair it yields the wedge
volume identity with `dihV` (hull ⊆ fan by CONVEX_HULL_4_SUBSET_AFF_GE_2_2,
fan∩D ⊆ hull by `p23_fan_cap_sub_hull4`, non-degeneracy by
`p23_quartet_nondeg`, volume by `p23_vol_D_inter_affGe`). -/
theorem p23_hull_arm_eq {u0 u1 w1 w2 : V3} {r d : ℝ} {T : Set V3}
    (hr : 0 < r) (hd : 0 < d) (hd1 : d < 1) (hu01 : u0 ≠ u1)
    (hT : T = convexHull ℝ ({u0, u1, w1, w2} : Set V3))
    (hTnn : ¬ nullSet (T ∩ grutotiConicCap u0 u1 r d))
    (hface : ∀ z ∈ (affineSpan ℝ ({u1, w1, w2} : Set V3)), r ≤ dist u0 z)
    (hcone : ∀ z ∈ convexHull ℝ ({w1, w2} : Set V3), z ∉ rconeGt u0 u1 d) :
    volume.real (T ∩ grutotiConicCap u0 u1 r d)
      = volume.real (grutotiConicCap u0 u1 r d) * dihV u0 u1 w1 w2 / (2 * Real.pi) := by
  have hvolT : volume T ≠ 0 := fun h0 =>
    hTnn (measure_mono_null Set.inter_subset_left h0)
  have hsub : T ⊆ (affineSpan ℝ ({u0, u1, w1, w2} : Set V3)) := by
    rw [hT]; exact convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
  obtain ⟨hc1, hc2, hw12, hpl⟩ := p23_quartet_nondeg hu01 hsub hvolT
  have hsubL : T ∩ grutotiConicCap u0 u1 r d
      ⊆ (affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d :=
    Set.inter_subset_inter (by rw [hT]; exact CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 w1 w2)
      (subset_refl _)
  have hsubR : (affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d
      ⊆ T ∩ grutotiConicCap u0 u1 r d := by
    rintro z ⟨hzL, hzD⟩
    refine ⟨?_, hzD⟩
    rw [hT]
    exact p23_fan_cap_sub_hull4 hr hd hc1 hc2 hw12 hface hcone hzL hzD
  have heq : T ∩ grutotiConicCap u0 u1 r d
      = (affGe {u0, u1} {w1, w2} : Set V3) ∩ grutotiConicCap u0 u1 r d :=
    le_antisymm hsubL hsubR
  rw [heq, p23_vol_D_inter_affGe u0 u1 w1 w2 r d hr hd hd1 hc1 hc2 hpl]

/-- GT-3f: the `elV` reads of a family list — the first two entries are the
edge (`dihX`'s `dihu2/3/4` dispatch consumes these). -/
theorem p23_elV0 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : elV vl 0 = u0 := by
  have h := p23_hdV_eq_u0 hvl
  cases vl with
  | nil => simpa [hdV, elV, List.headD] using h
  | cons a t => simpa [hdV, elV, List.headD] using h

theorem p23_elV1 {V : Set V3} {u0 u1 : V3} {vl : List V3}
    (hvl : vl ∈ p23Fam V u0 u1) : elV vl 1 = u1 := by
  have h := p23_hdTail_eq_u1 hvl
  cases vl with
  | nil => simpa [hdV, elV, List.tail, List.headD] using h
  | cons a t =>
    cases t with
    | nil => simpa [hdV, elV, List.tail, List.headD] using h
    | cons b t' => simpa [hdV, elV, List.tail, List.headD] using h


end Kepler.Text
