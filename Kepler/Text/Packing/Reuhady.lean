/-
Kepler.Text.Packing.Reuhady — Concise proof of `REUHADY_p24` and `truncateSimplex1_pair`
directly from `Kepler.Text.Packing.Grutoti.Capstone.grutoti_edge_cap_package`, retiring
the legacy 11,653-line `PackingAuto24` (`Part01.lean` + `Part02.lean`) monolith.
-/

module

public import Kepler.Text.Packing.Grutoti.Capstone

@[expose] public section

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-- `truncateSimplex 1 vl = [elV vl 0, elV vl 1]` for `2 ≤ vl.length`. -/
theorem truncateSimplex1_pair (vl : List V3) (h2 : 2 ≤ vl.length) :
    truncateSimplex 1 vl = [elV vl 0, elV vl 1] := by
  cases vl with
  | nil => exact absurd h2 (by simp)
  | cons x tl =>
    cases tl with
    | nil => exact absurd h2 (by simp)
    | cons y rest =>
      have hsub : initialSublist [x, y] (x :: y :: rest) := ⟨rest, rfl⟩
      exact (INITIAL_SUBLIST_IMP_TRUNCATE_SIMPLEX hsub (by simp)).1.symm

private theorem reuhady_elV_mem : ∀ {ul : List V3} {i : ℕ}, i < ul.length → elV ul i ∈ ul
  | [], _, h => absurd h (by simp)
  | _ :: _, 0, _ => by simp [elV]
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (reuhady_elV_mem (by simpa using h))

private theorem reuhady_barV2_not_collinear (V : Set V3) (ul : List V3)
    (hp : Packing V) (hbar : barV V 2 ul) : ¬ Collinear ℝ (setOfList ul) := by
  intro hcol
  have hd : affDim (setOfList ul) = 2 := MHFTTZN1 V ul 2 hp hbar
  have hne : setOfList ul ≠ ∅ := by
    rintro h0; rw [affDim, h0] at hd; simp at hd
  rw [affDim, if_neg hne] at hd
  have hrank : Module.finrank ℝ (vectorSpan ℝ (setOfList ul)) ≤ 1 :=
    Collinear.finrank_le_one hcol
  omega

private theorem reuhady_extract {V : Set V3} {u0 u1 v : V3} {vl : List V3}
    (hp : Packing V) (hbar : barV V 2 vl)
    (htr : setOfList (truncateSimplex 1 vl) = ({u0, u1} : Set V3))
    (hv : v = elV vl 2) :
    u0 ∈ V ∧ u1 ∈ V ∧ ¬ Collinear3 u0 u1 v := by
  have hlen : vl.length = 3 := hbar.1
  have htr' : ({elV vl 0, elV vl 1} : Set V3) = {u0, u1} := by
    rw [← htr, truncateSimplex1_pair vl (by omega)]
    ext x; simp [setOfList]
  have hm0 : elV vl 0 ∈ vl := reuhady_elV_mem (by omega)
  have hm1 : elV vl 1 ∈ vl := reuhady_elV_mem (by omega)
  have hV : setOfList vl ⊆ V := (hbar.2 vl ⟨⟨[], by simp⟩, by omega⟩).2.1
  have hu0 : u0 ∈ vl := by
    have hm : u0 ∈ ({elV vl 0, elV vl 1} : Set V3) := by rw [htr']; simp
    rcases Set.mem_insert_iff.mp hm with rfl | h1
    · exact hm0
    · rw [Set.mem_singleton_iff.mp h1]; exact hm1
  have hu1 : u1 ∈ vl := by
    have hm : u1 ∈ ({elV vl 0, elV vl 1} : Set V3) := by rw [htr']; simp
    rcases Set.mem_insert_iff.mp hm with rfl | h1
    · exact hm0
    · rw [Set.mem_singleton_iff.mp h1]; exact hm1
  refine ⟨hV hu0, hV hu1, fun hc => reuhady_barV2_not_collinear V vl hp hbar (Collinear.subset ?_ hc)⟩
  intro x hx
  rcases vl with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have htl : tl = [] := by simpa using hlen
    subst htl
    have hx' : x = a ∨ x = b ∨ x = c := by simpa [setOfList] using hx
    have h0 : a ∈ ({u0, u1} : Set V3) := by rw [← htr']; simp [elV]
    have h1 : b ∈ ({u0, u1} : Set V3) := by rw [← htr']; simp [elV]
    rcases hx' with rfl | rfl | rfl
    · rcases h0 with rfl | h0 <;> simp_all
    · rcases h1 with rfl | h1 <;> simp_all
    · simp [hv, elV]

private theorem reuhady_hl_pair_lt_sqrt2 {u0 u1 : V3} (hd : dist u0 u1 < Real.sqrt 8) :
    hl [u0, u1] < Real.sqrt 2 := by
  have h8 : (Real.sqrt 8 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 from by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  rw [HL_2]; linarith

private theorem reuhady_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases h : a = x
  · subst h; simp only [sub_self]; exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul h, collinear3_iff_smul (sub_ne_zero.mpr h)]; simp only [sub_zero]

private theorem reuhady_azim_sub_self (x a b c : V3) :
    azim x a b c = azim 0 (a - x) (b - x) (c - x) := by
  unfold azim
  rw [reuhady_collinear3_zero_sub (x := x) (a := a) (b := b),
    reuhady_collinear3_zero_sub (x := x) (a := a) (b := c)]
  have hpred : AzimSpec x a b c = AzimSpec 0 (a - x) (b - x) (c - x) := by
    funext θ; apply propext; unfold AzimSpec
    simp only [sub_zero, sub_ne_zero]
    rw [show dist a x = dist (a - x) 0 from by rw [dist_eq_norm, dist_eq_norm, sub_zero]]
  rw [hpred]

private theorem reuhady_exp_azim_mul {v0 v1 a b c : V3}
    (ha : ¬ Collinear3 v0 v1 a) (hb : ¬ Collinear3 v0 v1 b) (hc : ¬ Collinear3 v0 v1 c) :
    Complex.exp ((azim v0 v1 a c : ℝ) * Complex.I) =
      Complex.exp ((azim v0 v1 a b : ℝ) * Complex.I) *
        Complex.exp ((azim v0 v1 b c : ℝ) * Complex.I) := by
  have hwv : v1 ≠ v0 := fun he => ha (collinear3_of_eq he)
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v1 - v0) (sub_ne_zero.mpr hwv)
  have hax2 : (v1 - v0 : V3) = dist v1 v0 • e3 := by rw [dist_eq_norm]; exact halign
  have hax : (v1 - v0 : V3) = dist (v1 - v0) 0 • e3 := by
    rw [dist_eq_norm, sub_zero]; exact halign
  have key : ∀ x y : V3, ¬ Collinear3 v0 v1 x → ¬ Collinear3 v0 v1 y →
      azim v0 v1 x y = ang ((zOf e1 e2 (x - v0))⁻¹ * zOf e1 e2 (y - v0)) := fun x y hx hy => by
    rw [reuhady_azim_sub_self]
    exact azim_eq_ang_of_frame e1 e2 e3 hon hax (sub_ne_zero.mpr hwv)
      (reuhady_collinear3_zero_sub.not.mp hx) (reuhady_collinear3_zero_sub.not.mp hy)
  have polar : ∀ t : ℂ, t ≠ 0 → Complex.exp (ang t * Complex.I) = t * ((‖t‖ : ℝ) : ℂ)⁻¹ := by
    intro t ht
    have h2 : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ht
    have h3 := congrArg (fun x : ℂ => ((‖t‖ : ℝ) : ℂ)⁻¹ * x) (ang_mul_exp t)
    rw [inv_mul_cancel_left₀ h2] at h3
    exact ((mul_comm t _).trans h3).symm
  have ha0 : zOf e1 e2 (a - v0) ≠ 0 := (zOf_ne_zero_iff hon hax2 hwv a).mpr ha
  have hb0 : zOf e1 e2 (b - v0) ≠ 0 := (zOf_ne_zero_iff hon hax2 hwv b).mpr hb
  have hc0 : zOf e1 e2 (c - v0) ≠ 0 := (zOf_ne_zero_iff hon hax2 hwv c).mpr hc
  rw [key a c ha hc, key a b ha hb, key b c hb hc,
    polar _ (mul_ne_zero (inv_ne_zero ha0) hc0),
    polar _ (mul_ne_zero (inv_ne_zero ha0) hb0),
    polar _ (mul_ne_zero (inv_ne_zero hb0) hc0)]
  simp only [norm_mul, norm_inv]
  have hna : ((‖zOf e1 e2 (a - v0)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha0
  have hnb : ((‖zOf e1 e2 (b - v0)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hb0
  have hnc : ((‖zOf e1 e2 (c - v0)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc0
  push_cast; field_simp

private theorem reuhady_collinear3_mem_plane {u0 u1 w z : V3} (hne : u0 ≠ u1)
    (hcol : Collinear3 u0 u1 z) : z ∈ (affineSpan ℝ ({u0, u1, w} : Set V3) : Set V3) := by
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (Ne.symm hne)).mp hcol
  exact p23_mem_affineSpan_triple u0 u1 w z c 0 (by rw [zero_smul, add_zero, ← hc]; abel)

private theorem reuhady_two_planes_null (u0 u1 v1 v2 : V3) :
    volume ((affineSpan ℝ ({u0, u1, v1} : Set V3) : Set V3) ∪
      (affineSpan ℝ ({u0, u1, v2} : Set V3) : Set V3)) = 0 :=
  measure_union_null
    (p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 v1) Subset.rfl)
    (p23_coplanar_affineSpan_null (p23_coplanar_triple u0 u1 v2) Subset.rfl)

/-- The intersection of complementary closed wedges lies in the two boundary planes, hence is null. -/
private theorem reuhady_wedgeGe_inter_null (u0 u1 v1 v2 : V3)
    (h1 : ¬ Collinear3 u0 u1 v1) (h2 : ¬ Collinear3 u0 u1 v2) :
    volume (wedgeGe u0 u1 v1 v2 ∩ wedgeGe u0 u1 v2 v1) = 0 := by
  have hne : u0 ≠ u1 := fun h => h1 (collinear3_of_eq h.symm)
  refine measure_mono_null (fun z hz => ?_) (reuhady_two_planes_null u0 u1 v1 v2)
  obtain ⟨ha1, ha2⟩ := hz
  simp only [wedgeGe, Set.mem_setOf_eq] at ha1 ha2
  by_cases hzcol : Collinear3 u0 u1 z
  · exact Or.inl (reuhady_collinear3_mem_plane hne hzcol)
  · by_cases hθ : azim u0 u1 v1 v2 = 0
    · have hφ0 : azim u0 u1 v1 z = 0 := le_antisymm (by linarith [ha1.2]) (azim_nonneg u0 u1 v1 z)
      exact Or.inl (p23_mem_plane_of_azim_eq hne h1 hzcol (Or.inl hφ0))
    · by_cases hφ0 : azim u0 u1 v1 z = 0
      · exact Or.inl (p23_mem_plane_of_azim_eq hne h1 hzcol (Or.inl hφ0))
      · rcases eq_or_lt_of_le ha1.2 with hφθ | hφlt
        · exact Or.inr (p23_mem_affineSpan_of_affGe
            (p23_affGt_sub_affGe _ _ ((azim_eq_azim_iff_alt h1 hzcol h2).mp hφθ)))
        · exfalso
          have hψle : azim u0 u1 v2 z ≤ 2 * Real.pi - azim u0 u1 v1 v2 := by
            have h' := ha2.2; rw [azim_compl h1 h2, if_neg hθ] at h'; exact h'
          have hexp := reuhady_exp_azim_mul h1 h2 hzcol
          have hθpos : 0 < azim u0 u1 v1 v2 :=
            lt_of_le_of_ne (azim_nonneg u0 u1 v1 v2) (Ne.symm hθ)
          have hηle : azim u0 u1 v1 v2 + azim u0 u1 v2 z ≤ 2 * Real.pi := by linarith
          have hηpos : (0 : ℝ) < azim u0 u1 v1 v2 + azim u0 u1 v2 z := by
            linarith [azim_nonneg u0 u1 v2 z]
          rcases lt_or_eq_of_le hηle with hη | hη
          · have heq := angle_eq_of_exp_eq (azim_nonneg u0 u1 v1 z)
              (azim_lt_two_pi u0 u1 v1 z) hηpos.le hη (by
                rw [hexp, ← Complex.exp_add]; congr 1; push_cast; ring)
            linarith [azim_nonneg u0 u1 v2 z]
          · have hexp3 : Complex.exp ((azim u0 u1 v1 z : ℝ) * Complex.I) =
                Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
              rw [hexp, ← Complex.exp_add]
              have harg : (azim u0 u1 v1 v2 : ℂ) * Complex.I +
                  (azim u0 u1 v2 z : ℂ) * Complex.I =
                  ((Real.pi : ℝ) : ℂ) * Complex.I + ((Real.pi : ℝ) : ℂ) * Complex.I := by
                have hcast : ((azim u0 u1 v1 v2 + azim u0 u1 v2 z : ℝ) : ℂ) =
                    ((2 * Real.pi : ℝ) : ℂ) := by exact_mod_cast hη
                push_cast at hcast ⊢
                linear_combination Complex.I * hcast
              rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; simp
            exact hφ0 (angle_eq_of_exp_eq (azim_nonneg u0 u1 v1 z)
              (azim_lt_two_pi u0 u1 v1 z) le_rfl (by positivity) hexp3)

/-- Closed-wedge conic-cap volume equals open-wedge conic-cap volume `vol D * azim / (2π)`. -/
private theorem reuhady_vol_cap_wedgeGe (v0 v1 w1 w2 : V3) (r a : ℝ) (ha : 0 < a)
    (h1 : ¬ Collinear3 v0 v1 w1) (h2 : ¬ Collinear3 v0 v1 w2) :
    volume.real (grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2) =
      volume.real (grutotiConicCap v0 v1 r a) * azim v0 v1 w1 w2 / (2 * Real.pi) := by
  have hne : v0 ≠ v1 := fun h => h1 (collinear3_of_eq h.symm)
  have hsub1 : grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2 ⊆
      grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2 :=
    fun z ⟨hD, hw⟩ => ⟨hD, hw.2.1.le, hw.2.2.le⟩
  have hsub2 : grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2 ⊆
      (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ∪
        ((affineSpan ℝ ({v0, v1, w1} : Set V3) : Set V3) ∪
          (affineSpan ℝ ({v0, v1, w2} : Set V3) : Set V3)) := by
    rintro z ⟨hD, ha1, ha2⟩
    by_cases hzcol : Collinear3 v0 v1 z
    · exact Or.inr (Or.inl (reuhady_collinear3_mem_plane hne hzcol))
    · by_cases h0 : azim v0 v1 w1 z = 0
      · exact Or.inr (Or.inl (p23_mem_plane_of_azim_eq hne h1 hzcol (Or.inl h0)))
      · rcases eq_or_lt_of_le ha2 with heq | hlt
        · exact Or.inr (Or.inr (p23_mem_affineSpan_of_affGe
            (p23_affGt_sub_affGe _ _ ((azim_eq_azim_iff_alt h1 hzcol h2).mp heq))))
        · exact Or.inl ⟨hD, hzcol, lt_of_le_of_ne ha1 (Ne.symm h0), hlt⟩
  have hvol : volume (grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2) =
      volume (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc volume (grutotiConicCap v0 v1 r a ∩ wedgeGe v0 v1 w1 w2)
        ≤ volume ((grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) ∪
            ((affineSpan ℝ ({v0, v1, w1} : Set V3) : Set V3) ∪
              (affineSpan ℝ ({v0, v1, w2} : Set V3) : Set V3))) := measure_mono hsub2
      _ ≤ volume (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) +
            volume ((affineSpan ℝ ({v0, v1, w1} : Set V3) : Set V3) ∪
              (affineSpan ℝ ({v0, v1, w2} : Set V3) : Set V3)) := measure_union_le _ _
      _ = volume (grutotiConicCap v0 v1 r a ∩ wedge v0 v1 w1 w2) := by
            rw [reuhady_two_planes_null, add_zero]
  rw [Measure.real_def, hvol, ← Measure.real_def]
  exact volumeConicCapWedge v0 v1 w1 w2 r a ha h1 h2

/-- HOL `REUHADY` (consumed by `Kepler.Text.Packing.Ox3q1h.Defs.REUHADY`):
the dihedral angles of all Marchal cells along a short edge inside `wedgeGe u0 u1 v1 v2`
sum to `azim u0 u1 v1 v2`. Derived directly from `grutoti_edge_cap_package`. -/
theorem REUHADY_p24 : ∀ (V : Set V3) (u0 u1 : V3) (vl1 vl2 : List V3) (v1 v2 : V3)
    (e : Set V3) (w1 w2 : V3), saturated V → Packing V → dist u0 u1 < Real.sqrt 8 →
    e = {u0, u1} → ¬(azim u0 u1 w1 w2 = 0) →
    hl vl1 < Real.sqrt 2 ∧ hl vl2 < Real.sqrt 2 →
    barV V 2 vl1 ∧ barV V 2 vl2 →
    setOfList (truncateSimplex 1 vl1) = e ∧
    setOfList (truncateSimplex 1 vl2) = e ∧
    v1 = elV vl1 2 ∧ v2 = elV vl2 2 ∧
    (∀ X : Set V3, X ∈ mcellSet V ∧ e ∈ edgeX V X →
      X ⊆ wedgeGe u0 u1 v1 v2 ∨ X ⊆ wedgeGe u0 u1 v2 v1) →
    setSum {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X ∧
        X ⊆ wedgeGe u0 u1 v1 v2} (fun t => dihX V t (u0, u1)) =
      azim u0 u1 v1 v2 := by
  intro V u0 u1 vl1 vl2 v1 v2 e _w1 _w2 hs hp hdist he _haz _hhl ⟨hbar1, hbar2⟩
    ⟨htr1, htr2, hv1, hv2, heX⟩
  obtain ⟨hu0V, hu1V, hnc1⟩ := reuhady_extract hp hbar1 (by rw [htr1, he]) hv1
  have hnc2 := (reuhady_extract hp hbar2 (by rw [htr2, he]) hv2).2.2
  have hu01 : u0 ≠ u1 := fun h => hnc1 (collinear3_of_eq h.symm)
  have hhlpair : hl [u0, u1] < Real.sqrt 2 := reuhady_hl_pair_lt_sqrt2 hdist
  obtain ⟨r, d, _hr0, hr1, hd0, _hd1, hfin, hvolD, hmeas, hpair, htop, hcovNull, hpt⟩ :=
    grutoti_edge_cap_package V u0 u1 e hs hp hu0V hu1V hu01 hhlpair he
  set D := grutotiConicCap u0 u1 r d
  set W1 := wedgeGe u0 u1 v1 v2
  set W2 := wedgeGe u0 u1 v2 v1
  set s := grutotiEdgeCells V e
  set s1 : Set (Set V3) := {X : Set V3 | X ∈ mcellSet V ∧ e ∈ edgeX V X ∧ X ⊆ W1}
  have hs1sub : s1 ⊆ s := fun _ h => ⟨h.1, h.2.1⟩
  have hs1fin : s1.Finite := hfin.subset hs1sub
  set T := ⋃₀ ((fun X => X ∩ D) '' s)
  set T1 := ⋃₀ ((fun X => X ∩ D) '' s1)
  have hT1sub : T1 ⊆ D ∩ W1 := by
    rintro z hz
    obtain ⟨_, ⟨X, hX, rfl⟩, hzX, hzD⟩ := Set.mem_sUnion.mp hz
    exact ⟨hzD, hX.2.2 hzX⟩
  have hDWtop : volume (D ∩ W1) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (measure_mono fun z hz => Metric.closedBall_subset_closedBall hr1
      (grutoti_cap_subset_closedBall u0 u1 r d hz.1)) measure_closedBall_lt_top)
  have hT1top : volume T1 ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono hT1sub) (lt_top_iff_ne_top.mpr hDWtop))
  have hdiffNull : volume ((D ∩ W1) \ T1) = 0 := by
    refine measure_mono_null (fun z ⟨⟨hzD, hzW1⟩, hzT1⟩ => ?_)
      (measure_union_null hcovNull (reuhady_wedgeGe_inter_null u0 u1 v1 v2 hnc1 hnc2))
    by_cases hzT : z ∈ T
    · obtain ⟨_, ⟨X, hX, rfl⟩, hzX, _⟩ := Set.mem_sUnion.mp hzT
      rcases heX X hX with hXW1 | hXW2
      · exact False.elim (hzT1 (Set.mem_sUnion.mpr ⟨X ∩ D, ⟨X, ⟨hX.1, hX.2, hXW1⟩, rfl⟩, hzX, hzD⟩))
      · exact Or.inr ⟨hzW1, hXW2 hzX⟩
    · exact Or.inl ⟨hzD, hzT⟩
  have hT1vol : volume.real T1 = volume.real (D ∩ W1) := by
    have hge : volume (D ∩ W1) ≤ volume T1 := by
      have h1 : D ∩ W1 ⊆ T1 ∪ ((D ∩ W1) \ T1) := fun z hz => by
        by_cases h : z ∈ T1; exact Or.inl h; exact Or.inr ⟨hz, h⟩
      calc volume (D ∩ W1) ≤ volume (T1 ∪ ((D ∩ W1) \ T1)) := measure_mono h1
        _ ≤ volume T1 + volume ((D ∩ W1) \ T1) := measure_union_le _ _
        _ = volume T1 := by rw [hdiffNull, add_zero]
    exact le_antisymm ((ENNReal.toReal_le_toReal hT1top hDWtop).mpr (measure_mono hT1sub))
      ((ENNReal.toReal_le_toReal hDWtop hT1top).mpr hge)
  have hsum1 : setSum s1 (fun X => volume.real (X ∩ D)) = volume.real (D ∩ W1) := by
    rw [p23_measure_setSum_biUnion hs1fin (fun X hX => hmeas X (hs1sub hX))
      (fun X hX Y hY hne => hpair X (hs1sub hX) Y (hs1sub hY) hne)
      (fun X hX => htop X (hs1sub hX))]
    exact hT1vol
  have hsum2 : setSum s1 (fun X => volume.real (X ∩ D)) =
      volume.real D * setSum s1 (fun X => dihX V X (u0, u1)) / (2 * Real.pi) :=
    (p23_setSum_congr hs1fin fun X hX => hpt X (hs1sub hX)).trans
      (grutoti_setSum_mul_div s1 (volume.real D) (fun X => dihX V X (u0, u1)) hs1fin)
  have hvolW : volume.real (D ∩ W1) = volume.real D * azim u0 u1 v1 v2 / (2 * Real.pi) :=
    reuhady_vol_cap_wedgeGe u0 u1 v1 v2 r d hd0 hnc1 hnc2
  have heq : volume.real D * setSum s1 (fun X => dihX V X (u0, u1)) / (2 * Real.pi) =
      volume.real D * azim u0 u1 v1 v2 / (2 * Real.pi) := hsum2.symm.trans (hsum1.trans hvolW)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hDne : volume.real D ≠ 0 := ne_of_gt hvolD
  exact mul_left_cancel₀ hDne ((div_left_inj' h2pi).mp heq)

end Kepler.Text
