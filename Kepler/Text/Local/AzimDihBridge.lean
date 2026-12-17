/-
Kepler.Text.Local.AzimDihBridge — Minimal pure-`Geom` azimuth/dihedral bridge
extracted during `LocalAuto7.lean` retirement (B4b-Phase1).

Imports ONLY `Kepler.Geom.{Aff, AzimLemmas, LuneVolume}` (zero `LocalAuto*`
and zero `Kepler.Text.*` dependencies). Provides the three azimuth lemmas
consumed by `LocalAuto16`, `LocalAuto22`, `LocalAuto34`, and `XivphksKit`:
  - `AZIM_DIHV_SAME_STRONG` (HOL `polar_fan.hl:23`)
  - `AZIM_SAME_WITHIN_AFF_GE` (HOL `polar_fan.hl:120`)
  - `AZIM_SAME_WITHIN_AFF_GE_ALT` (HOL `polar_fan.hl:148`)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Geom.Aff
public import Kepler.Geom.AzimLemmas
public import Kepler.Geom.LuneVolume

@[expose] public section

namespace Kepler.Text

open Kepler.Geom

set_option autoImplicit false

private theorem ad_col_112 (a b : V3) : Collinear3 a a b := by
  have : ({a, a, b} : Set V3) = {a, b} := by ext z; simp
  rw [Collinear3, this]
  exact collinear_pair ℝ a b

private theorem ad_col_122 (a b : V3) : Collinear3 a b b := by
  have : ({a, b, b} : Set V3) = {a, b} := by ext z; simp
  rw [Collinear3, this]
  exact collinear_pair ℝ a b

private theorem ad_col_131 (a b : V3) : Collinear3 a b a := by
  have : ({a, b, a} : Set V3) = {a, b} := by ext z; simp; tauto
  rw [Collinear3, this]
  exact collinear_pair ℝ a b

private theorem ad_ncol_ne12 {a b c : V3} (h : ¬ Collinear3 a b c) : a ≠ b :=
  fun hab => h (hab ▸ ad_col_112 a c)

private theorem ad_ncol_ne13 {a b c : V3} (h : ¬ Collinear3 a b c) : a ≠ c :=
  fun hac => h (hac ▸ ad_col_131 a b)

private theorem ad_ncol_ne23 {a b c : V3} (h : ¬ Collinear3 a b c) : b ≠ c :=
  fun hbc => h (hbc ▸ ad_col_122 a b)

private theorem ad_affGe_pair_extract {a p q y : V3} (hpa : p ≠ a) (hqa : q ≠ a)
    (hmem : y ∈ affGe ({a} : Set V3) ({p, q})) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ y - a = r • (p - a) + s • (q - a) := by
  simp only [affGe, Set.mem_setOf_eq, Affsign] at hmem
  obtain ⟨f, hfin, hvec, hsgn, hone⟩ := hmem
  by_cases hpq : p = q
  · subst hpq
    have hTeq : hfin.toFinset = ({a, p} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hTeq, Finset.sum_insert (by simp [Ne.symm hpa]), Finset.sum_singleton] at hvec hone
    have hfp : 0 ≤ f p := hsgn p (by simp)
    have hfa : f a = 1 - f p := by linarith
    refine ⟨f p, 0, hfp, by positivity, ?_⟩
    rw [hvec, hfa, sub_smul, one_smul, zero_smul, smul_sub]
    abel
  · have hTeq : hfin.toFinset = ({a, p, q} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [hTeq, Finset.sum_insert (by simp [Ne.symm hpa, Ne.symm hqa]),
      Finset.sum_insert (by simp [hpq]), Finset.sum_singleton] at hvec hone
    have hfp : 0 ≤ f p := hsgn p (by simp)
    have hfq : 0 ≤ f q := hsgn q (by simp)
    have hfa : f a = 1 - f p - f q := by linarith
    refine ⟨f p, f q, hfp, hfq, ?_⟩
    rw [hvec, hfa, sub_smul, sub_smul, one_smul, smul_sub, smul_sub]
    abel

/-- HOL `AZIM_DIHV_SAME_STRONG` (polar_fan.hl:23). -/
theorem AZIM_DIHV_SAME_STRONG {v w v1 v2 : V3} (h1 : ¬ Collinear3 v w v1)
    (h2 : ¬ Collinear3 v w v2) (hπ : azim v w v1 v2 ≤ Real.pi) :
    azim v w v1 v2 = dihV v w v1 v2 := by
  rcases lt_or_eq_of_le hπ with hlt | heq
  · exact azim_dihv_same h1 h2 hlt
  · have hcompl := azim_dihv_compl h1 h2 (le_of_eq heq.symm)
    rw [heq]; linarith

/-- HOL `AZIM_SAME_WITHIN_AFF_GE` (polar_fan.hl:120). -/
theorem AZIM_SAME_WITHIN_AFF_GE (a u v w z : V3) (hmem : v ∈ affGe {a} {u, w})
    (h1 : ¬ Collinear3 a u v) (h2 : ¬ Collinear3 a u w) :
    azim a u v z = azim a u w z := by
  by_cases hz : Collinear3 a u z
  · have h1z : azim a u v z = 0 := by unfold azim; rw [if_pos (Or.inr hz)]
    have h2z : azim a u w z = 0 := by unfold azim; rw [if_pos (Or.inr hz)]
    rw [h1z, h2z]
  · have hau : a ≠ u := ad_ncol_ne12 h1
    obtain ⟨m, n, hm, hn, hv⟩ := ad_affGe_pair_extract (Ne.symm hau)
      (Ne.symm (ad_ncol_ne13 h2)) hmem
    have hn0 : 0 < n := by
      rcases lt_or_eq_of_le hn with h | h
      · exact h
      · exfalso
        apply h1
        rw [← h, zero_smul, add_zero] at hv
        exact (collinear3_iff_smul (Ne.symm hau)).mpr ⟨m, hv⟩
    have hv' : v - a = n • (w - a) + m • (u - a) := by rw [hv]; abel
    have hvgt : v ∈ affGt {a, u} {w} :=
      (affGt_pair_iff hau (Ne.symm (ad_ncol_ne13 h2))
        (Ne.symm (ad_ncol_ne23 h2))).mpr ⟨n, hn0, m, hv'⟩
    rw [azim_compl hz h1, azim_compl hz h2]
    rw [(azim_eq_azim_iff_alt hz h1 h2).mpr hvgt]

/-- HOL `AZIM_SAME_WITHIN_AFF_GE_ALT` (polar_fan.hl:148). -/
theorem AZIM_SAME_WITHIN_AFF_GE_ALT (a u v w z : V3) (hmem : v ∈ affGe {a} {u, w})
    (h1 : ¬ Collinear3 a u v) (h2 : ¬ Collinear3 a u w) :
    azim a u z v = azim a u z w := by
  by_cases hz : Collinear3 a u z
  · have h1z : azim a u z v = 0 := by unfold azim; rw [if_pos (Or.inl hz)]
    have h2z : azim a u z w = 0 := by unfold azim; rw [if_pos (Or.inl hz)]
    rw [h1z, h2z]
  · have hau : a ≠ u := ad_ncol_ne12 h1
    obtain ⟨m, n, hm, hn, hv⟩ := ad_affGe_pair_extract (Ne.symm hau)
      (Ne.symm (ad_ncol_ne13 h2)) hmem
    have hn0 : 0 < n := by
      rcases lt_or_eq_of_le hn with h | h
      · exact h
      · exfalso
        apply h1
        rw [← h, zero_smul, add_zero] at hv
        exact (collinear3_iff_smul (Ne.symm hau)).mpr ⟨m, hv⟩
    have hkey : w - a = (1 / n) • (v - a) + (-(m / n)) • (u - a) := by
      apply smul_right_injective V3 (ne_of_gt hn0)
      show n • (w - a)
          = n • ((1 / n) • (v - a) + (-(m / n)) • (u - a))
      rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel (ne_of_gt hn0),
        one_smul, mul_neg, mul_div_cancel₀ m (ne_of_gt hn0), hv]
      module
    have hwgt : w ∈ affGt {a, u} {v} :=
      (affGt_pair_iff hau (Ne.symm (ad_ncol_ne13 h1))
        (Ne.symm (ad_ncol_ne23 h1))).mpr ⟨1 / n, by positivity, -(m / n), hkey⟩
    exact ((azim_eq_azim_iff_alt hz h2 h1).mpr hwgt).symm

end Kepler.Text
