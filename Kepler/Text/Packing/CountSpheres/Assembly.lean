/-
Kepler.Text.Packing.CountSpheres.Assembly — Direct assembly of `DLWCHEM_full`
and `XULJEPR_full` from `CountSpheres.{Defs,SphericalVoronoi}`, bypassing the
entire legacy `PolyAuto{3,5,7}` + `PackingAuto22/Part01..03` + `FAN`/`Hypermap`
machinery.
-/
module

public import Kepler.Text.Packing.CountSpheres.SphericalVoronoi

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.CountSpheres Classical
open scoped BigOperators

private lemma not_localAnnulus_to_lfun_sum {V : Set V3} (hfin : V.Finite)
    (hV : V ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality V) :
    12 < ∑ v ∈ hfin.toFinset, lfun (‖v‖ / 2) := by
  unfold localAnnulusInequality at hloc
  rw [setSum, dif_pos hfin] at hloc
  push Not at hloc
  have heq : ∑ v ∈ hfin.toFinset, lmfun (hl [0, v]) = ∑ v ∈ hfin.toFinset, lfun (‖v‖ / 2) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvA := (ckq_in_ball_annulus v).mp (hV (hfin.mem_toFinset.mp hv))
    rw [cs_hl_center, cs_lmfun_eq_lfun (by linarith [hvA.2.1])]
  linarith

/-- HOL `DLWCHEM` (`counting_spheres.hl:7063`) — direct spherical Voronoi proof. -/
theorem DLWCHEM_full (V : Set V3) (hP : Packing V) (hpa : packIneqDefAP22)
    (hV : V ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality V) :
    V.ncard = 13 ∨ V.ncard = 14 ∨ V.ncard = 15 := by
  classical
  have hfin : V.Finite := fat_lemma1 V hP hV
  have h13 : 13 ≤ V.ncard := cs_lmfun_ineq_center_imp_13 V hfin hV hloc
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, -, hV'loc, hV'13⟩ :=
    cs_saturate_ball_annulus V ∅ 2 hP hV hloc (Set.empty_subset _)
      ⟨le_refl 2, show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0]⟩
      fun a _ ha _ _ => absurd ha (Set.notMem_empty a)
  let Vfin : Finset V3 := hV'fin.toFinset
  have hVfin_coe : (Vfin : Set V3) = V' := hV'fin.coe_toFinset
  have hcard13 : 13 ≤ Vfin.card := by
    rwa [← Set.ncard_eq_toFinset_card V' hV'fin]
  let θ : V3 → ℝ := fun v => acs (‖v‖ / 4) - Real.pi / 6
  let C : CapConfig :=
    { V := Vfin
      theta := θ
      r := 2
      hV := by rwa [hVfin_coe]
      hP := by rwa [hVfin_coe]
      hws := by rwa [hVfin_coe]
      hr := ⟨le_refl 2, by norm_num [h0]⟩
      hcard := hcard13
      htheta := fun v hv w hw hvw => by
        have hv' : v ∈ V' := hV'fin.mem_toFinset.mp hv
        have hw' : w ∈ V' := hV'fin.mem_toFinset.mp hw
        exact cs_YSSKQOY_VECTOR v w (hV'a hv') (hV'a hw')
          (le_of_not_gt fun h => hvw (hV'p v hv' w hw' h))
      htpos := fun v hv => cs_THETA_BOUNDS v (hV'a (hV'fin.mem_toFinset.mp hv)) }
  obtain ⟨k, hk3, hksum, hasum⟩ := C.exists_spherical_voronoi_counts
  have hcos_eq : ∀ v ∈ Vfin,
      Real.cos (θ v) = ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2 := by
    intro v hv
    have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
    have h1 := cs_cosg (‖v‖ / 2) ⟨by linarith [hvn.1], by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]⟩
    simpa only [θ, show ‖v‖ / 2 / 2 = ‖v‖ / 4 by ring] using h1
  have hasum' : ∑ v ∈ Vfin, max 0 (regularSphericalPolygonAreaP22
      (‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi := by
    refine le_trans (le_of_eq ?_) hasum
    exact Finset.sum_congr rfl fun v hv => by rw [hcos_eq v hv]
  have hksum' : ∑ v ∈ Vfin, (k v : ℝ) ≤ ((6 * Vfin.card - 12 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hksum
  have hn16 : Vfin.card < 16 :=
    cs_DLWCHEM_sum k hpa (by omega)
      (fun v hv => by
        have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
        exact ⟨hk3 v hv, by linarith [hvn.1], by linarith [hvn.2.1]⟩)
      hksum' hasum' (not_localAnnulus_to_lfun_sum hV'fin hV'a hV'loc)
  have hV'16 : V'.ncard < 16 := by rwa [Set.ncard_eq_toFinset_card V' hV'fin]
  have hV16 : V.ncard < 16 := lt_of_le_of_lt (Set.ncard_le_ncard hWV hV'fin) hV'16
  omega

/-- HOL `XULJEPR` (`counting_spheres.hl:7191`) — direct spherical Voronoi proof. -/
theorem XULJEPR_full (V : Set V3) (hP : Packing V) (hV : V ⊆ ballAnnulus)
    (hpa : packIneqDefAP22)
    (hv : ∃ v ∈ V, ‖v‖ = 2 ∧ ∀ u ∈ V, u ≠ v → 2 * h0 ≤ dist u v) :
    localAnnulusInequality V := by
  classical
  by_contra hloc
  obtain ⟨v0, hv0V, hv0n, hfar⟩ := hv
  obtain ⟨V', hV'a, hV'p, hV'ws, hV'fin, hWV, hV'sep, hV'loc, hV'13⟩ :=
    cs_saturate_ball_annulus V {v0} (2 * h0) hP hV hloc
      (fun a ha => by rw [Set.mem_singleton_iff.mp ha]; exact hv0V)
      ⟨show (2 : ℝ) ≤ 2 * h0 from by norm_num [h0], le_refl _⟩
      (by
        intro a w ha hw hlt
        have ha0 : a = v0 := Set.mem_singleton_iff.mp ha
        subst ha0; by_contra hne
        have hle : 2 * h0 ≤ dist w a := hfar w hw fun he => hne he.symm
        rw [dist_comm a w] at hlt; linarith)
  have hfarV' : ∀ w ∈ V', w ≠ v0 → 2 * h0 ≤ dist w v0 := by
    intro w hw' hne; by_contra hlt
    exact hne (hV'sep v0 w (Set.mem_singleton v0) hw'
      (show dist v0 w < 2 * h0 from by rw [dist_comm]; exact not_le.mp hlt)).symm
  let Vfin : Finset V3 := hV'fin.toFinset
  have hVfin_coe : (Vfin : Set V3) = V' := hV'fin.coe_toFinset
  have hcard13 : 13 ≤ Vfin.card := by rwa [← Set.ncard_eq_toFinset_card V' hV'fin]
  let θ : V3 → ℝ := fun z => if z = v0 then (0.797 : ℝ) else acs (‖z‖ / 4) - Real.pi / 6
  let C : CapConfig :=
    { V := Vfin
      theta := θ
      r := 2 * h0
      hV := by rwa [hVfin_coe]
      hP := by rwa [hVfin_coe]
      hws := by rwa [hVfin_coe]
      hr := ⟨by norm_num [h0], le_refl _⟩
      hcard := hcard13
      htheta := fun v hv w hw hvw =>
        cs_YSSKQOY_VECTOR2_ALT V' v w v0 hV'a hV'p
          (hV'fin.mem_toFinset.mp hv) (hV'fin.mem_toFinset.mp hw) hvw hfarV' hpa hv0n
      htpos := fun v hv => by
        dsimp only [θ]
        by_cases hvv0 : v = v0
        · rw [if_pos hvv0]; exact ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
        · rw [if_neg hvv0]; exact cs_THETA_BOUNDS v (hV'a (hV'fin.mem_toFinset.mp hv)) }
  obtain ⟨k, hk3, hksum, hasum⟩ := C.exists_spherical_voronoi_counts
  have hcos_eq : ∀ v ∈ Vfin, Real.cos (θ v) =
      if v = v0 then Real.cos 0.797
      else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2 := by
    intro v hv
    dsimp only [θ]
    by_cases hvv0 : v = v0
    · simp only [if_pos hvv0]
    · simp only [if_neg hvv0]
      have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
      have h1 := cs_cosg (‖v‖ / 2) ⟨by linarith [hvn.1], by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]⟩
      simpa only [show ‖v‖ / 2 / 2 = ‖v‖ / 4 by ring] using h1
  have hasum' : ∑ v ∈ Vfin, max 0 (regularSphericalPolygonAreaP22
      (if v = v0 then Real.cos 0.797
        else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi := by
    refine le_trans (le_of_eq ?_) hasum
    exact Finset.sum_congr rfl fun v hv => by rw [hcos_eq v hv]
  have hksum' : ∑ v ∈ Vfin, (k v : ℝ) ≤ ((6 * Vfin.card - 12 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hksum
  exact cs_XULJEPR_sum (V := Vfin) k v0 hpa (hV'fin.mem_toFinset.mpr (hWV hv0V))
    (show 12 < Vfin.card by omega) hv0n
    (fun v hv => by
      have hvn := (ckq_in_ball_annulus v).mp (hV'a (hV'fin.mem_toFinset.mp hv))
      exact ⟨hk3 v hv, by linarith [hvn.1], by linarith [hvn.2.1]⟩)
    hksum' hasum' (not_localAnnulus_to_lfun_sum hV'fin hV'a hV'loc)

end Kepler.Text
