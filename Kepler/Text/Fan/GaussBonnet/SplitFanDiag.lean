/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Direct Gauss-Bonnet proof of diagonal-addition (`E1 = insert {w, σ_v w} E`)
for a fully surrounded fan when `|face (v, w)| > 3`:
- `FAN 0 V E1`
- `dartOfFan V E1 = dart1OfFan V E ∪ {(w1, w), (w, w1)}`
- `fan80 0 V E1`
- Exact `sigmaFan` values at `w1`, `w`, and all other vertices.
Replaces `ConformingAuto9`, `ConformingAuto10`, `ConformingAuto11`, `ConformingAuto15`
for `LpGeoSplitFan` and `LpGeoSplitFanNSplit`.
-/
module

public import Kepler.Text.Fan.GaussBonnet.ConformingBridge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical

/-! ## 1. Cyclic-order insertion lemma for `sigmaFan` -/

private theorem fan_ne_zero' {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v : V3} (hv : v ∈ V) : v ≠ 0 :=
  fun h => hfan.2.2.2.1 (h ▸ hv)

private theorem fan6_edge' {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w : V3} (he : {v, w} ∈ E) : ¬ Collinear3 0 v w :=
  hfan.2.2.2.2.1 {v, w} he

private theorem azim_refl' (v w : V3) : azim 0 v w w = 0 := by
  by_cases h : Collinear3 0 v w
  · unfold azim; simp [h]
  · exact (azim_eq_zero_iff h h).mpr (by
      have h0v : (0 : V3) ≠ v := fun he => h (collinear3_of_eq he.symm)
      have hw0 : w ≠ 0 := fun he => h (collinear3_pair_left he)
      have hwv : w ≠ v := fun he => h (collinear3_pair_right he)
      exact (affGt_pair_iff h0v hw0 hwv).mpr ⟨1, one_pos, 0, by simp⟩)

private theorem azim_pos_of_ne_edges {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v a b : V3} (ha : {v, a} ∈ E) (hb : {v, b} ∈ E) (hne : a ≠ b) :
    0 < azim 0 v a b := by
  have h0 := azim_nonneg 0 v a b
  rcases eq_or_lt_of_le h0 with h | h
  · exfalso
    have hEq := unique_azim_point_fan hfan ha hb ha (by rw [← h, azim_refl'])
    exact hne hEq.symm
  · exact h

/-- Inserting a new neighbor `c` strictly inside the open sector `(a, σ_v a)` at vertex `v0`
updates `sigmaFan` at `a` and `c` only, splits `azim 0 v0 a b` into two positive pieces,
and leaves `sigmaFan` unchanged at every other neighbor `y ≠ a`. -/
private theorem sigmaFan_insert_between {V : Set V3} {E E1 : Set (Set V3)}
    (hfan : FAN 0 V E) (hfan1 : FAN 0 V E1)
    {v0 a c : V3} (ha : {v0, a} ∈ E)
    (hcard_v : 1 < (setOfEdge v0 V E).ncard)
    (hsoe : setOfEdge v0 V E1 = insert c (setOfEdge v0 V E))
    (hc_not : c ∉ setOfEdge v0 V E)
    (hc_edge : {v0, c} ∈ E1)
    (hsubE : E ⊆ E1)
    (h0_ac : 0 < azim 0 v0 a c)
    (hlt_ab : azim 0 v0 a c < azim 0 v0 a (sigmaFan 0 V E v0 a)) :
    let b := sigmaFan 0 V E v0 a
    sigmaFan 0 V E1 v0 a = c ∧
    sigmaFan 0 V E1 v0 c = b ∧
    0 < azim 0 v0 c b ∧
    azim 0 v0 c b < azim 0 v0 a b ∧
    (∀ y ∈ setOfEdge v0 V E, y ≠ a → sigmaFan 0 V E1 v0 y = sigmaFan 0 V E v0 y) := by
  intro b
  have haS : a ∈ setOfEdge v0 V E := (properties_of_setOfEdge_fan 0 V E v0 a hfan).mp ha
  have haS1 : a ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert_of_mem c haS
  have hcS1 : c ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert c _
  have hne_sing : setOfEdge v0 V E ≠ {a} := by
    intro h; rw [h, Set.ncard_singleton] at hcard_v; omega
  obtain ⟨hbS, hba, hbmin⟩ := SIGMA_FAN hne_sing hfan haS
  have hbE : {v0, b} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 b hfan).mpr hbS
  have hbS1 : b ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert_of_mem c hbS
  have hca : c ≠ a := fun h => hc_not (h ▸ haS)
  have hcb : c ≠ b := fun h => hc_not (h ▸ hbS)
  have hne_sing1 : ∀ u ∈ setOfEdge v0 V E1, setOfEdge v0 V E1 ≠ {u} := by
    intro u _ hsing
    have hle : (setOfEdge v0 V E).ncard ≤ (setOfEdge v0 V E1).ncard := by
      refine Set.ncard_le_ncard (by rw [hsoe]; exact Set.subset_insert _ _) ?_
      exact (hfan1.2.2.1.1).subset (fun z hz => hz.2)
    rw [hsing, Set.ncard_singleton] at hle
    omega
  have hnc_a : ¬ Collinear3 0 v0 a := fan6_edge' hfan1 (hsubE ha)
  have hnc_b : ¬ Collinear3 0 v0 b := fan6_edge' hfan1 (hsubE hbE)
  have hnc_c : ¬ Collinear3 0 v0 c := fan6_edge' hfan1 hc_edge
  -- (1) `sigmaFan 0 V E1 v0 a = c`
  have hσ_a : sigmaFan 0 V E1 v0 a = c := by
    apply UNIQUE_SIGMA_FAN (hne_sing1 a haS1) hfan1 haS1 hcS1 hca
    intro w1 hw1 hw1a
    rw [hsoe, Set.mem_insert_iff] at hw1
    rcases hw1 with rfl | hw1E
    · exact le_rfl
    · exact le_of_lt (lt_of_lt_of_le hlt_ab (hbmin w1 hw1E hw1a))
  -- (2) `azim 0 v0 a b = azim 0 v0 a c + azim 0 v0 c b`
  have hadd_ab : azim 0 v0 a b = azim 0 v0 a c + azim 0 v0 c b :=
    azim_add_of_le hnc_a hnc_c hnc_b (le_of_lt hlt_ab)
  have hcb_pos : 0 < azim 0 v0 c b := by linarith
  have hcb_lt : azim 0 v0 c b < azim 0 v0 a b := by linarith
  -- (3) `sigmaFan 0 V E1 v0 c = b`
  have hσ_c : sigmaFan 0 V E1 v0 c = b := by
    apply UNIQUE_SIGMA_FAN (hne_sing1 c hcS1) hfan1 hcS1 hbS1 hcb.symm
    intro w1 hw1 hw1c
    rw [hsoe, Set.mem_insert_iff] at hw1
    rcases hw1 with rfl | hw1E
    · exact absurd rfl hw1c
    · have hw1E' : {v0, w1} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 w1 hfan).mpr hw1E
      have hnc_w1 : ¬ Collinear3 0 v0 w1 := fan6_edge' hfan1 (hsubE hw1E')
      by_cases hw1a : w1 = a
      · rw [hw1a]
        have hcomp := azim_compl hnc_a hnc_c
        have hne0 : azim 0 v0 a c ≠ 0 := h0_ac.ne'
        rw [if_neg hne0] at hcomp
        have hlt2pi := azim_lt_two_pi 0 v0 a b
        linarith
      · have hle_bw : azim 0 v0 a b ≤ azim 0 v0 a w1 := hbmin w1 hw1E hw1a
        have hadd_aw : azim 0 v0 a w1 = azim 0 v0 a c + azim 0 v0 c w1 :=
          azim_add_of_le hnc_a hnc_c hnc_w1 (le_of_lt (lt_of_lt_of_le hlt_ab hle_bw))
        linarith
  -- (4) `sigmaFan 0 V E1 v0 y = sigmaFan 0 V E v0 y` for `y ∈ setOfEdge v0 V E`, `y ≠ a`
  refine ⟨hσ_a, hσ_c, hcb_pos, hcb_lt, fun y hyS hya => ?_⟩
  have hyE : {v0, y} ∈ E := (properties_of_setOfEdge_fan 0 V E v0 y hfan).mpr hyS
  have hyS1 : y ∈ setOfEdge v0 V E1 := by rw [hsoe]; exact Set.mem_insert_of_mem c hyS
  have hne_sing_y : setOfEdge v0 V E ≠ {y} := by
    intro h; rw [h, Set.ncard_singleton] at hcard_v; omega
  obtain ⟨hsS, hsy, hsmin⟩ := SIGMA_FAN hne_sing_y hfan hyS
  have hsS1 : sigmaFan 0 V E v0 y ∈ setOfEdge v0 V E1 := by
    rw [hsoe]; exact Set.mem_insert_of_mem c hsS
  apply UNIQUE_SIGMA_FAN (hne_sing1 y hyS1) hfan1 hyS1 hsS1 hsy
  intro w1 hw1 hw1y
  rw [hsoe, Set.mem_insert_iff] at hw1
  rcases hw1 with hw1c | hw1E
  · -- Compare `azim 0 v0 y (sigmaFan y) ≤ azim 0 v0 y a < azim 0 v0 y c`
    rw [hw1c]
    have hnc_y : ¬ Collinear3 0 v0 y := fan6_edge' hfan1 (hsubE hyE)
    have hle_sa : azim 0 v0 y (sigmaFan 0 V E v0 y) ≤ azim 0 v0 y a := hsmin a haS hya.symm
    have hle_by : azim 0 v0 a b ≤ azim 0 v0 a y := hbmin y hyS hya
    have hadd_ay : azim 0 v0 a y = azim 0 v0 a c + azim 0 v0 c y :=
      azim_add_of_le hnc_a hnc_c hnc_y (le_of_lt (lt_of_lt_of_le hlt_ab hle_by))
    have hay_pos : 0 < azim 0 v0 a y := azim_pos_of_ne_edges hfan1 (hsubE ha) (hsubE hyE) hya.symm
    have hcy_pos : 0 < azim 0 v0 c y :=
      azim_pos_of_ne_edges hfan1 hc_edge (hsubE hyE) (fun h => hc_not (h ▸ hyS))
    have hcomp_ya := azim_compl hnc_a hnc_y
    rw [if_neg hay_pos.ne'] at hcomp_ya
    have hcomp_yc := azim_compl hnc_c hnc_y
    rw [if_neg hcy_pos.ne'] at hcomp_yc
    linarith
  · exact hsmin w1 hw1E hw1y

/-! ## 2. Master Diagonal-Split Theorem for Fully Surrounded Fans -/

/-- Adding the diagonal `{w, σ_v w}` across a non-triangular face (`|face (v, w)| > 3`)
of a `fan80` fan with all degrees `> 1` yields a valid `FAN 0 V E1` with `fan80 0 V E1`,
exact dart set `dart1OfFan V E ∪ {(w1, w), (w, w1)}`, and exact `sigmaFan` values everywhere. -/
theorem splitFanDiag_suite {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E)
    (hcard : ∀ z ∈ V, 1 < (setOfEdge z V E).ncard)
    (h80 : fan80 0 V E)
    {v w : V3} (hvw : {v, w} ∈ E)
    (hdiag_not : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E) :
    let w1 := sigmaFan 0 V E v w
    let E1 := insert ({w, w1} : Set V3) E
    let p := inverse1SigmaFan 0 V E w v
    FAN 0 V E1 ∧
    (∀ z ∈ V, 1 < (setOfEdge z V E1).ncard) ∧
    dartOfFan V E1 = dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) ∧
    fan80 0 V E1 ∧
    sigmaFan 0 V E1 w1 w = sigmaFan 0 V E w1 v ∧
    sigmaFan 0 V E1 w1 v = w ∧
    sigmaFan 0 V E1 w w1 = v ∧
    sigmaFan 0 V E1 w p = w1 ∧
    (∀ y, {w1, y} ∈ E → y ≠ v → sigmaFan 0 V E1 w1 y = sigmaFan 0 V E w1 y) ∧
    (∀ y, {w, y} ∈ E → y ≠ p → sigmaFan 0 V E1 w y = sigmaFan 0 V E w y) := by
  intro w1 E1 p
  have hsubE : E ⊆ E1 := Set.subset_insert _ _
  have hvV : v ∈ V := (fan_mem_of_edge hfan hvw).1
  have hwV : w ∈ V := (fan_mem_of_edge hfan hvw).2
  have hwv : {w, v} ∈ E := by rw [Set.pair_comm]; exact hvw
  have hcv : 1 < (setOfEdge v V E).ncard := hcard v hvV
  have hcw : 1 < (setOfEdge w V E).ncard := hcard w hwV
  have hne_v : setOfEdge v V E ≠ {w} := by
    intro h; rw [h, Set.ncard_singleton] at hcv; omega
  have hwS_v : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw
  obtain ⟨hw1S_v, hw1_ne_w, _⟩ := SIGMA_FAN hne_v hfan hwS_v
  have hvw1 : {v, w1} ∈ E := (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr hw1S_v
  have hw1v : {w1, v} ∈ E := by rw [Set.pair_comm]; exact hvw1
  have hw1V : w1 ∈ V := (fan_mem_of_edge hfan hw1v).1
  have hcw1 : 1 < (setOfEdge w1 V E).ncard := hcard w1 hw1V
  have hwp : {w, p} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 v hwv
  have hσwp : sigmaFan 0 V E w p = v := (INVERSE1_SIGMA_FAN hfan).2.1 v hwv
  have hpw_ne : p ≠ w := (edge_ne_of_fan hfan hwp).symm
  have hpw1_ne : p ≠ w1 := by intro h; apply hdiag_not; change ({w, w1} : Set V3) ∈ E; rw [← h]; exact hwp
  set q := sigmaFan 0 V E w1 v
  have hne_w1 : setOfEdge w1 V E ≠ {v} := by
    intro h; rw [h, Set.ncard_singleton] at hcw1; omega
  have hvS_w1 : v ∈ setOfEdge w1 V E := (properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hw1v
  obtain ⟨hqS_w1, hqv_ne, _⟩ := SIGMA_FAN hne_w1 hfan hvS_w1
  have hw1q : {w1, q} ∈ E := (properties_of_setOfEdge_fan 0 V E w1 q hfan).mpr hqS_w1
  have hqw1 : {q, w1} ∈ E := by rw [Set.pair_comm]; exact hw1q
  have hqw_ne : q ≠ w := by intro h; apply hdiag_not; change ({w, w1} : Set V3) ∈ E; rw [Set.pair_comm, ← h]; exact hw1q
  -- Put `(q, w1), (w1, v), (v, w), (w, p)` in the same face `f` of `H = hypermapOfFan 0 V E hfan`.
  set H := hypermapOfFan 0 V E hfan
  have hqw1H : (q, w1) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hqw1
  have hw1vH : (w1, v) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hw1v
  have hvwH : (v, w) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hvw
  have hwpH : (w, p) ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hwp
  set f := H.face (q, w1)
  have hf : f ∈ H.faceSet := ⟨(q, w1), hqw1H, rfl⟩
  have hqw1_f : (q, w1) ∈ f := ⟨0, by simp⟩
  have hfm_qw1 : H.faceMap (q, w1) = (w1, v) := by
    rw [hypermapOfFan_faceMap_apply hfan hqw1H]
    simp only [fFanPair]
    congr 1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hw1q]
    exact (INVERSE1_SIGMA_FAN hfan).2.2 v hw1v
  have hw1v_f : (w1, v) ∈ f := ⟨1, by simpa [pow_one] using hfm_qw1⟩
  have hfm_w1v : H.faceMap (w1, v) = (v, w) := by
    rw [hypermapOfFan_faceMap_apply hfan hw1vH]
    simp only [fFanPair]
    congr 1
    rw [← inverse_sigma_fan_eq_inverse1 hfan hvw1]
    exact (INVERSE1_SIGMA_FAN hfan).2.2 w hvw
  have hvw_f : (v, w) ∈ f := ⟨2, by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_one, hfm_qw1, hfm_w1v]⟩
  have hfm_vw : H.faceMap (v, w) = (w, p) := by
    rw [hypermapOfFan_faceMap_apply hfan hvwH]
    simp only [fFanPair]
    congr 1
    exact (inverse_sigma_fan_eq_inverse1 hfan hwv).symm
  have hwp_f : (w, p) ∈ f := ⟨3, by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, pow_one,
      hfm_qw1, hfm_w1v, hfm_vw]⟩
  -- Use `PIIJBJK` (`conformingDiagonalFan`) on `(w1, v), (w, p) ∈ f`!
  have hconf := PIIJBJK 0 V E hfan ⟨hfan, hcard, h80⟩
  have hne_d : (w1, v) ≠ (w, p) := fun h => hw1_ne_w (congrArg Prod.fst h)
  obtain ⟨hnc_w1w, hdiag_cases⟩ := hconf.2.2.2.2.2 f hf (w1, v) hw1v_f (w, p) hwp_f hne_d
  have hnc_ww1 : ¬ Collinear3 0 w w1 := fun h => hnc_w1w (by
    show Collinear ℝ ({(0 : V3), w1, w} : Set V3)
    have hs : ({(0 : V3), w1, w} : Set V3) = {0, w, w1} := by ext z; simp; tauto
    rw [hs]; exact h)
  have hdiag_sub : affGt ({(0 : V3)} : Set V3) {w1, w} ⊆ dartsetLeadsIntoFan 0 V E f := by
    rcases hdiag_cases with h1 | h2 | h3
    · exfalso
      have hfst : w1 = p := congrArg Prod.fst h1
      exact hpw1_ne hfst.symm
    · exfalso
      have hfst : w = v := congrArg Prod.fst h2
      exact edge_ne_of_fan hfan hvw hfst.symm
    · exact h3
  have hdiag_yfan : affGt ({(0 : V3)} : Set V3) {w, w1} ⊆ yfan 0 V E := by
    rw [Set.pair_comm]
    exact hdiag_sub.trans (dartset_leads_into_subset_yfan hfan hcard h80 hf)
  -- Step 1: `FAN 0 V E1`
  have hfan1 : FAN 0 V E1 := by
    have ⟨hsubV, hgraph, hfan1', hfan2', hfan6', hfan7'⟩ := hfan
    refine ⟨?_, ?_, hfan1', hfan2', ?_, ?_⟩
    · rintro z ⟨e, he, hze⟩
      rcases Set.mem_insert_iff.mp he with rfl | heE
      · rcases hze with rfl | rfl
        · exact hwV
        · exact hw1V
      · exact hsubV (Set.mem_sUnion.mpr ⟨e, heE, hze⟩)
    · intro e he
      rcases Set.mem_insert_iff.mp he with rfl | heE
      · refine ⟨Set.toFinite ({w, w1} : Set V3), ?_⟩
        have hto : (Set.toFinite ({w, w1} : Set V3)).toFinset = ({w, w1} : Finset V3) := by
          ext z; simp
        rw [hto, Finset.card_pair hw1_ne_w.symm]
      · exact hgraph e heE
    · intro e he
      rcases Set.mem_insert_iff.mp he with rfl | heE
      · exact hnc_ww1
      · exact hfan6' e heE
    · -- `fan7`: check intersections with `{w, w1}` using `affGt {0} {w, w1} ⊆ yfan 0 V E`!
      have hoff : ∀ e ∈ E ∪ {s | ∃ z ∈ V, s = {z}},
          affGe ({(0 : V3)} : Set V3) e ⊆ xfan 0 V E := by
        rintro e (heE | ⟨z, hzV, rfl⟩)
        · intro y hy; exact ⟨e, heE, hy⟩
        · have hcz := hcard z hzV
          have hne_emp : (setOfEdge z V E).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Set.ncard_empty] at hcz; omega
          obtain ⟨z', hz'⟩ := hne_emp
          have hzz' : {z, z'} ∈ E := (properties_of_setOfEdge_fan 0 V E z z' hfan).mpr hz'
          have hnc_zz' : ¬ Collinear3 0 z z' := fan6_edge' hfan hzz'
          intro y hy
          refine ⟨{z, z'}, hzz', ?_⟩
          rw [aff_ge_eq_aff_gt_union_aff_ge hnc_zz']
          exact Set.mem_union_left _ (Set.mem_union_right _ hy)
      have hpair_inter : ∀ e ∈ E ∪ {s | ∃ z ∈ V, s = {z}},
          affGe ({(0 : V3)} : Set V3) {w, w1} ∩ affGe ({(0 : V3)} : Set V3) e =
            affGe ({(0 : V3)} : Set V3) ({w, w1} ∩ e) := by
        intro e he
        have hw_mem : ({w} : Set V3) ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := Or.inr ⟨w, hwV, rfl⟩
        have hw1_mem : ({w1} : Set V3) ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := Or.inr ⟨w1, hw1V, rfl⟩
        have hdis_gt : Disjoint (affGt ({(0 : V3)} : Set V3) {w, w1})
            (affGe ({(0 : V3)} : Set V3) e) := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          exact (hdiag_yfan hy1).2 (hoff e he hy2)
        have hnot_both : ¬ (w ∈ e ∧ w1 ∈ e) := by
          rintro ⟨hwe, hw1e⟩
          rcases he with heE | ⟨z, _, rfl⟩
          · obtain ⟨a, b, hab, rfl⟩ := edge_eq_pair hgraph heE
            have heq : ({a, b} : Set V3) = {w, w1} := by
              ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwe hw1e ⊢
              rcases hwe with hwe1 | hwe2 <;> rcases hw1e with hw1e1 | hw1e2
              · exact absurd (hwe1.trans hw1e1.symm) hw1_ne_w.symm
              · rw [← hwe1, ← hw1e2]
              · rw [← hwe2, ← hw1e1]; tauto
              · exact absurd (hwe2.trans hw1e2.symm) hw1_ne_w.symm
            exact hdiag_not (heq ▸ heE)
          · exact hw1_ne_w (hw1e.trans hwe.symm)
        rw [aff_ge_eq_aff_gt_union_aff_ge hnc_ww1, Set.union_inter_distrib_right,
          Set.union_inter_distrib_right, hdis_gt.inter_eq, Set.empty_union,
          hfan7' {w} hw_mem e he, hfan7' {w1} hw1_mem e he]
        by_cases hwe : w ∈ e
        · have hw1e : w1 ∉ e := fun h => hnot_both ⟨hwe, h⟩
          have h1 : ({w} : Set V3) ∩ e = {w} := Set.singleton_inter_of_mem hwe
          have h2 : ({w1} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hw1e
          have h3 : ({w, w1} : Set V3) ∩ e = {w} := by
            ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨rfl | rfl, hz⟩
              · rfl
              · exact absurd hz hw1e
            · rintro rfl; exact ⟨Or.inl rfl, hwe⟩
          rw [h1, h2, h3]
          have hsub0 : affGe ({(0 : V3)} : Set V3) ∅ ⊆ affGe ({(0 : V3)} : Set V3) {w} := by
            intro y hy
            have hy0 : y = 0 := by
              obtain ⟨f', hfin, hsum, -, hone⟩ := hy
              have hto : hfin.toFinset = ({(0 : V3)} : Finset V3) := by ext z; simp
              rw [hto, Finset.sum_singleton] at hsum hone
              rw [hsum, hone, one_smul]
            rw [hy0]
            have h0w : (0 : V3) ≠ w := (fan_ne_zero' hfan hwV).symm
            have hfin : ({(0 : V3)} ∪ ({w} : Set V3)).Finite :=
              (Set.finite_singleton 0).union (Set.finite_singleton w)
            have hto : hfin.toFinset = ({(0 : V3), w} : Finset V3) := by ext z; simp; tauto
            refine ⟨fun z => if z = 0 then 1 else 0, hfin, ?_, ?_, ?_⟩
            · rw [hto, Finset.sum_pair h0w]; simp [h0w.symm]
            · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [h0w.symm]
            · rw [hto, Finset.sum_pair h0w]; simp [h0w.symm]
          exact Set.union_eq_left.mpr hsub0
        · by_cases hw1e : w1 ∈ e
          · have h1 : ({w} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hwe
            have h2 : ({w1} : Set V3) ∩ e = {w1} := Set.singleton_inter_of_mem hw1e
            have h3 : ({w, w1} : Set V3) ∩ e = {w1} := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨rfl | rfl, hz⟩
                · exact absurd hz hwe
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hw1e⟩
            rw [h1, h2, h3]
            have hsub0 : affGe ({(0 : V3)} : Set V3) ∅ ⊆ affGe ({(0 : V3)} : Set V3) {w1} := by
              intro y hy
              have hy0 : y = 0 := by
                obtain ⟨f', hfin, hsum, -, hone⟩ := hy
                have hto : hfin.toFinset = ({(0 : V3)} : Finset V3) := by ext z; simp
                rw [hto, Finset.sum_singleton] at hsum hone
                rw [hsum, hone, one_smul]
              rw [hy0]
              have h0w1 : (0 : V3) ≠ w1 := (fan_ne_zero' hfan hw1V).symm
              have hfin : ({(0 : V3)} ∪ ({w1} : Set V3)).Finite :=
                (Set.finite_singleton 0).union (Set.finite_singleton w1)
              have hto : hfin.toFinset = ({(0 : V3), w1} : Finset V3) := by ext z; simp; tauto
              refine ⟨fun z => if z = 0 then 1 else 0, hfin, ?_, ?_, ?_⟩
              · rw [hto, Finset.sum_pair h0w1]; simp [h0w1.symm]
              · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp [h0w1.symm]
              · rw [hto, Finset.sum_pair h0w1]; simp [h0w1.symm]
            exact Set.union_eq_right.mpr hsub0
          · have h1 : ({w} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hwe
            have h2 : ({w1} : Set V3) ∩ e = ∅ := Set.singleton_inter_of_notMem hw1e
            have h3 : ({w, w1} : Set V3) ∩ e = ∅ := by
              ext z; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]
              rintro (rfl | rfl) <;> assumption
            rw [h1, h2, h3, Set.union_self]
      intro e1 he1 e2 he2
      have hsplit_mem : ∀ e, e ∈ E1 ∪ {s | ∃ z ∈ V, s = {z}} →
          e = {w, w1} ∨ e ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := by
        rintro e (heE1 | heV)
        · rcases Set.mem_insert_iff.mp heE1 with rfl | heE
          · exact Or.inl rfl
          · exact Or.inr (Or.inl heE)
        · exact Or.inr (Or.inr heV)
      rcases hsplit_mem e1 he1 with rfl | he1' <;> rcases hsplit_mem e2 he2 with rfl | he2'
      · simp
      · exact hpair_inter e2 he2'
      · rw [Set.inter_comm, hpair_inter e1 he1', Set.inter_comm]
      · exact hfan7' e1 he1' e2 he2'
  -- Step 2: `setOfEdge` & degree `> 1` & `dartOfFan`
  have hsoe_sub : ∀ z, setOfEdge z V E ⊆ setOfEdge z V E1 := fun z y hy =>
    ⟨hsubE hy.1, hy.2⟩
  have hcard1 : ∀ z ∈ V, 1 < (setOfEdge z V E1).ncard := fun z hzV =>
    lt_of_lt_of_le (hcard z hzV)
      (Set.ncard_le_ncard (hsoe_sub z) (hfan1.2.2.1.1.subset (fun _ hy => hy.2)))
  have hdart1_eq : dart1OfFan V E1 = dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
    ext d
    simp only [dart1OfFan, Set.mem_setOf_eq, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, E1]
    constructor
    · rintro (heq | hE)
      · right
        have h1 : d.1 ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert d.1 {d.2}
        have h2 : d.2 ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem d.1 rfl
        have hne : d.1 ≠ d.2 := by
          intro h; rw [h] at heq
          have hc : ({w, w1} : Set V3).ncard = 2 := Set.ncard_pair hw1_ne_w.symm
          rw [← heq] at hc; simp at hc
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · exact Or.inr (Prod.ext h1 h2)
        · exact Or.inl (Prod.ext h1 h2)
        · exact absurd (h1.trans h2.symm) hne
      · exact Or.inl hE
    · rintro (hE | rfl | rfl)
      · exact Or.inr hE
      · exact Or.inl (Set.pair_comm w1 w)
      · exact Or.inl rfl
  have hdart_eq : dartOfFan V E1 = dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
    rw [← hdart1_eq]
    ext d
    simp only [dartOfFan, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨-, hdV, hemp⟩ | hd1)
      · exfalso; have h1 := hcard1 d.1 hdV; rw [hemp, Set.ncard_empty] at h1; omega
      · exact hd1
    · exact Or.inr
  -- Step 3: `setOfEdge` at `w1`, `w`, and off `{w1, w}`
  have hsoe_w1 : setOfEdge w1 V E1 = insert w (setOfEdge w1 V E) := by
    ext z; simp only [setOfEdge, Set.mem_setOf_eq, Set.mem_insert_iff, E1]
    constructor
    · rintro ⟨heq | hE, hzV⟩
      · left
        have hz : z ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w1 rfl
        have hne : w1 ≠ z := by
          intro h; rw [← h] at heq
          have hc : ({w, w1} : Set V3).ncard = 2 := Set.ncard_pair hw1_ne_w.symm
          rw [← heq] at hc; simp at hc
        rcases hz with hzw | hzw1
        · exact hzw
        · exact absurd hzw1.symm hne
      · exact Or.inr ⟨hE, hzV⟩
    · rintro (hzw | ⟨hE, hzV⟩)
      · rw [hzw]; exact ⟨Or.inl (Set.pair_comm w1 w), hwV⟩
      · exact ⟨Or.inr hE, hzV⟩
  have hsoe_w : setOfEdge w V E1 = insert w1 (setOfEdge w V E) := by
    ext z; simp only [setOfEdge, Set.mem_setOf_eq, Set.mem_insert_iff, E1]
    constructor
    · rintro ⟨heq | hE, hzV⟩
      · left
        have hz : z ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w rfl
        have hne : w ≠ z := by
          intro h; rw [← h] at heq
          have hc : ({w, w1} : Set V3).ncard = 2 := Set.ncard_pair hw1_ne_w.symm
          rw [← heq] at hc; simp at hc
        rcases hz with hzw | hzw1
        · exact absurd hzw.symm hne
        · exact hzw1
      · exact Or.inr ⟨hE, hzV⟩
    · rintro (rfl | ⟨hE, hzV⟩)
      · exact ⟨Or.inl rfl, hw1V⟩
      · exact ⟨Or.inr hE, hzV⟩
  have hsoe_other : ∀ z, z ≠ w → z ≠ w1 → setOfEdge z V E1 = setOfEdge z V E := by
    intro z hzw hzw1
    ext y; simp only [setOfEdge, Set.mem_setOf_eq, E1, Set.mem_insert_iff]
    constructor
    · rintro ⟨heq | hE, hyV⟩
      · exfalso
        have hz : z ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert z {y}
        rcases hz with rfl | rfl
        · exact hzw rfl
        · exact hzw1 rfl
      · exact ⟨hE, hyV⟩
    · rintro ⟨hE, hyV⟩; exact ⟨Or.inr hE, hyV⟩
  -- Step 4: Strict wedge inclusions via `face_vertex_strict_pos` at `w1` and `w`!
  have hw_in_wedge_w1 : 0 < azim 0 w1 v w ∧ azim 0 w1 v w < azim 0 w1 v q := by
    have h1 : 0 < dotV (crossV w1 v) w :=
      face_vertex_strict_pos hfan hcard h80 hf hw1v_f hwp_f hw1_ne_w.symm (edge_ne_of_fan hfan hvw).symm
    have h2 : 0 < dotV (crossV q w1) w :=
      face_vertex_strict_pos hfan hcard h80 hf hqw1_f hwp_f hqw_ne.symm hw1_ne_w.symm
    have hw_eq := wedge_eq_inter_halfSpaces (fan6_edge' hfan hw1v) (fan6_edge' hfan hw1q)
      (h80 w1 v hw1v).1 (h80 w1 v hw1v).2
    have hmem : w ∈ wedge 0 w1 v q := by rw [hw_eq]; exact ⟨h1, h2⟩
    exact hmem.2
  have hw1_in_wedge_w : 0 < azim 0 w p w1 ∧ azim 0 w p w1 < azim 0 w p v := by
    have h1 : 0 < dotV (crossV w p) w1 :=
      face_vertex_strict_pos hfan hcard h80 hf hwp_f hw1v_f hw1_ne_w hpw1_ne.symm
    have h2 : 0 < dotV (crossV v w) w1 :=
      face_vertex_strict_pos hfan hcard h80 hf hvw_f hw1v_f (edge_ne_of_fan hfan hw1v) hw1_ne_w
    have h80_wp := h80 w p hwp
    rw [hσwp] at h80_wp
    have hw_eq := wedge_eq_inter_halfSpaces (fan6_edge' hfan hwp) (fan6_edge' hfan hwv)
      h80_wp.1 h80_wp.2
    have hmem : w1 ∈ wedge 0 w p v := by rw [hw_eq]; exact ⟨h1, h2⟩
    exact hmem.2
  -- Apply `sigmaFan_insert_between` at `w1` and `w`!
  have hw_not_w1 : w ∉ setOfEdge w1 V E := fun h =>
    hdiag_not (by rw [Set.pair_comm]; exact (properties_of_setOfEdge_fan 0 V E w1 w hfan).mpr h)
  have hw1_not_w : w1 ∉ setOfEdge w V E := fun h =>
    hdiag_not ((properties_of_setOfEdge_fan 0 V E w w1 hfan).mpr h)
  have hw1w_E1 : {w1, w} ∈ E1 := by rw [Set.pair_comm]; exact Set.mem_insert _ _
  have hww1_E1 : {w, w1} ∈ E1 := Set.mem_insert _ _
  obtain ⟨hσ_w1v, hσ_w1w, h0_w1w, hlt_w1w, hσ_w1_rest⟩ :=
    sigmaFan_insert_between hfan hfan1 hw1v hcw1 hsoe_w1 hw_not_w1 hw1w_E1 hsubE
      hw_in_wedge_w1.1 hw_in_wedge_w1.2
  have hlt_wp_w1 : azim 0 w p w1 < azim 0 w p (sigmaFan 0 V E w p) := by
    rw [hσwp]; exact hw1_in_wedge_w.2
  obtain ⟨hσ_wp, hσ_ww1, h0_ww1, hlt_ww1, hσ_w_rest⟩ :=
    sigmaFan_insert_between hfan hfan1 hwp hcw hsoe_w hw1_not_w hww1_E1 hsubE
      hw1_in_wedge_w.1 hlt_wp_w1
  rw [hσwp] at hσ_ww1 h0_ww1 hlt_ww1
  -- Step 5: `fan80 0 V E1`
  have h80_1 : fan80 0 V E1 := by
    intro a b hab
    by_cases ha_w1 : a = w1
    · rw [ha_w1] at hab ⊢
      by_cases hb_v : b = v
      · rw [hb_v, hσ_w1v]
        exact ⟨hw_in_wedge_w1.1, lt_trans hw_in_wedge_w1.2 (h80 w1 v hw1v).2⟩
      · by_cases hb_w : b = w
        · rw [hb_w, hσ_w1w]
          exact ⟨h0_w1w, lt_trans hlt_w1w (h80 w1 v hw1v).2⟩
        · have habE : {w1, b} ∈ E := by
            rcases Set.mem_insert_iff.mp hab with heq | hE
            · exfalso
              have hb' : b ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w1 rfl
              rcases hb' with hbw | hbw1
              · exact hb_w hbw
              · exact (edge_ne_of_fan hfan1 hab) hbw1.symm
            · exact hE
          have hbS : b ∈ setOfEdge w1 V E := (properties_of_setOfEdge_fan 0 V E w1 b hfan).mp habE
          rw [hσ_w1_rest b hbS hb_v]
          exact h80 w1 b habE
    · by_cases ha_w : a = w
      · rw [ha_w] at hab ⊢
        by_cases hb_p : b = p
        · rw [hb_p, hσ_wp]
          have h80_wp := (h80 w p hwp).2; rw [hσwp] at h80_wp
          exact ⟨hw1_in_wedge_w.1, lt_trans hw1_in_wedge_w.2 h80_wp⟩
        · by_cases hb_w1 : b = w1
          · rw [hb_w1, hσ_ww1]
            have h80_wp := (h80 w p hwp).2; rw [hσwp] at h80_wp
            exact ⟨h0_ww1, lt_trans hlt_ww1 h80_wp⟩
          · have habE : {w, b} ∈ E := by
              rcases Set.mem_insert_iff.mp hab with heq | hE
              · exfalso
                have hb' : b ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert_of_mem w rfl
                rcases hb' with hbw | hbw1
                · exact (edge_ne_of_fan hfan1 hab) hbw.symm
                · exact hb_w1 hbw1
              · exact hE
            have hbS : b ∈ setOfEdge w V E := (properties_of_setOfEdge_fan 0 V E w b hfan).mp habE
            rw [hσ_w_rest b hbS hb_p]
            exact h80 w b habE
      · have habE : {a, b} ∈ E := by
          rcases Set.mem_insert_iff.mp hab with heq | hE
          · exfalso
            have ha' : a ∈ ({w, w1} : Set V3) := heq ▸ Set.mem_insert a {b}
            rcases ha' with haw | haw1
            · exact ha_w haw
            · exact ha_w1 haw1
          · exact hE
        have hσ_eq : sigmaFan 0 V E1 a b = sigmaFan 0 V E a b := by
          unfold sigmaFan; rw [hsoe_other a ha_w ha_w1]
        rw [hσ_eq]
        exact h80 a b habE
  refine ⟨hfan1, hcard1, hdart_eq, h80_1, hσ_w1w, hσ_w1v, hσ_ww1, hσ_wp, ?_, ?_⟩
  · intro y hyE hyv
    exact hσ_w1_rest y ((properties_of_setOfEdge_fan 0 V E w1 y hfan).mp hyE) hyv
  · intro y hyE hyp
    exact hσ_w_rest y ((properties_of_setOfEdge_fan 0 V E w y hfan).mp hyE) hyp

end Kepler.Text.Fan.GaussBonnet
