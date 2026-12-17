/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFanNSplit — S2 (wave 1) of the split-fan
  package: the `n`-map (sigma) behaviour on the split fan
  (HOL `add_triangle-compiled.hl:849/980/994`).

  Contents:
  * `n_split_fan_face` (HOL :849) — the four special `σ` values on the split
    fan plus the "no change off the special darts" clause, via the landed
    `SIGMA_FAN_OF_FANADD_AT_POINT1/2/3/4/5/6` (`ConformingAuto10/11`);
  * `n_split_fan_face_eq1` (HOL :980);
  * `n_split_fan_face_eq2` (HOL :994).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoSplitFan

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Set-of-edge invariance off the diagonal endpoints -/

/-- Adding the edge `{w, σ_v w}` does not change `setOfEdge x` when
`x ∉ {w, σ_v w}`. -/
private theorem soe_splitFanEdge_eq {V : Set V3} {E : Set (Set V3)} {v w x : V3}
    (hxw : x ≠ w) (hxw1 : x ≠ sigmaFan 0 V E v w) :
    setOfEdge x V (splitFanEdge V E v w) = setOfEdge x V E := by
  ext y
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hy⟩
    · exfalso
      have hxmem : x ∈ ({w, sigmaFan 0 V E v w} : Set V3) := by
        rw [← heq]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      rcases Set.mem_insert_iff.mp hxmem with h | h
      · exact hxw h
      · exact hxw1 h
    · exact ⟨hE, hy⟩
  · rintro ⟨hE, hy⟩
    exact ⟨Or.inr hE, hy⟩

/-! ## §1 `n_split_fan_face` (HOL add_triangle:849) -/

/-- HOL `n_split_fan_face` (`add_triangle-compiled.hl:849`): the `σ`-map of
the split fan on the four special darts, and identity with the old `σ`
elsewhere. -/
theorem n_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    let n := nFanPair 0 V (splitFanEdge V E v w)
    n (w1, w) = nFanPair 0 V E (w1, v) ∧
    n (w1, v) = (w1, w) ∧
    n d2 = (w, w1) ∧
    n (w, w1) = (w, v) ∧
    (∀ d : V3 × V3, d ∈ dartOfFan V (splitFanEdge V E v w) →
      d ≠ (w1, w) → d ≠ (w1, v) → d ≠ d2 → d ≠ (w, w1) →
      n d = nFanPair 0 V E d) := by
  intro w1 d2 n
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
  have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs
  have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hd1).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1
  have hv_ne_w1 : v ≠ w1 := by
    intro h
    have hθ : 0 < azim 0 v w w1 := (h80 v w hd1).1
    rw [← h] at hθ
    have hz : azim 0 v w v = 0 := by
      unfold azim
      rw [if_pos]
      right
      exact collinear3_pair_right (v0 := (0 : V3)) (v1 := v) (x := v) rfl
    rw [hz] at hθ
    linarith
  have hwv_notin : ({w, w1} : Set V3) ∉ E := by
    intro hmem
    exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
      rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
  obtain ⟨hFAN2, -, hDART2, -, hσ1, hσ2, hσ3, hσ4, hσ_w1_rest, hσ_w_rest⟩ :=
    Kepler.Text.Fan.GaussBonnet.splitFanDiag_suite hfan hcard1 h80 hd1 hwv_notin
  have hEsplit : insert {(v, w).2, sigmaFan 0 V E (v, w).1 (v, w).2} E = splitFanEdge V E v w := rfl
  rw [hEsplit] at hFAN2 hDART2 hσ1 hσ2 hσ3 hσ4 hσ_w1_rest hσ_w_rest
  -- p = inverse1SigmaFan w v; d2 = (w, p)
  set p : V3 := inverse1SigmaFan 0 V E w v with hp
  have hd2p : d2 = (w, p) := by
    show fFanPair 0 V E (v, w) = (w, p)
    unfold fFanPair
    rw [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan hwvE]
  have h1 : n (w1, w) = nFanPair 0 V E (w1, v) := by
    show (w1, sigmaFan 0 V (splitFanEdge V E v w) w1 w) =
      (w1, sigmaFan 0 V E w1 v)
    rw [hσ1]
  have h2 : n (w1, v) = (w1, w) := by
    show (w1, sigmaFan 0 V (splitFanEdge V E v w) w1 v) = (w1, w)
    rw [hσ2]
  have h3' : n d2 = (w, w1) := by
    show (w, sigmaFan 0 V (splitFanEdge V E v w) w d2.2) = (w, w1)
    rw [show d2.2 = p from congrArg Prod.snd hd2p]
    rw [hσ4]
  have h4 : n (w, w1) = (w, v) := by
    show (w, sigmaFan 0 V (splitFanEdge V E v w) w w1) = (w, v)
    rw [hσ3]
  refine ⟨h1, h2, h3', h4, ?_⟩
  intro d hdmem hne1 hne2 hne3 hne4
  have hdmem' : d ∈ dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) :=
    hDART2 ▸ hdmem
  have hdE : d ∈ dart1OfFan V E := by
    rcases (Set.mem_union _ _ _).mp hdmem' with h | h
    · exact h
    · rcases Set.mem_insert_iff.mp h with h' | h'
      · exact absurd h' hne1
      · rw [Set.mem_singleton_iff] at h'
        exact absurd h' hne4
  show (d.1, sigmaFan 0 V (splitFanEdge V E v w) d.1 d.2) =
    (d.1, sigmaFan 0 V E d.1 d.2)
  by_cases hxv : d.1 = v
  · have hxw : d.1 ≠ w := by rw [hxv]; exact hvw_ne
    have hxw1 : d.1 ≠ w1 := by rw [hxv]; exact hv_ne_w1
    have hsoe := soe_splitFanEdge_eq (v := v) (w := w) (x := d.1) hxw hxw1
    unfold sigmaFan
    rw [hsoe]
  by_cases hxw : d.1 = w
  · have hd2' : d = (w, d.2) := by
      conv => lhs; rw [show d = (d.1, d.2) from rfl, hxw]
    have hd2E : ({w, d.2} : Set V3) ∈ E := by
      rw [hd2'] at hdE; exact hdE
    by_cases hyw1 : d.2 = w1
    · exact absurd (hd2'.trans (by rw [hyw1])) hne4
    by_cases hyp : d.2 = p
    · have hd_eq : d = d2 := by rw [hd2', hyp, hd2p]
      exact absurd hd_eq hne3
    · rw [show d.1 = w from hxw, hσ_w_rest d.2 hd2E hyp]
  by_cases hxw1 : d.1 = w1
  · have hd2' : d = (w1, d.2) := by
      conv => lhs; rw [show d = (d.1, d.2) from rfl, hxw1]
    have hd2E : ({w1, d.2} : Set V3) ∈ E := by
      rw [hd2'] at hdE; exact hdE
    by_cases hyv : d.2 = v
    · exact absurd (hd2'.trans (by rw [hyv])) hne2
    · rw [show d.1 = w1 from hxw1, hσ_w1_rest d.2 hd2E hyv]
  · have hsoe := soe_splitFanEdge_eq (v := v) (w := w) (x := d.1) hxw hxw1
    unfold sigmaFan
    rw [hsoe]


/-! ## §2 `n_split_fan_face_eq1/eq2` (HOL add_triangle:980/994) -/

/-- HOL `n_split_fan_face_eq1` (`add_triangle-compiled.hl:980`). -/
theorem n_split_fan_face_eq1 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdmem : d ∈ dartOfFan V (splitFanEdge V E v w))
    (hx1 : d.1 ≠ sigmaFan 0 V E v w) (hx2 : d.1 ≠ w) :
    nFanPair 0 V (splitFanEdge V E v w) d = nFanPair 0 V E d := by
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hn := n_split_fan_face hfan hfs hd0 h3
    refine hn.2.2.2.2 d hdmem ?_ ?_ ?_ ?_
    · intro h; exact hx1 (by simpa using congrArg Prod.fst h)
    · intro h; exact hx1 (by simpa using congrArg Prod.fst h)
    · intro h; exact hx2 (by simpa [fFanPair] using congrArg Prod.fst h)
    · intro h; exact hx2 (by simpa using congrArg Prod.fst h)
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd hsplit
      simpa [splitFanFace_snd] using this
    rw [hE]

/-- HOL `n_split_fan_face_eq2` (`add_triangle-compiled.hl:994`). -/
theorem n_split_fan_face_eq2 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    nFanPair 0 V (splitFanEdge V E v w) d = nFanPair 0 V E d := by
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdE; exact hdE
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
  have hvuE : ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr h
    rwa [Set.pair_comm v (sigmaFan 0 V E v w)] at h1
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hn := n_split_fan_face hfan hfs hd0 h3
    have hwv_notin : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E := by
      intro hmem
      exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
        rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
    have hDART2 := (fan_split_fan_face hfan hfs hd0).2.1
    have hmemE1 : d ∈ dartOfFan V (splitFanEdge V E v w) := by
      rw [← splitFanFace_snd]
      rw [hDART2]; exact Or.inl hdE1
    by_cases hw1v : d = (sigmaFan 0 V E v w, v)
    · exfalso
      apply hface
      rw [hw1v]
      -- (w1,v) is the last face dart
      have hinv1 : inverseSigmaFan 0 V E v (sigmaFan 0 V E v w) = w := by
        rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := sigmaFan 0 V E v w) hfan
          (by rw [show ({v, sigmaFan 0 V E v w} : Set V3) =
            {sigmaFan 0 V E v w, v} from Set.pair_comm v _]; exact hvuE)]
        exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
      have hfm1 : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) := by
        rw [faceMapTl_apply hvuE]
        unfold fFanPair
        rw [hinv1]
      have hsymm : (hypermapOfFanTl V E hfan).faceMap.symm (v, w) =
          (sigmaFan 0 V E v w, v) :=
        (Equiv.symm_apply_eq (hypermapOfFanTl V E hfan).faceMap).mpr hfm1.symm
      have hmem := Kepler.Text.Hypermap.faceMap_symm_mem_face (hypermapOfFanTl V E hfan)
        (Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w))
      rw [hsymm] at hmem
      exact hmem
    by_cases hd2 : d = fFanPair 0 V E (v, w)
    · exfalso
      apply hface
      have hfm : (hypermapOfFanTl V E hfan).faceMap (v, w) = fFanPair 0 V E (v, w) :=
        faceMapTl_apply hd1
      have hmem := apply_mem_orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)
      rw [hfm] at hmem
      rw [← hd2] at hmem
      exact hmem
    refine hn.2.2.2.2 d hmemE1 ?_ hw1v hd2 ?_
    · intro h
      subst h
      exact hwv_notin (by
        have hmem : ({sigmaFan 0 V E v w, w} : Set V3) ∈ E := hdE1
        rwa [Set.pair_comm (sigmaFan 0 V E v w) w] at hmem)
    · intro h
      subst h
      exact hwv_notin hdE1
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd hsplit
      simpa [splitFanFace_snd] using this
    rw [hE]


end Kepler.Text.LP.GeoCore.SplitFan
