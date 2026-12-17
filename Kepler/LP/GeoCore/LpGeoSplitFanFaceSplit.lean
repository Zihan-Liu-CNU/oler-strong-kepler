/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFanFaceSplit - S2c(ii) of the split-fan
  package: face-map invariance off the split face, and the neighbor-set
  (setOfEdge) cases on the split fan
  (HOL `add_triangle-compiled.hl` 1056 / 1081; toolkit for :811).

  Contents: `face_last_point'`, the three `setOfEdge` cases,
  `f_split_fan_face_eq` (HOL :1056), `face_split_fan_face` (HOL :1081).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoSplitFanFSplit

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 `setOfEdge` on the split fan -/

/-- Adding `{w, σ_v w}` adds exactly `σ_v w` to the neighbor set of `w`
(no freshness assumption needed: `insert` absorbs duplicates). -/
theorem setOfEdge_splitFanEdge_w {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hne : sigmaFan 0 V E v w ≠ w) (hV : sigmaFan 0 V E v w ∈ V) :
    setOfEdge w V (splitFanEdge V E v w)
      = insert (sigmaFan 0 V E v w) (setOfEdge w V E) := by
  ext z
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hz⟩
    · rcases Set.pair_eq_pair_iff.mp heq with ⟨-, hz1⟩ | ⟨h, -⟩
      · exact Or.inl hz1
      · exact absurd h.symm hne
    · exact Or.inr ⟨hE, hz⟩
  · rintro (rfl | ⟨hE, hz⟩)
    · exact ⟨Or.inl rfl, hV⟩
    · exact ⟨Or.inr hE, hz⟩

/-- Adding `{w, σ_v w}` adds exactly `w` to the neighbor set of `σ_v w`. -/
theorem setOfEdge_splitFanEdge_w1 {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hne : sigmaFan 0 V E v w ≠ w) (hV : w ∈ V) :
    setOfEdge (sigmaFan 0 V E v w) V (splitFanEdge V E v w)
      = insert w (setOfEdge (sigmaFan 0 V E v w) V E) := by
  ext z
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hz⟩
    · rcases Set.pair_eq_pair_iff.mp heq with ⟨h, -⟩ | ⟨-, hz1⟩
      · exact absurd h hne
      · exact Or.inl hz1
    · exact Or.inr ⟨hE, hz⟩
  · rintro (hz | ⟨hE, hz⟩)
    · subst z
      exact ⟨Or.inl (Set.pair_comm (sigmaFan 0 V E v w) w), hV⟩
    · exact ⟨Or.inr hE, hz⟩

/-- Adding `{w, σ_v w}` does not change the neighbor set of `x` when
`x ∉ {w, σ_v w}`. -/
theorem setOfEdge_splitFanEdge_eq_of_ne {V : Set V3} {E : Set (Set V3)} {v w x : V3}
    (hxw : x ≠ w) (hxw1 : x ≠ sigmaFan 0 V E v w) :
    setOfEdge x V (splitFanEdge V E v w) = setOfEdge x V E := by
  ext z
  unfold setOfEdge splitFanEdge
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨heq | hE, hz⟩
    · rcases Set.pair_eq_pair_iff.mp heq with ⟨h1, -⟩ | ⟨h2, -⟩
      · exact absurd h1 hxw
      · exact absurd h2 hxw1
    · exact ⟨hE, hz⟩
  · rintro ⟨hE, hy⟩
    exact ⟨Or.inr hE, hy⟩

/-- HOL `FACE_LAST_POINT` (`hypermap_and_fan.hl:1302`): for a fan dart
`(v,w)`, the last point `(σ_v w, v)` belongs to the face of `(v,w)`. -/
private theorem face_last_point' {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    (sigmaFan 0 V E v w, v) ∈ (hypermapOfFanTl V E hfan).face (v, w) := by
  have hvu : ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd)
    have h1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr h
    rwa [Set.pair_comm v (sigmaFan 0 V E v w)] at h1
  have hvu_dart : (sigmaFan 0 V E v w, v) ∈ dart1OfFan V E := hvu
  have hvw1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E := by
    rw [Set.pair_comm v (sigmaFan 0 V E v w)]
    exact hvu
  have hinv : inverseSigmaFan 0 V E v (sigmaFan 0 V E v w) = w := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := sigmaFan 0 V E v w) hfan hvw1]
    exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd
  have hfm : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) := by
    rw [faceMapTl_apply hvu_dart]
    unfold fFanPair
    rw [hinv]
  have hsym : (hypermapOfFanTl V E hfan).faceMap.symm (v, w) =
      (sigmaFan 0 V E v w, v) :=
    (Equiv.symm_apply_eq _).mpr hfm.symm
  have hmem := Kepler.Text.Hypermap.faceMap_symm_mem_face (hypermapOfFanTl V E hfan)
    (Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w))
  rwa [hsym] at hmem

/-! ## §3 `f_split_fan_face_eq` (HOL add_triangle:1056) -/

/-- HOL `f_split_fan_face_eq` (`add_triangle-compiled.hl:1056`): off the
split face the face map is unchanged. -/
theorem f_split_fan_face_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    fFanPair 0 V (splitFanEdge V E v w) d = fFanPair 0 V E d := by
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdE; exact hdE
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hf := f_split_fan_face hfan hfs hd0 h3
    have hwv_notin : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E := by
      intro hmem
      exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
        rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
    have hdE2 : d ∈ dartOfFan V (splitFanEdge V E v w) :=
      Or.inr (dart1_subset_splitFanEdge v w hdE1)
    have hvuE : ({sigmaFan 0 V E v w, v} : Set V3) ∈ E := by
      have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
        ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
      have h1 : ({v, sigmaFan 0 V E v w} : Set V3) ∈ E :=
        (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr h
      rwa [Set.pair_comm v (sigmaFan 0 V E v w)] at h1
    refine hf.2.2.2.2 d hdE2 ?_ ?_ ?_ ?_
    · intro h
      apply hface
      rw [h]
      exact Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w)
    · intro h
      apply hwv_notin
      rw [h] at hdE1
      simpa only [dart1OfFan, Set.mem_setOf_eq] using hdE1
    · intro h
      apply hwv_notin
      rw [h] at hdE1
      have hE : ({sigmaFan 0 V E v w, w} : Set V3) ∈ E := by
        simpa only [dart1OfFan, Set.mem_setOf_eq] using hdE1
      rwa [Set.pair_comm (sigmaFan 0 V E v w) w] at hE
    · intro h
      apply hface
      rw [h]
      rw [Kepler.Text.Hypermap.face_eq_of_mem (hypermapOfFanTl V E hfan)
        (face_last_point' hfan hd1)]
      exact face_last_point' hfan hvuE
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd hsplit
      simpa [splitFanFace_snd] using this
    rw [hE]


/-! ## §4 `face_split_fan_face` (HOL add_triangle:1081) -/

/-- HOL `face_split_fan_face` (`add_triangle-compiled.hl:1081`): off the
split face, the face of a dart of the old fan is unchanged. -/
theorem face_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w)) {d : V3 × V3}
    (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face d =
      (hypermapOfFanTl V E hfan).face d := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdE; exact hdE
  -- off the split face the step maps agree
  have hstep : ∀ x ∈ dart1OfFan V E,
      x ∉ (hypermapOfFanTl V E hfan).face (v, w) →
      (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap x =
        (hypermapOfFanTl V E hfan).faceMap x := by
    intro x hx hxface
    rw [faceMapTl_apply (hfan := hfan2) (dart1_subset_splitFanEdge v w hx),
      faceMapTl_apply (hfan := hfan) hx]
    exact f_split_fan_face_eq hfan hfs hd
      (by rwa [p22b_fs_dartOfFan_eq hfan hfs]) hxface
  have key : ∀ n : ℕ,
      (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap^[n] d =
        (hypermapOfFanTl V E hfan).faceMap^[n] d ∧
      (hypermapOfFanTl V E hfan).faceMap^[n] d ∈ dart1OfFan V E ∧
      (hypermapOfFanTl V E hfan).faceMap^[n] d ∉
        (hypermapOfFanTl V E hfan).face (v, w) := by
    intro n
    induction n with
    | zero =>
      exact ⟨rfl, hdE1, hface⟩
    | succ n ih =>
      obtain ⟨heq, hmem, hnot⟩ := ih
      have hstepn := hstep ((hypermapOfFanTl V E hfan).faceMap^[n] d) hmem hnot
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hstepn]
      · rw [Function.iterate_succ_apply', faceMapTl_apply hmem]
        exact fFanPair_mem_dart1 hfan hmem
      · rw [Function.iterate_succ_apply']
        intro hcon
        apply hnot
        have hfmap : (hypermapOfFanTl V E hfan).faceMap
            ((hypermapOfFanTl V E hfan).faceMap^[n] d) ∈
            (hypermapOfFanTl V E hfan).face ((hypermapOfFanTl V E hfan).faceMap^[n] d) :=
          apply_mem_orbitMap _ _
        have h1 : (hypermapOfFanTl V E hfan).face
            ((hypermapOfFanTl V E hfan).faceMap^[n] d) =
            (hypermapOfFanTl V E hfan).face
              ((hypermapOfFanTl V E hfan).faceMap
                ((hypermapOfFanTl V E hfan).faceMap^[n] d)) :=
          Kepler.Text.Hypermap.face_eq_of_mem _ hfmap
        have h2 : (hypermapOfFanTl V E hfan).face
            ((hypermapOfFanTl V E hfan).faceMap
              ((hypermapOfFanTl V E hfan).faceMap^[n] d)) =
            (hypermapOfFanTl V E hfan).face (v, w) :=
          (Kepler.Text.Hypermap.face_eq_of_mem _ hcon).symm
        have hmem2 := Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan)
          ((hypermapOfFanTl V E hfan).faceMap^[n] d)
        rwa [h1, h2] at hmem2
  have hpow : ∀ n : ℕ,
      ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ n) d =
        ((hypermapOfFanTl V E hfan).faceMap ^ n) d := by
    intro n
    simpa only [Equiv.Perm.coe_pow] using (key n).1
  have horb := orbitMap_eq_of_pow_apply_eq
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap
    (hypermapOfFanTl V E hfan).faceMap d hpow
  show orbitMap
      (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap d =
    orbitMap (hypermapOfFanTl V E hfan).faceMap d
  exact horb


end Kepler.Text.LP.GeoCore.SplitFan
