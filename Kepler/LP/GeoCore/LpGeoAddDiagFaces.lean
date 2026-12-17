/-
  Kepler.Text.LP.GeoCore.LpGeoAddDiagFaces - S4a of the split-face cure:
  HOL `faces_add_diag` (`lp_ineqs_proofs-compiled.hl:825`): the face set of
  `add_diag` is the two new split faces plus the old face set minus the split
  face.  `add_diag` is `splitFanEdge` on a `dart1OfFan` dart.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoSplitFanExplicit

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-- HOL `faces_add_diag` (`lp_ineqs_proofs-compiled.hl:825`). -/
theorem faces_addDiag {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (addDiag V E (v, w))) :
    let w1 := sigmaFan 0 V E v w
    (hypermapOfFanTl V (addDiag V E (v, w)) hfan2).faceSet =
      insert ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (v, w))
        (insert ((hypermapOfFanTl V (addDiag V E (v, w)) hfan2).face (w1, w))
          ((hypermapOfFanTl V E hfan).faceSet \
            {(hypermapOfFanTl V E hfan).face (v, w)})) := by
  intro w1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hadd : addDiag V E (v, w) = splitFanEdge V E v w := by
    rw [addDiag_of_mem hd1]; rfl
  simp only [hadd] at hfan2 ⊢
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  -- `dart1` of the split fan: the old darts plus the two inserted ones
  have hDART2 := hsplit.2.1
  rw [splitFanFace_snd] at hDART2
  have hDART1 : dart1OfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
    rw [← p22b_fs_dartOfFan_eq hfan2 hFS2]
    exact hDART2
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · -- ---- card > 3: the explicit face split ----
    set H := hypermapOfFanTl V E hfan with hH
    set H2 := hypermapOfFanTl V (splitFanEdge V E v w) hfan2 with hH2
    have hface := face_split_fan_face_explicit hfan hfs hd0 hfan2 h3
    dsimp only at hface
    obtain ⟨hF2a_eq, hF2b_eq, -, -, hd0_in, hlast_in, hw1w_notF, -, -, -⟩ := hface
    -- memberships of the two new faces
    have hvw1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
      dart1_subset_splitFanEdge v w hd1
    have hw1w1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
      rw [hDART1]; exact Or.inr (by simp)
    have hww11 : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
      rw [hDART1]; exact Or.inr (by simp)
    have hF2a_mem : H2.face (v, w) ∈ H2.faceSet :=
      ⟨(v, w), mem_dartsTl hvw1, rfl⟩
    have hF2b_mem : H2.face (w1, w) ∈ H2.faceSet :=
      ⟨(w1, w), mem_dartsTl hw1w1, rfl⟩
    have hF_mem : H.face (v, w) ∈ H.faceSet :=
      ⟨(v, w), mem_dartsTl hd1, rfl⟩
    -- faces of old darts off the split face are unchanged
    have hoff : ∀ y ∈ dart1OfFan V E, y ∉ H.face (v, w) → H2.face y = H.face y :=
      fun y hy hyF => face_split_fan_face hfan hfs hd0 hfan2 (Or.inr hy) hyF
    ext f
    constructor
    · -- ---- forward: classify the `H2`-face of every `H2`-dart ----
      rintro ⟨y, hy, rfl⟩
      have hy1 : y ∈ dart1OfFan V (splitFanEdge V E v w) := dartsTl_mem hy
      rw [hDART1] at hy1
      rcases hy1 with hyE | hyNew
      · -- an old dart
        by_cases hyF : y ∈ H.face (v, w)
        · -- on the old split face
          by_cases hyd0 : y = (v, w)
          · rw [hyd0]; exact Or.inl rfl
          by_cases hylast : y = (w1, v)
          · -- `(w1,v)` lies on the new triangle `F2a`
            have hyF2a : y ∈ H2.face (v, w) := by
              rw [hF2a_eq, hylast]
              exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inr rfl)))
            exact Or.inl (Hypermap.face_eq_of_mem H2 hyF2a).symm
          · -- the rest of `F` lies on `F2b`
            have hyF2b : y ∈ H2.face (w1, w) := by
              rw [hF2b_eq]
              refine Set.mem_insert_iff.mpr (Or.inr ⟨hyF, ?_⟩)
              intro h
              rcases h with h | h
              · exact hyd0 h
              · exact hylast h
            exact Or.inr (Or.inl (Hypermap.face_eq_of_mem H2 hyF2b).symm)
        · -- off the split face: same old face, and it is not `F`
          have hEq := hoff y hyE hyF
          refine Or.inr (Or.inr ⟨⟨y, mem_dartsTl hyE, hEq.symm⟩, ?_⟩)
          intro hcon
          rw [Set.mem_singleton_iff] at hcon
          exact hyF ((hEq.symm.trans hcon) ▸ Hypermap.mem_face_self H y)
      · -- one of the two inserted darts
        rcases hyNew with hw1w | hww1
        · rw [hw1w]; exact Or.inr (Or.inl rfl)
        · rw [hww1]
          have hyF2a : (w, w1) ∈ H2.face (v, w) := by
            rw [hF2a_eq]
            exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inl rfl)))
          exact Or.inl (Hypermap.face_eq_of_mem H2 hyF2a).symm
    · -- ---- backward ----
      rintro (hf2a | hf2b | ⟨hf, hfne⟩)
      · rw [hf2a]; exact hF2a_mem
      · rw [hf2b]; exact hF2b_mem
      · obtain ⟨y, hy, hfy⟩ := hf
        have hyE : y ∈ dart1OfFan V E := dartsTl_mem hy
        have hyF : y ∉ H.face (v, w) := by
          intro hcon
          refine hfne ?_
          rw [Set.mem_singleton_iff]
          exact hfy.symm.trans (Hypermap.face_eq_of_mem H hcon).symm
        have hEq := hoff y hyE hyF
        exact ⟨y, mem_dartsTl (dart1_subset_splitFanEdge v w hyE), hEq.trans hfy⟩
  · -- ---- card = 3: the split is the identity ----
    have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd0 with h | h
      · exact h
      · omega
    have hsplit_eq := splitFanFace_eq_of_three hfan hd1 h3eq
    have hE : splitFanEdge V E v w = E := by
      have h := congrArg Prod.snd hsplit_eq
      simpa only [splitFanFace_snd] using h
    revert hfan2
    simp only [hE]
    intro hfan2
    obtain ⟨-, -, -, -, -, -, hww1_dart, -⟩ := wk_fan3 hfan hd1 h3eq
    have hw1w_dart : (w1, w) ∈ dart1OfFan V E := by
      show ({w1, w} : Set V3) ∈ E
      rw [Set.pair_comm w1 w]
      exact hww1_dart
    have hF_mem : (hypermapOfFanTl V E hfan2).face (v, w)
        ∈ (hypermapOfFanTl V E hfan2).faceSet :=
      ⟨(v, w), mem_dartsTl hd1, rfl⟩
    have hG_mem : (hypermapOfFanTl V E hfan2).face (w1, w)
        ∈ (hypermapOfFanTl V E hfan2).faceSet :=
      ⟨(w1, w), mem_dartsTl hw1w_dart, rfl⟩
    ext f
    constructor
    · intro hf
      by_cases hfF : f = (hypermapOfFanTl V E hfan2).face (v, w)
      · exact Or.inl hfF
      · exact Or.inr (Or.inr ⟨hf, hfF⟩)
    · rintro (h1 | h2 | ⟨hf, -⟩)
      · rw [h1]; exact hF_mem
      · rw [h2]; exact hG_mem
      · exact hf


end Kepler.Text.LP.GeoCore.SplitFan
