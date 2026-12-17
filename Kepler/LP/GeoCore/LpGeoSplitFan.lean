/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFan — S1 of the split-fan package
  (lane `hlp-splitface-cure-w2`; HOL `add_triangle-compiled.hl` 18/563/641/661/746).

  Contents (A–F):
  * A `splitFanFace` / `splitFanEdge` (HOL `split_fan_face`, :18);
  * B `addDiag` (HOL `add_diag`, `lp_ineqs_proofs-compiled.hl:24`);
  * C `fs_diag_not_in_dart` (HOL `fully_surrounded_diag_not_in_dart`, :661);
  * D `splitFanFace_eq_of_three` (HOL `split_fan_face_eq`, :563);
  * F `fs_face_card_alt` (HOL `fully_surrounded_card_face_alt`, :641);
  * E `fan_split_fan_face` (HOL `fan_split_fan_face`, :746), via the
    landed FANADD layer (`STEP3_REDUCE_FAN`/`DART_FANADD_EQ_DART_FAN_ADD_2DART`/
    `FAN80_FANADD`, `ConformingAuto9/15`).

  The HOL `aux_lemma`/`ext_dart`/`fan_hypermaps_iso_explicit2` transport layer
  is NOT needed: Lean's `hypermapOfFan` already carries pair darts and
  `f1Fan` is the face step, so `STEP3_REDUCE_FAN` applies directly with
  `(v, u, w) = (σ_v w, v, w)`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Fan.GaussBonnet.SplitFanDiag
public import Kepler.Text.Local.FullySurroundedSlice
public import Kepler.Text.Local.TameLp.ListHypermap
public import Kepler.Text.Fan.AzimBridge

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 Definitions (A/B, HOL `split_fan_face` / `add_diag`) -/

/-- The edge set of the split fan: `{w, σ_v w} INSERT E`. -/
noncomputable def splitFanEdge (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    Set (Set V3) :=
  insert {w, sigmaFan 0 V E v w} E

/-- HOL `split_fan_face` (`add_triangle-compiled.hl:18`):
`split_fan_face (V,E) (v,w) = (V, {w, σ_v w} INSERT E)`. -/
noncomputable def splitFanFace (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    Set V3 × Set (Set V3) :=
  (V, splitFanEdge V E v w)

@[simp] theorem splitFanFace_snd (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    (splitFanFace V E v w).2 = splitFanEdge V E v w := rfl

/-- HOL `add_diag` (`lp_ineqs_proofs-compiled.hl:24`), set-comprehension form:
`if d ∈ dart1 then {d.2, σ_d d.2} INSERT E else E` is the same set as
`E ∪ ({d.2, σ_d d.2} if d ∈ dart1 else ∅)`; the comprehension avoids the
decidability instance on `dart1OfFan` (classical `if`), keeping the axiom
footprint canonical. -/
noncomputable def addDiag (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    Set (Set V3) :=
  {e | e ∈ E ∨ (d ∈ dart1OfFan V E ∧ e = {d.2, sigmaFan 0 V E d.1 d.2})}

/-- `add_diag` on a fan dart: the diagonal is inserted. -/
theorem addDiag_of_mem {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) :
    addDiag V E d = insert {d.2, sigmaFan 0 V E d.1 d.2} E := by
  ext e
  unfold addDiag
  constructor
  · rintro (h | ⟨-, rfl⟩)
    · exact Set.mem_insert_of_mem _ h
    · exact Set.mem_insert _ _
  · intro he
    rcases Set.mem_insert_iff.mp he with rfl | he
    · exact Or.inr ⟨hd, rfl⟩
    · exact Or.inl he

/-- `add_diag` off the dart set: no change. -/
theorem addDiag_of_not_mem {V : Set V3} {E : Set (Set V3)} {d : V3 × V3}
    (hd : d ∉ dart1OfFan V E) : addDiag V E d = E := by
  ext e
  unfold addDiag
  constructor
  · rintro (h | ⟨hmem, -⟩)
    · exact h
    · exact absurd hmem hd
  · exact Or.inl

/-! ## §2 HOL `fully_surrounded_diag_not_in_dart` (C) -/

/-- HOL `fully_surrounded_diag_not_in_dart` (`add_triangle-compiled.hl:661`):
for a fan dart whose face has more than 3 darts, the diagonal
`(w, σ_v w)` is not a dart of the fan.

Lean proof: assume `(w, σ_v w)` is a dart; then `{v,w}`, `{w,σ_v w}`,
`{σ_v w,v}` form a triangle, `PROPERTIES_TRIANGLE_FAN` gives
`σ_{σ_v w} v = w` and `σ_w (σ_v w) = v`, hence the face of `(v,w)` is the
3-cycle `(v,w) → (w,σ_v w) → (σ_v w,v) → (v,w)` (`faceMap` explicit), and
`Hypermap.card_orbit_le` bounds its cardinality by 3. -/
theorem fs_diag_not_in_dart {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    (w, sigmaFan 0 V E v w) ∉ dartOfFan V E := by
  set w1 := sigmaFan 0 V E v w with hw1
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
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
  intro hdiag
  have hdiag1 : (w, w1) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdiag; exact hdiag
  have hdiagE : ({w, w1} : Set V3) ∈ E := hdiag1
  have htri := PROPERTIES_TRIANGLE_FAN (x := (0 : V3)) (v := w1) (u := v) (w := w)
    hfan hvuE hd1 hdiagE rfl hcard1 h80
  have hσw : sigmaFan 0 V E w w1 = v := htri.2
  have hσv : sigmaFan 0 V E w1 v = w := htri.1
  have hw1wE : ({w1, w} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hdiagE
  have hinv_w : inverseSigmaFan 0 V E w v = w1 := by
    have h := (INVERSE1_SIGMA_FAN (v := w) hfan).2.2 w1 hdiagE
    rw [hσw] at h
    rwa [← inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan hwvE]
  have hinv_w1 : inverseSigmaFan 0 V E w1 w = v := by
    have h := (INVERSE1_SIGMA_FAN (v := w1) hfan).2.2 v hvuE
    rw [hσv] at h
    rwa [← inverse_sigma_fan_eq_inverse1 (v := w1) (w := w) hfan hw1wE]
  have hL1 : (hypermapOfFanTl V E hfan).faceMap (v, w) = (w, w1) := by
    rw [faceMapTl_apply hd1]
    unfold fFanPair
    rw [hinv_w]
  have hL2 : (hypermapOfFanTl V E hfan).faceMap (w, w1) = (w1, v) := by
    rw [faceMapTl_apply hdiag1]
    unfold fFanPair
    rw [hinv_w1]
  have hL3 : (hypermapOfFanTl V E hfan).faceMap (w1, v) = (v, w) := by
    have h1 : ({v, w1} : Set V3) ∈ E := by
      rw [show ({v, w1} : Set V3) = {w1, v} from Set.pair_comm v w1]
      exact hvuE
    have h2 : inverseSigmaFan 0 V E v w1 = w := by
      have h := (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
      rwa [← inverse_sigma_fan_eq_inverse1 (v := v) (w := w1) hfan h1]
    rw [faceMapTl_apply hvuE]
    unfold fFanPair
    rw [h2]
  have hcyc : ((hypermapOfFanTl V E hfan).faceMap ^ 3) (v, w) = (v, w) := by
    show (hypermapOfFanTl V E hfan).faceMap
        ((hypermapOfFanTl V E hfan).faceMap
          ((hypermapOfFanTl V E hfan).faceMap (v, w))) = (v, w)
    rw [hL1, hL2, hL3]
  have hle := card_orbit_le (hypermapOfFanTl V E hfan).faceMap
    (by norm_num : (3:ℕ) ≠ 0) (x := (v, w)) hcyc
  have hface : (hypermapOfFanTl V E hfan).face (v, w)
      = orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w) := rfl
  rw [hface] at h3
  omega

/-! ## §3 HOL `split_fan_face_eq` (D) -/

/-- HOL `split_fan_face_eq` (`add_triangle-compiled.hl:563`): a triangular
face is unchanged by the split (`σ_v w` is already a neighbor of `w`). -/
theorem splitFanFace_eq_of_three {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    splitFanFace V E v w = (V, E) := by
  obtain ⟨-, -, -, -, -, -, hwd, -⟩ := wk_fan3 hfan hd h3
  have hedge : ({w, sigmaFan 0 V E v w} : Set V3) ∈ E := hwd
  show splitFanFace V E v w = (V, E)
  unfold splitFanFace splitFanEdge
  rw [Set.insert_eq_of_mem hedge]

/-! ## §4 HOL `fully_surrounded_card_face_alt` (F) -/

/-- HOL `fully_surrounded_card_face_alt` (`add_triangle-compiled.hl:641`):
a fan face has either exactly 3 darts or more than 3. -/
theorem fs_face_card_alt {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {d : V3 × V3} (hd : d ∈ dartOfFan V E) :
    ((hypermapOfFanTl V E hfan).face d).ncard = 3 ∨
      3 < ((hypermapOfFanTl V E hfan).face d).ncard := by
  have hd1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hcard3 : ∀ z : V3, z ∈ V → 3 ≤ (setOfEdge z V E).ncard := fun z hz =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hz (fun e he _ => hfs e he)
  have hge := CARD_FACE_GE_3_TL hfan hd1 hcard3
  rcases eq_or_lt_of_le hge with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

/-! ## §5 HOL `fan_split_fan_face` (E) -/

/-- HOL `fan_split_fan_face` (`add_triangle-compiled.hl:746`): splitting a
fan along the diagonal `{w, σ_v w}` keeps a FAN, its dart set is the old
`dart1` plus the two new darts, and it stays fully surrounded. -/
theorem fan_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E) :
    FAN 0 V (splitFanFace V E v w).2 ∧
      dartOfFan V (splitFanFace V E v w).2 =
        dart1OfFan V E ∪
          ({(sigmaFan 0 V E v w, w), (w, sigmaFan 0 V E v w)} : Set (V3 × V3)) ∧
      FullySurrounded V (splitFanFace V E v w).2 := by
  set w1 := sigmaFan 0 V E v w with hw1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
    p22a_fs_ncard_gt1 hfan hfs
  have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v w hfan hd1).1
  have hne_soe : setOfEdge v V E ≠ {w} := by
    intro he
    have h1 := hcard1 v hvV
    rw [he, Set.ncard_singleton] at h1
    omega
  have hw1_ne : w1 ≠ w := ((SIGMA_FAN hne_soe hfan
    ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1)
  have hE1 : E ∪ {({w1, w} : Set V3)} = splitFanEdge V E v w := by
    unfold splitFanEdge
    rw [show ({w1, w} : Set V3) = {w, w1} from Set.pair_comm w1 w]
    exact Set.union_comm E _
  rcases fs_face_card_alt hfan hfs hd0 with h3 | h3gt
  · -- ---- triangular face: split is the identity ----
    have hsplit := splitFanFace_eq_of_three hfan hd1 h3
    have hE2 : (splitFanFace V E v w).2 = E := congrArg Prod.snd hsplit
    have hFAN : FAN 0 V (splitFanFace V E v w).2 := by rw [hE2]; exact hfan
    have hdart : dartOfFan V (splitFanFace V E v w).2 =
        dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := by
      rw [hE2, p22b_fs_dartOfFan_eq hfan hfs]
      have hwd : (w, w1) ∈ dart1OfFan V E := by
        obtain ⟨-, -, -, -, -, -, hwd, -⟩ := wk_fan3 hfan hd1 h3
        exact hwd
      have hw1d : (w1, w) ∈ dart1OfFan V E := by
        show ({w1, w} : Set V3) ∈ E
        rw [Set.pair_comm]
        exact hwd
      have hsub : ({(w1, w), (w, w1)} : Set (V3 × V3)) ⊆ dart1OfFan V E := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact hw1d
        · rw [Set.mem_singleton_iff] at hz
          simpa only [hz] using hwd
      apply Set.Subset.antisymm
      · exact Set.subset_union_left
      · intro z hz
        rcases (Set.mem_union _ _ _).mp hz with h | h
        · exact h
        · exact hsub h
    have hFS : FullySurrounded V (splitFanFace V E v w).2 := by rw [hE2]; exact hfs
    exact ⟨hFAN, hdart, hFS⟩
  · -- ---- face with > 3 darts ----
    have hwv_notin : ({w, w1} : Set V3) ∉ E := by
      intro hmem
      apply fs_diag_not_in_dart hfan hfs hd0 h3gt
      rw [p22b_fs_dartOfFan_eq hfan hfs]
      exact hmem
    obtain ⟨hFAN2, hcard2, hdart', h80E2, -⟩ :=
      Kepler.Text.Fan.GaussBonnet.splitFanDiag_suite hfan hcard1 h80 hd1 hwv_notin
    have hEsplit : insert {(v, w).2, sigmaFan 0 V E (v, w).1 (v, w).2} E = splitFanEdge V E v w := rfl
    rw [hEsplit] at hFAN2 hcard2 hdart' h80E2
    change dartOfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) at hdart'
    have hFS2 : FullySurrounded V (splitFanEdge V E v w) := by
      intro d hdmem
      rw [hdart'] at hdmem
      have hd1E2 : d ∈ dart1OfFan V (splitFanEdge V E v w) := by
        rcases (Set.mem_union _ _ _).mp hdmem with h | h
        · show ({d.1, d.2} : Set V3) ∈ splitFanEdge V E v w
          exact Set.mem_insert_of_mem _ h
        · rcases Set.mem_insert_iff.mp h with rfl | h
          · show ({w1, w} : Set V3) ∈ splitFanEdge V E v w
            unfold splitFanEdge
            rw [show ({w1, w} : Set V3) = {w, w1} from Set.pair_comm w1 w]
            exact Set.mem_insert _ _
          · rw [Set.mem_singleton_iff] at h
            subst h
            show ({w, w1} : Set V3) ∈ splitFanEdge V E v w
            unfold splitFanEdge
            exact Set.mem_insert _ _
      have hdV : d.1 ∈ V := (FAN_in_setOfEdge 0 V (splitFanEdge V E v w) d.1 d.2
        hFAN2 hd1E2).1
      have h1lt : 1 < (setOfEdge d.1 V (splitFanEdge V E v w)).ncard := hcard2 d.1 hdV
      rw [p22b_azimDart_dart1 hFAN2 hd1E2 h1lt]
      exact (h80E2 d.1 d.2 hd1E2).2
    exact ⟨by simpa only [splitFanFace_snd] using hFAN2,
      by simpa only [splitFanFace_snd] using hdart',
      by simpa only [splitFanFace_snd] using hFS2⟩


end Kepler.Text.LP.GeoCore.SplitFan
