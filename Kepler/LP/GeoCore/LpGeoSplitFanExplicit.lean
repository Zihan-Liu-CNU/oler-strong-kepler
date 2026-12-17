/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFanExplicit - S2d of the split-fan
  package: node orbits and the explicit split faces
  (HOL `add_triangle-compiled.hl` 811 / 1111).

  Contents: `node_split_fan` (HOL :811),
  `face_split_fan_face_explicit` (HOL :1111).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoSplitFanFaceSplit

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §1 `node_split_fan` (HOL add_triangle:811) -/

/-- HOL `node_split_fan` (`add_triangle-compiled.hl:811`): the node orbit of
the split fan is the old node orbit, with `σ_v w` (resp. `w`) added at the
first coordinate `w` (resp. `σ_v w`). -/
theorem node_split_fan {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w)) :
    let w1 := sigmaFan 0 V E v w
    ∀ d ∈ dartOfFan V E,
      (d.1 = w → (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).node d
          = insert (w, w1) ((hypermapOfFanTl V E hfan).node d)) ∧
      (d.1 = w1 → (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).node d
          = insert (w1, w) ((hypermapOfFanTl V E hfan).node d)) ∧
      (d.1 ≠ w → d.1 ≠ w1 →
          (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).node d
            = (hypermapOfFanTl V E hfan).node d) := by
  intro w1 d hdD
  have hd1 : d ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hdD; exact hdD
  have hvw_dart : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hd1' : d ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd1
  have hnodeE := nodeTl_eq_image hfan hd1
  have hnodeE1 := nodeTl_eq_image (hfan := hfan2) hd1'
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw_dart)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hvw_dart).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hvw_dart)).2.1
  have hw1V : w1 ∈ V := (FAN_in_setOfEdge 0 V E w1 v hfan hvuE).1
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V E v w hfan hvw_dart).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro hx
    rw [hnodeE1, hnodeE, hx, setOfEdge_splitFanEdge_w hw1_ne hw1V,
      Set.image_insert_eq]
  · intro hx
    rw [hnodeE1, hnodeE, hx, setOfEdge_splitFanEdge_w1 hw1_ne hwV,
      Set.image_insert_eq]
  · intro hx hx1
    rw [hnodeE1, hnodeE, setOfEdge_splitFanEdge_eq_of_ne hx hx1]


/-! ## §2 `face_split_fan_face_explicit` (HOL add_triangle:1111) -/

/-- HOL `face_split_fan_face_explicit` (`add_triangle-compiled.hl:1111`):
the two faces created by the split, their cardinalities, and the
membership/inequality clauses. -/
theorem face_split_fan_face_explicit {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) {v w : V3}
    (hd : (v, w) ∈ dartOfFan V E) (hfan2 : FAN 0 V (splitFanEdge V E v w))
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w) =
        ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3)) ∧
    (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
        insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \
          ({(v, w), (w1, v)} : Set (V3 × V3))) ∧
    ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w)).ncard = 3 ∧
    ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)).ncard =
        ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 1 ∧
    (v, w) ∈ (hypermapOfFanTl V E hfan).face (v, w) ∧
    (w1, v) ∈ (hypermapOfFanTl V E hfan).face (v, w) ∧
    (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) ∧
    w1 ≠ w ∧ v ≠ w ∧ v ≠ w1 := by
  intro w1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hw1_ne : w1 ≠ w := by
    have hcard1 : ∀ z : V3, z ∈ V → 1 < (setOfEdge z V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs
    have hne : setOfEdge v V E ≠ {w} := by
      intro he
      have h1 := hcard1 v (FAN_in_setOfEdge 0 V E v w hfan hd1).1
      rw [he, Set.ncard_singleton] at h1
      omega
    exact (SIGMA_FAN hne hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)).2.1
  have hv_ne_w1 : v ≠ w1 := by
    intro h
    have h80 : fan80 0 V E := p22b_fully_surrounded_imp_fan80 hfan hfs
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
  have hw1v_dartE : (w1, v) ∈ dart1OfFan V E := hvuE
  have hw1v_dartE1 : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hw1V : w1 ∈ V := (FAN_in_setOfEdge 0 V E w1 v hfan hvuE).1
  have hf := f_split_fan_face hfan hfs hd0 h3
  dsimp only at hf
  -- `f` of the old fan at the two darts adjacent to the split
  have hinv_vw1 : inverseSigmaFan 0 V E v w1 = w := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := v) (w := w1) hfan
      (by rw [Set.pair_comm v w1]; exact hvuE)]
    exact (INVERSE1_SIGMA_FAN (v := v) hfan).2.2 w hd1
  have hfE_w1v : fFanPair 0 V E (w1, v) = (v, w) := by
    unfold fFanPair
    rw [hinv_vw1]
  have hw1w2E : ({w1, sigmaFan 0 V E w1 v} : Set V3) ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
      (sigma_fan_in_setOfEdge hfan
        ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
  have hinv_w1w2 : inverseSigmaFan 0 V E w1 (sigmaFan 0 V E w1 v) = v := by
    rw [← inverse_sigma_fan_eq_inverse1 (v := w1) (w := sigmaFan 0 V E w1 v) hfan hw1w2E]
    exact (INVERSE1_SIGMA_FAN (v := w1) hfan).2.2 v hvuE
  have hfE_w2 : fFanPair 0 V E (sigmaFan 0 V E w1 v, w1) = (w1, v) := by
    unfold fFanPair
    rw [hinv_w1w2]
  have hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E := by
    show ({sigmaFan 0 V E w1 v, w1} : Set V3) ∈ E
    rw [Set.pair_comm (sigmaFan 0 V E w1 v) w1]
    exact hw1w2E
  have hvw_dartE1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd1
  have hww1_dartE1 : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    show ({w, sigmaFan 0 V E v w} : Set V3) ∈ splitFanEdge V E v w
    unfold splitFanEdge
    exact Set.mem_insert _ _
  have hw1w_dartE1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    show ({w1, w} : Set V3) ∈ splitFanEdge V E v w
    rw [Set.pair_comm w1 w]
    unfold splitFanEdge
    exact Set.mem_insert _ _
  have hw2_dartE1 : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hw2_dartE
  -- (1) the triangular face `face H2 (v,w)`
  have hfm2_w1v : (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap (w1, v) =
      (v, w) := by
    have hgen := hf.2.2.2.2 (w1, v) (Or.inr hw1v_dartE1)
      (by intro h; exact hvw_ne (congrArg Prod.snd h))
      (by intro h; exact hw1_ne (congrArg Prod.fst h))
      (by intro h; exact hvw_ne (congrArg Prod.snd h))
      (by intro h; exact hv_ne_w1 (congrArg Prod.snd h))
    rw [faceMapTl_apply (hfan := hfan2) hw1v_dartE1, hgen, hfE_w1v]
  have hcyc3 : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 3) (v, w)
      = (v, w) := by
    rw [Equiv.Perm.coe_pow]
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      show (1 : ℕ) = 0 + 1 from rfl, Function.iterate_succ_apply',
      Function.iterate_zero, id_eq]
    rw [faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1,
      faceMapTl_apply (hfan := hfan2) hww1_dartE1, hf.2.1, hfm2_w1v]
  have hface2_vw : (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w) =
      ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3)) := by
    have horb := orbit_cyclic (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap
      (by norm_num : (3 : ℕ) ≠ 0) hcyc3
    rw [show (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w) =
      orbitMap (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap (v, w) from rfl, horb]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (v, w) ∈
        ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3))
      have hi3 : i < 3 := Finset.mem_range.mp hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · rw [pow_zero, Equiv.Perm.one_apply]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · rw [pow_one, faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1]
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr (Or.inl rfl)))
      · rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply,
          faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1,
          faceMapTl_apply (hfan := hfan2) hww1_dartE1, hf.2.1]
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_insert_iff.mpr
          (Or.inr (Set.mem_singleton_iff.mpr rfl))))
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨0, Finset.mem_range.mpr (by norm_num),
          by change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 0) (v, w) = (v, w)
             rw [pow_zero, Equiv.Perm.one_apply]⟩
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨1, Finset.mem_range.mpr (by norm_num),
          by change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 1) (v, w) = (w, w1)
             rw [pow_one, faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1]⟩
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨2, Finset.mem_range.mpr (by norm_num),
        by change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 2) (v, w) = (w1, v)
           rw [show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one, Equiv.Perm.mul_apply,
             faceMapTl_apply (hfan := hfan2) hvw_dartE1, hf.1,
             faceMapTl_apply (hfan := hfan2) hww1_dartE1, hf.2.1]⟩
  have hcard1 : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w)).ncard = 3 := by
    have hnot : (v, w) ∉ ({(w, w1), (w1, v)} : Set (V3 × V3)) := by
      intro hx
      rcases Set.mem_insert_iff.mp hx with h | h
      · exact hvw_ne (congrArg Prod.fst h)
      · rw [Set.mem_singleton_iff] at h
        exact hvw_ne (congrArg Prod.snd h).symm
    have hneq : (w, w1) ≠ (w1, v) := by
      intro h
      exact hw1_ne (congrArg Prod.fst h).symm
    have hfin : ({(w, w1), (w1, v)} : Set (V3 × V3)).Finite :=
      (Set.finite_singleton (w1, v)).insert (w, w1)
    rw [hface2_vw, show ({(v, w), (w, w1), (w1, v)} : Set (V3 × V3)) =
      insert (v, w) ({(w, w1), (w1, v)} : Set (V3 × V3)) from rfl,
      Set.ncard_insert_of_notMem hnot hfin, Set.ncard_pair hneq]
  -- (2) the spliced face `face H2 (w1,w)`
  have hfw1v : (hypermapOfFanTl V E hfan).faceMap (w1, v) = (v, w) := by
    rw [faceMapTl_apply hw1v_dartE]
    exact hfE_w1v
  have hfw2 : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E w1 v, w1) = (w1, v) := by
    rw [faceMapTl_apply hw2_dartE]
    exact hfE_w2
  set k := ((hypermapOfFanTl V E hfan).face (v, w)).ncard with hkdef
  have hk3 : 3 < k := h3
  have hk_eq : (orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)).ncard
      = k := rfl
  have hp_f := (hypermapOfFanTl V E hfan).faceMap_permutes
  have hfk : ((hypermapOfFanTl V E hfan).faceMap ^ k) (v, w) = (v, w) :=
    hp_f.pow_ncard_orbitMap_apply_self (v, w)
  have hlast : ((hypermapOfFanTl V E hfan).faceMap ^ (k - 1)) (v, w) = (w1, v) := by
    have hfk' : (hypermapOfFanTl V E hfan).faceMap
        (((hypermapOfFanTl V E hfan).faceMap ^ (k - 1)) (v, w)) = (v, w) := by
      have h := hfk
      rw [show k = (k - 1) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply] at h
      exact h
    have hsym : (hypermapOfFanTl V E hfan).faceMap.symm (v, w) = (w1, v) :=
      (Equiv.symm_apply_eq _).mpr hfw1v.symm
    rw [← hsym]
    exact (hypermapOfFanTl V E hfan).faceMap.injective
      (by rw [hfk', Equiv.apply_symm_apply])
  have hprev : ((hypermapOfFanTl V E hfan).faceMap ^ (k - 2)) (v, w) =
      (sigmaFan 0 V E w1 v, w1) := by
    have hfk2 : (hypermapOfFanTl V E hfan).faceMap
        (((hypermapOfFanTl V E hfan).faceMap ^ (k - 2)) (v, w)) = (w1, v) := by
      have h := hlast
      rw [show k - 1 = (k - 2) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply] at h
      exact h
    exact (hypermapOfFanTl V E hfan).faceMap.injective
      (by rw [hfk2, hfw2])
  have hinj_idx : ∀ i j : ℕ, i < k → j < k →
      ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w) =
        ((hypermapOfFanTl V E hfan).faceMap ^ j) (v, w) → i = j := by
    intro i j hi hj heq
    have hpair := (injOrbit_iff_pairwise (hypermapOfFanTl V E hfan).faceMap (v, w)
      (k - 1)).mp (hp_f.injOrbit_of_lt_ncard (m := k - 1) (by rw [hk_eq]; omega))
    exact hpair i j (by omega) (by omega) heq
  -- the key orbit formula for `(w1,w)` under the split face map
  have hg : ∀ i : ℕ, i < k - 1 →
      (i = 0 ∧ ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w)
          = (w1, w)) ∨
      (1 ≤ i ∧ ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w)
          = ((hypermapOfFanTl V E hfan).faceMap ^ i) (v, w)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact Or.inl ⟨rfl, by simp only [pow_zero, Equiv.Perm.one_apply]⟩
    | succ n ih =>
      intro hn
      have hnlt : n < k - 1 := by omega
      rcases ih hnlt with ⟨hn0, -⟩ | ⟨hn1, hgn⟩
      · subst hn0
        refine Or.inr ⟨by norm_num, ?_⟩
        rw [pow_one, pow_one, faceMapTl_apply (hfan := hfan2) hw1w_dartE1, hf.2.2.1,
          faceMapTl_apply hd1]
      · refine Or.inr ⟨by omega, ?_⟩
        have hnk : n ≤ k - 3 := by omega
        have hmemE : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈ dart1OfFan V E := by
          have h1 := Kepler.Text.Hypermap.dart_invariant_power_face (hypermapOfFanTl V E hfan)
            (mem_dartsTl hd1) n
          have h1' : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈
              (↑(hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) := h1
          rwa [dartsTl_coe] at h1'
        have hmemE1 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ∈
            dartOfFan V (splitFanEdge V E v w) := Or.inr (dart1_subset_splitFanEdge v w hmemE)
        have hne0 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (v, w) := by
          intro h
          have := hinj_idx n 0 (by omega) (by omega) h
          omega
        have hne_ww1 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (w, w1) := by
          intro h
          have hd : ({w, w1} : Set V3) ∈ E := by
            have hh := hmemE
            rw [h] at hh
            simpa only [dart1OfFan, Set.mem_setOf_eq] using hh
          exact hwv_notin hd
        have hne_w1w : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠ (w1, w) := by
          intro h
          have hd : ({w1, w} : Set V3) ∈ E := by
            have hh := hmemE
            rw [h] at hh
            simpa only [dart1OfFan, Set.mem_setOf_eq] using hh
          exact hwv_notin (by rwa [← Set.pair_comm w w1] at hd)
        have hne_w2 : ((hypermapOfFanTl V E hfan).faceMap ^ n) (v, w) ≠
            (sigmaFan 0 V E w1 v, w1) := by
          intro h
          have := hinj_idx n (k - 2) (by omega) (by omega) (h.trans hprev.symm)
          omega
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hgn,
          faceMapTl_apply (hfan := hfan2) (dart1_subset_splitFanEdge v w hmemE),
          hf.2.2.2.2 _ hmemE1 hne0 hne_ww1 hne_w1w hne_w2, faceMapTl_apply hmemE]
  have hgk : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ (k - 1))
      (w1, w) = (w1, w) := by
    rcases hg (k - 2) (by omega) with ⟨h0, -⟩ | ⟨-, hgi⟩
    · omega
    · rw [show k - 1 = (k - 2) + 1 from by omega, pow_succ', Equiv.Perm.mul_apply,
        hgi, hprev, faceMapTl_apply (hfan := hfan2) hw2_dartE1, hf.2.2.2.1]
  have hface2_w1w : (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
      insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \
        ({(v, w), (w1, v)} : Set (V3 × V3))) := by
    have horb2 := orbit_cyclic (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap
      (by omega : k - 1 ≠ 0) hgk
    rw [show (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w) =
      orbitMap (hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap (w1, w) from rfl, horb2]
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w) ∈
        insert (w1, w) ((hypermapOfFanTl V E hfan).face (v, w) \
          ({(v, w), (w1, v)} : Set (V3 × V3)))
      have hilt : i < k - 1 := Finset.mem_range.mp hi
      rcases hg i hilt with ⟨rfl, h0⟩ | ⟨hi1, hgi⟩
      · rw [h0]
        exact Set.mem_insert_iff.mpr (Or.inl rfl)
      · rw [hgi]
        refine Set.mem_insert_iff.mpr (Or.inr ⟨pow_apply_mem_orbitMap _ i _, ?_⟩)
        intro hx
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with h | h
        · have := hinj_idx i 0 (by omega) (by omega) h
          omega
        · have := hinj_idx i (k - 1) (by omega) (by omega) (h.trans hlast.symm)
          omega
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ 0) (w1, w) = (w1, w)
        rw [pow_zero, Equiv.Perm.one_apply]
      · obtain ⟨hmemF, hnotmem⟩ := hy
        obtain ⟨i, hi, hiy⟩ := hp_f.exists_lt_ncard_pow_apply hmemF
        rw [hk_eq] at hi
        have hi1 : 1 ≤ i := by
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · exfalso
            apply hnotmem
            rw [hiy, h0, pow_zero, Equiv.Perm.one_apply]
            exact Set.mem_insert_iff.mpr (Or.inl rfl)
          · exact h0
        have hik1 : i < k - 1 := by
          rcases lt_or_ge i (k - 1) with h | h
          · exact h
          · exfalso
            have hik : i = k - 1 := by omega
            apply hnotmem
            rw [hiy, hik, hlast]
            exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
        refine ⟨i, Finset.mem_range.mpr hik1, ?_⟩
        change ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).faceMap ^ i) (w1, w) = y
        rcases hg i hik1 with ⟨h0, -⟩ | ⟨-, hgi⟩
        · omega
        · rw [hgi, hiy]
  -- (3) cardinality of the spliced face
  have hw1w_notF : (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) := by
    intro hmem
    have hdart : (w1, w) ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.face_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hd1) hmem
      rwa [dartsTl_coe] at h
    have hE : ({w, w1} : Set V3) ∈ E := by
      have hh := hdart
      rw [Set.pair_comm w w1]
      exact hh
    exact hwv_notin hE
  have hsub : ({(v, w), (w1, v)} : Set (V3 × V3)) ⊆
      (hypermapOfFanTl V E hfan).face (v, w) := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [← hlast]
      exact pow_apply_mem_orbitMap _ _ _
  have hcard2 : ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)).ncard
      = ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 1 := by
    rw [hface2_w1w]
    have hnot : (w1, w) ∉ (hypermapOfFanTl V E hfan).face (v, w) \
        ({(v, w), (w1, v)} : Set (V3 × V3)) := fun hx => hw1w_notF hx.1
    have hfin : ((hypermapOfFanTl V E hfan).face (v, w) \
        ({(v, w), (w1, v)} : Set (V3 × V3))).Finite :=
      (Kepler.Text.Hypermap.face_finite (hypermapOfFanTl V E hfan) (v, w)).subset
        (fun x hx => hx.1)
    rw [Set.ncard_insert_of_notMem hnot hfin, Set.ncard_sdiff hsub,
      Set.ncard_pair (by intro h; exact hv_ne_w1 (congrArg Prod.fst h))]
    show ((hypermapOfFanTl V E hfan).face (v, w)).ncard - 2 + 1 = k - 1
    rw [show ((hypermapOfFanTl V E hfan).face (v, w)).ncard = k from rfl]
    omega
  exact ⟨hface2_vw, hface2_w1w, hcard1, hcard2,
    Kepler.Text.Hypermap.mem_face_self (hypermapOfFanTl V E hfan) (v, w),
    (by rw [← hlast]; exact pow_apply_mem_orbitMap _ _ _),
    hw1w_notF, hw1_ne, hvw_ne, hv_ne_w1⟩


end Kepler.Text.LP.GeoCore.SplitFan
