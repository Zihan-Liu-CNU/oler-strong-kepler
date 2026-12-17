/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFanAzim - S3a of the split-fan package:
  `azim_dart` invariance/additivity on the split fan
  (HOL `add_triangle-compiled.hl` 1090 / 1160 / 1173 / 1307).

  Contents:
  * `SUM_AZIM_DART` - the DOT statement of HOL `SUM_AZIM_DART`
    (`hypermap_and_fan.hl`), transferred from the strengthened Lean variant
    `SUM_AZIM_DART_NODE_TL` (`TameLp/Part01.lean:2670`): a `dartOfFan` dart is
    a `dart1OfFan` dart (`p22b_fs_dartOfFan_eq`) and `surroundedNode` follows
    pointwise from `FullySurrounded`;
  * `setSum_congr`, `setSum_singleton`, `insert_sdiff_singleton_of_mem`
    (set-sum plumbing shared with S3b);
  * `face_last_point` (HOL `FACE_LAST_POINT`);
  * `azim_split_fan_face_eq` (HOL :1090);
  * `azim_split_fan_face_not_in_face` (HOL :1160);
  * `azim_split_fan_face_add` (HOL :1173, compiled :1307).

  Faithful-translation notes:
  * `azimDart V (splitFanEdge V E v w)` replaces HOL `azim_dart F2`
    (`F2 = split_fan_face (V,E) (v,w)`; only its edge set is used);
  * `f_fan_pair (V,E) (v,w)` = `fFanPair 0 V E (v, w)`; `w' = sigma_fan v w`.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoSplitFanExplicit

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Set-sum plumbing -/

/-- Congruence for `setSum` on a set. -/
theorem setSum_congr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : setSum s f = setSum s g := by
  by_cases hs : s.Finite
  · unfold setSum
    rw [dif_pos hs, dif_pos hs]
    exact Finset.sum_congr rfl (fun x hx =>
      h x ((Set.Finite.mem_toFinset hs).mp hx))
  · unfold setSum
    rw [dif_neg hs, dif_neg hs]

/-- Singleton `setSum`. -/
theorem setSum_singleton {α : Type*} (f : α → ℝ) (a : α) :
    setSum ({a} : Set α) f = f a := by
  have h0 : setSum (∅ : Set α) f = 0 := by
    unfold setSum
    rw [dif_pos Set.finite_empty]
    simp
  have h := setSum_insert (s := (∅ : Set α)) (a := a) (by simp) Set.finite_empty f
  simpa [h0] using h

/-- Re-inserting a member after deleting it recovers the set. -/
theorem insert_sdiff_singleton_of_mem {α : Type*} {s : Set α} {a : α} (ha : a ∈ s) :
    insert a (s \ {a}) = s := by
  ext x
  constructor
  · rintro (rfl | ⟨hx, -⟩)
    · exact ha
    · exact hx
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr ⟨hx, by simpa using hxa⟩

/-! ## §1 `SUM_AZIM_DART` (HOL hypermap_and_fan.hl:2028) -/

/-- HOL `SUM_AZIM_DART` (`hypermap_and_fan.hl:2028`): the `azim_dart` sum over
a node orbit of a fully-surrounded fan equals `2 * pi`. Transferred from
`SUM_AZIM_DART_NODE_TL` (which needs `d ∈ dart1OfFan` and `surroundedNode`). -/
theorem SUM_AZIM_DART {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {d : V3 × V3} (hd : d ∈ dartOfFan V E) :
    setSum ((hypermapOfFanTl V E hfan).node d) (fun y => azimDart V E y)
      = 2 * Real.pi := by
  have hd1 : d ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  exact SUM_AZIM_DART_NODE_TL hfan hd1 (fun d' hd' _ => hfs d' hd')

/-- HOL `FACE_LAST_POINT` (`hypermap_and_fan.hl:1302`): for a fan dart
`(v,w)`, the last point `(σ_v w, v)` lies on the face of `(v,w)`. -/
theorem face_last_point {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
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

/-! ## §2 `azim_split_fan_face_eq` (HOL add_triangle:1090) -/

/-- HOL `azim_split_fan_face_eq` (`add_triangle-compiled.hl:1090`): the only
darts whose `azim_dart` changes under the split are `f_fan_pair (v,w)` and
`(σ_v w, v)`. -/
theorem azim_split_fan_face_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hne1 : d ≠ (sigmaFan 0 V E v w, v))
    (hne2 : d ≠ fFanPair 0 V E (v, w)) :
    azimDart V (splitFanEdge V E v w) d = azimDart V E d := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hdE1 : d ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hdE
  by_cases h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard
  · have hwv_notin : ({w, sigmaFan 0 V E v w} : Set V3) ∉ E := by
      intro hmem
      exact fs_diag_not_in_dart hfan hfs hd h3 (by
        rwa [p22b_fs_dartOfFan_eq hfan hfs])
    have hdE1' : d ∈ dartOfFan V (splitFanEdge V E v w) :=
      Or.inr (dart1_subset_splitFanEdge v w hdE1)
    have hσ : sigmaFan 0 V (splitFanEdge V E v w) d.1 d.2
        = sigmaFan 0 V E d.1 d.2 := by
      have hn := n_split_fan_face hfan hfs hd h3
      dsimp only at hn
      have hneq_a : d ≠ (sigmaFan 0 V E v w, w) := by
        intro h
        have hh := hdE1
        rw [h] at hh
        have hh' : ({sigmaFan 0 V E v w, w} : Set V3) ∈ E := by
          simpa only [dart1OfFan, Set.mem_setOf_eq] using hh
        exact hwv_notin (by rwa [Set.pair_comm (sigmaFan 0 V E v w) w] at hh')
      have hneq_d : d ≠ (w, sigmaFan 0 V E v w) := by
        intro h
        apply hwv_notin
        have hh := hdE1
        rw [h] at hh
        simpa only [dart1OfFan, Set.mem_setOf_eq] using hh
      exact congrArg Prod.snd (hn.2.2.2.2 d hdE1' hneq_a hne1 hne2 hneq_d)
    have hne : d.1 ≠ d.2 := edge_ne_of_fan hfan hdE1
    have hposE : 1 < (setOfEdge d.1 V E).ncard :=
      p22a_fs_ncard_gt1 hfan hfs d.1
        (FAN_in_setOfEdge 0 V E d.1 d.2 hfan hdE1).1
    have hsub : setOfEdge d.1 V E ⊆ setOfEdge d.1 V (splitFanEdge V E v w) := by
      intro z hz
      exact ⟨Set.mem_insert_of_mem _ hz.1, hz.2⟩
    have hfin1 : (setOfEdge d.1 V (splitFanEdge V E v w)).Finite :=
      remark_finite_fan1 d.1 V (splitFanEdge V E v w) hfan.2.2.1.1
    have hposE1 : 1 < (setOfEdge d.1 V (splitFanEdge V E v w)).ncard :=
      lt_of_lt_of_le hposE (Set.ncard_le_ncard hsub hfin1)
    have hfanEq : ∀ (E' : Set (Set V3)) (h : (setOfEdge d.1 V E').ncard > 1),
        Kepler.Text.Fan.azimFan 0 V E' d.1 d.2 = azim 0 d.1 d.2 (sigmaFan 0 V E' d.1 d.2) := by
      intro E' h
      show (if (setOfEdge d.1 V E').ncard > 1 then
          azim 0 d.1 d.2 (sigmaFan 0 V E' d.1 d.2) else 2 * Real.pi) =
        azim 0 d.1 d.2 (sigmaFan 0 V E' d.1 d.2)
      rw [if_pos h]
    simp only [azimDart, if_neg hne]
    rw [hfanEq (splitFanEdge V E v w) hposE1, hfanEq E hposE, hσ]
  · have h3eq : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3 := by
      rcases fs_face_card_alt hfan hfs hd with h | h
      · exact h
      · omega
    have hE : splitFanEdge V E v w = E := by
      have := congrArg Prod.snd (splitFanFace_eq_of_three hfan hd1 h3eq)
      simpa [splitFanFace_snd] using this
    rw [hE]


/-! ## §3 `azim_split_fan_face_not_in_face` (HOL add_triangle:1160) -/

/-- HOL `azim_split_fan_face_not_in_face` (`add_triangle-compiled.hl:1160`). -/
theorem azim_split_fan_face_not_in_face {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hfs : FullySurrounded V E) {v w : V3}
    (hd : (v, w) ∈ dartOfFan V E) {d : V3 × V3} (hdE : d ∈ dartOfFan V E)
    (hface : d ∉ (hypermapOfFanTl V E hfan).face (v, w)) :
    azimDart V (splitFanEdge V E v w) d = azimDart V E d := by
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  refine azim_split_fan_face_eq hfan hfs hd hdE ?_ ?_
  · intro h
    apply hface
    rw [h]
    exact face_last_point hfan hd1
  · intro h
    apply hface
    rw [h, ← faceMapTl_apply hd1]
    exact apply_mem_orbitMap _ _


/-! ## §4 `azim_split_fan_face_add` (HOL add_triangle:1173, compiled :1307) -/

/-- HOL `azim_split_fan_face_add` (`add_triangle-compiled.hl:1307`): the
`azim_dart` split identities for the two darts whose stars change. -/
theorem azim_split_fan_face_add {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    azimDart V E d2 =
        azimDart V (splitFanEdge V E v w) (w, w1) + azimDart V (splitFanEdge V E v w) d2 ∧
    azimDart V E (w1, v) =
        azimDart V (splitFanEdge V E v w) (w1, w) +
          azimDart V (splitFanEdge V E v w) (w1, v) := by
  intro w1 d2
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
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
  have hwv_notin : ({w, w1} : Set V3) ∉ E := by
    intro hmem
    exact fs_diag_not_in_dart hfan hfs hd0 h3 (by
      rw [p22b_fs_dartOfFan_eq hfan hfs]; exact hmem)
  have hd2E : d2 ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd1
  have hd2E1 : d2 ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd2E
  have hw1vE : (w1, v) ∈ dart1OfFan V E := hvuE
  have hw1vE1 : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hd2D : d2 ∈ dartOfFan V E := Or.inr hd2E
  have hw1vD : (w1, v) ∈ dartOfFan V E := Or.inr hw1vE
  -- (1) first additivity, at `d2 = f_fan_pair (v,w)`
  have hn2 := node_split_fan hfan hfs hd0 hFAN2 d2 hd2D
  have hn2' : (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node d2 =
      insert (w, w1) ((hypermapOfFanTl V E hfan).node d2) := hn2.1 rfl
  have hd2_node : d2 ∈ (hypermapOfFanTl V E hfan).node d2 :=
    Kepler.Text.Hypermap.mem_node_self _ _
  have hww1_notnode : (w, w1) ∉ (hypermapOfFanTl V E hfan).node d2 := by
    intro hmem
    have hdart : (w, w1) ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hd2E) hmem
      rwa [dartsTl_coe] at h
    exact hwv_notin (by simpa only [dart1OfFan, Set.mem_setOf_eq] using hdart)
  have hfinN : ((hypermapOfFanTl V E hfan).node d2).Finite :=
    Kepler.Text.Hypermap.node_finite (hypermapOfFanTl V E hfan) d2
  have hsumE : setSum ((hypermapOfFanTl V E hfan).node d2)
      (fun y => azimDart V E y) = 2 * Real.pi :=
    SUM_AZIM_DART hfan hfs hd2D
  have hsumE1 : setSum ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node d2)
      (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi :=
    SUM_AZIM_DART hFAN2 hFS2 (Or.inr hd2E1)
  have hsumE1' : azimDart V (splitFanEdge V E v w) (w, w1) +
      setSum ((hypermapOfFanTl V E hfan).node d2)
        (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi := by
    rw [hn2', setSum_insert hww1_notnode hfinN] at hsumE1
    exact hsumE1
  set M := (hypermapOfFanTl V E hfan).node d2 \ {d2} with hMdef
  have hN_decomp : (hypermapOfFanTl V E hfan).node d2 = insert d2 M := by
    rw [hMdef]
    exact (insert_sdiff_singleton_of_mem hd2_node).symm
  have hd2_notM : d2 ∉ M := by
    intro h
    exact h.2 (Set.mem_singleton_iff.mpr rfl)
  have hMfin : M.Finite := hfinN.subset (fun x hx => hx.1)
  have hsumE_decomp : setSum ((hypermapOfFanTl V E hfan).node d2)
      (fun y => azimDart V E y) =
      azimDart V E d2 + setSum M (fun y => azimDart V E y) := by
    rw [hN_decomp]
    exact setSum_insert hd2_notM hMfin _
  have hsumE1_decomp : setSum ((hypermapOfFanTl V E hfan).node d2)
      (fun y => azimDart V (splitFanEdge V E v w) y) =
      azimDart V (splitFanEdge V E v w) d2 +
        setSum M (fun y => azimDart V (splitFanEdge V E v w) y) := by
    rw [hN_decomp]
    exact setSum_insert hd2_notM hMfin _
  have hmid : setSum M (fun y => azimDart V (splitFanEdge V E v w) y)
      = setSum M (fun y => azimDart V E y) := by
    apply setSum_congr
    intro x hx
    have hxN : x ∈ (hypermapOfFanTl V E hfan).node d2 := hx.1
    have hxd2 : x ≠ d2 := by
      intro h
      exact hx.2 (Set.mem_singleton_iff.mpr h)
    have hx_dart : x ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hd2E) hxN
      rwa [dartsTl_coe] at h
    have hxw : x.1 = w := by
      have hh := hxN
      rw [nodeTl_eq_image hfan hd2E] at hh
      obtain ⟨z, -, hz⟩ := hh
      have h1 : x.1 = d2.1 := by rw [← hz]
      exact h1
    have hx_ne_last : x ≠ (w1, v) := by
      intro h
      have hfirst : x.1 = w1 := congrArg Prod.fst h
      exact (Ne.symm hw1_ne) (hxw.symm.trans hfirst)
    exact azim_split_fan_face_eq hfan hfs hd0 (Or.inr hx_dart) hx_ne_last hxd2
  have hmain1 : azimDart V E d2 =
      azimDart V (splitFanEdge V E v w) (w, w1) +
        azimDart V (splitFanEdge V E v w) d2 := by
    have h1 := hsumE1'
    rw [hsumE1_decomp] at h1
    rw [hmid] at h1
    have h2 := hsumE
    rw [hsumE_decomp] at h2
    linarith
  -- (2) second additivity, at `(w1,v)`
  have hnv := node_split_fan hfan hfs hd0 hFAN2 (w1, v) hw1vD
  have hnv' : (hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node (w1, v) =
      insert (w1, w) ((hypermapOfFanTl V E hfan).node (w1, v)) := hnv.2.1 rfl
  have hw1v_node : (w1, v) ∈ (hypermapOfFanTl V E hfan).node (w1, v) :=
    Kepler.Text.Hypermap.mem_node_self _ _
  have hw1w_notnode : (w1, w) ∉ (hypermapOfFanTl V E hfan).node (w1, v) := by
    intro hmem
    have hdart : (w1, w) ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hw1vE) hmem
      rwa [dartsTl_coe] at h
    have hh' : ({w1, w} : Set V3) ∈ E := by
      simpa only [dart1OfFan, Set.mem_setOf_eq] using hdart
    exact hwv_notin (by rwa [Set.pair_comm w1 w] at hh')
  have hfinNv : ((hypermapOfFanTl V E hfan).node (w1, v)).Finite :=
    Kepler.Text.Hypermap.node_finite (hypermapOfFanTl V E hfan) (w1, v)
  have hsumEv : setSum ((hypermapOfFanTl V E hfan).node (w1, v))
      (fun y => azimDart V E y) = 2 * Real.pi :=
    SUM_AZIM_DART hfan hfs hw1vD
  have hsumE1v : setSum ((hypermapOfFanTl V (splitFanEdge V E v w) hFAN2).node (w1, v))
      (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi :=
    SUM_AZIM_DART hFAN2 hFS2 (Or.inr hw1vE1)
  have hsumE1v' : azimDart V (splitFanEdge V E v w) (w1, w) +
      setSum ((hypermapOfFanTl V E hfan).node (w1, v))
        (fun y => azimDart V (splitFanEdge V E v w) y) = 2 * Real.pi := by
    rw [hnv', setSum_insert hw1w_notnode hfinNv] at hsumE1v
    exact hsumE1v
  set Mv := (hypermapOfFanTl V E hfan).node (w1, v) \ {(w1, v)} with hMvdef
  have hNv_decomp : (hypermapOfFanTl V E hfan).node (w1, v) = insert (w1, v) Mv := by
    rw [hMvdef]
    exact (insert_sdiff_singleton_of_mem hw1v_node).symm
  have hw1v_notMv : (w1, v) ∉ Mv := by
    intro h
    exact h.2 (Set.mem_singleton_iff.mpr rfl)
  have hMvfin : Mv.Finite := hfinNv.subset (fun x hx => hx.1)
  have hsumEv_decomp : setSum ((hypermapOfFanTl V E hfan).node (w1, v))
      (fun y => azimDart V E y) =
      azimDart V E (w1, v) + setSum Mv (fun y => azimDart V E y) := by
    rw [hNv_decomp]
    exact setSum_insert hw1v_notMv hMvfin _
  have hsumE1v_decomp : setSum ((hypermapOfFanTl V E hfan).node (w1, v))
      (fun y => azimDart V (splitFanEdge V E v w) y) =
      azimDart V (splitFanEdge V E v w) (w1, v) +
        setSum Mv (fun y => azimDart V (splitFanEdge V E v w) y) := by
    rw [hNv_decomp]
    exact setSum_insert hw1v_notMv hMvfin _
  have hmidv : setSum Mv (fun y => azimDart V (splitFanEdge V E v w) y)
      = setSum Mv (fun y => azimDart V E y) := by
    apply setSum_congr
    intro x hx
    have hxN : x ∈ (hypermapOfFanTl V E hfan).node (w1, v) := hx.1
    have hxd : x ≠ (w1, v) := by
      intro h
      exact hx.2 (Set.mem_singleton_iff.mpr h)
    have hx_dart : x ∈ dart1OfFan V E := by
      have h := Kepler.Text.Hypermap.node_subset_darts (hypermapOfFanTl V E hfan)
        (mem_dartsTl hw1vE) hxN
      rwa [dartsTl_coe] at h
    have hxw1 : x.1 = w1 := by
      have hh := hxN
      rw [nodeTl_eq_image hfan hw1vE] at hh
      obtain ⟨z, -, hz⟩ := hh
      have h1 : x.1 = (w1, v).1 := by rw [← hz]
      exact h1
    have hx_ne_d2 : x ≠ d2 := by
      intro h
      have hfirst : x.1 = w := by rw [h]; rfl
      exact hw1_ne (hxw1.symm.trans hfirst)
    exact azim_split_fan_face_eq hfan hfs hd0 (Or.inr hx_dart) hxd hx_ne_d2
  have hmain2 : azimDart V E (w1, v) =
      azimDart V (splitFanEdge V E v w) (w1, w) +
        azimDart V (splitFanEdge V E v w) (w1, v) := by
    have h1 := hsumE1v'
    rw [hsumE1v_decomp] at h1
    rw [hmidv] at h1
    have h2 := hsumEv
    rw [hsumEv_decomp] at h2
    linarith
  exact ⟨hmain1, hmain2⟩


end Kepler.Text.LP.GeoCore.SplitFan
