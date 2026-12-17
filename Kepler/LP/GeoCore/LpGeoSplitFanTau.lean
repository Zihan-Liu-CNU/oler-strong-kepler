/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFanTau - S3b of the split-fan package:
  `tauVEF` invariance/additivity on the split fan
  (HOL `add_triangle-compiled.hl` 1250 / 1288, i.e. vhl 1270 / 1290).

  Contents:
  * set-sum decomposition helpers;
  * `tau_split_fan_face_eq` (HOL `tau_split_fan_face_eq`);
  * `tau_split_fan_face_add` (HOL `tau_split_fan_face_add`, compiled :1404).

  `tauVEF` is `Kepler.Text.tauVEF_p2` (`localization.hl:1559`); the split is
  `splitFanEdge V E v w` (only the edge set enters `tauVEF`/`azimDart`).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoSplitFanAzim

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Set-sum decomposition -/

private theorem setSum_pair_insert {α : Type*} {s : Set α} {a b : α} (hab : a ≠ b)
    (ha : a ∉ s) (hb : b ∉ s) (hs : s.Finite) (f : α → ℝ) :
    setSum (insert a (insert b s)) f = f a + f b + setSum s f := by
  rw [setSum_insert (by simp [hab, ha]) (hs.insert b), setSum_insert hb hs]
  ring

private theorem insert_pair_sdiff_of_mem {α : Type*} {s : Set α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    insert a (insert b (s \ {a, b})) = s := by
  ext x
  constructor
  · rintro (rfl | rfl | ⟨hx, -⟩)
    · exact ha
    · exact hb
    · exact hx
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    · exact Or.inr (Or.inr ⟨hx, by simp [hxa, hxb]⟩)

private theorem setSum_pair_sdiff {α : Type*} {s : Set α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hs : s.Finite) (f : α → ℝ) :
    setSum s f = f a + f b + setSum (s \ {a, b}) f := by
  conv_lhs => rw [← insert_pair_sdiff_of_mem ha hb hab]
  rw [setSum_pair_insert hab (by simp) (by simp)
    (hs.subset Set.diff_subset) f]

private theorem setSum_sdiff_singleton_of_mem {α : Type*} {s : Set α} {a : α}
    (ha : a ∈ s) (hs : s.Finite) (f : α → ℝ) :
    setSum s f = f a + setSum (s \ {a}) f := by
  conv_lhs => rw [← insert_sdiff_singleton_of_mem ha]
  rw [setSum_insert (by simp) (hs.subset Set.diff_subset) f]

/-! ## §1 `tau_split_fan_face_eq` (HOL add_triangle:1250 / vhl:1270) -/

/-- HOL `tau_split_fan_face_eq`: `tauVEF` is unchanged on every old face other
than the split face. -/
theorem tau_split_fan_face_eq {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    {f : Set (V3 × V3)} (hfmem : f ∈ (hypermapOfFanTl V E hfan).faceSet)
    (hfne : f ≠ (hypermapOfFanTl V E hfan).face (v, w)) :
    tauVEF_p2 V (splitFanEdge V E v w) f = tauVEF_p2 V E f := by
  obtain ⟨y, hy, hfy⟩ := hfmem
  rw [← hfy]
  have hy' : y ∈ (hypermapOfFanTl V E hfan).darts := by simpa using hy
  have hF_subset : (hypermapOfFanTl V E hfan).face y ⊆ dart1OfFan V E := by
    have h := Kepler.Text.Hypermap.face_subset_darts (hypermapOfFanTl V E hfan) hy'
    rwa [dartsTl_coe] at h
  have hF_ne : (hypermapOfFanTl V E hfan).face y
      ≠ (hypermapOfFanTl V E hfan).face (v, w) := by
    intro h
    exact hfne (by rw [← hfy]; exact h)
  let wgt : V3 × V3 → ℝ := fun x => 1 + (sol0 / Real.pi) * (1 - lmfun (hDart_p2 x))
  have htau : ∀ (E' : Set (Set V3)) (g : Set (V3 × V3)),
      tauVEF_p2 V E' g =
        setSum g (fun x => azimDart V E' x * wgt x)
          + (Real.pi + sol0) * (2 - (g.ncard : ℝ)) := by
    intro E' g
    rfl
  have hcongr : setSum (orbitMap (hypermapOfFanTl V E hfan).faceMap y)
      (fun x => azimDart V (splitFanEdge V E v w) x * wgt x) =
      setSum (orbitMap (hypermapOfFanTl V E hfan).faceMap y)
        (fun x => azimDart V E x * wgt x) := by
    apply setSum_congr
    intro x hx
    have hx_dart : x ∈ dartOfFan V E := Or.inr (hF_subset hx)
    have hx_notface : x ∉ (hypermapOfFanTl V E hfan).face (v, w) := by
      intro hx'
      apply hF_ne
      calc (hypermapOfFanTl V E hfan).face y
          = (hypermapOfFanTl V E hfan).face x :=
            Kepler.Text.Hypermap.face_eq_of_mem _ hx
        _ = (hypermapOfFanTl V E hfan).face (v, w) :=
            (Kepler.Text.Hypermap.face_eq_of_mem _ hx').symm
    rw [azim_split_fan_face_not_in_face hfan hfs hd hx_dart hx_notface]
  rw [htau (splitFanEdge V E v w) (orbitMap (hypermapOfFanTl V E hfan).faceMap y),
    htau E (orbitMap (hypermapOfFanTl V E hfan).faceMap y), hcongr]


/-! ## §2 `tau_split_fan_face_add` (HOL add_triangle:1290 / compiled :1404) -/

/-- HOL `tau_split_fan_face_add`: the old face `tauVEF` splits into the two new
faces' `tauVEF`s. -/
theorem tau_split_fan_face_add {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (hfan2 : FAN 0 V (splitFanEdge V E v w))
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face (v, w)) =
      tauVEF_p2 V (splitFanEdge V E v w)
          ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (v, w)) +
        tauVEF_p2 V (splitFanEdge V E v w)
          ((hypermapOfFanTl V (splitFanEdge V E v w) hfan2).face (w1, w)) := by
  intro w1
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rwa [p22b_fs_dartOfFan_eq hfan hfs] at hd
  have hsplit := fan_split_fan_face hfan hfs hd0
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
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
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
  have hface := face_split_fan_face_explicit hfan hfs hd0 hfan2 h3
  have haz := azim_split_fan_face_add hfan hfs hd0 h3
  dsimp only at hface haz
  -- abbreviations
  set H := hypermapOfFanTl V E hfan with hH
  set H2 := hypermapOfFanTl V (splitFanEdge V E v w) hfan2 with hH2
  set F : Set (V3 × V3) := H.face (v, w) with hF
  set F2a : Set (V3 × V3) := H2.face (v, w) with hF2a
  set F2b : Set (V3 × V3) := H2.face (w1, w) with hF2b
  obtain ⟨hF2a_eq, hF2b_eq, hcard_a, hcard_b, hd0_in, hlast_in, hw1w_notF,
    hw1_ne', hvw_ne', hv_ne_w1'⟩ := hface
  obtain ⟨haz1, haz2⟩ := haz
  let wgt : V3 × V3 → ℝ := fun x => 1 + (sol0 / Real.pi) * (1 - lmfun (hDart_p2 x))
  have htau : ∀ (E' : Set (Set V3)) (g : Set (V3 × V3)),
      tauVEF_p2 V E' g =
        setSum g (fun x => azimDart V E' x * wgt x)
          + (Real.pi + sol0) * (2 - (g.ncard : ℝ)) := by
    intro E' g
    rfl
  rw [htau E F, htau (splitFanEdge V E v w) F2a, htau (splitFanEdge V E v w) F2b]
  set W : V3 × V3 → ℝ := fun x => azimDart V E x * wgt x with hW
  set W2 : V3 × V3 → ℝ := fun x => azimDart V (splitFanEdge V E v w) x * wgt x with hW2
  -- membership/inequality facts for the decomposition
  have hfinF : F.Finite := by
    rw [hF]
    exact Kepler.Text.Hypermap.face_finite H (v, w)
  have hF_subset : F ⊆ dart1OfFan V E := by
    intro x hx
    have h := Kepler.Text.Hypermap.face_subset_darts H (mem_dartsTl hd1) hx
    rwa [dartsTl_coe] at h
  have hd0_ne_last : (v, w) ≠ (w1, v) := by
    intro h
    exact hv_ne_w1 (congrArg Prod.fst h)
  have hd2_inF : fFanPair 0 V E (v, w) ∈ F := by
    have hmem := apply_mem_orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w)
    rw [faceMapTl_apply hd1] at hmem
    exact hmem
  have hd2_ne_d0 : fFanPair 0 V E (v, w) ≠ (v, w) := by
    intro h
    exact hvw_ne (congrArg Prod.fst h).symm
  have hd2_ne_last : fFanPair 0 V E (v, w) ≠ (w1, v) := by
    intro h
    exact hw1_ne (congrArg Prod.fst h).symm
  have hF0fin : (F \ ({(v, w), (w1, v)} : Set (V3 × V3))).Finite :=
    hfinF.subset (fun x hx => hx.1)
  have hd2_inF0 : fFanPair 0 V E (v, w)
      ∈ F \ ({(v, w), (w1, v)} : Set (V3 × V3)) := by
    refine ⟨hd2_inF, ?_⟩
    intro h
    rcases Set.mem_insert_iff.mp h with h | h
    · exact hd2_ne_d0 h
    · rw [Set.mem_singleton_iff] at h
      exact hd2_ne_last h
  have hw1w_notF0 : (w1, w) ∉ F \ ({(v, w), (w1, v)} : Set (V3 × V3)) := by
    intro h
    exact hw1w_notF h.1
  -- left decomposition
  have hL1 : setSum F W = W (v, w) + W (w1, v)
      + setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W :=
    setSum_pair_sdiff hd0_in hlast_in hd0_ne_last hfinF W
  have hL2 : setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W =
      W (fFanPair 0 V E (v, w))
        + setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
            ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W :=
    setSum_sdiff_singleton_of_mem hd2_inF0 hF0fin W
  -- right decompositions
  have hRa : setSum F2a W2 = W2 (v, w) + W2 (w, w1) + W2 (w1, v) := by
    rw [hF2a_eq]
    have h := setSum_pair_insert (s := ({(w1, v)} : Set (V3 × V3))) (a := (v, w))
      (b := (w, w1)) (by intro h; exact hvw_ne (congrArg Prod.fst h))
      (by intro h
          rw [Set.mem_singleton_iff] at h
          exact hv_ne_w1 (congrArg Prod.fst h))
      (by intro h
          rw [Set.mem_singleton_iff] at h
          exact hw1_ne (congrArg Prod.fst h).symm)
      (Set.finite_singleton (w1, v)) W2
    rw [setSum_singleton] at h
    simpa using h
  have hRb : setSum F2b W2 = W2 (w1, w)
      + setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W2 := by
    rw [hF2b_eq]
    exact setSum_insert hw1w_notF0 hF0fin W2
  have hRb2 : setSum (F \ ({(v, w), (w1, v)} : Set (V3 × V3))) W2 =
      W2 (fFanPair 0 V E (v, w))
        + setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
            ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W2 :=
    setSum_sdiff_singleton_of_mem hd2_inF0 hF0fin W2
  -- weights and middle agreement
  have hW0 : W (v, w) = W2 (v, w) := by
    show azimDart V E (v, w) * wgt (v, w)
      = azimDart V (splitFanEdge V E v w) (v, w) * wgt (v, w)
    rw [azim_split_fan_face_eq hfan hfs hd0 (Or.inr hd1)
      (by intro h; exact hv_ne_w1 (congrArg Prod.fst h))
      (by intro h; exact hvw_ne (congrArg Prod.fst h))]
  have hWlast : W (w1, v) = W2 (w1, w) + W2 (w1, v) := by
    show azimDart V E (w1, v) * wgt (w1, v)
      = azimDart V (splitFanEdge V E v w) (w1, w) * wgt (w1, w)
        + azimDart V (splitFanEdge V E v w) (w1, v) * wgt (w1, v)
    calc azimDart V E (w1, v) * wgt (w1, v)
        = (azimDart V (splitFanEdge V E v w) (w1, w)
            + azimDart V (splitFanEdge V E v w) (w1, v)) * wgt (w1, v) := by
          rw [haz2]
      _ = azimDart V (splitFanEdge V E v w) (w1, w) * wgt (w1, v)
            + azimDart V (splitFanEdge V E v w) (w1, v) * wgt (w1, v) := by ring
      _ = azimDart V (splitFanEdge V E v w) (w1, w) * wgt (w1, w)
            + azimDart V (splitFanEdge V E v w) (w1, v) * wgt (w1, v) := by
          rw [show wgt (w1, v) = wgt (w1, w) from rfl]
  have hWd2 : W (fFanPair 0 V E (v, w)) = W2 (w, w1) + W2 (fFanPair 0 V E (v, w)) := by
    show azimDart V E (fFanPair 0 V E (v, w)) * wgt (fFanPair 0 V E (v, w))
      = azimDart V (splitFanEdge V E v w) (w, w1) * wgt (w, w1)
        + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w))
          * wgt (fFanPair 0 V E (v, w))
    calc azimDart V E (fFanPair 0 V E (v, w)) * wgt (fFanPair 0 V E (v, w))
        = (azimDart V (splitFanEdge V E v w) (w, w1)
            + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w)))
            * wgt (fFanPair 0 V E (v, w)) := by
          rw [haz1]
      _ = azimDart V (splitFanEdge V E v w) (w, w1) * wgt (fFanPair 0 V E (v, w))
            + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w))
              * wgt (fFanPair 0 V E (v, w)) := by ring
      _ = azimDart V (splitFanEdge V E v w) (w, w1) * wgt (w, w1)
            + azimDart V (splitFanEdge V E v w) (fFanPair 0 V E (v, w))
              * wgt (fFanPair 0 V E (v, w)) := by
          rw [show wgt (fFanPair 0 V E (v, w)) = wgt (w, w1) from rfl]
  have hM : setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
        ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W2 =
      setSum ((F \ ({(v, w), (w1, v)} : Set (V3 × V3))) \
        ({fFanPair 0 V E (v, w)} : Set (V3 × V3))) W := by
    apply setSum_congr
    intro x hx
    have hx' : x ∈ F \ ({(v, w), (w1, v)} : Set (V3 × V3)) := hx.1
    have hxd2 : x ≠ fFanPair 0 V E (v, w) := by
      intro h
      exact hx.2 (Set.mem_singleton_iff.mpr h)
    have hx_dart : x ∈ dartOfFan V E := Or.inr (hF_subset hx'.1)
    have hx_ne_last : x ≠ (w1, v) := by
      have hnot : x ∉ ({(v, w), (w1, v)} : Set (V3 × V3)) := hx'.2
      intro h
      exact hnot (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h)))
    show azimDart V (splitFanEdge V E v w) x * wgt x = azimDart V E x * wgt x
    rw [azim_split_fan_face_eq hfan hfs hd0 hx_dart hx_ne_last hxd2]
  -- the set-sum identity
  have hS : setSum F W = setSum F2a W2 + setSum F2b W2 := by
    rw [hL1, hL2, hRa, hRb, hRb2, hW0, hWlast, hWd2, hM]
    ring
  -- card arithmetic
  have hK1 : 1 ≤ F.ncard := by omega
  have hcast : (((F.ncard - 1 : ℕ)) : ℝ) = (F.ncard : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hK1
  rw [hS, hcard_a, hcard_b, hcast]
  ring


end Kepler.Text.LP.GeoCore.SplitFan
