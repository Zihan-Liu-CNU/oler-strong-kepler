module

public import Kepler.Text.Local.LocalFan.AzimCycle

@[expose] public section

/-!
# Fan Hypermap Darts, Orbits, and Face-Vertex Bijection (`WRGCVDR.hl` Part 2)

Port of the fan-hypermap dart and bijection machinery from Flyspeck `local/WRGCVDR.hl`:
* `nnOfHyp_p3` and `ffOfHyp_p3` permutation proofs on fan darts.
* `FIRST_AAUHTVE`, `HYP_LEMMA`, and `ELMS_OF_HYPERMAP_HYP`.
* `N_HYP_TO_AZIM_CYCLE_LEM`, `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`,
  `CYCLIC_SET_IMP_STABLE_SET2`, `FAN_IMP_BIJ_V_NODE_OF_HYP`, and `BIJ_BETWEEN_FF_AND_V`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## FAN darts machinery: nn/ff of hyp vs the fan pair maps (proved; the
helpers transport between `dartsOfHyp_p3` (WRGCVDR encoding) and the
`dart1OfFan`/`nFanPair`/`fFanPair` kit of Kepler.Text.Fan) -/

private theorem FAN_darts_dichotomy {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dartsOfHyp_p3 E V) :
    y ∈ dart1OfFan V E ∨ (y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) := by
  rcases (Set.mem_union _ _ _).mp hy with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, h.2.1, h.2.2⟩

private theorem nnOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    nnOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr (show y ∈ selfPairs_p3 E V from hy)
  rw [show nnOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y from rfl,
    if_pos hd,
    W_SUBSET_SINGLETON_IMP_IDE (W := EE_p3 y.1 E) (p := y.2) (v := x) (w := y.1)
      (fun w hw => by rw [hy.2.2] at hw; exact absurd hw (by simp))]

private theorem ffOfHyp_isolated {x : V3} {V : Set V3} {E : Set (Set V3)}
    {y : V3 × V3} (hy : y.1 = y.2 ∧ y.1 ∈ V ∧ EE_p3 y.1 E = ∅) :
    ffOfHyp_p3 x V E y = y := by
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inr (show y ∈ selfPairs_p3 E V from hy)
  rw [show ffOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
    from rfl,
    if_pos hd,
    show EE_p3 y.2 E = (∅ : Set V3) from by rw [← hy.1]; exact hy.2.2,
    show ivsAzimCycle_p3 (∅ : Set V3) x y.2 y.1 = y.1 from by
      rw [ivsAzimCycle_p3, if_pos (c := (∅ : Set V3) = ∅) rfl]]
  exact Prod.ext hy.1.symm hy.1

private theorem nnOfHyp_eq_nFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    nnOfHyp_p3 x V E y = nFanPair x V E y := by
  have hy2 : y.2 ∈ setOfEdge y.1 V E :=
    (properties_of_setOfEdge_fan x V E y.1 y.2 hfan).mp hy
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl (show y ∈ ordPairs_p3 E from hy)
  rw [show nnOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
    from rfl,
    if_pos hd, AZIM_CYCLE_EQ_SIGMA_FAN hfan hy2]
  rfl

private theorem ffOfHyp_eq_fFanPair {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {y : V3 × V3} (hy : y ∈ dart1OfFan V E) :
    ffOfHyp_p3 x V E y = fFanPair x V E y := by
  have hw : {y.2, y.1} ∈ E := Set.pair_comm _ _ ▸ hy
  have hd : y ∈ dartsOfHyp_p3 E V := Or.inl (show y ∈ ordPairs_p3 E from hy)
  rw [show ffOfHyp_p3 x V E y =
    if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
    from rfl,
    if_pos hd, IVS_AZIM_EQ_INVERSE_SIGMA_FAN hfan hw,
    inverse_sigma_fan_eq_inverse1 hfan hw]
  rfl

/-- WRGCVDR.hl:1302 `IN_DARTS_IFF_NN_OF_HYP_TOO`. -/
private theorem nnOfHyp_dart {x : V3} {V : Set V3} {E : Set (Set V3)} {u w : V3}
    (hw : (u, w) ∈ dartsOfHyp_p3 E V) :
    nnOfHyp_p3 x V E (u, w) = (u, azimCycle_p3 (EE_p3 u E) x u w) := by
  have hd : (u, w) ∈ dartsOfHyp_p3 E V := hw
  rw [show nnOfHyp_p3 x V E (u, w) =
    if (u, w) ∈ dartsOfHyp_p3 E V
    then ((u, w).1, azimCycle_p3 (EE_p3 (u, w).1 E) x (u, w).1 (u, w).2) else (u, w)
    from rfl, if_pos hd]

theorem IN_DARTS_IFF_NN_OF_HYP_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ nnOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · intro hy
    rcases FAN_darts_dichotomy _hfan hy with h1 | h2
    · rw [nnOfHyp_eq_nFanPair _hfan h1]
      exact Set.mem_union_left (b := selfPairs_p3 E V)
        (show (nFanPair x V E y) ∈ ordPairs_p3 E from nFanPair_mem_dart1 _hfan h1)
    · rw [nnOfHyp_isolated h2]
      exact hy
  · intro hy
    by_contra hnd
    rw [show nnOfHyp_p3 x V E y =
      if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
      from rfl, if_neg hnd] at hy
    exact hnd hy

/-- WRGCVDR.hl:1372 `FAN_IMP_NN_OF_HYP_PERMUTES_DARTS`. -/
theorem FAN_IMP_NN_OF_HYP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (IN_DARTS_IFF_NN_OF_HYP_TOO _hfan d).mp hd, fun d hd => ?_, ?_⟩
  · rw [show nnOfHyp_p3 x V E d =
      if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d
      from rfl, if_neg hd]
  · intro a ha b hb hab
    rcases FAN_darts_dichotomy _hfan ha with ha1 | ha2
    · rw [nnOfHyp_eq_nFanPair _hfan ha1] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [nnOfHyp_eq_nFanPair _hfan hb1] at hab
        simp only [nFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.1 := hc
        have hc2 : sigmaFan x V E a.1 a.2 = sigmaFan x V E b.1 b.2 :=
          congrArg Prod.snd hab
        have hmem1 : a.2 ∈ setOfEdge a.1 V E :=
          (properties_of_setOfEdge_fan x V E a.1 a.2 _hfan).mp ha1
        have hmem2 : b.2 ∈ setOfEdge b.1 V E :=
          (properties_of_setOfEdge_fan x V E b.1 b.2 _hfan).mp hb1
        rw [← hc1] at hmem2 hc2
        exact Prod.ext hc1 (mono_sigma_fan _hfan hmem1 hmem2 hc2)
      · rw [nnOfHyp_isolated hb2] at hab
        simp only [nFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.1 := hc
        have hc2 : sigmaFan x V E a.1 a.2 = b.2 := congrArg Prod.snd hab
        have h12 : sigmaFan x V E a.1 a.2 = b.1 := hc2.trans hb2.1.symm
        have hsig : sigmaFan x V E a.1 a.2 ∈ setOfEdge a.1 V E :=
          sigma_fan_in_setOfEdge _hfan
            ((properties_of_setOfEdge_fan x V E a.1 a.2 _hfan).mp ha1)
        rw [h12, ← hc1] at hsig
        exact absurd rfl
          (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E a.1 a.1 _hfan).mpr hsig))
    · rw [nnOfHyp_isolated ha2] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [nnOfHyp_eq_nFanPair _hfan hb1] at hab
        simp only [nFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.1 := hc
        have hc2 : a.2 = sigmaFan x V E b.1 b.2 := congrArg Prod.snd hab
        have hsig : sigmaFan x V E b.1 b.2 ∈ setOfEdge b.1 V E :=
          sigma_fan_in_setOfEdge _hfan
            ((properties_of_setOfEdge_fan x V E b.1 b.2 _hfan).mp hb1)
        rw [← hc2, hc1.symm.trans ha2.1] at hsig
        exact absurd rfl
          (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E a.2 a.2 _hfan).mpr hsig))
      · rw [nnOfHyp_isolated hb2] at hab
        exact hab

/-- WRGCVDR.hl:1521 `IVS_AZIM_EMPTY_IDE`. -/
theorem IVS_AZIM_EMPTY_IDE (x y t : V3) : ivsAzimCycle_p3 ∅ x y t = t := by
  rw [ivsAzimCycle_p3, if_pos rfl]

/-- WRGCVDR.hl:1529 `FAN_IMP_IN_DARTS_IFF_FF_TOO`. -/
theorem FAN_IMP_IN_DARTS_IFF_FF_TOO {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ dartsOfHyp_p3 E V ↔ ffOfHyp_p3 x V E y ∈ dartsOfHyp_p3 E V := by
  constructor
  · intro hy
    rcases FAN_darts_dichotomy _hfan hy with h1 | h2
    · rw [ffOfHyp_eq_fFanPair _hfan h1]
      exact Set.mem_union_left (b := selfPairs_p3 E V)
        (show (fFanPair x V E y) ∈ ordPairs_p3 E from fFanPair_mem_dart1 _hfan h1)
    · rw [ffOfHyp_isolated h2]
      exact hy
  · intro hy
    by_contra hnd
    rw [show ffOfHyp_p3 x V E y =
      if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
      from rfl, if_neg hnd] at hy
    exact hnd hy

/-- WRGCVDR.hl:1748 `nn_of_hyp3_alt`. -/
theorem nn_of_hyp3_alt (x : V3) (V : Set V3) (E : Set (Set V3)) (y : V3 × V3) :
    nnOfHyp_p3 x V E y =
      if y ∉ dartsOfHyp_p3 E V ∨ y ∈ selfPairs_p3 E V then y
      else (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) := by
  by_cases h : y ∈ dartsOfHyp_p3 E V
  · rw [show nnOfHyp_p3 x V E y =
        if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
      from rfl, if_pos h]
    by_cases hs : y ∈ selfPairs_p3 E V
    · have he : y.1 = y.2 := hs.1
      have hE : EE_p3 y.1 E = ∅ := hs.2.2
      rw [if_pos (Or.inr hs),
        W_SUBSET_SINGLETON_IMP_IDE (v := x) (w := y.1) (p := y.2) (by simp [hE]),
        Prod.mk.eta]
    · have hneg : ¬(y ∉ dartsOfHyp_p3 E V ∨ y ∈ selfPairs_p3 E V) := by
        intro hc
        rcases hc with h' | h'
        · exact h' h
        · exact hs h'
      rw [if_neg hneg]
  · rw [show nnOfHyp_p3 x V E y =
        if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y
      from rfl, if_neg h, if_pos (Or.inl h)]

/-- WRGCVDR.hl:1762 `ff_of_hyp3`. -/
theorem ff_of_hyp3 (x : V3) (V : Set V3) (E : Set (Set V3)) (u : V3 × V3) :
    ffOfHyp_p3 x V E u =
      if u ∉ dartsOfHyp_p3 E V ∨ u ∈ selfPairs_p3 E V then u
      else (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) := by
  by_cases h : u ∈ dartsOfHyp_p3 E V
  · rw [show ffOfHyp_p3 x V E u =
        if u ∈ dartsOfHyp_p3 E V then (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) else u
      from rfl, if_pos h]
    by_cases hs : u ∈ selfPairs_p3 E V
    · have he : u.1 = u.2 := hs.1
      have hE : EE_p3 u.1 E = ∅ := hs.2.2
      have hz : ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1 = u.1 := by
        rw [ivsAzimCycle_p3, if_pos (by rw [← he]; exact hE)]
      rw [if_pos (Or.inr hs), hz]
      have hu' : u = (u.2, u.2) := PAIR_EQ2.mpr ⟨he, rfl⟩
      rw [he, hu']
    · have hneg : ¬(u ∉ dartsOfHyp_p3 E V ∨ u ∈ selfPairs_p3 E V) := by
        intro hc
        rcases hc with h' | h'
        · exact h' h
        · exact hs h'
      rw [if_neg hneg]
  · rw [show ffOfHyp_p3 x V E u =
        if u ∈ dartsOfHyp_p3 E V then (u.2, ivsAzimCycle_p3 (EE_p3 u.2 E) x u.2 u.1) else u
      from rfl, if_neg h, if_pos (Or.inl h)]

/-- WRGCVDR.hl:1610 `FAN_IMP_FACE_MAP_PERMUTES_DARTS`. -/
theorem FAN_IMP_FACE_MAP_PERMUTES_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) : permutesF_p3 (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) := by
  refine ⟨fun d hd => (FAN_IMP_IN_DARTS_IFF_FF_TOO _hfan d).mp hd, fun d hd => ?_, ?_⟩
  · rw [show ffOfHyp_p3 x V E d =
      if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) x d.2 d.1) else d
      from rfl, if_neg hd]
  · intro a ha b hb hab
    rcases FAN_darts_dichotomy _hfan ha with ha1 | ha2
    · rw [ffOfHyp_eq_fFanPair _hfan ha1] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [ffOfHyp_eq_fFanPair _hfan hb1] at hab
        simp only [fFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.2 = b.2 := hc
        have hc2 : inverseSigmaFan x V E a.2 a.1 = inverseSigmaFan x V E b.2 b.1 :=
          congrArg Prod.snd hab
        have hmem : a.1 ∈ setOfEdge a.2 V E :=
          (properties_of_setOfEdge_fan x V E a.2 a.1 _hfan).mp
            (Set.pair_comm _ _ ▸ ha1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := a.1) hmem).2
        have h1 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 a.1) = a.1 :=
          congrFun hcomp a.1
        have h2 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 b.1) = b.1 :=
          congrFun hcomp b.1
        have hc2' : inverseSigmaFan x V E a.2 a.1 = inverseSigmaFan x V E a.2 b.1 := by
          rw [← hc1] at hc2
          exact hc2
        rw [hc2'] at h1
        rw [h1] at h2
        exact Prod.ext h2 hc1
      · rw [ffOfHyp_isolated hb2] at hab
        simp only [fFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.2 = b.1 := hc
        have hc2 : inverseSigmaFan x V E a.2 a.1 = b.2 := congrArg Prod.snd hab
        have h13 : inverseSigmaFan x V E a.2 a.1 = a.2 := by
          rw [hc2, ← hb2.1, ← hc1]
        have hmem : a.1 ∈ setOfEdge a.2 V E :=
          (properties_of_setOfEdge_fan x V E a.2 a.1 _hfan).mp
            (Set.pair_comm _ _ ▸ ha1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := a.1) hmem).2
        have h1 : extensionSigmaFan x V E a.2 (inverseSigmaFan x V E a.2 a.1) = a.1 :=
          congrFun hcomp a.1
        have hnotmem : ¬ (a.2 ∈ setOfEdge a.2 V E) := fun hm =>
          absurd rfl (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E a.2 a.2 _hfan).mpr hm))
        have h2 : extensionSigmaFan x V E a.2 a.2 = a.2 := by
          simp [extensionSigmaFan, hnotmem]
        rw [h13] at h1
        have hal : a.1 = a.2 := h1.symm.trans h2
        have hae : {a.2, a.1} ∈ E := Set.pair_comm _ _ ▸ ha1
        rw [hal] at hae
        exact absurd rfl (edge_ne_of_fan _hfan hae)
    · rw [ffOfHyp_isolated ha2] at hab
      rcases FAN_darts_dichotomy _hfan hb with hb1 | hb2
      · rw [ffOfHyp_eq_fFanPair _hfan hb1] at hab
        simp only [fFanPair] at hab
        have hc := congrArg Prod.fst hab
        have hc1 : a.1 = b.2 := hc
        have hc2 : a.2 = inverseSigmaFan x V E b.2 b.1 := congrArg Prod.snd hab
        have h13 : inverseSigmaFan x V E b.2 b.1 = b.2 := by
          rw [← hc2, ← ha2.1, ← hc1]
        have hmem : b.1 ∈ setOfEdge b.2 V E :=
          (properties_of_setOfEdge_fan x V E b.2 b.1 _hfan).mp
            (Set.pair_comm _ _ ▸ hb1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := b.1) hmem).2
        have h1 : extensionSigmaFan x V E b.2 (inverseSigmaFan x V E b.2 b.1) = b.1 :=
          congrFun hcomp b.1
        have hnotmem : ¬ (b.2 ∈ setOfEdge b.2 V E) := fun hm =>
          absurd rfl (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E b.2 b.2 _hfan).mpr hm))
        have h2 : extensionSigmaFan x V E b.2 b.2 = b.2 := by
          simp [extensionSigmaFan, hnotmem]
        rw [h13] at h1
        have hal : b.1 = b.2 := h1.symm.trans h2
        have hbe : {b.2, b.1} ∈ E := Set.pair_comm _ _ ▸ hb1
        rw [hal] at hbe
        exact absurd rfl (edge_ne_of_fan _hfan hbe)
      · rw [ffOfHyp_isolated hb2] at hab
        exact hab

/-- WRGCVDR.hl:1779 `FAN_IMP_FIMITE_DARTS`. -/
theorem FAN_IMP_FIMITE_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    (dartsOfHyp_p3 E V).Finite := by
  have hprod : (V ×ˢ V).Finite := hfan.2.2.1.1.prod hfan.2.2.1.1
  refine hprod.subset ?_
  intro p hp
  obtain ⟨h1, h2⟩ := IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 hp
  exact ⟨h1, h2⟩

/-- WRGCVDR.hl:1802 `FAN_IMP_EE_EQ_SET_OF_EDGE`. -/
theorem FAN_IMP_EE_EQ_SET_OF_EDGE {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (v : V3) : EE_p3 v E = setOfEdge v V E :=
  UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v

/-- WRGCVDR.hl:1809 `FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP`. -/
theorem FAN_IMP_IN_SELF_PAIRS_IFF_FF_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) (y : V3 × V3) :
    y ∈ selfPairs_p3 E V ↔ ffOfHyp_p3 x V E y ∈ selfPairs_p3 E V := by
  constructor
  · intro hy
    rw [ffOfHyp_isolated hy]
    exact hy
  · intro hy
    by_cases hd : y ∈ dartsOfHyp_p3 E V
    · rcases FAN_darts_dichotomy _hfan hd with h1 | h2
      · rw [ffOfHyp_eq_fFanPair _hfan h1, fFanPair] at hy
        -- hy : (y.2, σ⁻¹ y.2 y.1) ∈ selfPairs forces y.2 = σ⁻¹ y.2 y.1; applying
        -- the extension σ (which fixes y.2 off its own neighbor set) gives y.2 = y.1
        have hc : y.2 = inverseSigmaFan x V E y.2 y.1 := hy.1
        have hmem : y.1 ∈ setOfEdge y.2 V E :=
          (properties_of_setOfEdge_fan x V E y.2 y.1 _hfan).mp
            (Set.pair_comm _ _ ▸ h1)
        have hcomp := (inverse_sigma_fan_comp _hfan (u := y.1) hmem).2
        have h2 : extensionSigmaFan x V E y.2 (inverseSigmaFan x V E y.2 y.1) = y.1 :=
          congrFun hcomp y.1
        have hnotmem : ¬ (y.2 ∈ setOfEdge y.2 V E) := fun hm =>
          absurd rfl (edge_ne_of_fan _hfan
            ((properties_of_setOfEdge_fan x V E y.2 y.2 _hfan).mpr hm))
        have h3 : extensionSigmaFan x V E y.2 y.2 = y.2 := by
          simp [extensionSigmaFan, hnotmem]
        rw [← hc, h3] at h2
        exact absurd h2.symm (edge_ne_of_fan _hfan h1)
      · rw [ffOfHyp_isolated h2] at hy
        exact hy
    · rw [show ffOfHyp_p3 x V E y =
        if y ∈ dartsOfHyp_p3 E V then (y.2, ivsAzimCycle_p3 (EE_p3 y.2 E) x y.2 y.1) else y
        from rfl, if_neg hd] at hy
      exact hy

/-- Kit: the `Hypermap` witness underlying `FIRST_AAUHTVE`/`HYP_LEMMA`
(same construction as `ELMS_OF_HYPERMAP_HYP`, stopping at the component
equalities instead of the `HYP_p3` tuple equality). -/
private theorem p3_exists_hyp_hypermap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := by
  have hfin : (dartsOfHyp_p3 E V).Finite := FAN_IMP_FIMITE_DARTS hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  -- `permutesF_p3` + finiteness ↦ `Set.BijOn` (surjectivity by cardinality)
  have permutesF_bijOn : ∀ {g : V3 × V3 → V3 × V3},
      permutesF_p3 g (dartsOfHyp_p3 E V) →
      Set.BijOn g (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) := by
    intro g hp
    have himg : g '' (dartsOfHyp_p3 E V) ⊆ dartsOfHyp_p3 E V := fun y hy => by
      obtain ⟨a, ha, hay⟩ := hy
      have hg : g a ∈ dartsOfHyp_p3 E V := hp.1 a ha
      rw [← hay]
      exact hg
    have hinj : (g '' (dartsOfHyp_p3 E V)).ncard = (dartsOfHyp_p3 E V).ncard :=
      Set.InjOn.ncard_image hp.2.2
    have heq : g '' (dartsOfHyp_p3 E V) = dartsOfHyp_p3 E V :=
      Set.eq_of_subset_of_ncard_le himg (le_of_eq hinj.symm) hfin
    exact ⟨hp.1, hp.2.2, fun y hy => by
      rw [← heq] at hy
      obtain ⟨a, ha, hay⟩ := hy
      exact ⟨a, ha, hay⟩⟩
  have hBe : Set.BijOn (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (EE_OF_HYP_PERMUTES_DARTS x V E)
  have hBn : Set.BijOn (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS hfan)
  have hBf : Set.BijOn (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_FACE_MAP_PERMUTES_DARTS hfan)
  have hBre := bijOn_res hcoe hBe
  have hBrn := bijOn_res hcoe hBn
  have hBrf := bijOn_res hcoe hBf
  have hHe : ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre :
      V3 × V3 → V3 × V3)) = eeOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [eeOfHyp_p3, if_neg hd]
  have hHn : ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn :
      V3 × V3 → V3 × V3)) = nnOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [nnOfHyp_p3, if_neg hd]
  have hHf : ((extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf :
      V3 × V3 → V3 × V3)) = ffOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [ffOfHyp_p3, if_neg hd]
  -- the pointwise composition law `e ∘ n ∘ f = id`
  have ee_eq_eFanPair : ∀ {z : V3 × V3}, z ∈ dartsOfHyp_p3 E V →
      eeOfHyp_p3 x V E z = eFanPair V E z := by
    intro z hz
    show (if z ∈ dartsOfHyp_p3 E V then (z.2, z.1) else z) = eFanPair V E z
    rw [if_pos hz]
    rfl
  have comp : ∀ d : V3 × V3, eeOfHyp_p3 x V E (nnOfHyp_p3 x V E (ffOfHyp_p3 x V E d)) = d := by
    intro d
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rcases (Set.mem_union _ _ _).mp hd with hord | hself
      · have hd1 : d ∈ dart1OfFan V E := hord
        rw [ffOfHyp_eq_fFanPair hfan hd1]
        have hf1 : fFanPair x V E d ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd1
        rw [nnOfHyp_eq_nFanPair hfan hf1]
        have hn1 : nFanPair x V E (fFanPair x V E d) ∈ dartsOfHyp_p3 E V :=
          Or.inl (nFanPair_mem_dart1 hfan hf1)
        rw [ee_eq_eFanPair hn1]
        exact condition_hypermap_fan hfan d hd1
      · rw [ffOfHyp_isolated hself, nnOfHyp_isolated hself]
        rw [show eeOfHyp_p3 x V E d = (d.2, d.1) from by rw [eeOfHyp_p3, if_pos hd]]
        exact Prod.ext hself.1.symm hself.1
    · simp only [ffOfHyp_p3, nnOfHyp_p3, eeOfHyp_p3, if_neg hd]
  let H : Hypermap (V3 × V3) :=
    { darts := hfin.toFinset
      edgeMap := extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre
      nodeMap := extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn
      faceMap := extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf
      edgeMap_permutes := extendPerm_permutes
      nodeMap_permutes := extendPerm_permutes
      faceMap_permutes := extendPerm_permutes
      comp_eq_one := by
        refine Equiv.Perm.ext fun d => ?_
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
        exact comp d }
  refine ⟨H, hcoe, ?_, ?_, ?_⟩
  · show ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre :
      V3 × V3 → V3 × V3)) = eeOfHyp_p3 x V E
    exact hHe
  · show ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn :
      V3 × V3 → V3 × V3)) = nnOfHyp_p3 x V E
    exact hHn
  · show ((extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf :
      V3 × V3 → V3 × V3)) = ffOfHyp_p3 x V E
    exact hHf

/-- WRGCVDR.hl:1846 `FIRST_AAUHTVE`: under `FAN`, the components of `HYP`
carry a hypermap structure with `e² = I`. -/
theorem FIRST_AAUHTVE {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      (H.edgeMap : V3 × V3 → V3 × V3) ∘ (H.edgeMap : V3 × V3 → V3 × V3) = id := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_⟩
  rw [he]
  funext d
  show eeOfHyp_p3 x V E (eeOfHyp_p3 x V E d) = d
  by_cases hmem : d ∈ dartsOfHyp_p3 E V
  · have h1 : eeOfHyp_p3 x V E d = (d.2, d.1) := by rw [eeOfHyp_p3, if_pos hmem]
    have hsw : (d.2, d.1) ∈ dartsOfHyp_p3 E V := by
      rw [← h1]
      exact (EE_OF_HYP_PERMUTES_DARTS x V E).1 d hmem
    have h2 : eeOfHyp_p3 x V E (d.2, d.1) = ((d.2, d.1).2, (d.2, d.1).1) := by
      rw [eeOfHyp_p3, if_pos hsw]
    rw [h1, h2]
  · have h1 : eeOfHyp_p3 x V E d = d := by rw [eeOfHyp_p3, if_neg hmem]
    rw [h1, h1]

/-- WRGCVDR.hl:1966 `HYP_LEMMA` (structure encoding: the tuple is realized
by an honest `Hypermap`). -/
theorem HYP_LEMMA {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E := p3_exists_hyp_hypermap _hfan

/-- WRGCVDR.hl:1986 `ELMS_OF_HYPERMAP_HYP` (component reading of
`hypermap (HYP (x,V,E))`). -/
theorem ELMS_OF_HYPERMAP_HYP {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      HYP_p3 x V E = ((↑H.darts : Set (V3 × V3)),
        ((H.edgeMap : V3 × V3 → V3 × V3),
          ((H.nodeMap : V3 × V3 → V3 × V3), (H.faceMap : V3 × V3 → V3 × V3)))) := by
  have hfin : (dartsOfHyp_p3 E V).Finite := FAN_IMP_FIMITE_DARTS _hfan
  have hcoe : (↑hfin.toFinset : Set (V3 × V3)) = dartsOfHyp_p3 E V := hfin.coe_toFinset
  -- `permutesF_p3` + finiteness ↦ `Set.BijOn` (surjectivity by cardinality)
  have permutesF_bijOn : ∀ {g : V3 × V3 → V3 × V3},
      permutesF_p3 g (dartsOfHyp_p3 E V) →
      Set.BijOn g (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) := by
    intro g hp
    have himg : g '' (dartsOfHyp_p3 E V) ⊆ dartsOfHyp_p3 E V := fun y hy => by
      obtain ⟨a, ha, hay⟩ := hy
      have hg : g a ∈ dartsOfHyp_p3 E V := hp.1 a ha
      rw [← hay]
      exact hg
    have hinj : (g '' (dartsOfHyp_p3 E V)).ncard = (dartsOfHyp_p3 E V).ncard :=
      Set.InjOn.ncard_image hp.2.2
    have heq : g '' (dartsOfHyp_p3 E V) = dartsOfHyp_p3 E V :=
      Set.eq_of_subset_of_ncard_le himg (le_of_eq hinj.symm) hfin
    exact ⟨hp.1, hp.2.2, fun y hy => by
      rw [← heq] at hy
      obtain ⟨a, ha, hay⟩ := hy
      exact ⟨a, ha, hay⟩⟩
  have hBe : Set.BijOn (eeOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (EE_OF_HYP_PERMUTES_DARTS x V E)
  have hBn : Set.BijOn (nnOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_NN_OF_HYP_PERMUTES_DARTS _hfan)
  have hBf : Set.BijOn (ffOfHyp_p3 x V E) (dartsOfHyp_p3 E V) (dartsOfHyp_p3 E V) :=
    permutesF_bijOn (FAN_IMP_FACE_MAP_PERMUTES_DARTS _hfan)
  have hBre := bijOn_res hcoe hBe
  have hBrn := bijOn_res hcoe hBn
  have hBrf := bijOn_res hcoe hBf
  have hHe : ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre :
      V3 × V3 → V3 × V3)) = eeOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [eeOfHyp_p3, if_neg hd]
  have hHn : ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn :
      V3 × V3 → V3 × V3)) = nnOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [nnOfHyp_p3, if_neg hd]
  have hHf : ((extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf :
      V3 × V3 → V3 × V3)) = ffOfHyp_p3 x V E := by
    funext d
    simp only [extendPerm, Equiv.ofBijective_apply, Kepler.Text.Fan.res, hcoe]
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rw [if_pos hd]
    · simp only [ffOfHyp_p3, if_neg hd]

  -- the pointwise composition law `e ∘ n ∘ f = id`
  have ee_eq_eFanPair : ∀ {z : V3 × V3}, z ∈ dartsOfHyp_p3 E V →
      eeOfHyp_p3 x V E z = eFanPair V E z := by
    intro z hz
    show (if z ∈ dartsOfHyp_p3 E V then (z.2, z.1) else z) = eFanPair V E z
    rw [if_pos hz]
    rfl
  have comp : ∀ d : V3 × V3, eeOfHyp_p3 x V E (nnOfHyp_p3 x V E (ffOfHyp_p3 x V E d)) = d := by
    intro d
    by_cases hd : d ∈ dartsOfHyp_p3 E V
    · rcases (Set.mem_union _ _ _).mp hd with hord | hself
      · have hd1 : d ∈ dart1OfFan V E := hord
        rw [ffOfHyp_eq_fFanPair _hfan hd1]
        have hf1 : fFanPair x V E d ∈ dart1OfFan V E := fFanPair_mem_dart1 _hfan hd1
        rw [nnOfHyp_eq_nFanPair _hfan hf1]
        have hn1 : nFanPair x V E (fFanPair x V E d) ∈ dartsOfHyp_p3 E V :=
          Or.inl (nFanPair_mem_dart1 _hfan hf1)
        rw [ee_eq_eFanPair hn1]
        exact condition_hypermap_fan _hfan d hd1
      · rw [ffOfHyp_isolated hself, nnOfHyp_isolated hself]
        rw [show eeOfHyp_p3 x V E d = (d.2, d.1) from by rw [eeOfHyp_p3, if_pos hd]]
        exact Prod.ext hself.1.symm hself.1
    · simp only [ffOfHyp_p3, nnOfHyp_p3, eeOfHyp_p3, if_neg hd]
  let H : Hypermap (V3 × V3) :=
    { darts := hfin.toFinset
      edgeMap := extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre
      nodeMap := extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn
      faceMap := extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf
      edgeMap_permutes := extendPerm_permutes
      nodeMap_permutes := extendPerm_permutes
      faceMap_permutes := extendPerm_permutes
      comp_eq_one := by
        refine Equiv.Perm.ext fun d => ?_
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hHe, hHn, hHf]
        exact comp d }
  refine ⟨H, ?_⟩
  show HYP_p3 x V E = ((↑hfin.toFinset : Set (V3 × V3)),
    ((extendPerm hfin.toFinset (eeOfHyp_p3 x V E) hBre : V3 × V3 → V3 × V3),
      ((extendPerm hfin.toFinset (nnOfHyp_p3 x V E) hBrn : V3 × V3 → V3 × V3),
        (extendPerm hfin.toFinset (ffOfHyp_p3 x V E) hBrf : V3 × V3 → V3 × V3))))
  exact Prod.ext hcoe.symm (Prod.ext hHe.symm (Prod.ext hHn.symm hHf.symm))


/-- WRGCVDR.hl:2030 `iter_sigma_fan_in_set_of_edge`. -/
theorem iter_sigma_fan_in_set_of_edge {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {v u : V3} (hu : u ∈ setOfEdge v V E) (n : ℕ) :
    (sigmaFan x V E v)^[n] u ∈ setOfEdge v V E := by
  induction n with
  | zero => simpa using hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact sigma_fan_in_setOfEdge hfan ih

/-! ## Orbits of the nn map; faces as orbits (WRGCVDR.hl:1995–2101,
2311–2360, 2503–2616) -/

/-- WRGCVDR.hl:1995 `N_HYP_TO_AZIM_CYCLE_LEM`. -/
theorem N_HYP_TO_AZIM_CYCLE_LEM {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {u v : V3} (_huv : (u, v) ∈ dartsOfHyp_p3 E V) (n : ℕ) :
    (nnOfHyp_p3 x V E)^[n] (u, v) = (u, (azimCycle_p3 (EE_p3 u E) x u)^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih _huv]
    have hwD : (u, (azimCycle_p3 (EE_p3 u E) x u)^[k] v) ∈ dartsOfHyp_p3 E V := by
      rcases FAN_darts_dichotomy _hfan _huv with h1 | h2
      · have hEE : EE_p3 u E = setOfEdge u V E :=
          UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 u
        have hvE : v ∈ EE_p3 u E := by
          rw [hEE]
          exact (properties_of_setOfEdge_fan x V E u v _hfan).mp h1
        have hstep : ∀ m : ℕ, ∀ z : V3, z ∈ EE_p3 u E →
            (azimCycle_p3 (EE_p3 u E) x u)^[m] z ∈ EE_p3 u E := by
          intro m
          induction m with
          | zero => intro z hz; exact hz
          | succ j jh =>
            intro z hz
            rw [Function.iterate_succ_apply']
            have hq : (azimCycle_p3 (EE_p3 u E) x u)^[j] z ∈ EE_p3 u E := jh z hz
            by_cases hsub : EE_p3 u E ⊆ {(azimCycle_p3 (EE_p3 u E) x u)^[j] z}
            · rw [W_SUBSET_SINGLETON_IMP_IDE (W := EE_p3 u E)
                (p := (azimCycle_p3 (EE_p3 u E) x u)^[j] z) (v := x) (w := u) hsub]
              exact hq
            · exact (AZIM_CYCLE_PROPERTIES (W := EE_p3 u E)
                (p := (azimCycle_p3 (EE_p3 u E) x u)^[j] z) hsub
                (FAN_IMP_FINITE_EE _hfan u) x u).2.1
        have hwE : (azimCycle_p3 (EE_p3 u E) x u)^[k] v ∈ EE_p3 u E := hstep k v hvE
        have hE2 : {u, (azimCycle_p3 (EE_p3 u E) x u)^[k] v} ∈ E :=
          (properties_of_setOfEdge_fan x V E u _ _hfan).mpr
            (by rw [hEE] at hwE ⊢; exact hwE)
        exact Set.mem_union_left (b := selfPairs_p3 E V) hE2
      · have hE : EE_p3 u E = ∅ := h2.2.2
        have huv2 : u = v := h2.1
        rw [← huv2, hE]
        have hfix : ∀ m : ℕ, (azimCycle_p3 (∅ : Set V3) x u)^[m] u = u := by
          intro m
          induction m with
          | zero => rfl
          | succ j jh =>
            rw [Function.iterate_succ_apply',
              W_SUBSET_SINGLETON_IMP_IDE (W := (∅ : Set V3))
                (p := (azimCycle_p3 (∅ : Set V3) x u)^[j] u) (v := x) (w := u)
                (by simp), jh]
        rw [hfix]
        exact Set.mem_union_right (a := ordPairs_p3 E)
          ⟨rfl, h2.2.1, h2.2.2⟩
    rw [nnOfHyp_dart hwD]

/-- WRGCVDR.hl:2044 `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`. -/
theorem ITER_AZIM_CYCLE_EQ_ITER_SIGMA {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E)
    (n : ℕ) :
    (azimCycle_p3 (EE_p3 v E) x v)^[n] a = (sigmaFan x V E v)^[n] a := by
  have haE : a ∈ setOfEdge v V E := by
    rw [← UNI_E_IMP_EE_EQ_SET_OF_EDGE _hfan.1 v]
    exact _ha
  have hmem : ∀ m : ℕ, (sigmaFan x V E v)^[m] a ∈ setOfEdge v V E := by
    intro m
    induction m with
    | zero => exact haE
    | succ j jh =>
      rw [Function.iterate_succ_apply']
      exact sigma_fan_in_setOfEdge _hfan jh
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact AZIM_CYCLE_EQ_SIGMA_FAN _hfan (hmem k)

/-- WRGCVDR.hl:2070 `pmp_to_iter`. -/
theorem pmp_to_iter (f : V3 → Set V3 → Set (Set V3) → V3 → V3 → V3) (x : V3) (V : Set V3)
    (E : Set (Set V3)) (v w : V3) (n : ℕ) :
    powerMapPoints_p3 f x V E v w n = (f x V E v)^[n] w := rfl

/-! ### Private aux kit for the bij block (fills of CYCLIC_SET_IMP_STABLE_SET2,
IN_NODE_IMP_FIRST_EQ, BIJ_BETWEEN_FF_AND_V and the DIH2K trio; the HOL source
is WRGCVDR.hl:589–744, 2519, 2548 with the `hypermap (HYP …)` tuple absorbed
by the proof-carrying `Hypermap` rendering) -/

/-- Node orbits read through the `HYP` component `nn_of_hyp` (plain-function
iterate form of `H.node`; the bridge is `Equiv.Perm.coe_pow`). -/
private theorem p3_nodeMem_iterate {x : V3} {V : Set V3} {E : Set (Set V3)}
    {H : Hypermap (V3 × V3)}
    (hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E) (d w : V3 × V3) :
    w ∈ H.node d ↔ ∃ n : ℕ, (nnOfHyp_p3 x V E)^[n] d = w := by
  rw [Hypermap.node, orbitMap]
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rwa [Equiv.Perm.coe_pow, hn] at hnn⟩
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rw [Equiv.Perm.coe_pow, hn]; exact hnn⟩

/-- Faces are orbits of the face map (bridge, generic form). -/
theorem p3_faceEqOrbit {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    H.face d = orbitF_p3 (H.faceMap : α → α) d := by
  rw [Hypermap.face, orbitMap]
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rwa [Equiv.Perm.coe_pow] at hnn⟩
  · rintro ⟨n, hnn⟩
    exact ⟨n, by rw [Equiv.Perm.coe_pow]; exact hnn⟩

/-- `nn_of_hyp` preserves the first component, hence so do its iterates. -/
private theorem p3_fst_iterate (x : V3) (V : Set V3) (E : Set (Set V3)) :
    ∀ (m : ℕ) (d : V3 × V3), ((nnOfHyp_p3 x V E)^[m] d).1 = d.1 := by
  have hFST : ∀ d : V3 × V3, (nnOfHyp_p3 x V E d).1 = d.1 := by
    intro d
    by_cases hdd : d ∈ dartsOfHyp_p3 E V
    · rw [show nnOfHyp_p3 x V E d =
        if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d
        from rfl, if_pos hdd]
    · rw [show nnOfHyp_p3 x V E d =
        if d ∈ dartsOfHyp_p3 E V then (d.1, azimCycle_p3 (EE_p3 d.1 E) x d.1 d.2) else d
        from rfl, if_neg hdd]
  intro m
  induction m with
  | zero => intro d; rfl
  | succ k ih =>
    intro d
    rw [Function.iterate_succ_apply', hFST]
    exact ih d

/-- WRGCVDR.hl:589 `DIH2K_IMP_PRE_SIMPLE_HYP` (abstract; private working copy
for the bij block). -/
theorem p3_preSimple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) :
    ∀ z ∈ H.darts, (H.nodeMap : α → α) z ∉ H.face z := by
  intro z hz hmem
  have hxS : z ∈ H.face z := H.mem_face_self z
  have hsub : H.face z ⊆ (↑H.darts : Set α) := H.face_subset_darts hz
  have hfinS : (H.face z).Finite := (H.darts.finite_toSet).subset hsub
  have hfinImg : ((H.nodeMap : α → α) '' H.face z).Finite :=
    Set.Finite.image (H.nodeMap : α → α) hfinS
  have hSle : (H.face z).ncard ≤ k := by
    rw [p3_faceEqOrbit]
    exact HAVING_ORDERS_K_IMP_CARD_ORBIT_LE_K (f := (H.faceMap : α → α)) hd.2.2.1 hk z
  have hmemI : (H.nodeMap : α → α) z ∈ H.face z ∩ ((H.nodeMap : α → α) '' H.face z) :=
    ⟨hmem, z, hxS, rfl⟩
  have hinter : (H.face z ∩ ((H.nodeMap : α → α) '' H.face z)) ≠ ∅ := by
    intro hc
    rw [hc] at hmemI
    simp at hmemI
  have hcard := CARD_UNION_NOT_DISTJ_LT hfinS hfinImg hinter
  have himg : ((H.nodeMap : α → α) '' H.face z).ncard ≤ (H.face z).ncard :=
    Set.ncard_image_le (hs := hfinS)
  have hcover := hd.2.1 z hz
  have hstep1 : (↑H.darts : Set α).ncard <
      (H.face z).ncard + ((H.nodeMap : α → α) '' H.face z).ncard := by
    rw [hcover]; exact hcard
  have hstep2 : (H.face z).ncard + ((H.nodeMap : α → α) '' H.face z).ncard
      ≤ (H.face z).ncard + (H.face z).ncard := add_le_add (le_refl _) himg
  have h9 : (↑H.darts : Set α).ncard = 2 * k := by
    rw [Set.ncard_coe_finset, hd.1]
  omega

/-- WRGCVDR.hl:641 `DIH2K_IMP_SIMPLE_HYPERMAP` (abstract; private working
copy). -/
theorem p3_simple {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) (hk : k ≠ 0) : H.Simple := by
  have hpre := p3_preSimple hd hk
  intro z hz
  have horders2 : hasOrders_p3 (H.nodeMap : α → α) 2 := hd.2.2.2.2
  have hnodeOrbit : H.node z = orbitF_p3 (H.nodeMap : α → α) z := by
    simp only [Hypermap.node, orbitMap, orbitF_p3, Equiv.Perm.coe_pow]
  have hnode : H.node z = {z, (H.nodeMap : α → α) z} := by
    rw [hnodeOrbit, HAS_ORDERS_IMP_ORBIT_MAP_FIRST_ROW horders2 two_ne_zero z]
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hnlt, hn⟩
      have hn2 : n = 0 ∨ n = 1 := by omega
      rcases hn2 with rfl | rfl
      · subst hn; simp
      · subst hn; simp
    · rintro (hy | hy)
      · exact ⟨0, by norm_num, hy.symm⟩
      · refine ⟨1, by norm_num, ?_⟩
        rw [hy, Function.iterate_one]
  ext w
  constructor
  · rintro ⟨hn', hf'⟩
    rw [hnode] at hn'
    rcases Set.mem_insert_iff.mp hn' with hw | hw
    · exact hw
    · exact absurd (hw ▸ hf') (hpre z hz)
  · intro hw
    rw [hw]
    exact ⟨H.mem_node_self z, H.mem_face_self z⟩

/-- WRGCVDR.hl:717 `DIH_IMP_EVERY_NODE_INTER_FACE` (abstract; private working
copy). -/
theorem p3_everyNode {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (hd : dih2k_p3 H k) {a b : α} (ha : a ∈ H.darts) (hb : b ∈ H.darts) :
    ∃ d, d ∈ H.node a ∧ d ∈ H.face b := by
  have horders2 : hasOrders_p3 (H.nodeMap : α → α) 2 := hd.2.2.2.2
  have hinv : ∀ z : α, (H.nodeMap : α → α) ((H.nodeMap : α → α) z) = z := by
    intro z
    have h2 : (H.nodeMap : α → α)^[2] z = z := by rw [horders2.2]; rfl
    simpa [Function.iterate_succ_apply', Function.iterate_one] using h2
  have hcover := hd.2.1 b hb
  have hamem : a ∈ ((H.face b : Set α) ∪ (H.nodeMap : α → α) '' H.face b) := hcover ▸ ha
  rcases Set.mem_or_mem_of_mem_union hamem with h1 | h2
  · exact ⟨a, H.mem_node_self a, h1⟩
  · obtain ⟨z, hzF, hza⟩ := h2
    refine ⟨z, ?_, hzF⟩
    rw [Hypermap.node, orbitMap]
    simp only [Set.mem_setOf_eq]
    refine ⟨1, ?_⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_one]
    exact ((hinv z).symm.trans (congrArg (H.nodeMap : α → α) hza)).symm

/-- WRGCVDR.hl:2080 `CYCLIC_SET_IMP_STABLE_SET2`. -/
theorem CYCLIC_SET_IMP_STABLE_SET2 {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) {v u : V3} (_hv : {v, u} ∈ E) (a : V3) (_ha : a ∈ EE_p3 v E) :
    EE_p3 v E = {y | ∃ n : ℕ, y = (azimCycle_p3 (EE_p3 v E) x v)^[n] a} := by
  -- WRGCVDR.hl:2080. Single-cyclicity `orbit_eq_setOfEdge` (TopologyFan) makes
  -- every `a ∈ EE v E` a generator of the full neighbor set; the σ/azim_cycle
  -- iterate bridge is `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`.
  have hfan : FAN x V E := ‹FAN x V E›
  have hv : {v, u} ∈ E := ‹{v, u} ∈ E›
  have ha : a ∈ EE_p3 v E := ‹a ∈ EE_p3 v E›
  have hEE : EE_p3 v E = setOfEdge v V E := UNI_E_IMP_EE_EQ_SET_OF_EDGE hfan.1 v
  have hae : {v, a} ∈ E :=
    (properties_of_setOfEdge_fan x V E v a hfan).mpr (by rw [← hEE]; exact ha)
  have hconv : ∀ n : ℕ, (azimCycle_p3 (EE_p3 v E) x v)^[n] a = (sigmaFan x V E v)^[n] a :=
    fun n => ITER_AZIM_CYCLE_EQ_ITER_SIGMA hfan hv a ha n
  ext y
  constructor
  · intro hy
    have hyE : y ∈ setOfEdge v V E := hEE ▸ hy
    have hyn : y ∈ setOfOrbitsPointsFan x V E v a :=
      orbit_eq_setOfEdge hfan hae ▸ hyE
    simp only [setOfOrbitsPointsFan, Set.mem_setOf_eq] at hyn
    obtain ⟨n, hn⟩ := hyn
    exact ⟨n, hn.symm.trans (hconv n).symm⟩
  · rintro ⟨n, hn⟩
    have hyE : y ∈ setOfEdge v V E := by
      rw [← orbit_eq_setOfEdge hfan hae]
      simp only [setOfOrbitsPointsFan, Set.mem_setOf_eq]
      exact ⟨n, (hconv n).symm.trans hn.symm⟩
    rw [hEE]
    exact hyE

/-- Early copy of the `p3_same_fst_node` combinatorial core (that lemma is
declared later in the file; `FAN_IMP_BIJ_V_NODE_OF_HYP` needs it here). Two
darts with the same first component lie in the same node orbit. -/
private theorem p3_same_fst_node_early {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p3 E V)
    (hd2 : d2 ∈ dartsOfHyp_p3 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p3 (nnOfHyp_p3 x V E) d1 := by
  rcases Set.mem_or_mem_of_mem_union hd1 with ho1 | hs1
  · have hvE1 : d1.2 ∈ EE_p3 d1.1 E := ho1
    rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      have hE1 : {d1.1, d1.2} ∈ E := ho1
      obtain ⟨m, hm⟩ :=
        (CYCLIC_SET_IMP_STABLE_SET2 (x := x) hfan (v := d1.1) (u := d1.2) hE1 d1.2 hvE1) ▸ hvE2
      exact ⟨m, by rw [N_HYP_TO_AZIM_CYCLE_LEM hfan hd1 m]; exact Prod.ext h12 hm.symm⟩
    · exfalso
      have hz2 : EE_p3 d1.1 E = ∅ := by rw [h12]; exact hs2.2.2
      exact absurd hvE1 (by rw [hz2]; exact fun hc => hc)
  · rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · exfalso
      have hz1 : EE_p3 d1.1 E = ∅ := hs1.2.2
      have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      exact absurd hvE2 (by rw [hz1]; exact fun hc => hc)
    · have he2 : d1.2 = d2.2 := hs1.1.symm.trans (h12.trans hs2.1)
      exact ⟨0, by rw [Function.iterate_zero_apply]; exact Prod.ext h12 he2⟩

/-- WRGCVDR.hl:2106 `FAN_IMP_BIJ_V_NODE_OF_HYP` (`∃`-rendering; the HOL
`f` is the stated pointwise function). -/
theorem FAN_IMP_BIJ_V_NODE_OF_HYP {x : V3} {V : Set V3} {E : Set (Set V3)}
    (_hfan : FAN x V E) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E ∧
      Set.BijOn
        (fun u : V3 =>
          if u ∈ V then H.node (u, chooseNdPoint_p3 u E V) else (∅ : Set (V3 × V3)))
        V ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  obtain ⟨H, hd, he, hn, hf⟩ := p3_exists_hyp_hypermap _hfan
  refine ⟨H, hd, he, hn, hf, ?_, ?_, ?_⟩
  · -- MapsTo: the chosen dart at `u ∈ V` is a dart, and its node orbit is the value
    intro u hu
    simp only [if_pos hu]
    exact ⟨(u, chooseNdPoint_p3 u E V),
      (choose_nd_point u E V _hfan.1 hu).2, rfl⟩
  · -- InjOn: equal node orbits force equal first components (`IN_NODE_IMP_FIRST_EQ`)
    intro u1 hu1 u2 hu2 heq
    simp only [if_pos hu1, if_pos hu2] at heq
    have hmem : (u1, chooseNdPoint_p3 u1 E V) ∈ H.node (u2, chooseNdPoint_p3 u2 E V) := by
      rw [← heq]
      exact H.mem_node_self _
    rw [p3_nodeMem_iterate hn] at hmem
    obtain ⟨n, hnn⟩ := hmem
    have hfst := p3_fst_iterate x V E n (u2, chooseNdPoint_p3 u2 E V)
    rw [hnn] at hfst
    exact hfst
  · -- SurjOn: a dart `d` and the chosen dart at `d.1` share `FST`, hence the same
    -- node orbit (`p3_same_fst_node` + `p3_nodeMem_iterate`)
    rintro y ⟨d, hdD, rfl⟩
    have hdV : d.1 ∈ V := (IN_DARTS_HYP_IMP_FST_SND_IN_V _hfan.1 hdD).1
    refine ⟨d.1, hdV, ?_⟩
    simp only [if_pos hdV]
    have hc : (d.1, chooseNdPoint_p3 d.1 E V) ∈ dartsOfHyp_p3 E V :=
      (choose_nd_point d.1 E V _hfan.1 hdV).2
    have hsame : d ∈ orbitF_p3 (nnOfHyp_p3 x V E) (d.1, chooseNdPoint_p3 d.1 E V) :=
      p3_same_fst_node_early _hfan hc hdD rfl
    have hmem : d ∈ H.node (d.1, chooseNdPoint_p3 d.1 E V) := by
      rw [p3_nodeMem_iterate hn]
      exact hsame
    exact H.node_eq_of_mem hmem

/-- WRGCVDR.hl:2311 `LOCAL_FAN_IMP_FF_SUBSET_DARTS`. -/
theorem LOCAL_FAN_IMP_FF_SUBSET_DARTS {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : localFan_p3 V E FF) : FF ⊆ dartsOfHyp_p3 E V := by
  obtain ⟨H, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  have hsub := H.face_subset_darts hx
  intro d hdF
  rw [hFx] at hdF
  rw [← hd]
  exact hsub hdF

/-- WRGCVDR.hl:2333 `LOCAL_IMP_FINITE_DARTS`. -/
theorem LOCAL_IMP_FINITE_DARTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : (dartsOfHyp_p3 E V).Finite := by
  obtain ⟨H, hd, -, -, -, -, -, -⟩ := h
  rw [← hd]
  exact H.darts.finite_toSet

/-- WRGCVDR.hl:2345 `LOCAL_FAN_FINITE_FF`. -/
theorem LOCAL_FAN_FINITE_FF {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p3 V E FF) : FF.Finite := by
  obtain ⟨H, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  have hsub := H.face_subset_darts hx
  refine (H.darts.finite_toSet).subset ?_
  rw [hFx]
  exact hsub

/-- WRGCVDR.hl:2362 `LOCAL_FAN_IMP_BIJ_FF_NODES` (`∃`-rendering). -/
theorem LOCAL_FAN_IMP_BIJ_FF_NODES {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) :
    ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 0 V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 0 V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 0 V E ∧
      Set.BijOn (fun y : V3 × V3 => H.node y) FF
        ((fun y : V3 × V3 => H.node y) '' dartsOfHyp_p3 E V) := by
  obtain ⟨H, hd, he, hn, hf, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := ‹localFan_p3 V E FF›
  have hzF : z ∈ FF := by rw [hFF]; exact H.mem_face_self z
  have hfinFF : FF.Finite := LOCAL_FAN_FINITE_FF ‹localFan_p3 V E FF›
  have hk : FF.ncard ≠ 0 := by
    intro h0
    have hFE : FF = ∅ := (Set.ncard_eq_zero hfinFF).mp h0
    rw [hFE] at hzF
    simp at hzF
  have hfaceOrbit : ∀ d ∈ FF, H.face d = FF := by
    intro d hdF
    have hbr : FF = orbitF_p3 (H.faceMap : V3 × V3 → V3 × V3) z := by
      rw [hFF, p3_faceEqOrbit]
    rw [hbr]
    exact HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT
      (f := (H.faceMap : V3 × V3 → V3 × V3)) hdih.2.2.1 hk
      ((p3_faceEqOrbit H z) ▸ (hFF ▸ hdF))
  refine ⟨H, hd, he, hn, hf, ?_, ?_, ?_⟩
  · -- MapsTo
    intro d hdF
    exact ⟨d, LOCAL_FAN_IMP_FF_SUBSET_DARTS ‹localFan_p3 V E FF› hdF, rfl⟩
  · -- InjOn: same node orbit + same face orbit, and the hypermap is simple
    intro d1 hd1 d2 hd2 heq
    have hnode2 : d2 ∈ H.node d1 := by
      rw [show H.node d1 = H.node d2 from heq]
      exact H.mem_node_self d2
    have hsimple : H.node d1 ∩ H.face d1 = {d1} :=
      p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 :=
      ⟨hnode2, by rw [hfaceOrbit d1 hd1]; exact hd2⟩
    rw [hsimple] at hboth
    exact hboth.symm
  · -- SurjOn: every node orbit meets the face `FF` (`p3_everyNode`)
    rintro y ⟨d, hdD, rfl⟩
    have hdd : d ∈ (↑H.darts : Set (V3 × V3)) := by rw [hd]; exact hdD
    obtain ⟨e, heN, heF⟩ := p3_everyNode hdih hdd hzd
    refine ⟨e, hFF ▸ heF, ?_⟩
    exact (H.node_eq_of_mem heN).symm

/-- WRGCVDR.hl:2508 `NOT_IN_DARTS_NN_OF_HYP_POWER_IDE`. -/
theorem NOT_IN_DARTS_NN_OF_HYP_POWER_IDE (x : V3) (V : Set V3) (E : Set (Set V3))
    {y : V3 × V3} (h : y ∉ dartsOfHyp_p3 E V) :
    ∀ n : ℕ, (nnOfHyp_p3 x V E)^[n] y = y := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [show nnOfHyp_p3 x V E y =
      if y ∈ dartsOfHyp_p3 E V then (y.1, azimCycle_p3 (EE_p3 y.1 E) x y.1 y.2) else y from rfl,
      if_neg h]

/-- The combinatorial core of `BIJ_BETWEEN_FF_AND_V`: two darts with the same
first component lie in the same node orbit (`EE` is a single azim cycle:
`CYCLIC_SET_IMP_STABLE_SET2` + `N_HYP_TO_AZIM_CYCLE_LEM`). -/
private theorem p3_same_fst_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d1 d2 : V3 × V3} (hd1 : d1 ∈ dartsOfHyp_p3 E V)
    (hd2 : d2 ∈ dartsOfHyp_p3 E V) (h12 : d1.1 = d2.1) :
    d2 ∈ orbitF_p3 (nnOfHyp_p3 x V E) d1 := by
  rcases Set.mem_or_mem_of_mem_union hd1 with ho1 | hs1
  · have hvE1 : d1.2 ∈ EE_p3 d1.1 E := ho1
    rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      have hE1 : {d1.1, d1.2} ∈ E := ho1
      obtain ⟨m, hm⟩ :=
        (CYCLIC_SET_IMP_STABLE_SET2 (x := x) hfan (v := d1.1) (u := d1.2) hE1 d1.2 hvE1) ▸ hvE2
      exact ⟨m, by rw [N_HYP_TO_AZIM_CYCLE_LEM hfan hd1 m]; exact Prod.ext h12 hm.symm⟩
    · exfalso
      have hz2 : EE_p3 d1.1 E = ∅ := by rw [h12]; exact hs2.2.2
      exact absurd hvE1 (by rw [hz2]; exact fun hc => hc)
  · rcases Set.mem_or_mem_of_mem_union hd2 with ho2 | hs2
    · exfalso
      have hz1 : EE_p3 d1.1 E = ∅ := hs1.2.2
      have hvE2 : d2.2 ∈ EE_p3 d1.1 E := by
        have h' : d2.2 ∈ EE_p3 d2.1 E := ho2
        rw [← h12] at h'
        exact h'
      exact absurd hvE2 (by rw [hz1]; exact fun hc => hc)
    · have he2 : d1.2 = d2.2 := hs1.1.symm.trans (h12.trans hs2.1)
      exact ⟨0, by rw [Function.iterate_zero_apply]; exact Prod.ext h12 he2⟩

/-- WRGCVDR.hl:2519 `IN_NODE_IMP_FIRST_EQ` (given the fan hypermap). -/
theorem IN_NODE_IMP_FIRST_EQ {x : V3} {V : Set V3} {E : Set (Set V3)} (_hfan : FAN x V E)
    {H : Hypermap (V3 × V3)}
    (_hd : (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V)
    (_he : (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 x V E)
    (_hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E)
    (_hf : (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 x V E)
    {a b : V3 × V3} (_ha : a ∈ H.node b) : a.1 = b.1 := by
  -- WRGCVDR.hl:2519. `nn_of_hyp` preserves the first component in both
  -- branches of its defining conditional, so node orbits never change `FST`.
  have ha : a ∈ H.node b := ‹a ∈ H.node b›
  have hn : (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E :=
    ‹(H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 x V E›
  rw [p3_nodeMem_iterate hn b a] at ha
  obtain ⟨n, hnn⟩ := ha
  rw [← hnn]
  exact p3_fst_iterate x V E n b

/-- WRGCVDR.hl:2548 `BIJ_BETWEEN_FF_AND_V` (fst maps faces bijectively to
vertices). -/
theorem BIJ_BETWEEN_FF_AND_V {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_h : localFan_p3 V E FF) : Set.BijOn (fun d : V3 × V3 => d.1) FF V := by
  -- WRGCVDR.hl:2548. Direct route (avoiding the HOL TOW_BIJS assembly):
  -- MapsTo from `FF ⊆ darts`; SurjOn from `DIH_IMP_EVERY_NODE_INTER_FACE` +
  -- `choose_nd_point`; InjOn because darts of one face sharing `FST` share the
  -- node orbit (`p3_same_fst_node`), lie in the same face orbit
  -- (`HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT`), and the hypermap is simple
  -- (`DIH2K_IMP_SIMPLE_HYPERMAP`).
  obtain ⟨H, hd, he, hn, hf, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := ‹localFan_p3 V E FF›
  have hzF : z ∈ FF := by rw [hFF]; exact H.mem_face_self z
  have hfinFF : FF.Finite := LOCAL_FAN_FINITE_FF ‹localFan_p3 V E FF›
  have hk : FF.ncard ≠ 0 := by
    intro h0
    have hFE : FF = ∅ := (Set.ncard_eq_zero hfinFF).mp h0
    rw [hFE] at hzF
    simp at hzF
  have hfaceOrbit : ∀ d ∈ FF, H.face d = FF := by
    intro d hdF
    have hbr : FF = orbitF_p3 (H.faceMap : V3 × V3 → V3 × V3) z := by
      rw [hFF, p3_faceEqOrbit]
    rw [hbr]
    exact HAS_ORDK_IN_ORBIT_IMP_SAME_ORBIT
      (f := (H.faceMap : V3 × V3 → V3 × V3)) hdih.2.2.1 hk
      ((p3_faceEqOrbit H z) ▸ (hFF ▸ hdF))
  have hdartOf : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := by
    intro d hdF
    have hsub := H.face_subset_darts hzd (hFF ▸ hdF)
    rw [hd] at hsub
    exact hsub
  refine ⟨?_, ?_, ?_⟩
  · -- MapsTo
    intro d hdF
    exact (IN_DARTS_HYP_IMP_FST_SND_IN_V hfan.1 (hdartOf d hdF)).1
  · -- InjOn
    intro d1 hd1 d2 hd2 h12
    have hsame : d2 ∈ orbitF_p3 (nnOfHyp_p3 0 V E) d1 :=
      p3_same_fst_node hfan (hdartOf d1 hd1) (hdartOf d2 hd2) h12
    have hnode2 : d2 ∈ H.node d1 := by
      rw [p3_nodeMem_iterate hn d1 d2]
      exact hsame
    have hsimple : H.node d1 ∩ H.face d1 = {d1} :=
      p3_simple hdih hk d1 (H.face_subset_darts hzd (hFF ▸ hd1))
    have hboth : d2 ∈ H.node d1 ∩ H.face d1 :=
      ⟨hnode2, by rw [hfaceOrbit d1 hd1]; exact hd2⟩
    rw [hsimple] at hboth
    exact hboth.symm
  · -- SurjOn
    intro v hv
    have hcp := choose_nd_point v E V hfan.1 hv
    have hdart : ((v, chooseNdPoint_p3 v E V) : V3 × V3) ∈ (↑H.darts : Set (V3 × V3)) := by
      rw [hd]; exact hcp.2
    obtain ⟨d, hdN, hdF⟩ := p3_everyNode hdih hdart hzd
    refine ⟨d, ?_, ?_⟩
    · rw [hFF]; exact hdF
    rw [p3_nodeMem_iterate hn (v, chooseNdPoint_p3 v E V) d] at hdN
    obtain ⟨n, hnn⟩ := hdN
    rw [← hnn]
    exact p3_fst_iterate 0 V E n (v, chooseNdPoint_p3 v E V)


end Kepler.Text
