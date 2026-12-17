/-
  Kepler.Text.LP.GeoCore.LpGeoSplitFanFSplit - S2c(i) of the split-fan
  package: the inverse node map and the face map of the split fan
  (HOL `add_triangle-compiled.hl` 915 / 1015).

  Contents: helpers (`nFanPairExt_apply_of_mem` / `_of_not_mem`,
  `nFanPairExt_injective`, `dart1_subset_splitFanEdge`,
  `fFanPair_eq_invFun_node`), `inv_n_split_fan_face` (HOL :915),
  `f_split_fan_face` (HOL :1015).

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.LP.GeoCore.LpGeoSplitFanNSplit

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.LP.GeoCore.SplitFan

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Helpers -/

private theorem nFanPairExt_apply_of_mem {x : V3} {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    nFanPairExt x V E d = nFanPair x V E d := by
  unfold nFanPairExt
  rw [if_pos hd]

private theorem nFanPairExt_apply_of_not_mem {x : V3} {V : Set V3} {E : Set (Set V3)}
    {d : V3 × V3} (hd : d ∉ dart1OfFan V E) :
    nFanPairExt x V E d = d := by
  unfold nFanPairExt
  rw [if_neg hd]

private theorem nFanPairExt_injective {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : Function.Injective (nFanPairExt x V E) := by
  intro a b hab
  by_cases ha : a ∈ dart1OfFan V E
  · by_cases hb : b ∈ dart1OfFan V E
    · rw [nFanPairExt_apply_of_mem ha, nFanPairExt_apply_of_mem hb] at hab
      exact mono_nFanPair hfan ha hb hab
    · rw [nFanPairExt_apply_of_mem ha, nFanPairExt_apply_of_not_mem hb] at hab
      exact absurd (hab ▸ nFanPair_mem_dart1 hfan ha) hb
  · by_cases hb : b ∈ dart1OfFan V E
    · rw [nFanPairExt_apply_of_not_mem ha, nFanPairExt_apply_of_mem hb] at hab
      exact absurd (hab.symm ▸ nFanPair_mem_dart1 hfan hb) ha
    · rw [nFanPairExt_apply_of_not_mem ha, nFanPairExt_apply_of_not_mem hb] at hab
      exact hab

theorem dart1_subset_splitFanEdge {V : Set V3} {E : Set (Set V3)} (v w : V3) :
    dart1OfFan V E ⊆ dart1OfFan V (splitFanEdge V E v w) := by
  intro d hd
  show ({d.1, d.2} : Set V3) ∈ splitFanEdge V E v w
  unfold splitFanEdge
  exact Set.mem_insert_of_mem _ hd

/-- The face map is the inverse of the (extended) node map composed with `e`:
`f = n⁻¹ ∘ e` on the darts of a fan (HOL `f_fan_pair_eq_inv_n_o_e`). -/
private theorem fFanPair_eq_invFun_node {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    fFanPair x V E d = Function.invFun (nFanPairExt x V E) (eFanPair V E d) := by
  have hfd : fFanPair x V E d ∈ dart1OfFan V E := fFanPair_mem_dart1 hfan hd
  have h1 : nFanPairExt x V E (fFanPair x V E d) = eFanPair V E d := by
    rw [nFanPairExt_apply_of_mem hfd]
    obtain ⟨a, b⟩ := d
    have hdba : (b, a) ∈ dart1OfFan V E := by
      show ({b, a} : Set V3) ∈ E
      rw [Set.pair_comm b a]
      exact hd
    have hb : a ∈ setOfEdge b V E := (FAN_in_setOfEdge x V E b a hfan hdba).2.2.1
    have hcomp : sigmaFan x V E b (inverseSigmaFan x V E b a) = a := by
      have h1' : inverseSigmaFan x V E b a = inverse1SigmaFan x V E b a :=
        (inverse_sigma_fan_eq_inverse1 (v := b) (w := a) hfan hdba).symm
      rw [h1']
      exact (INVERSE1_SIGMA_FAN (v := b) hfan).2.1 a hdba
    show (b, sigmaFan x V E b (inverseSigmaFan x V E b a)) = (b, a)
    rw [hcomp]
  rw [← h1]
  exact (Function.leftInverse_invFun (nFanPairExt_injective hfan) _).symm


/-! ## §1 `inv_n_split_fan_face` (HOL add_triangle:915) -/

/-- HOL `inv_n_split_fan_face` (`add_triangle-compiled.hl:915`): the inverse
of the split-fan node map on the four special darts, and its agreement with
the inverse of the old node map elsewhere. -/
theorem inv_n_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    let n := Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
    n (nFanPair 0 V E (w1, v)) = (w1, w) ∧
    n (w1, w) = (w1, v) ∧
    n (w, w1) = d2 ∧
    n (w, v) = (w, w1) ∧
    (∀ d : V3 × V3, d ≠ nFanPair 0 V E (w1, v) → d ≠ (w1, w) →
      d ≠ (w, w1) → d ≠ (w, v) →
      n d = Function.invFun (nFanPairExt 0 V E) d) := by
  intro w1 d2 n
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvw_ne : v ≠ w := edge_ne_of_fan hfan hd1
  have hwvE : ({w, v} : Set V3) ∈ E := by rw [Set.pair_comm]; exact hd1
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
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hDART2 : dartOfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := hsplit.2.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hdart1E1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert _ _)
  have hww1_dart : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw1v_dart : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hd2_dart : d2 ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w (fFanPair_mem_dart1 hfan hd1)
  have hinj0 : Function.Injective (nFanPairExt 0 V E) := nFanPairExt_injective hfan
  have hinj1 : Function.Injective (nFanPairExt 0 V (splitFanEdge V E v w)) :=
    nFanPairExt_injective hFAN2
  have hn := n_split_fan_face hfan hfs hd0 h3
  dsimp only at hn
  have hval1 : n (nFanPair 0 V E (w1, v)) = (w1, w) := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) (w1, w)
        = nFanPair 0 V E (w1, v) := by
      rw [nFanPairExt_apply_of_mem hdart1E1]
      exact hn.1
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
      (nFanPair 0 V E (w1, v)) = (w1, w)
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 (w1, w)
  have hval2 : n (w1, w) = (w1, v) := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) (w1, v) = (w1, w) := by
      rw [nFanPairExt_apply_of_mem hw1v_dart]
      exact hn.2.1
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w1, w) =
      (w1, v)
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 (w1, v)
  have hval3 : n (w, w1) = d2 := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) d2 = (w, w1) := by
      rw [nFanPairExt_apply_of_mem hd2_dart]
      exact hn.2.2.1
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, w1) = d2
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 d2
  have hval4 : n (w, v) = (w, w1) := by
    have hτ : nFanPairExt 0 V (splitFanEdge V E v w) (w, w1) = (w, v) := by
      rw [nFanPairExt_apply_of_mem hww1_dart]
      exact hn.2.2.2.1
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, v) =
      (w, w1)
    rw [← hτ]
    exact Function.leftInverse_invFun hinj1 (w, w1)
  refine ⟨hval1, hval2, hval3, hval4, ?_⟩
  intro d h1 h2 h3' h4
  show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) d =
    Function.invFun (nFanPairExt 0 V E) d
  by_cases hdE : d ∈ dart1OfFan V E
  · obtain ⟨y, hy_mem, hy_d⟩ := sur_nFanPair hfan hdE
    have hyE1 : y ∈ dart1OfFan V (splitFanEdge V E v w) :=
      dart1_subset_splitFanEdge v w hy_mem
    have hy_ne_a : y ≠ (w1, w) := by
      intro h
      have hmem : ({w1, w} : Set V3) ∈ E := by
        have hh := hy_mem
        rw [h] at hh
        simpa only [dart1OfFan, Set.mem_setOf_eq] using hh
      exact hwv_notin (by rwa [← Set.pair_comm w w1] at hmem)
    have hy_ne_b : y ≠ (w1, v) := by
      intro h
      apply h1
      rw [← hy_d, h]
    have hy_ne_c : y ≠ (w, w1) := by
      intro h
      have hmem : ({w, w1} : Set V3) ∈ E := by
        have hh := hy_mem
        rw [h] at hh
        simpa only [dart1OfFan, Set.mem_setOf_eq] using hh
      exact hwv_notin hmem
    have hd2p : d2 = (w, inverse1SigmaFan 0 V E w v) := by
      show fFanPair 0 V E (v, w) = (w, inverse1SigmaFan 0 V E w v)
      unfold fFanPair
      rw [inverse_sigma_fan_eq_inverse1 (v := w) (w := v) hfan hwvE]
    have hy_ne_d2 : y ≠ d2 := by
      intro h
      apply h4
      rw [← hy_d, h, hd2p]
      show (w, sigmaFan 0 V E w (inverse1SigmaFan 0 V E w v)) = (w, v)
      rw [(INVERSE1_SIGMA_FAN (v := w) hfan).2.1 v hwvE]
    have hgen := hn.2.2.2.2 y (by rwa [p22b_fs_dartOfFan_eq hFAN2 hFS2])
      hy_ne_a hy_ne_b hy_ne_d2 hy_ne_c
    have hτ1 : nFanPairExt 0 V (splitFanEdge V E v w) y = d := by
      rw [nFanPairExt_apply_of_mem hyE1, hgen, hy_d]
    have hy_eq : Function.invFun (nFanPairExt 0 V E) d = y := by
      rw [← hy_d, ← nFanPairExt_apply_of_mem hy_mem]
      exact Function.leftInverse_invFun hinj0 y
    calc Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) d
        = Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
            (nFanPairExt 0 V (splitFanEdge V E v w) y) := by rw [hτ1]
      _ = y := Function.leftInverse_invFun hinj1 y
      _ = Function.invFun (nFanPairExt 0 V E) d := hy_eq.symm
  · have hdE1 : d ∉ dart1OfFan V (splitFanEdge V E v w) := by
      intro hmem
      have hmem' : d ∈ dartOfFan V (splitFanEdge V E v w) := Or.inr hmem
      rw [hDART2] at hmem'
      rcases hmem' with h | h
      · exact hdE h
      · rcases Set.mem_insert_iff.mp h with rfl | h'
        · exact h2 rfl
        · rw [Set.mem_singleton_iff] at h'
          exact h3' h'
    have hτ1 : nFanPairExt 0 V (splitFanEdge V E v w) d = d :=
      nFanPairExt_apply_of_not_mem hdE1
    have hτ0 : nFanPairExt 0 V E d = d := nFanPairExt_apply_of_not_mem hdE
    calc Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) d
        = Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
            (nFanPairExt 0 V (splitFanEdge V E v w) d) := by rw [hτ1]
      _ = d := Function.leftInverse_invFun hinj1 d
      _ = Function.invFun (nFanPairExt 0 V E)
            (nFanPairExt 0 V E d) := (Function.leftInverse_invFun hinj0 d).symm
      _ = Function.invFun (nFanPairExt 0 V E) d := by rw [hτ0]


/-! ## §2 `f_split_fan_face` (HOL add_triangle:1015) -/

/-- HOL `f_split_fan_face` (`add_triangle-compiled.hl:1015`): the face map of
the split fan on the four special darts, and identity with the old face map
off the split face. -/
theorem f_split_fan_face {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) {v w : V3} (hd : (v, w) ∈ dartOfFan V E)
    (h3 : 3 < ((hypermapOfFanTl V E hfan).face (v, w)).ncard) :
    let w1 := sigmaFan 0 V E v w
    let d2 := fFanPair 0 V E (v, w)
    let f := fFanPair 0 V (splitFanEdge V E v w)
    f (v, w) = (w, w1) ∧
    f (w, w1) = (w1, v) ∧
    f (w1, w) = d2 ∧
    f (sigmaFan 0 V E w1 v, w1) = (w1, w) ∧
    (∀ d ∈ dartOfFan V (splitFanEdge V E v w), d ≠ (v, w) → d ≠ (w, w1) →
      d ≠ (w1, w) → d ≠ (sigmaFan 0 V E w1 v, w1) →
      f d = fFanPair 0 V E d) := by
  intro w1 d2 f
  have hd0 := hd
  have hd1 : (v, w) ∈ dart1OfFan V E := by
    rw [p22b_fs_dartOfFan_eq hfan hfs] at hd; exact hd
  have hvuE : ({w1, v} : Set V3) ∈ E := by
    have h := sigma_fan_in_setOfEdge (x := 0) (v := v) (u := w) hfan
      ((properties_of_setOfEdge_fan 0 V E v w hfan).mp hd1)
    have h1 : ({v, w1} : Set V3) ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v w1 hfan).mpr h
    rwa [Set.pair_comm v w1] at h1
  have hsplit := fan_split_fan_face hfan hfs hd0
  have hFAN2 : FAN 0 V (splitFanEdge V E v w) := hsplit.1
  have hDART2 : dartOfFan V (splitFanEdge V E v w) =
      dart1OfFan V E ∪ ({(w1, w), (w, w1)} : Set (V3 × V3)) := hsplit.2.1
  have hFS2 : FullySurrounded V (splitFanEdge V E v w) := hsplit.2.2
  have hv1 : (v, w) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hd1
  have hw1v1 : (w1, v) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hvuE
  have hww11 : (w, w1) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hw1w1 : (w1, w) ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2, hDART2]
    exact Or.inr (Set.mem_insert _ _)
  have hw2_dartE : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V E := by
    show ({sigmaFan 0 V E w1 v, w1} : Set V3) ∈ E
    rw [Set.pair_comm (sigmaFan 0 V E w1 v) w1]
    exact (properties_of_setOfEdge_fan 0 V E w1 (sigmaFan 0 V E w1 v) hfan).mpr
      (sigma_fan_in_setOfEdge hfan
        ((properties_of_setOfEdge_fan 0 V E w1 v hfan).mp hvuE))
  have hw2_dartE1 : (sigmaFan 0 V E w1 v, w1) ∈ dart1OfFan V (splitFanEdge V E v w) :=
    dart1_subset_splitFanEdge v w hw2_dartE
  have hinv := inv_n_split_fan_face hfan hfs hd0 h3
  dsimp only at hinv
  have hfval1 : f (v, w) = (w, w1) := by
    have h := fFanPair_eq_invFun_node hFAN2 hv1
    show fFanPair 0 V (splitFanEdge V E v w) (v, w) = (w, w1)
    rw [h]
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, v) = (w, w1)
    exact hinv.2.2.2.1
  have hfval2 : f (w, w1) = (w1, v) := by
    have h := fFanPair_eq_invFun_node hFAN2 hww11
    show fFanPair 0 V (splitFanEdge V E v w) (w, w1) = (w1, v)
    rw [h]
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w1, w) = (w1, v)
    exact hinv.2.1
  have hfval3 : f (w1, w) = d2 := by
    have h := fFanPair_eq_invFun_node hFAN2 hw1w1
    show fFanPair 0 V (splitFanEdge V E v w) (w1, w) = d2
    rw [h]
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w)) (w, w1) = d2
    exact hinv.2.2.1
  have hfval4 : f (sigmaFan 0 V E w1 v, w1) = (w1, w) := by
    have h := fFanPair_eq_invFun_node hFAN2 hw2_dartE1
    show fFanPair 0 V (splitFanEdge V E v w) (sigmaFan 0 V E w1 v, w1) = (w1, w)
    rw [h]
    show Function.invFun (nFanPairExt 0 V (splitFanEdge V E v w))
      (w1, sigmaFan 0 V E w1 v) = (w1, w)
    exact hinv.1
  refine ⟨hfval1, hfval2, hfval3, hfval4, ?_⟩
  intro d hdmem h1 h2 h3' h4
  have hdE : d ∈ dart1OfFan V E := by
    have hmem := hdmem
    rw [hDART2] at hmem
    rcases hmem with h | h
    · exact h
    · rcases Set.mem_insert_iff.mp h with rfl | h'
      · exact absurd rfl h3'
      · rw [Set.mem_singleton_iff] at h'
        exact absurd h' h2
  have hdE1 : d ∈ dart1OfFan V (splitFanEdge V E v w) := by
    rw [← p22b_fs_dartOfFan_eq hFAN2 hFS2]
    exact hdmem
  show fFanPair 0 V (splitFanEdge V E v w) d = fFanPair 0 V E d
  rw [fFanPair_eq_invFun_node hFAN2 hdE1, fFanPair_eq_invFun_node hfan hdE]
  have hinvgen := hinv.2.2.2.2 (d.2, d.1)
    (by
      intro h
      apply h4
      have hfst : d.2 = w1 := congrArg Prod.fst h
      have hsnd : d.1 = sigmaFan 0 V E w1 v := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
    (by
      intro h
      apply h2
      have hfst : d.2 = w1 := congrArg Prod.fst h
      have hsnd : d.1 = w := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
    (by
      intro h
      apply h3'
      have hfst : d.2 = w := congrArg Prod.fst h
      have hsnd : d.1 = w1 := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
    (by
      intro h
      apply h1
      have hfst : d.2 = w := congrArg Prod.fst h
      have hsnd : d.1 = v := congrArg Prod.snd h
      rw [show d = (d.1, d.2) from rfl, hsnd, hfst])
  exact hinvgen


end Kepler.Text.LP.GeoCore.SplitFan
