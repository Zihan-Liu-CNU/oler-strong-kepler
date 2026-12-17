/-
  Kepler.Text.LP.GeoCore.LpFanAzimSumDelete — HOL `sigma_fan_delete1` (:293)
  + `azim_dart_sum_delete` (:354)，lane `hlp-modelsatx-crossdiag-fan-w1`,
  2026-12-10（pure addition）。工具件在 `LpFanDeleteKit.lean`；
  HOL 锚与证明路线见该模块头。

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.LP.GeoCore.LpFanDeleteKit

@[expose] public section

set_option maxHeartbeats 8000000

namespace Kepler.Text.LP.GeoCore.FanDeleteKit

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-- 邻点集非零时 `azim 0 a b c ≠ 0`（`unique_azim0_point_fan` 的瘦封装）。 -/
private theorem azim_ne_zero_of_fan (hfan : FAN 0 V E) {a b c : V3}
    (hab : {a, b} ∈ E) (hac : {a, c} ∈ E) (hbc : b ≠ c) :
    azim 0 a b c ≠ 0 := by
  intro h0
  exact hbc (unique_azim0_point_fan hfan hab hac h0)

/-- HOL `sigma_fan_delete1`（`lp_ineqs_proofs2-compiled.hl:293`）：
`v,w ∈ dart1`、`CARD (set_of_edge w V E) > 1` 时，删掉边 `{w, σ_w v}` 后
(i) `σ_{E2}(w,v) = σ_E(w, σ_E(w,v))`；
(ii) 其余邻点 `x ≠ v` 的 σ 不变。 -/
theorem sigmaFanDelete1 (hfan : FAN 0 V E) {v w : V3}
    (hvw : (v, w) ∈ dart1OfFan V E) (hcard : 1 < (setOfEdge w V E).ncard) :
    sigmaFan 0 V (E \ {{w, sigmaFan 0 V E w v}}) w v
        = sigmaFan 0 V E w (sigmaFan 0 V E w v) ∧
      ∀ x ∈ setOfEdge w V (E \ {{w, sigmaFan 0 V E w v}}), x ≠ v →
        sigmaFan 0 V (E \ {{w, sigmaFan 0 V E w v}}) w x
          = sigmaFan 0 V E w x := by
  set w' : V3 := sigmaFan 0 V E w v with hw'
  set E2 : Set (Set V3) := E \ {{w, w'}} with hE2
  have hwvE : {w, v} ∈ E := by
    have h : ({v, w} : Set V3) ∈ E := hvw
    rwa [Set.pair_comm] at h
  have hwvS : v ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w v hfan).mp hwvE
  have hw'S0 : w' ∈ setOfEdge w V E := by
    rw [hw']
    exact sigma_fan_in_setOfEdge hfan hwvS
  have hww'E : {w, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mpr hw'S0
  have hww'Dart : (w, w') ∈ dart1OfFan V E := hww'E
  have hw'S : w' ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mp hww'E
  have hfan2 : FAN 0 V E2 := fanDeleteEdge_pair hfan w w'
  have hS2 : setOfEdge w V E2 = setOfEdge w V E \ {w'} := setOfEdge_delete_eq
    (edge_ne_of_fan hfan hww'E)
  have hneS : setOfEdge w V E ≠ {v} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  have hneS' : setOfEdge w V E ≠ {w'} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  obtain ⟨-, hw'ne_v, -⟩ := SIGMA_FAN hneS hfan hwvS
  have hvS2 : v ∈ setOfEdge w V E2 := by
    rw [hS2]
    exact ⟨hwvS, by
      simp only [Set.mem_singleton_iff]
      rw [hw']
      exact Ne.symm hw'ne_v⟩
  have h2card : (setOfEdge w V E).ncard = (setOfEdge w V E2).ncard + 1 :=
    ncard_setOfEdge_delete hfan hww'Dart
  have hfinS2 : (setOfEdge w V E2).Finite := by
    rw [hS2]
    exact (remark_finite_fan1 w V E hfan.2.2.1.1).subset Set.sdiff_subset
  -- S = {v, w'} 的显式形（S2 = {v} 时用）
  have hSeven_of : setOfEdge w V E2 = {v} -> setOfEdge w V E = {v, w'} := by
    intro hS2eq
    have hins := setOfEdge_delete_insert hfan hww'Dart
    rw [← hE2] at hins
    rw [hins, hS2eq]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  -- σ_E(w') = v（双射 + σ(v) = w'；S2 = {v} 时用）
  have hw''v_of : setOfEdge w V E2 = {v} -> sigmaFan 0 V E w w' = v := by
    intro hS2eq
    have hSeven := hSeven_of hS2eq
    obtain ⟨-, -, hsurj⟩ := sigma_bijOn hfan hwvS
    obtain ⟨a, haS, haeq⟩ := hsurj hwvS
    have ha : a = v ∨ a = w' := by
      rw [hSeven] at haS
      simpa using haS
    rcases ha with h | h
    · rw [h] at haeq
      exact (hw'ne_v haeq).elim
    · rw [h] at haeq
      exact haeq
  refine ⟨?_, ?_⟩
  · set w'' : V3 := sigmaFan 0 V E w w' with hw''
    have hw''S : w'' ∈ setOfEdge w V E := sigma_fan_in_setOfEdge hfan hw'S
    have hw''ne_w' : w'' ≠ w' := (SIGMA_FAN hneS' hfan hw'S).2.1
    have hww''E : {w, w''} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E w w'' hfan).mpr hw''S
    by_cases hS2eq : setOfEdge w V E2 = {v}
    · -- 退化形：S2 = {v}，两边都等于 v
      have hL : sigmaFan 0 V E2 w v = v := by
        rw [sigmaFan_eq 0 V E2 w v, if_pos hS2eq]
      have hw''v' : w'' = v := hw''v_of hS2eq
      rw [hL, hw''v']
    · -- 非退化形：w'' 是 E2 中 v 的下一邻点
      have hS2ge : 2 ≤ (setOfEdge w V E2).ncard := by
        by_contra h
        have hlt : (setOfEdge w V E2).ncard < 2 := Nat.lt_of_not_le h
        exact hS2eq (eq_singleton_of_ncard_le_one hvS2 hfinS2
          (Nat.lt_succ_iff.mp hlt))
      have hw''v : w'' ≠ v := by
        intro hEq
        have hle2 : (setOfEdge w V E).ncard ≤ 2 :=
          sigma_no_two_cycle hfan hwvS hw'S (Ne.symm hw'ne_v) hw'.symm hEq
        have hb1 : (setOfEdge w V E2).ncard + 1 ≤ 2 := by
          rw [← h2card]
          exact hle2
        have hb : (setOfEdge w V E2).ncard ≤ 1 := Nat.succ_le_succ_iff.mp hb1
        exact absurd hS2ge (Nat.not_le.mpr (Nat.lt_succ_iff.mpr hb))
      have hw''S2 : w'' ∈ setOfEdge w V E2 := by
        rw [hS2]
        exact ⟨hw''S, by
          simp only [Set.mem_singleton_iff]
          exact hw''ne_w'⟩
      refine UNIQUE_SIGMA_FAN hS2eq hfan2 hvS2 hw''S2 hw''v ?_
      intro z hzS2 hzv
      have hzS : z ∈ setOfEdge w V E := (by
        rw [hS2] at hzS2
        exact hzS2.1)
      have hzw' : z ≠ w' := (by
        rw [hS2] at hzS2
        exact hzS2.2)
      have hs_z : azim 0 w v z
          = azim 0 w v w' + azim 0 w w' z :=
        azim_sum_sigmaFan hfan v w hvw hzS hzv
      have hs_w : azim 0 w v w''
          = azim 0 w v w' + azim 0 w w' w'' :=
        azim_sum_sigmaFan hfan v w hvw hw''S hw''v
      have hmin2 : azim 0 w w' w'' ≤ azim 0 w w' z :=
        (SIGMA_FAN hneS' hfan hw'S).2.2 z hzS hzw'
      linarith
  · intro x hxS2 hxv
    have hxS : x ∈ setOfEdge w V E := (by
      rw [hS2] at hxS2
      exact hxS2.1)
    have hneSx : setOfEdge w V E ≠ {x} := by
      intro h
      have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
      exact absurd h1c (Nat.ne_of_gt hcard)
    obtain ⟨hyS, hyne_x, hymin⟩ := SIGMA_FAN hneSx hfan hxS
    have hyne_w' : sigmaFan 0 V E w x ≠ w' := by
      intro hEq
      have hxe : x = v := mono_sigma_fan hfan hxS hwvS (hEq.trans hw'.symm)
      exact hxv hxe
    have hyS2 : sigmaFan 0 V E w x ∈ setOfEdge w V E2 := by
      rw [hS2]
      exact ⟨hyS, by
        simp only [Set.mem_singleton_iff]
        exact hyne_w'⟩
    have hneS2x : setOfEdge w V E2 ≠ {x} := by
      intro h
      have hvmem : v ∈ ({x} : Set V3) := h ▸ hvS2
      exact hxv (Set.mem_singleton_iff.mp hvmem).symm
    refine UNIQUE_SIGMA_FAN hneS2x hfan2 hxS2 hyS2 hyne_x ?_
    intro z hzS2 hzx
    have hzS : z ∈ setOfEdge w V E := (by
      rw [hS2] at hzS2
      exact hzS2.1)
    exact hymin z hzS hzx
/-- HOL `azim_dart_sum_delete`（`lp_ineqs_proofs2-compiled.hl:354`）的
显式 `w'`/`E2` 核心：`w' = σ_w v`、`E2 = E DELETE {w,w'}` 时删边后
`(w,v)` 的 `azim_dart` 等于两个分支之和。 -/
theorem azimDartSumDelete_core (hfan : FAN 0 V E) {v w w' : V3}
    {E2 : Set (Set V3)} (hE2 : E2 = E \ {{w, w'}})
    (hvw : (v, w) ∈ dart1OfFan V E) (hcard : 1 < (setOfEdge w V E).ncard)
    (hw' : w' = sigmaFan 0 V E w v) :
    azimDart V E2 (w, v)
      = azimDart V E (w, v) + azimDart V E (w, w') := by
  set w'' : V3 := sigmaFan 0 V E w w' with hw''
  have hwvE : {w, v} ∈ E := by
    have h : ({v, w} : Set V3) ∈ E := hvw
    rwa [Set.pair_comm] at h
  have hwvS : v ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w v hfan).mp hwvE
  have hw'S0 : w' ∈ setOfEdge w V E := by
    rw [hw']
    exact sigma_fan_in_setOfEdge hfan hwvS
  have hww'E : {w, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mpr hw'S0
  have hww'Dart : (w, w') ∈ dart1OfFan V E := hww'E
  have hwv : w ≠ v := edge_ne_of_fan hfan hwvE
  have hww' : w ≠ w' := edge_ne_of_fan hfan hww'E
  have hw'S : w' ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mp hww'E
  have hw''S : w'' ∈ setOfEdge w V E := sigma_fan_in_setOfEdge hfan hw'S
  have hneS : setOfEdge w V E ≠ {v} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  have hneS' : setOfEdge w V E ≠ {w'} := by
    intro h
    have h1c : (setOfEdge w V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt hcard)
  obtain ⟨-, hw'ne_v, hw'min⟩ := SIGMA_FAN hneS hfan hwvS
  have hw''ne_w' : w'' ≠ w' := (SIGMA_FAN hneS' hfan hw'S).2.1
  have hS2 : setOfEdge w V E2 = setOfEdge w V E \ {w'} := by
    rw [hE2]
    exact setOfEdge_delete_eq hww'
  have hfan2 : FAN 0 V E2 := by
    rw [hE2]
    exact fanDeleteEdge_pair hfan w w'
  have hfinE : (setOfEdge w V E).Finite :=
    remark_finite_fan1 w V E hfan.2.2.1.1
  have hfinS2 : (setOfEdge w V E2).Finite := by
    rw [hS2]
    exact hfinE.subset Set.sdiff_subset
  have hvS2 : v ∈ setOfEdge w V E2 := by
    rw [hS2]
    exact ⟨hwvS, by
      simp only [Set.mem_singleton_iff]
      rw [hw']
      exact Ne.symm hw'ne_v⟩
  -- 三个 azim_dart 的展开
  have hA : azimDart V E (w, v) = azim 0 w v w' := by
    have h := azimDart_eq_of_card hfan (d := (w, v)) hwv hcard
    simpa only [← hw'] using h
  have hB : azimDart V E (w, w') = azim 0 w w' w'' := by
    have h := azimDart_eq_of_card hfan (d := (w, w')) hww' hcard
    simpa only [← hw''] using h
  have hnc_wv : ¬ Collinear3 0 w v := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {w, v} hwvE
  have hnc_ww' : ¬ Collinear3 0 w w' := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {w, w'} hww'E
  have hvw' : v ≠ w' := by
    intro hEq
    have h2 : sigmaFan 0 V E w w' = w' := by
      rw [hEq] at hw'
      exact hw'.symm
    exact hw''ne_w' (by rw [hw'']; exact h2)
  have hne0 : azim 0 w v w' ≠ 0 :=
    azim_ne_zero_of_fan hfan hwvE hww'E hvw'
  -- S = {v, w'} / σ_E(w') = v 的退化工具
  have hSeven_of : setOfEdge w V E2 = {v} -> setOfEdge w V E = {v, w'} := by
    intro hS2eq
    have hins := setOfEdge_delete_insert hfan hww'Dart
    rw [← hE2] at hins
    rw [hins, hS2eq]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hw''v_of : setOfEdge w V E2 = {v} -> sigmaFan 0 V E w w' = v := by
    intro hS2eq
    have hSeven := hSeven_of hS2eq
    obtain ⟨-, -, hsurj⟩ := sigma_bijOn hfan hwvS
    obtain ⟨a, haS, haeq⟩ := hsurj hwvS
    have ha : a = v ∨ a = w' := by
      rw [hSeven] at haS
      simpa using haS
    rcases ha with h | h
    · rw [h] at haeq
      exact (hw'ne_v haeq).elim
    · rw [h] at haeq
      exact haeq
  by_cases hcard2 : 1 < (setOfEdge w V E2).ncard
  · -- 非退化分支
    have hL0 : azimDart V E2 (w, v) = azim 0 w v (sigmaFan 0 V E2 w v) := by
      have h := azimDart_eq_of_card hfan2 (d := (w, v)) hwv hcard2
      simpa only using h
    have hσ1 : sigmaFan 0 V E2 w v = w'' := by
      rw [hE2]
      have h := (sigmaFanDelete1 hfan hvw hcard).1
      rw [← hw'] at h
      rw [hw'']
      exact h
    have hneS2v : setOfEdge w V E2 ≠ {v} := by
      intro h
      have h1c : (setOfEdge w V E2).ncard = 1 := by rw [h, Set.ncard_singleton]
      exact absurd h1c (Nat.ne_of_gt hcard2)
    have hw''ne_v : w'' ≠ v := by
      rw [← hσ1]
      exact (SIGMA_FAN hneS2v hfan2 hvS2).2.1
    rw [hL0, hσ1, hA, hB]
    have hww''E : {w, w''} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E w w'' hfan).mpr hw''S
    have hle : azim 0 w v w' ≤ azim 0 w v w'' := by
      have h := hw'min w'' hw''S hw''ne_v
      rwa [← hw'] at h
    exact sum2_azim_fan hfan hwvE hww'E hww''E hle
  · -- 退化分支：E2 邻集 = {v}，S = {v, w'}，σ_E(w') = v，两边都是 2π
    have hcard2le : (setOfEdge w V E2).ncard ≤ 1 := Nat.le_of_not_gt hcard2
    have hS2eq : setOfEdge w V E2 = {v} :=
      eq_singleton_of_ncard_le_one hvS2 hfinS2 hcard2le
    have hw''v : sigmaFan 0 V E w w' = v := hw''v_of hS2eq
    have hL : azimDart V E2 (w, v) = 2 * Real.pi := by
      rw [azimDart_eq V E2 (w, v),
        if_neg (show ¬ ((w, v).1 = (w, v).2) from hwv)]
      rw [azimFan_eq 0 V E2 (w, v).1 (w, v).2, if_neg
        (show ¬ 1 < (setOfEdge (w, v).1 V E2).ncard from hcard2)]
    have hw''vv : w'' = v := by
      rw [hw'']
      exact hw''v
    rw [hL, hA, hB, hw''vv]
    have hcomp := azim_compl hnc_wv hnc_ww'
    rw [if_neg hne0] at hcomp
    linarith

/-- HOL `azim_dart_sum_delete`（`lp_ineqs_proofs2-compiled.hl:354`，
`let w' = sigma_fan …` 字形）。 -/
theorem azimDartSumDelete (hfan : FAN 0 V E) {v w : V3}
    (hvw : (v, w) ∈ dart1OfFan V E) (hcard : 1 < (setOfEdge w V E).ncard) :
    azimDart V (E \ {{w, sigmaFan 0 V E w v}}) (w, v)
      = azimDart V E (w, v) + azimDart V E (w, sigmaFan 0 V E w v) :=
  azimDartSumDelete_core (w' := sigmaFan 0 V E w v)
    (E2 := E \ {{w, sigmaFan 0 V E w v}}) hfan rfl hvw hcard rfl



end Kepler.Text.LP.GeoCore.FanDeleteKit
