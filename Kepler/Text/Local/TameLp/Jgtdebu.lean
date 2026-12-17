module

public import Kepler.Text.Local.TameLp.FanHypermap

@[expose] public section

/-!
# Face-3 Closure Kit, `JGTDEBU`, and Node Azimuth Sum Lemmas

General properties of contravening fan hypermaps ported from Flyspeck
`tame/JGTDEBU.hl` and `formal_lp/hypermap/ineqs/lp_main_estimate-compiled.hl`:
* Triangular-face (`tau3`) closure kit (`W2Kit`), `ineq_tauK_tauVEF_std`, and
  numerical `dTame` evaluation helpers.
* `JGTDEBU1..8`, `JGTDEBU10`, `JGTDEBU11`, and `contraveningConformingTl`.
* `setSum` counting auxiliaries, node azimuth sum kit (`SUM_AZIM_DART_NODE_TL`),
  and `CDTETAT` support lemmas.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

/-! ## 1. Face-3 Closure Kit (`lp_main_estimate` `tau3` / `TRIANGULAR_FACE`) -/

section W2Kit

variable {V : Set V3} {E : Set (Set V3)} {hfan : FAN 0 V E}

/-- 同集合上逐点相等的 setSum（SUM_EQ 折算；§4b 同型件的前置副本）。 -/
theorem wk_setSum_congr {α : Type*} {s : Set α} {f g : α → ℝ}
    (h : ∀ x ∈ s, f x = g x) : setSum s f = setSum s g := by
  by_cases hfin : s.Finite
  · simp only [setSum, dif_pos hfin, dif_pos hfin]
    exact Finset.sum_congr rfl (fun x hx =>
      h x ((Set.Finite.mem_toFinset hfin).mp hx))
  · simp only [setSum, dif_neg hfin, dif_neg hfin]

/-- 单点插入的和分解（SUM_CLAUSES 折算；§4b `setSum_insert` 前置副本）。 -/
private theorem wk_setSum_insert {α : Type*} {s : Set α} {a : α} (ha : a ∉ s)
    (hs : s.Finite) (f : α → ℝ) : setSum (insert a s) f = f a + setSum s f := by
  simp only [setSum, dif_pos (hs.insert a), dif_pos hs,
    Set.Finite.toFinset_insert (hs.insert a)]
  exact Finset.sum_insert (by simpa using ha)

/-- `ee v E = set_of_edge v V E`（FAN 下；localization 的 EE_elim 折算）。 -/
theorem wk_ee_eq_setOfEdge (hfan : FAN 0 V E) (v : V3) :
    ee v E = setOfEdge v V E := by
  ext u
  simp only [ee, setOfEdge, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨h, FAN_EDGE_EL_V hfan h⟩, fun h => h.1⟩

/-- σ 与 V 无关（FAN 下邻域一致）；`sigmaFan 0 univ E = sigmaFan 0 V E`。 -/
theorem wk_sigmaFan_congr (hfan : FAN 0 V E) (v u : V3) :
    sigmaFan 0 Set.univ E v u = sigmaFan 0 V E v u := by
  have hE : setOfEdge v Set.univ E = setOfEdge v V E := by
    ext u
    simp only [setOfEdge, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨h.1, FAN_EDGE_EL_V hfan h.1⟩, fun h => ⟨h.1, Set.mem_univ u⟩⟩
  simp only [sigmaFan, hE]

/-- `azim_in_fan = azim_dart` 在 dart1 上（localization.hl:1515
`azim_dart_azim_in_fan` 的 dart1 形；LocalAuto2 同名件为 _p2 编码且 sorried，
此处独立真证）。 -/
theorem wk_azimInFan_eq_azimDart (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) : azimInFan d E = azimDart V E d := by
  have hvw : d.1 ≠ d.2 := edge_ne_of_fan hfan hd
  have hE : ee d.1 E = setOfEdge d.1 V E := wk_ee_eq_setOfEdge hfan d.1
  by_cases hnc : (setOfEdge d.1 V E).ncard > 1
  · have hl : azimInFan d E = azim 0 d.1 d.2 (sigmaFan 0 Set.univ E d.1 d.2) := by
      simp only [azimInFan, hE]
      exact if_pos hnc
    rw [hl, wk_sigmaFan_congr hfan]
    show azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2)
      = (if d.1 = d.2 then (2 : ℝ) * Real.pi
        else if (setOfEdge d.1 V E).ncard > 1
          then azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) else 2 * Real.pi)
    rw [if_neg hvw, if_pos hnc]
  · have hnl : azimInFan d E = 2 * Real.pi := by
      simp only [azimInFan, hE]
      exact if_neg hnc
    rw [hnl]
    show (2 : ℝ) * Real.pi
      = (if d.1 = d.2 then (2 : ℝ) * Real.pi
        else if (setOfEdge d.1 V E).ncard > 1
          then azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) else 2 * Real.pi)
    rw [if_neg hvw, if_neg hnc]

/-- `rho_fun y = 1 + (sol0/π)(1 - lmfun (y/2))`（norm 界下；lp_main_estimate
tau_fun_eq_tauVEF :351 证明中 rho_rho_fun + ly_EQ_lmfun + sol0_over_pi 段的
合并折算，纯 h0 = 1.26 算术）。 -/
private theorem wk_rho_eq {v : V3} (hv : (2 : ℝ) ≤ ‖v‖) (hv2 : ‖v‖ ≤ 2 * h0) :
    rhoFun ‖v‖ = 1 + (sol0 / Real.pi) * (1 - lmfun (‖v‖ / 2)) := by
  have hhalf : ‖v‖ / 2 ≤ h0 := by
    rw [div_le_iff₀ two_pos]
    linarith
  have h20 : (2 : ℝ) * h0 - 2 ≠ 0 := by norm_num [h0]
  have h01 : (h0 : ℝ) - 1 ≠ 0 := by norm_num [h0]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlm : lmfun (‖v‖ / 2) = (h0 - ‖v‖ / 2) / (h0 - 1) := by
    simp only [lmfun, if_pos hhalf]
  rw [rho_rho_fun]
  unfold rho
  rw [hlm]
  have hkey : (‖v‖ - 2) * (sol0 / Real.pi) / (2 * h0 - 2)
      = (sol0 / Real.pi) * (1 - (h0 - ‖v‖ / 2) / (h0 - 1)) := by
    field_simp
    ring
  rw [hkey]

/-- V 上的范数界（norm_v :1204 折算；§9c `yk_norm_v` 前置副本）。 -/
private theorem wk_norm_bounds (hsub : V ⊆ ballAnnulus) {v : V3} (hv : v ∈ V) :
    (2 : ℝ) ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 := by
  have hmem : v ∈ ballAnnulus := hsub hv
  have hlow : (2 : ℝ) ≤ ‖v‖ := by
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball] at hmem
    push_neg at hmem
    have h2 : dist v 0 = ‖v‖ := by rw [dist_eq_norm, sub_zero]
    linarith [h2]
  have hmem2 : v ∈ ballAnnulus := hsub hv
  simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball] at hmem2
  have h2 : dist v 0 = ‖v‖ := by rw [dist_eq_norm, sub_zero]
  exact ⟨hlow, h2 ▸ hmem2.1⟩

/-- ESTD 边的距离上界与端点相异（IN_ESTD 折算；§9c `yk_in_std` 核心副本）。 -/
theorem wk_estd_dist_le {V : Set V3} {a b : V3} (h : {a, b} ∈ ESTD V) :
    a ≠ b ∧ dist a b ≤ 2 * h0 := by
  obtain ⟨x, y, he, hx, hy, hxy, hle⟩ := h
  rcases Set.pair_eq_pair_iff.mp he with hp | hp
  · exact ⟨fun hcon => hxy ((hp.1.symm.trans hcon).trans hp.2),
      by rw [hp.1, hp.2]; exact hle⟩
  · refine ⟨fun hcon => hxy ((hp.2.symm.trans hcon.symm).trans hp.1), ?_⟩
    rw [hp.1, hp.2, dist_comm]
    exact hle

/-- face 轨道 ≥ 2 元（CARD_FACE_GT_1 折算 = `CARD_FACE_GE_3_TL` 前半私有副本；
W2 只需 ≥ 2 的 ℕ-截断桥，后半（≥ 3）不在本链）。 -/
private theorem wk_card_face_ge2 (hfan : FAN 0 V E) {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) :
    2 ≤ ((hypermapOfFanTl V E hfan).face x).ncard := by
  have hd1 : x ∈ dart1OfFan V E := dartsTl_mem hx
  have hself : x ∈ (hypermapOfFanTl V E hfan).face x :=
    (hypermapOfFanTl V E hfan).mem_face_self x
  have hfd : (hypermapOfFanTl V E hfan).faceMap x
      ∈ (hypermapOfFanTl V E hfan).face x := apply_mem_orbitMap _ x
  have hf_d_eq : (hypermapOfFanTl V E hfan).faceMap x
      = (x.2, inverseSigmaFan 0 V E x.2 x.1) := by
    rw [faceMapTl_apply hd1]; rfl
  have hvw : x.1 ≠ x.2 := edge_ne_of_fan hfan hd1
  have hne : (hypermapOfFanTl V E hfan).faceMap x ≠ x := by
    intro he
    rw [hf_d_eq, Prod.mk.injEq] at he
    exact hvw he.1.symm
  have hpair : ({x, (hypermapOfFanTl V E hfan).faceMap x} : Set (V3 × V3))
      ⊆ (hypermapOfFanTl V E hfan).face x := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hself
    · rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hfd
  calc 2 = ({x, (hypermapOfFanTl V E hfan).faceMap x} : Set (V3 × V3)).ncard :=
      (Set.ncard_pair (Ne.symm hne)).symm
    _ ≤ ((hypermapOfFanTl V E hfan).face x).ncard := Set.ncard_le_ncard hpair
        ((hypermapOfFanTl V E hfan).face_finite x)

/-- HOL `f_surr_tau_fun_eq_tauVEF`（lp_main_estimate:523）的 Lean 折算：
face 上 `tauFun = tauVEF_p2`（逐元素 rho/azim 桥 + ℕ/ℝ 截断桥）。 -/
theorem wk_f_surr_tauFun_eq_tauVEF (hfan : FAN 0 V E)
    (hfs : FullySurrounded V E) (hsub : V ⊆ ballAnnulus) {f : Set (V3 × V3)}
    (hf : f ∈ (hypermapOfFanTl V E hfan).faceSet) :
    tauFun V E f = tauVEF_p2 V E f := by
  obtain ⟨x, hx, hxeq⟩ :=
    Hypermap.face_representation (hypermapOfFanTl V E hfan) hf
  have hcard2 := wk_card_face_ge2 hfan hx
  have hn2 : 2 ≤ f.ncard := by rw [hxeq]; exact hcard2
  have hE : ∀ e ∈ f, rhoFun (norm e.1) * azimInFan e E
      = azimDart V E e * (1 + (sol0 / Real.pi) * (1 - lmfun (norm e.1 / 2))) := by
    intro e he
    have he1 : e ∈ (hypermapOfFanTl V E hfan).face x := by
      rw [hxeq] at he
      exact he
    have he2 : e ∈ dart1OfFan V E := by
      have h3 : e ∈ ((hypermapOfFanTl V E hfan).darts : Set (V3 × V3)) :=
        (hypermapOfFanTl V E hfan).face_subset_darts hx he1
      rwa [dartsTl_coe] at h3
    have hv1 : e.1 ∈ V := (FAN_in_setOfEdge 0 V E e.1 e.2 hfan he2).1
    have hnb := wk_norm_bounds hsub hv1
    rw [wk_rho_eq hnb.1 hnb.2, wk_azimInFan_eq_azimDart hfan he2]
    exact mul_comm _ _
  unfold tauFun tauVEF_p2 hDart_p2
  rw [wk_setSum_congr hE]
  rw [Nat.cast_sub hn2]
  ring

/-- face ∈ faceSet（faceSet 的 image 刻画的正向）。 -/
theorem wk_face_mem_faceSet {x : V3 × V3}
    (hx : x ∈ (hypermapOfFanTl V E hfan).darts) :
    (hypermapOfFanTl V E hfan).face x ∈ (hypermapOfFanTl V E hfan).faceSet :=
  ((hypermapOfFanTl V E hfan).mem_darts_iff_face_mem x).mp hx

/-- 轨道三元刻画（HOL ORBIT_MAP_3/ORBIT_MAP_INV_3 折算）：3 元轨道 =
{x, f x, f² x} 且 f³ x = x。 -/
private theorem wk_orbit3 {α : Type*} [DecidableEq α] (f : Equiv.Perm α) (x : α)
    (h3 : (orbitMap f x).ncard = 3) :
    orbitMap f x = {x, f x, (f ^ 2) x} ∧ (f ^ 3) x = x := by
  have hstep : ∀ m : ℕ, (f ^ (m + 1)) x = f ((f ^ m) x) := by
    intro m
    simp [pow_succ', Equiv.Perm.mul_apply]
  have hmem : ∀ y ∈ ({x, f x, (f ^ 2) x} : Set α), y ∈ orbitMap f x := by
    intro y hy
    simp only [orbitMap, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_setOf_eq] at hy ⊢
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hfin : (orbitMap f x).Finite := by
    by_cases htop : (orbitMap f x).encard = ⊤
    · exfalso
      have h3e : (orbitMap f x).encard.toNat = 3 := h3
      rw [htop] at h3e
      simp at h3e
    · have hcoe : ((orbitMap f x).ncard : ℕ∞) = (orbitMap f x).encard :=
        ENat.coe_toNat htop
      refine Set.finite_of_encard_le_coe (k := 3) ?_
      rw [← hcoe, h3]
  have hc1 : f x = x → orbitMap f x ⊆ ({x} : Set α) := by
    intro he y hy
    simp only [orbitMap, Set.mem_setOf_eq] at hy
    obtain ⟨n, hn⟩ := hy
    have hfix : ∀ m : ℕ, (f ^ m) x = x := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [hstep, ih, he]
    rw [← hn, hfix n]
    rfl
  have hc2 : (f ^ 2) x = x → orbitMap f x ⊆ ({x, f x} : Set α) := by
    intro he y hy
    simp only [orbitMap, Set.mem_setOf_eq] at hy
    obtain ⟨n, hn⟩ := hy
    have hmod : ∀ m : ℕ, (f ^ m) x = x ∨ (f ^ m) x = f x := by
      intro m
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rcases ih with hp | hp
        · exact Or.inr (by rw [hstep, hp])
        · exact Or.inl (by rw [hstep, hp]; exact he)
    rcases hmod n with hp | hp
    · rw [← hn, hp]; simp
    · rw [← hn, hp]; simp
  have hc3 : f x = (f ^ 2) x → orbitMap f x ⊆ ({x, f x} : Set α) := by
    intro he y hy
    simp only [orbitMap, Set.mem_setOf_eq] at hy
    obtain ⟨n, hn⟩ := hy
    have hmod : ∀ m : ℕ, (f ^ m) x = x ∨ (f ^ m) x = f x := by
      intro m
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rcases ih with hp | hp
        · exact Or.inr (by rw [hstep, hp])
        · exact Or.inr (by rw [hstep, hp]; exact he.symm)
    rcases hmod n with hp | hp
    · rw [← hn, hp]; simp
    · rw [← hn, hp]; simp
  have hxfx : f x ≠ x := by
    intro he
    have hsub := hc1 he
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton x)
    rw [Set.ncard_singleton] at hle
    omega
  have hf2x : (f ^ 2) x ≠ x := by
    intro he
    have hsub := hc2 he
    have hcard : ({x, f x} : Set α).ncard ≤ 2 := by
      rw [Set.ncard_insert_of_notMem (a := x) (by
        intro hp
        simp only [Set.mem_singleton_iff] at hp
        exact hxfx hp.symm), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (by simp)
    omega
  have hfxf2 : f x ≠ (f ^ 2) x := by
    intro he
    have hsub := hc3 he
    have hcard : ({x, f x} : Set α).ncard ≤ 2 := by
      rw [Set.ncard_insert_of_notMem (a := x) (by
        intro hp
        simp only [Set.mem_singleton_iff] at hp
        exact hxfx hp.symm), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (by simp)
    omega
  have hcard3 : ({x, f x, (f ^ 2) x} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (a := x) (by
      intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp
      · exact hxfx hp.symm
      · exact hf2x hp.symm),
      Set.ncard_insert_of_notMem (a := f x) (by
        intro hp
        simp only [Set.mem_singleton_iff] at hp
        exact hfxf2 hp),
      Set.ncard_singleton]
  have heq : orbitMap f x = {x, f x, (f ^ 2) x} :=
    (Set.eq_of_subset_of_ncard_le hmem (by rw [hcard3]; exact h3.le) hfin).symm
  refine ⟨heq, ?_⟩
  have hmem3 : (f ^ 3) x ∈ orbitMap f x := pow_apply_mem_orbitMap f 3 x
  rw [heq] at hmem3
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem3
  rcases hmem3 with h | h | h
  · exact h
  · exfalso
    have h6 : f ((f ^ 2) x) = f x := show (f ^ 3) x = f x from h
    exact hf2x (Equiv.injective f h6)
  · exfalso
    have h11 : (f ^ 2) x = f x :=
      (Equiv.injective f) (show f ((f ^ 2) x) = f (f x) from h)
    exact hfxf2 h11.symm

/-- dart1 上的 σ 像点仍是 dart1（sigma_in_dart1 折算）。 -/
private theorem wk_sigma_mem_dart1 (hfan : FAN 0 V E) {v w : V3}
    (hd : (v, w) ∈ dart1OfFan V E) :
    (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E := by
  have hmemV := FAN_in_setOfEdge 0 V E v w hfan hd
  have hs : sigmaFan 0 V E v w ∈ setOfEdge v V E :=
    sigma_fan_in_setOfEdge hfan hmemV.2.2.1
  exact (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr hs

/-- HOL `azim_dart_eq_dihV`（lp_ineqs_proofs:1096，FullySurroundedAddDiag 节）
折算：FullySurrounded 下 dart 的方位角即二面角。 -/
private theorem wk_azimDart_eq_dihV (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart V E (v, w) = dihV 0 v w (sigmaFan 0 V E v w) := by
  have hπ : azimDart V E (v, w) < Real.pi := hfs (v, w) (Set.mem_union_right _ hd)
  by_cases hnc : (setOfEdge v V E).ncard > 1
  · have hbr : azimDart V E (v, w) = azim 0 v w (sigmaFan 0 V E v w) := by
      show (if (v : V3) = w then (2 : ℝ) * Real.pi
        else if (setOfEdge v V E).ncard > 1
          then azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi)
        = azim 0 v w (sigmaFan 0 V E v w)
      rw [if_neg (edge_ne_of_fan hfan hd), if_pos hnc]
    rw [hbr] at hπ
    have hncol1 : ¬ Collinear3 0 v w := hfan.2.2.2.2.1 {v, w} hd
    have hd' : (v, sigmaFan 0 V E v w) ∈ dart1OfFan V E := wk_sigma_mem_dart1 hfan hd
    have hncol2 : ¬ Collinear3 0 v (sigmaFan 0 V E v w) :=
      hfan.2.2.2.2.1 {v, sigmaFan 0 V E v w} hd'
    rw [hbr, azim_dihv_same hncol1 hncol2 hπ]
  · have h2pi : azimDart V E (v, w) = 2 * Real.pi := by
      show (if (v : V3) = w then (2 : ℝ) * Real.pi
        else if (setOfEdge v V E).ncard > 1
          then azim 0 v w (sigmaFan 0 V E v w) else 2 * Real.pi)
        = (2 : ℝ) * Real.pi
      rw [if_neg (edge_ne_of_fan hfan hd),
        if_neg (by omega : ¬ (setOfEdge v V E).ncard > 1)]
    rw [h2pi] at hπ
    linarith [Real.pi_pos]

/-- HOL `TRIANGULAR_FACE` + `f_fan_pair3`（hypermap_and_fan.hl:1222 /
add_triangle-compiled.hl:608）合并折算：3 元面 = {d, f d, f² d} 的显式循环。 -/
theorem wk_fan3 (hfan : FAN 0 V E) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    (hypermapOfFanTl V E hfan).face (v, w) =
      ({(v, w), (w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} : Set (V3 × V3)) ∧
    (hypermapOfFanTl V E hfan).faceMap (v, w) = (w, sigmaFan 0 V E v w) ∧
    (hypermapOfFanTl V E hfan).faceMap (w, sigmaFan 0 V E v w) =
      (sigmaFan 0 V E v w, v) ∧
    (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) ∧
    sigmaFan 0 V E w (sigmaFan 0 V E v w) = v ∧
    sigmaFan 0 V E (sigmaFan 0 V E v w) v = w ∧
    (w, sigmaFan 0 V E v w) ∈ dart1OfFan V E ∧
    (sigmaFan 0 V E v w, v) ∈ dart1OfFan V E := by
  have hba : {w, v} ∈ E := by rw [Set.pair_comm]; exact hd
  -- f d = (w, u)，u = inverse1 σ_w v 的两条性质（INVERSE1_SIGMA_FAN 直取）
  obtain ⟨u, hfd1, hu_soe, hu_sig⟩ :
      ∃ u, (hypermapOfFanTl V E hfan).faceMap (v, w) = (w, u) ∧
        u ∈ setOfEdge w V E ∧ sigmaFan 0 V E w u = v := by
    refine ⟨inverse1SigmaFan 0 V E w v, ?_, ?_, ?_⟩
    · have h6 : (hypermapOfFanTl V E hfan).faceMap (v, w)
          = (w, inverseSigmaFan 0 V E w v) := by
        rw [faceMapTl_apply hd]; rfl
      rw [h6, ← inverse_sigma_fan_eq_inverse1 hfan hba]
    · have h1 : {w, inverse1SigmaFan 0 V E w v} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 v hba
      exact (properties_of_setOfEdge_fan 0 V E w (inverse1SigmaFan 0 V E w v) hfan).mp h1
    · exact (INVERSE1_SIGMA_FAN hfan).2.1 v hba
  have hdu : (w, u) ∈ dart1OfFan V E := by
    have h6 : fFanPair 0 V E (v, w) = (w, u) := by
      rw [← faceMapTl_apply hd]; exact hfd1
    rw [← h6]
    exact fFanPair_mem_dart1 hfan hd
  -- f (w, u) = (u, u2)，u2 = inverse1 σ_u w
  obtain ⟨u2, hfd2, hu2_soe, hu2_sig⟩ :
      ∃ u2, (hypermapOfFanTl V E hfan).faceMap (w, u) = (u, u2) ∧
        u2 ∈ setOfEdge u V E ∧ sigmaFan 0 V E u u2 = w := by
    have hwu : w ∈ setOfEdge u V E := by
      have hmem := FAN_in_setOfEdge 0 V E w u hfan hdu
      exact hmem.2.2.2
    refine ⟨inverse1SigmaFan 0 V E u w, ?_, ?_, ?_⟩
    · have huw : {u, w} ∈ E := by rw [Set.pair_comm]; exact hdu
      have h6 : (hypermapOfFanTl V E hfan).faceMap (w, u)
          = (u, inverseSigmaFan 0 V E u w) := by
        rw [faceMapTl_apply hdu]; rfl
      rw [h6, ← inverse_sigma_fan_eq_inverse1 hfan huw]
    · have huw : {u, w} ∈ E := by rw [Set.pair_comm]; exact hdu
      have h1 : {u, inverse1SigmaFan 0 V E u w} ∈ E := (INVERSE1_SIGMA_FAN hfan).1 w huw
      exact (properties_of_setOfEdge_fan 0 V E u (inverse1SigmaFan 0 V E u w) hfan).mp h1
    · have huw : {u, w} ∈ E := by rw [Set.pair_comm]; exact hdu
      exact (INVERSE1_SIGMA_FAN hfan).2.1 w huw
  have hdu2 : (u, u2) ∈ dart1OfFan V E := by
    have h6 : fFanPair 0 V E (w, u) = (u, u2) := by
      rw [← faceMapTl_apply hdu]; exact hfd2
    rw [← h6]
    exact fFanPair_mem_dart1 hfan hdu
  -- 轨道三元 + f³d = d
  obtain ⟨horb, hfd3⟩ := wk_orbit3 (hypermapOfFanTl V E hfan).faceMap (v, w) h3
  -- f⁻¹ d = (σ_v w, v)
  have hz : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v) = (v, w) := by
    have hsym : {sigmaFan 0 V E v w, v} ∈ E := by
      have hs : sigmaFan 0 V E v w ∈ setOfEdge v V E :=
        sigma_fan_in_setOfEdge hfan (FAN_in_setOfEdge 0 V E v w hfan hd).2.2.1
      rw [Set.pair_comm]
      exact (properties_of_setOfEdge_fan 0 V E v (sigmaFan 0 V E v w) hfan).mpr hs
    have hz1 : (sigmaFan 0 V E v w, v) ∈ dart1OfFan V E :=
      (properties_of_setOfEdge_fan 0 V E (sigmaFan 0 V E v w) v hfan).mpr
        ⟨hsym, FAN_EDGE_EL_V hfan hsym⟩
    have hz2 : (hypermapOfFanTl V E hfan).faceMap (sigmaFan 0 V E v w, v)
        = fFanPairExt 0 V E (sigmaFan 0 V E v w, v) := by
      rw [faceMapTl_apply hz1]
      simp only [fFanPairExt, if_pos hz1]
    have hedg : {v, sigmaFan 0 V E v w} ∈ E := by
      rw [Set.pair_comm]; exact hz1
    have hinv : inverseSigmaFan 0 V E v (sigmaFan 0 V E v w) = w := by
      have h3' := (INVERSE1_SIGMA_FAN hfan).2.2 w hd
      rw [inverse_sigma_fan_eq_inverse1 hfan hedg] at h3'
      exact h3'
    rw [hz2]
    simp only [fFanPairExt, if_pos hz1, fFanPair]
    rw [hinv]
  -- f² d = f⁻¹ d = (σ_v w, v)
  have hfd3' : (hypermapOfFanTl V E hfan).faceMap
      ((hypermapOfFanTl V E hfan).faceMap ((hypermapOfFanTl V E hfan).faceMap (v, w)))
      = (v, w) := by
    simpa [pow_succ, pow_two, Equiv.Perm.mul_apply] using hfd3
  have hfd2z : (hypermapOfFanTl V E hfan).faceMap
      ((hypermapOfFanTl V E hfan).faceMap (v, w)) = (sigmaFan 0 V E v w, v) := by
    have h7 : (hypermapOfFanTl V E hfan).faceMap
        ((hypermapOfFanTl V E hfan).faceMap (v, w))
        = (hypermapOfFanTl V E hfan).faceMap.symm (v, w) :=
      (hypermapOfFanTl V E hfan).faceMap.injective
        (hfd3'.trans (Equiv.apply_symm_apply _ _).symm)
    have hsymm_eq : (sigmaFan 0 V E v w, v)
        = (hypermapOfFanTl V E hfan).faceMap.symm (v, w) :=
      (Equiv.apply_eq_iff_eq_symm_apply _).mp hz
    rw [h7, ← hsymm_eq]
  -- 逐分量读出 u = σ_v w，u2 = v
  have hcomp : (u, u2) = (sigmaFan 0 V E v w, v) := by
    rw [← hfd2, ← hfd1]
    exact hfd2z
  simp only [Prod.mk.injEq] at hcomp
  obtain ⟨hu1, hu22⟩ := hcomp
  have hfd4u : (hypermapOfFanTl V E hfan).faceMap (u, u2) = (v, w) := by
    rw [hfd1] at hfd3'
    rw [hfd2] at hfd3'
    exact hfd3'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (hypermapOfFanTl V E hfan).face (v, w)
          = orbitMap (hypermapOfFanTl V E hfan).faceMap (v, w) from rfl, horb,
      show ((hypermapOfFanTl V E hfan).faceMap ^ 2) (v, w)
          = (hypermapOfFanTl V E hfan).faceMap
            ((hypermapOfFanTl V E hfan).faceMap (v, w)) from rfl,
      hfd1, hfd2, hu1, hu22]
  · rw [hfd1, hu1]
  · rw [← hu1, hfd2, hu22]
  · conv_lhs => rw [← hu1, ← hu22]
    exact hfd4u
  · rw [← hu1]; exact hu_sig
  · rw [← hu1, ← hu22]; exact hu2_sig
  · rw [← hu1]; exact hdu
  · rw [← hu1, ← hu22]; exact hdu2

/-- HOL `tau3_eq_tau_fun`（lp_main_estimate:494）的 Lean 折算。 -/
private theorem wk_tau3_eq_tauFun (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    tau3 (sigmaFan 0 V E v w) v w
      = tauFun V E ((hypermapOfFanTl V E hfan).face (v, w)) := by
  obtain ⟨hfeq, -, -, -, hσw, hσw', hdu, hdu2⟩ := wk_fan3 hfan hd h3
  have e1 : azimInFan (v, w) E = dihV 0 v w (sigmaFan 0 V E v w) := by
    rw [wk_azimInFan_eq_azimDart hfan hd]
    exact wk_azimDart_eq_dihV hfan hfs hd
  have e2 : azimInFan (w, sigmaFan 0 V E v w) E = dihV 0 w (sigmaFan 0 V E v w) v := by
    have h1 : azimInFan (w, sigmaFan 0 V E v w) E
        = azimDart V E (w, sigmaFan 0 V E v w) := wk_azimInFan_eq_azimDart hfan hdu
    have h2 : azimDart V E (w, sigmaFan 0 V E v w)
        = dihV 0 w (sigmaFan 0 V E v w) (sigmaFan 0 V E w (sigmaFan 0 V E v w)) :=
      wk_azimDart_eq_dihV hfan hfs hdu
    rw [h1, h2]
    exact congrArg (dihV 0 w (sigmaFan 0 V E v w)) hσw
  have e3 : azimInFan (sigmaFan 0 V E v w, v) E
      = dihV 0 (sigmaFan 0 V E v w) v w := by
    have h1 : azimInFan (sigmaFan 0 V E v w, v) E
        = azimDart V E (sigmaFan 0 V E v w, v) := wk_azimInFan_eq_azimDart hfan hdu2
    have h2 : azimDart V E (sigmaFan 0 V E v w, v)
        = dihV 0 (sigmaFan 0 V E v w) v
          (sigmaFan 0 V E (sigmaFan 0 V E v w) v) := wk_azimDart_eq_dihV hfan hfs hdu2
    rw [h1, h2]
    exact congrArg (dihV 0 (sigmaFan 0 V E v w) v) hσw'
  have hfin : ({(w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)} :
      Set (V3 × V3)).Finite := by simp
  have hne1 : v ≠ w := edge_ne_of_fan hfan hd
  have hne2 : w ≠ sigmaFan 0 V E v w := edge_ne_of_fan hfan hdu
  have hne3 : sigmaFan 0 V E v w ≠ v := edge_ne_of_fan hfan hdu2
  have g1 : rhoFun (norm (v, w).1) * azimInFan (v, w) E
      = rho (norm v) * dihV 0 v w (sigmaFan 0 V E v w) := by
    rw [e1, rho_rho_fun]
  have g2 : rhoFun (norm (w, sigmaFan 0 V E v w).1) * azimInFan (w, sigmaFan 0 V E v w) E
      = rho (norm w) * dihV 0 w (sigmaFan 0 V E v w) v := by
    rw [e2, rho_rho_fun]
  have g3 : rhoFun (norm (sigmaFan 0 V E v w, v).1) * azimInFan (sigmaFan 0 V E v w, v) E
      = rho (norm (sigmaFan 0 V E v w)) * dihV 0 (sigmaFan 0 V E v w) v w := by
    rw [e3, rho_rho_fun]
  unfold tauFun
  rw [h3, hfeq,
    wk_setSum_insert (s := {(w, sigmaFan 0 V E v w), (sigmaFan 0 V E v w, v)})
      (a := (v, w)) (by
        intro hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hc
        exact hc.elim (fun h => hne1 h.1) (fun h => hne3 h.1.symm))
      hfin,
    wk_setSum_insert (s := {(sigmaFan 0 V E v w, v)}) (a := (w, sigmaFan 0 V E v w))
      (by
        intro hc
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hc
        exact hne2 hc.1)
      (by simp)]
  have hsing : setSum ({(sigmaFan 0 V E v w, v)} : Set (V3 × V3))
      (fun e => rhoFun (norm e.1) * azimInFan e E)
      = rhoFun (norm (sigmaFan 0 V E v w, v).1) * azimInFan (sigmaFan 0 V E v w, v) E := by
    simp [setSum]
  simp only []
  rw [hsing, g1, g2, g3]
  have hone : ((3 - 2 : ℕ) : ℝ) = 1 := by norm_num
  rw [hone, mul_one]
  unfold tau3
  ring

/-- HOL `f_surr_tau3_eq_tauVEF`（lp_main_estimate:542）的 Lean 折算：
tau3 = tauFun = tauVEF 两步装配。 -/
private theorem wk_f_surr_tau3_eq_tauVEF (hfan : FAN 0 V E) (hfs : FullySurrounded V E)
    (hsub : V ⊆ ballAnnulus) {v w : V3} (hd : (v, w) ∈ dart1OfFan V E)
    (h3 : ((hypermapOfFanTl V E hfan).face (v, w)).ncard = 3) :
    tau3 (sigmaFan 0 V E v w) v w
      = tauVEF_p2 V E ((hypermapOfFanTl V E hfan).face (v, w)) :=
  (wk_tau3_eq_tauFun hfan hfs hd h3).trans
    (wk_f_surr_tauFun_eq_tauVEF hfan hfs hsub (wk_face_mem_faceSet (mem_dartsTl hd)))

end W2Kit


/-! ### 1b. `ineq_tauK_tauVEF_std` Interface (`lp_main_estimate` `MainEstimate`) -/

/-- HOL `ineq_tau3_tauVEF_std`（`lp_main_estimate-compiled.hl:714-731`）。
DISCHARGES：骨架占位；HOL 证明 4 步（`ineq_tau3_tauVEF` + y4/y5/y6_hi_std2），
深依赖 Face3 分支不等式链。 -/
theorem ineq_tau3_tauVEF_std (V : Set V3) (hlpfan : LpFan V (ESTD V))
    (hineq : JEJTVGB_std3_concl) (d : V3 × V3)
    (hd : d ∈ dartsK 3 (hypermapOfFanTl V (ESTD V) hlpfan.1)) :
    0 ≤ tauVEF_p2 V (ESTD V) ((hypermapOfFanTl V (ESTD V) hlpfan.1).face d) := by
  -- W2 装配（Lane P 2026-10-23）：JEJTVGB_std3_concl 在 (σ_v w, v, w) 上的
  -- 12 件数值前提逐一由 dart1/ESTD/Packing/ballAnnulus 直接给出，再经
  -- wk_f_surr_tau3_eq_tauVEF（tau3 = tauFun = tauVEF 两步桥）回写目标。
  obtain ⟨hdarts, hcard3⟩ := hd
  obtain ⟨v, w⟩ := d
  have hfan : FAN 0 V (ESTD V) := hlpfan.1
  have hfs : FullySurrounded V (ESTD V) := hlpfan.2.1
  have hsub : V ⊆ ballAnnulus := hlpfan.2.2.2.1
  have hpack : Packing V := hlpfan.2.2.2.2
  have hd1 : (v, w) ∈ dart1OfFan V (ESTD V) := dartsTl_mem hdarts
  obtain ⟨-, -, -, -, -, -, hdu, hdu2⟩ := wk_fan3 hfan hd1 hcard3
  -- 三条边及其 ESTD/Packing 距离界（dist ≤ 2h0 由 ESTD，≥ 2 由 Packing）
  have he1 : {v, w} ∈ ESTD V := hd1
  have he2 : {w, sigmaFan 0 V (ESTD V) v w} ∈ ESTD V := hdu
  have he3 : {sigmaFan 0 V (ESTD V) v w, v} ∈ ESTD V := hdu2
  have hne1 : v ≠ w := edge_ne_of_fan hfan he1
  have hne2 : w ≠ sigmaFan 0 V (ESTD V) v w := edge_ne_of_fan hfan he2
  have hne3 : sigmaFan 0 V (ESTD V) v w ≠ v := edge_ne_of_fan hfan he3
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hd1).1
  have hwV : w ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v w hfan hd1).2.1
  have hw'V : sigmaFan 0 V (ESTD V) v w ∈ V := FAN_EDGE_EL_V hfan he2
  obtain ⟨hnv, hnv2⟩ := wk_norm_bounds hsub hvV
  obtain ⟨hnw, hnw2⟩ := wk_norm_bounds hsub hwV
  obtain ⟨hnw', hnw'2⟩ := wk_norm_bounds hsub hw'V
  have hd_ge1 : 2 ≤ dist v w := Packing.dist_ge_two hpack hvV hwV hne1
  have hd_ge2 : 2 ≤ dist w (sigmaFan 0 V (ESTD V) v w) :=
    Packing.dist_ge_two hpack hwV hw'V hne2
  have hd_ge3 : 2 ≤ dist (sigmaFan 0 V (ESTD V) v w) v := by
    rw [dist_comm]
    exact Packing.dist_ge_two hpack hvV hw'V (fun hc => hne3 hc.symm)
  have hd_ge2' : 2 ≤ dist (sigmaFan 0 V (ESTD V) v w) w := by
    rw [dist_comm]; exact hd_ge2
  have hle1 := (wk_estd_dist_le he1).2
  have hle2' := (wk_estd_dist_le he2).2
  have hle3 := (wk_estd_dist_le he3).2
  have hle2'' : dist (sigmaFan 0 V (ESTD V) v w) w ≤ 2 * h0 := by
    rw [dist_comm]; exact hle2'
  -- JEJTVGB_std3_concl 在 (v1, v2, v3) = (σ_v w, v, w) 上的实例
  have key := hineq (sigmaFan 0 V (ESTD V) v w) v w
    hnw' hnv hnw hnw'2 hnv2 hnw2
    hd_ge3 hd_ge2' hd_ge1 hle3 hle2'' hle1
  rw [← wk_f_surr_tau3_eq_tauVEF hfan hfs hsub hd1 hcard3]
  exact key

/-! ### 1c. Numerical `dTame` Evaluation Lemmas -/

/-- `dTame 4 = 0.206`（`dTame` if 链的第二支，核层可直接判定）。 -/
theorem wk_dtame4 : dTame 4 = 0.206 := rfl

/-- `dTame 5 = 0.4819`. -/
theorem wk_dtame5 : dTame 5 = 0.4819 := rfl

/-- `dTame 6 = 0.712`. -/
theorem wk_dtame6 : dTame 6 = 0.712 := rfl


/-! ## 2. `JGTDEBU` General Properties of Contravening Packings (`tame/JGTDEBU.hl`) -/

/-- HOL `contravening_imp_conforming`（JGTDEBU.hl:20-40）的 Lean 折算：
`Contravening V` + FAN 见证给 `conformingFan 0 V (ESTD V)`。
HOL 证明 4 步：`PIIJBJK` + `SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3`
（本文 `SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL`）+ `AZIM_DART_POS` /
`CONTRAVENING_IMP_AZIM_DART_EQ_AZIM`（fan80 两半）+ fully_surrounded；
正性半步由 `azim_nonneg` + `unique_azim0_point_fan`（azim = 0 ⟹ u = σ v u，
与 SIGMA_FAN 第二条件矛盾）收口。 -/
theorem contraveningConformingTl (V : Set V3) (hc : Contravening V)
    (hfan : FAN 0 V (ESTD V)) : conformingFan 0 V (ESTD V) hfan := by
  have hsurr : ∀ v ∈ V, surroundedNode V (ESTD V) v := hc.2.2.2.2.2.1
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V (ESTD V)).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hsurr v hv)
  have hcard : ∀ v ∈ V, 1 < (setOfEdge v V (ESTD V)).ncard := fun v hv =>
    lt_of_lt_of_le (by omega) (hcard3 v hv)
  have hfan80 : fan80 0 V (ESTD V) := by
    intro v u he
    have hvV : v ∈ V := (FAN_in_setOfEdge 0 V (ESTD V) v u hfan he).1
    have hd1 : (v, u) ∈ dart1OfFan V (ESTD V) := he
    have hlt : azimDart V (ESTD V) (v, u) < Real.pi :=
      hsurr v hvV (v, u) (Set.mem_union_right _ hd1) rfl
    have hne : v ≠ u := edge_ne_of_fan hfan he
    have heq : azimDart V (ESTD V) (v, u) = azim 0 v u (sigmaFan 0 V (ESTD V) v u) := by
      show (if (v, u).1 = (v, u).2 then 2 * Real.pi else
        if (setOfEdge (v, u).1 V (ESTD V)).ncard > 1 then
          azim 0 (v, u).1 (v, u).2 (sigmaFan 0 V (ESTD V) (v, u).1 (v, u).2)
        else 2 * Real.pi) = _
      have hgt : (setOfEdge (v, u).1 V (ESTD V)).ncard > 1 :=
        lt_of_lt_of_le (by omega : (1:ℕ) < 3) (hcard3 v hvV)
      rw [if_neg hne, if_pos hgt]
    rw [heq] at hlt
    refine ⟨?_, hlt⟩
    refine lt_of_le_of_ne (azim_nonneg 0 v u _) ?_
    intro h0
    have hsoene : setOfEdge v V (ESTD V) ≠ {u} := by
      intro h1
      have := hcard3 v hvV
      rw [h1, Set.ncard_singleton] at this
      omega
    have hsig := SIGMA_FAN hsoene hfan
      ((properties_of_setOfEdge_fan 0 V (ESTD V) v u hfan).mp he)
    exact hsig.2.1 (unique_azim0_point_fan hfan he
      ((properties_of_setOfEdge_fan 0 V (ESTD V) v (sigmaFan 0 V (ESTD V) v u) hfan).mpr
        hsig.1) h0.symm).symm
  exact PIIJBJK 0 V (ESTD V) hfan ⟨hfan, hcard, hfan80⟩

/-- HOL `JGTDEBU1`（`tame/JGTDEBU.hl:49-57`）：planar。
HOL 证明经 `CONTRAVENING_FAN` + `fan_hypermaps_iso` + `iso_planar` +
`Conforming.GGRLKHP`；此处 Conforming 章 twin（GGRLKHP，ConformingAuto23）
直接可用，桥件为 `contraveningConformingTl`。 -/
theorem JGTDEBU1 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Planar :=
  PlanarTl hfan (GGRLKHP 0 V (ESTD V) hfan (contraveningConformingTl V hc hfan))

/-- HOL `JGTDEBU2`（`tame/JGTDEBU.hl:61-65`）：plain。
HOL 证明 `PLAIN_HYPERMAP_OF_FAN` 一步；此处 `PLAIN_HYPERMAP_OF_FAN`
（hypermap_and_fan.hl:1360）按 `hypermapOfFan` 的 `extendPerm` 构造直接
展开：`eFanPair` 在 dart1 上为对合（`eFanPair_sq`），轨道外恒等。 -/
theorem JGTDEBU2 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Plain := by
  unfold Hypermap.Plain
  refine Equiv.Perm.ext fun x => ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hx : x ∈ dart1OfFan V (ESTD V)
  · rw [edgeMapTl_apply hx, edgeMapTl_apply (eFanPair_mem_dart1 hx), eFanPair_sq x hx]
  · have e1 : (hypermapOfFanTl V (ESTD V) hfan).edgeMap x = x := edgeMapTl_of_notMem hx
    rw [e1, e1]

/-- HOL `JGTDEBU3`（`tame/JGTDEBU.hl:69-77`）：connected。
同 JGTDEBU1 路径（`iso_connected` + `Conforming.WGVWSKE` twin）。 -/
theorem JGTDEBU3 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Connected :=
  ConnectedTl hfan (WGVWSKE 0 V (ESTD V) hfan (contraveningConformingTl V hc hfan))

/-- HOL `JGTDEBU4`（`tame/JGTDEBU.hl:81-89`）：simple。
同 JGTDEBU1 路径（`iso_simple` + `Conforming.SRPRNPL` twin，
ConformingAuto1）。MQMSMAB :36 与 KCBLRQC 证明以其为枢纽。 -/
theorem JGTDEBU4 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).Simple :=
  SimpleTl hfan (SRPRNPL hfan (contraveningConformingTl V hc hfan))

/-- HOL `JGTDEBU5`（`tame/JGTDEBU.hl:93-97`）：edge-nondegenerate。
HOL 经 `HYPERMAP_OF_FAN_EDGE_NONDEGENERATE`；此处 edge 非退化即
`PAIR_IN_DART1_OF_FAN_IMP_NOT_EQ`（`edge_ne_of_fan`：{v,w} ∈ E ⟹ v ≠ w）
+ dart 层展开，`fully_surrounded` 前提在 Lean 折算形（dart 集 =
`dart1OfFan`）下不需要。 -/
theorem JGTDEBU5 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    (hypermapOfFanTl V (ESTD V) hfan).EdgeNondegenerate := by
  unfold Hypermap.EdgeNondegenerate
  intro d hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := dartsTl_mem hd
  rw [edgeMapTl_apply hd1]
  show (d.2, d.1) ≠ d
  intro h
  exact edge_ne_of_fan hfan hd1 (congrArg Prod.fst h).symm

/-- HOL `JGTDEBU6`（`tame/JGTDEBU.hl:101-105`）：no_loops。
HOL 经 `HYPERMAP_OF_FAN_NO_LOOPS`；此处：edge-轨道 = `{d, eFanPair d}`
（`edgeMapTl_iterate`），node-轨道第一分量恒为 `d.1`
（`nodeMapTl_iterate`），`(d.2,d.1) ∈ node d` 迫使 `d.1 = d.2`，与
`edge_ne_of_fan` 矛盾；轨道外两映射恒等。 -/
theorem JGTDEBU6 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame4 (hypermapOfFanTl V (ESTD V) hfan) := by
  unfold Tame4 NoLoops
  intro x y hex hyn
  simp only [Hypermap.edge, orbitMap, Set.mem_setOf_eq] at hex
  simp only [Hypermap.node, orbitMap, Set.mem_setOf_eq] at hyn
  obtain ⟨k, hk⟩ := hex
  obtain ⟨m, hm⟩ := hyn
  rw [Equiv.Perm.coe_pow] at hk hm
  by_cases hy : y ∈ dart1OfFan V (ESTD V)
  · rcases edgeMapTl_iterate y hy k with hx | hx
    · rw [← hk, hx]
    · -- x = (y.2, y.1) 又 = (y.1, σ^[m] y.2) ⟹ y.2 = y.1，与 edge_ne_of_fan 矛盾
      have hx' : (hypermapOfFanTl V (ESTD V) hfan).edgeMap^[k] y = (y.2, y.1) := hx
      have e1 : (y.2, y.1) = x := hx'.symm.trans hk
      have e2 : (y.1, (sigmaFan 0 V (ESTD V) y.1)^[m] y.2) = x :=
        (nodeMapTl_iterate hy m).symm.trans hm
      exact (edge_ne_of_fan hfan hy
        (congrArg Prod.fst (e1.trans e2.symm)).symm).elim
  · exact hk.symm.trans
      (iterate_of_notMemTl hy k _ (fun z hz => edgeMapTl_of_notMem hz))

/-- HOL `JGTDEBU7`（`tame/JGTDEBU.hl:109-113`）：no_double_joins。
HOL 经 `HYPERMAP_OF_FAN_NO_DOUBLE_JOINTS`；此处：`v ∈ node u` 给
`v.1 = u.1`（node-轨道第一分量不变），`edgeMap v ∈ node (edgeMap u)` 给
`v.2 = u.2`（同理于反转 dart），两分量相等即 `u = v`。 -/
theorem JGTDEBU7 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame5a (hypermapOfFanTl V (ESTD V) hfan) := by
  unfold Tame5a Hypermap.IsNoDoubleJoins
  intro u v hu hvn hjoin
  simp only [Hypermap.node, orbitMap, Set.mem_setOf_eq] at hvn hjoin
  obtain ⟨k, hk⟩ := hvn
  obtain ⟨m, hm⟩ := hjoin
  rw [Equiv.Perm.coe_pow] at hk hm
  have hu1 : u ∈ dart1OfFan V (ESTD V) := dartsTl_mem hu
  -- v ∈ node u ⟹ v = (u.1, σ^[k] u.2)
  have hvnode : v = (u.1, (sigmaFan 0 V (ESTD V) u.1)^[k] u.2) := by
    rw [← hk, nodeMapTl_iterate hu1 k]
  -- edgeMap v ∈ node (edgeMap u) ⟹ (v.2, v.1) = (u.2, σ^[m] u.1)
  have huE : (u.2, u.1) ∈ dart1OfFan V (ESTD V) := eFanPair_mem_dart1 hu1
  have hv1 : v ∈ dart1OfFan V (ESTD V) := by
    rw [hvnode]
    exact nodeIterateTl_mem hfan hu1 k
  have hjoin' : (v.2, v.1) = (u.2, (sigmaFan 0 V (ESTD V) u.2)^[m] u.1) := by
    rw [edgeMapTl_apply hu1, edgeMapTl_apply hv1] at hm
    simp only [eFanPair] at hm
    rw [← hm, nodeMapTl_iterate huE m]
  exact Prod.ext (congrArg Prod.fst hvnode).symm (congrArg Prod.fst hjoin').symm

/-- HOL `JGTDEBU8（`tame/JGTDEBU.hl:133-210`）：`number_of_faces ≥ 3`。
HOL 证明约 30 步（`DART_EXISTS` + surrounded 取真 dart +
`SIMPLE_HYPERMAP_lemma`（face 在 node 轨道上单射的计数）+
`SURROUNDED_IMP_CARD_NODE_GE_3`）；此处按同一结构：face 像
`H.face '' node (v,w)` 既含于 `faceSet`（单射下基数相等）又 ≥ 3。 -/
theorem JGTDEBU8 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame8 (hypermapOfFanTl V (ESTD V) hfan) := by
  set H := hypermapOfFanTl V (ESTD V) hfan with hHdef
  have hsimple : H.Simple := JGTDEBU4 V hc hfan
  have hsurr : ∀ v ∈ V, surroundedNode V (ESTD V) v := hc.2.2.2.2.2.1
  -- V 非空（基数 13–15）
  have hvne : V ≠ ∅ := by
    intro he
    have h13 := hc.2.2.2.2.1
    rw [he, Set.ncard_empty] at h13
    omega
  obtain ⟨v, hvV⟩ := Set.nonempty_iff_ne_empty.mpr hvne
  -- DART_EXISTS + surrounded 取真 dart (v,w)
  obtain ⟨w, hw⟩ := DART_EXISTS_TL hfan v hvV
  have hlt : azimDart V (ESTD V) (v, w) < Real.pi := hsurr v hvV (v, w) hw rfl
  have hvw : v ≠ w := by
    intro he
    subst he
    have h2pi : azimDart V (ESTD V) (v, v) = 2 * Real.pi := by simp [azimDart]
    rw [h2pi] at hlt
    linarith [Real.pi_pos]
  have hd1 : (v, w) ∈ dart1OfFan V (ESTD V) := by
    rcases (Set.mem_union _ _ _).mp hw with h | h
    · exact absurd h.out.1 hvw
    · exact h
  have hdarts : (v, w) ∈ H.darts := mem_dartsTl hd1
  -- face 单射于 node (v,w)（SIMPLE_HYPERMAP_lemma 的计数核）
  have hinj : Set.InjOn (fun y => H.face y) (H.node (v, w)) :=
    faceInjOn_of_node hsimple (v, w) hdarts
  have hnode3 : 3 ≤ ((fun y => H.face y) '' H.node (v, w)).ncard := by
    rw [Set.InjOn.ncard_image hinj]
    exact SURROUNDED_IMP_CARD_NODE_GE_3_TL hfan hd1 (hsurr v hvV)
  -- face 像含于 faceSet
  have hsub : ((fun y => H.face y) '' H.node (v, w)) ⊆ H.faceSet := by
    intro f hf
    obtain ⟨y, hy, rfl⟩ := (Set.mem_image _ _ _).mp hf
    exact ⟨y, H.node_subset_darts hdarts hy, rfl⟩
  have hle := Set.ncard_le_ncard hsub H.faceSet_finite
  show 3 ≤ H.faceSet.ncard
  exact le_trans hnode3 hle

/-- HOL `JGTDEBU10`（`tame/JGTDEBU.hl:215-236`）：`tame_10`（节点数 13–15）。
HOL 证明经 `NODE_SET_AS_IMAGE` + `CARD_IMAGE_INJ`；此处：node 轨道只依赖
dart 第一分量（`nodeTl_eq_image` + 单循环 `orbit_eq_setOfEdge`），故
`nodeSet = (v ↦ (v,·) '' setOfEdge v) '' V`，再由第一分量恢复的单射 +
`contravening` 的基数合取收口。 -/
theorem JGTDEBU10 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame10 (hypermapOfFanTl V (ESTD V) hfan) := by
  set H := hypermapOfFanTl V (ESTD V) hfan with hHdef
  have hsurr : ∀ v ∈ V, surroundedNode V (ESTD V) v := hc.2.2.2.2.2.1
  have hcard3 : ∀ v ∈ V, 3 ≤ (setOfEdge v V (ESTD V)).ncard := fun v hv =>
    SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hv (hsurr v hv)
  have hnb : ∀ v ∈ V, ∃ w, (v, w) ∈ dart1OfFan V (ESTD V) := by
    intro v hv
    have hne : setOfEdge v V (ESTD V) ≠ ∅ := by
      intro he
      have := hcard3 v hv
      rw [he, Set.ncard_empty] at this
      omega
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact ⟨w, (properties_of_setOfEdge_fan 0 V (ESTD V) v w hfan).mpr hw⟩
  have hnode_eq : ∀ d ∈ H.darts,
      H.node d = (fun y => (d.1, y)) '' setOfEdge d.1 V (ESTD V) :=
    fun d hd => nodeTl_eq_image hfan (dartsTl_mem hd)
  -- 节点集 = v ↦ (v,·) '' setOfEdge v 在 V 上的像（NODE_SET_AS_IMAGE）
  have himg : H.nodeSet =
      (fun v : V3 => (fun y => (v, y)) '' setOfEdge v V (ESTD V)) '' V := by
    ext S
    constructor
    · intro hS
      obtain ⟨d, hd, rfl⟩ := hS.out
      show H.node d ∈ (fun v : V3 => (fun y => (v, y)) '' setOfEdge v V (ESTD V)) '' V
      rw [hnode_eq d hd]
      exact ⟨d.1, (FAN_in_setOfEdge 0 V (ESTD V) d.1 d.2 hfan (dartsTl_mem hd)).1, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw⟩ := hnb v hv
      exact ⟨(v, w), mem_dartsTl hw, hnode_eq (v, w) (mem_dartsTl hw)⟩
  -- 单射：像集相等 ⟹ 第一分量相等（两像集非空由 hcard3）
  have hinj : Set.InjOn (fun v : V3 => (fun y => (v, y)) '' setOfEdge v V (ESTD V)) V := by
    intro v hv w hw heq
    have hvne : (setOfEdge v V (ESTD V)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (by
        have := hcard3 v hv
        intro he0
        rw [he0, Set.ncard_empty] at this
        omega)
    obtain ⟨a, ha⟩ := hvne
    have hmemv : (v, a) ∈ ((fun y => (v, y)) '' setOfEdge v V (ESTD V) : Set (V3 × V3)) :=
      ⟨a, ha, rfl⟩
    have hmemw : (v, a) ∈ ((fun y => (w, y)) '' setOfEdge w V (ESTD V) : Set (V3 × V3)) := by
      have heq' : ((fun y => (v, y)) '' setOfEdge v V (ESTD V)) =
          ((fun y => (w, y)) '' setOfEdge w V (ESTD V)) := by
        simpa using heq
      rw [← heq']
      exact hmemv
    obtain ⟨b, -, hbe⟩ :=
      (Set.mem_image (fun y => (w, y)) (setOfEdge w V (ESTD V)) (v, a)).mp hmemw
    exact (Prod.mk.injEq w b v a).mp hbe |>.1.symm
  show H.numberOfNodes = 13 ∨ H.numberOfNodes = 14 ∨ H.numberOfNodes = 15
  show H.nodeSet.ncard = 13 ∨ H.nodeSet.ncard = 14 ∨ H.nodeSet.ncard = 15
  rw [himg, Set.InjOn.ncard_image hinj]
  exact hc.2.2.2.2.1

/-- HOL `JGTDEBU11`（`tame/JGTDEBU.hl:241-253`）：`tame_11a`（node ≥ 3）。
HOL 证明 `SURROUNDED_IMP_IN_DART1_OF_FAN` +
`SURROUNDED_IMP_CARD_NODE_GE_3`；此处 dart 集 = dart1OfFan（Lean 折算形）
故第一步直接由 membership 折算，计数核为
`SURROUNDED_IMP_CARD_NODE_GE_3_TL`。 -/
theorem JGTDEBU11 (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V)) :
    Tame11a (hypermapOfFanTl V (ESTD V) hfan) := by
  show ∀ d ∈ (hypermapOfFanTl V (ESTD V) hfan).darts,
    3 ≤ ((hypermapOfFanTl V (ESTD V) hfan).node d).ncard
  intro d hd
  have hd1 : d ∈ dart1OfFan V (ESTD V) := dartsTl_mem hd
  exact SURROUNDED_IMP_CARD_NODE_GE_3_TL hfan hd1
    (hc.2.2.2.2.2.1 d.1 (FAN_in_setOfEdge 0 V (ESTD V) d.1 d.2 hfan hd1).1)

/-! ### 2b. `setSum` Counting Helpers (`SUM_BOUND`, `SUM_BOUND_LT`, `SUM_UNION`) -/

section SetSumAux

variable {α : Type*}

/-- 常数和的基数倍数（ℕ-基数转 ℝ 的显式归纳，规避 smul/cast 规则细节）。 -/
private theorem sum_const_cast {t : Finset α} (c : ℝ) :
    ∑ _y ∈ t, c = (t.card : ℝ) * c := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add,
      add_mul, ih]
    ring

/-- HOL `SUM_BOUND`：有限集上逐点下界的和下界。 -/
theorem setSum_ge_of_le {s : Set α} {f : α → ℝ} {c : ℝ}
    (hs : s.Finite) (hf : ∀ y ∈ s, c ≤ f y) : s.ncard * c ≤ setSum s f := by
  rw [setSum, dif_pos hs, Set.ncard_eq_toFinset_card s hs]
  calc (hs.toFinset.card : ℝ) * c = ∑ _y ∈ hs.toFinset, c := (sum_const_cast c).symm
    _ ≤ ∑ y ∈ hs.toFinset, f y :=
      Finset.sum_le_sum
        (fun y hy => hf y ((Set.Finite.mem_toFinset hs).mp hy))

/-- HOL `SUM_BOUND` 上界版（逐点 ≤ ⟹ 和 ≤ card * c）。 -/
theorem setSum_le_of_le {s : Set α} {f : α → ℝ} {c : ℝ}
    (hs : s.Finite) (hf : ∀ y ∈ s, f y ≤ c) : setSum s f ≤ s.ncard * c := by
  rw [setSum, dif_pos hs, Set.ncard_eq_toFinset_card s hs]
  calc (∑ y ∈ hs.toFinset, f y) ≤ (∑ _y ∈ hs.toFinset, c) :=
      Finset.sum_le_sum (fun y hy => hf y ((Set.Finite.mem_toFinset hs).mp hy))
    _ = (hs.toFinset.card : ℝ) * c := sum_const_cast c

/-- 单点插入的和分解（`SUM_CLAUSES` 折算）。 -/
theorem setSum_insert {s : Set α} {a : α} (ha : a ∉ s) (hs : s.Finite)
    (f : α → ℝ) : setSum (insert a s) f = f a + setSum s f := by
  rw [setSum, setSum, dif_pos (hs.insert a), dif_pos hs,
    Set.Finite.toFinset_insert (hs.insert a)]
  exact Finset.sum_insert (by simpa using ha)

/-- HOL `SUM_UNION`（不交有限集的和可加）。 -/
theorem setSum_union_disjoint [DecidableEq α] {s t : Set α} {f : α → ℝ}
    (hd : Disjoint s t) (hs : s.Finite) (ht : t.Finite) :
    setSum (s ∪ t) f = setSum s f + setSum t f := by
  rw [setSum, setSum, setSum, dif_pos (hs.union ht), dif_pos hs, dif_pos ht,
    Set.Finite.toFinset_union hs ht]
  have hd' : Disjoint hs.toFinset ht.toFinset := by
    rw [Finset.disjoint_left]
    intro a ha hta
    exact (Set.disjoint_left.mp hd) ((Set.Finite.mem_toFinset hs).mp ha)
      ((Set.Finite.mem_toFinset ht).mp hta)
  exact Finset.sum_union hd'

end SetSumAux

/-! ### 5a. Node Azimuth Sum Kit (`SUM_AZIM_DART_NODE_TL`) -/

section CdtetatAux

variable {V : Set V3} {E : Set (Set V3)}

/-- σ-像的满射性（σ 在 soe 上单射 + `card_sigmaFan_image`）。 -/
theorem sigmaFan_surj_soe (hfan : FAN 0 V E) (v : V3) (w : V3)
    (hw : w ∈ setOfEdge v V E) :
    ∃ z ∈ setOfEdge v V E, sigmaFan 0 V E v z = w := by
  have hsoe := remark_finite_fan1 v V E hfan.2.2.1.1
  have hsub : (sigmaFan 0 V E v) '' (setOfEdge v V E) ⊆ setOfEdge v V E := by
    rintro y ⟨z, hz, rfl⟩
    exact sigma_fan_in_setOfEdge hfan hz
  have heq : (sigmaFan 0 V E v) '' (setOfEdge v V E) = setOfEdge v V E := by
    refine Set.Subset.antisymm hsub ?_
    intro y hy
    by_contra hnot
    have hss : (sigmaFan 0 V E v) '' (setOfEdge v V E) ⊂ setOfEdge v V E :=
      lt_of_le_of_ne hsub (fun he => hnot (show y ∈ sigmaFan 0 V E v '' setOfEdge v V E by
        rw [he]; exact hy))
    have hlt := Set.ncard_lt_ncard hss hsoe
    rw [card_sigmaFan_image hfan v] at hlt
    omega
  have hw' : w ∈ (sigmaFan 0 V E v) '' setOfEdge v V E := by rw [heq]; exact hw
  obtain ⟨z, hz, rfl⟩ := hw'
  exact ⟨z, hz, rfl⟩

/-- HOL `INVERSE_SIGMA_FAN` 区域的刻画：`inverse_sigma_fan v w` 是
`σ_v` 的原像（`w ∈ soe` 时原像唯一：soe 外恒等被迫排除，soe 内由
`mono_sigma_fan` 唯一；存在性经 `sigmaFan_surj_soe` + `Function.invFun_eq`）。 -/
theorem inverseSigmaFan_eq (hfan : FAN 0 V E) {v w z : V3}
    (hw : w ∈ setOfEdge v V E) (hinv : inverseSigmaFan 0 V E v w = z) :
    z ∈ setOfEdge v V E ∧ sigmaFan 0 V E v z = w := by
  haveI : Nonempty V3 := ⟨0⟩
  have hu_soe : ∀ z', extensionSigmaFan 0 V E v z' = w → z' ∈ setOfEdge v V E := by
    intro z' hz'
    by_contra hnot
    simp only [extensionSigmaFan, if_pos hnot] at hz'
    exact hnot (hz' ▸ hw)
  obtain ⟨w₀, hw₀, hw₀sig⟩ := sigmaFan_surj_soe hfan v w hw
  have hw₀' : extensionSigmaFan 0 V E v w₀ = w := by
    simp only [extensionSigmaFan, if_neg (not_not.mpr hw₀)]
    exact hw₀sig
  have happly : extensionSigmaFan 0 V E v (Function.invFun (extensionSigmaFan 0 V E v) w)
      = w := Function.invFun_eq ⟨w₀, hw₀'⟩
  rw [inverseSigmaFan] at hinv
  rw [hinv] at happly
  have hzsoe : z ∈ setOfEdge v V E := hu_soe _ happly
  have hsig : sigmaFan 0 V E v z = w := by
    simp only [extensionSigmaFan, if_neg (not_not.mpr hzsoe)] at happly
    exact happly
  exact ⟨hzsoe, hsig⟩

/-- HOL `CARD_FACE_GT_1` + `CARD_SET_OF_EDGE_GT_1_IMP_CARD_FACE_GE_3` 的
合并折算：所有邻边集 ≥ 3 元时 face 轨道 ≥ 3 元。face = {d, f d} 二元反证：
`f²d = d` 迫使 `inverse_sigma_fan d.2 d.1 = d.1`，经 `SIGMA_FAN` 矛盾。 -/
theorem CARD_FACE_GE_3_TL (hfan : FAN 0 V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E)
    (hcard : ∀ v ∈ V, 3 ≤ (setOfEdge v V E).ncard) :
    3 ≤ ((hypermapOfFanTl V E hfan).face d).ncard := by
  set H := hypermapOfFanTl V E hfan with hHdef
  have hdarts : d ∈ H.darts := mem_dartsTl hd
  have hself : d ∈ H.face d := H.mem_face_self d
  have hfd : H.faceMap d ∈ H.face d := apply_mem_orbitMap H.faceMap d
  have hf_d_eq : H.faceMap d = (d.2, inverseSigmaFan 0 V E d.2 d.1) := by
    rw [faceMapTl_apply hd]; rfl
  have hvw : d.1 ≠ d.2 := edge_ne_of_fan hfan hd
  have hne : H.faceMap d ≠ d := by
    intro he
    rw [hf_d_eq, Prod.mk.injEq] at he
    exact hvw he.1.symm
  have hperm := H.faceMap_permutes
  have hfd1 : H.faceMap d ∈ dart1OfFan V E := by
    rw [← dartsTl_coe]
    exact hperm.apply_mem hdarts
  have hfin : (H.face d).Finite := orbitMap_finite hperm d
  have hpair : ({d, H.faceMap d} : Set (V3 × V3)) ⊆ H.face d := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hself
    · rw [Set.mem_singleton_iff] at hz
      exact hz ▸ hfd
  have h2 : 2 ≤ (H.face d).ncard := by
    have hcard2 : ({d, H.faceMap d} : Set (V3 × V3)).ncard = 2 :=
      Set.ncard_pair (Ne.symm hne)
    calc 2 = ({d, H.faceMap d} : Set (V3 × V3)).ncard := hcard2.symm
      _ ≤ (H.face d).ncard := Set.ncard_le_ncard hpair hfin
  by_contra hcon
  push_neg at hcon
  have h2eq : (H.face d).ncard = 2 := by omega
  have hsub_eq : ({d, H.faceMap d} : Set (V3 × V3)) = H.face d := by
    refine Set.eq_of_subset_of_ncard_le hpair ?_ hfin
    rw [h2eq, Set.ncard_pair (Ne.symm hne)]
  have hf2 : H.faceMap (H.faceMap d) ∈ H.face d := by
    have h := pow_apply_mem_orbitMap H.faceMap 2 d
    rwa [show H.faceMap ^ 2 = H.faceMap * H.faceMap from pow_two _,
      Equiv.Perm.mul_apply] at h
  have hne2 : H.faceMap (H.faceMap d) ≠ H.faceMap d := fun h =>
    hne (Equiv.injective H.faceMap h)
  rw [← hsub_eq] at hf2
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hf2
  rcases hf2 with h22 | h22
  · -- f²d = d ⟹ 首分量 inverseSigmaFan d.2 d.1 = d.1
    have hι : inverseSigmaFan 0 V E d.2 d.1 = d.1 := by
      have h : H.faceMap (H.faceMap d) = ((d.1 : V3), (d.2 : V3)) := by
        rw [h22]
      rw [faceMapTl_apply hfd1, hf_d_eq] at h
      simp only [fFanPair, Prod.mk.injEq] at h
      exact h.1
    have he21 : {d.2, d.1} ∈ E := by rw [Set.pair_comm]; exact hd
    have hfan21 := FAN_in_setOfEdge 0 V E d.2 d.1 hfan he21
    obtain ⟨hmem, hsig⟩ := inverseSigmaFan_eq hfan hfan21.2.2.1 hι
    have h3d2 : 3 ≤ (setOfEdge d.2 V E).ncard := hcard d.2 hfan21.1
    have hne1 : setOfEdge d.2 V E ≠ {d.1} := by
      intro he
      rw [he, Set.ncard_singleton] at h3d2
      omega
    exact (SIGMA_FAN hne1 hfan hmem).2.1 hsig
  · exact hne2 h22

end CdtetatAux

/-! ### 2d. `CDTETAT` Support Lemmas (`hypermap_and_fan.hl` & `tame_general.hl`) -/

/-- dart 的方位角 = 第 i 步角增量（`azim_fan` 在 `ncard(soe) > 1` 分支的
展开；`σ_v (σ^[i] u) = σ^[i+1] u` 由 `iterate_succ_apply'` 收口）。 -/
theorem azimDart_iterate_eq (hfan : FAN 0 V E) {v u : V3} (hvu : {v, u} ∈ E)
    (hcard1 : 1 < (setOfEdge v V E).ncard) (i : ℕ)
    (hin : i < (setOfEdge v V E).ncard) :
    azimDart V E (v, (sigmaFan 0 V E v)^[i] u) = azimIfan 0 V E v u i := by
  have hvw : v ≠ (sigmaFan 0 V E v)^[i] u := by
    have he : {v, (sigmaFan 0 V E v)^[i] u} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr
        (iterates_mem_setOfEdge hfan v u
          ((properties_of_setOfEdge_fan 0 V E v u hfan).mp hvu) i)
    exact edge_ne_of_fan hfan he
  show (if (v, _).1 = (v, _).2 then 2 * Real.pi
      else azimFan 0 V E (v, _).1 (v, _).2) = azimIfan 0 V E v u i
  rw [if_neg hvw]
  show (if (setOfEdge v V E).ncard > 1 then
      azim 0 v ((sigmaFan 0 V E v)^[i] u) (sigmaFan 0 V E v ((sigmaFan 0 V E v)^[i] u))
    else 2 * Real.pi) = azim 0 v ((sigmaFan 0 V E v)^[i] u)
      ((sigmaFan 0 V E v)^[i + 1] u)
  rw [if_pos hcard1, Function.iterate_succ_apply']

/-- HOL `SUM_AZIM_DART_FULLY_SURROUNDED` 的 node 形（hypermap_and_fan.hl:2447）：
node 轨道上 azim_dart 的和 = 2π。经 `nodeTl_eq_image` + σ-循环的
`Finset.sum_bij` 重排 + `sum_azims_eq_2pi`。 -/
theorem SUM_AZIM_DART_NODE_TL (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dart1OfFan V E) (hsurr : surroundedNode V E d.1) :
    setSum ((hypermapOfFanTl V E hfan).node d) (fun y => azimDart V E y)
      = 2 * Real.pi := by
  rcases d with ⟨v, u⟩
  have hdE : {v, u} ∈ E := hd
  have hu_soe : u ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v u hfan).mp hdE
  have hvV : v ∈ V := (FAN_in_setOfEdge 0 V E v u hfan hdE).1
  have hcard3 := SURROUNDED_IMP_CARD_SET_OF_EDGE_GE_3_TL hfan hvV hsurr
  have hne_u : setOfEdge v V E ≠ {u} := by
    intro he
    rw [he, Set.ncard_singleton] at hcard3
    omega
  have hnode : (hypermapOfFanTl V E hfan).node (v, u)
      = (fun y => (v, y)) '' setOfEdge v V E := nodeTl_eq_image hfan hd
  have hfin : ((hypermapOfFanTl V E hfan).node (v, u)).Finite :=
    orbitMap_finite (hypermapOfFanTl V E hfan).nodeMap_permutes (v, u)
  have hsoefin : (setOfEdge v V E).Finite := remark_finite_fan1 v V E hfan.2.2.1.1
  have step1 : (∑ i ∈ Finset.range (setOfEdge v V E).ncard,
        azimDart V E (v, (sigmaFan 0 V E v)^[i] u))
      = setSum ((hypermapOfFanTl V E hfan).node (v, u)) (fun y => azimDart V E y) := by
    rw [setSum, dif_pos hfin]
    refine Finset.sum_bij (fun i _ => (v, (sigmaFan 0 V E v)^[i] u)) ?_ ?_ ?_ ?_
    · intro i hi
      have hmem : (v, (sigmaFan 0 V E v)^[i] u) ∈ (hypermapOfFanTl V E hfan).node (v, u) := by
        have h1 : (hypermapOfFanTl V E hfan).nodeMap^[i] (v, u)
            = (v, (sigmaFan 0 V E v)^[i] u) := nodeMapTl_iterate hd i
        rw [← h1]
        exact pow_apply_mem_orbitMap (hypermapOfFanTl V E hfan).nodeMap i (v, u)
      exact (Set.Finite.mem_toFinset hfin).mpr hmem
    · intro i hi j hj heq
      have hin : i < (setOfEdge v V E).ncard := Finset.mem_range.mp hi
      have hjn : j < (setOfEdge v V E).ncard := Finset.mem_range.mp hj
      simp only [Prod.mk.injEq] at heq
      rcases lt_trichotomy i j with hlt | heqi | hgt
      · exact absurd heq.2.symm (cyclic_power_sigmaFan 0 V E hfan hdE j i hjn hlt)
      · exact heqi
      · exact absurd heq.2 (cyclic_power_sigmaFan 0 V E hfan hdE i j hin hgt)
    · intro y hy
      have hyn : y ∈ (hypermapOfFanTl V E hfan).node (v, u) :=
        (Set.Finite.mem_toFinset hfin).mp hy
      simp only [Hypermap.node, orbitMap, Set.mem_setOf_eq] at hyn
      obtain ⟨n, hn⟩ := hyn
      rw [Equiv.Perm.coe_pow] at hn
      rw [nodeMapTl_iterate hd n] at hn
      have hsoe : (sigmaFan 0 V E v)^[n] u ∈ setOfEdge v V E :=
        iterates_mem_setOfEdge hfan v u hu_soe n
      obtain ⟨j, hj, hj_eq⟩ := iterates_mem_sigmaFan hfan hdE hsoe
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      rw [hj_eq]
      exact hn
    · intro i hi
      rfl
  have step2 : (∑ i ∈ Finset.range (setOfEdge v V E).ncard,
        azimDart V E (v, (sigmaFan 0 V E v)^[i] u))
      = (∑ i ∈ Finset.range (setOfEdge v V E).ncard, azimIfan 0 V E v u i) :=
    Finset.sum_congr rfl (fun i hi =>
      azimDart_iterate_eq hfan hdE (by omega) i (Finset.mem_range.mp hi))
  calc setSum ((hypermapOfFanTl V E hfan).node (v, u)) (fun y => azimDart V E y)
      = ∑ i ∈ Finset.range (setOfEdge v V E).ncard,
          azimDart V E (v, (sigmaFan 0 V E v)^[i] u) := step1.symm
    _ = ∑ i ∈ Finset.range (setOfEdge v V E).ncard, azimIfan 0 V E v u i := step2
    _ = 2 * Real.pi := sum_azims_eq_2pi hfan hdE hne_u

-- Legacy `CDTETAT` / `SZIPOAS` / `KCBLRQC` / `BDJYFFB1` / `BDJYFFB2` retired by
-- Wave 3B `B7` (`Kepler.Text.Tame.Tight.{StarAtoms,StarAgg,VertexStarLP}`).


end Kepler.Text.TameLp
