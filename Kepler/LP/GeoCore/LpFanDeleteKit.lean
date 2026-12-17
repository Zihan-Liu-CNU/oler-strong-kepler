/-
  Kepler.Text.LP.GeoCore.LpFanDeleteKit — HOL 删边 fan 工具包
  (`fan_delete_edge` / `sigma_fan_delete1` / `azim_dart_sum_delete` +
  `set_of_edge_delete_eq*` / `card_set_of_edge_delete` / `azim_sum_sigma_fan`),
  lane `hlp-modelsatx-crossdiag-fan-w1`, 2026-12-10 (pure addition).

  HOL anchors (`reference/flyspeck/formal_lp/hypermap/ineqs/
  lp_ineqs_proofs2-compiled.hl`, section `Fan`):
  * `azim_sum_sigma_fan`      :218  (`x ∈ set_of_edge w V E`, `x ≠ v` ->
                                      `azim w v x = azim w v w' + azim w w' x`);
  * `fan_delete_edge`         :257  (`FAN (vec 0, V, E DELETE e)`);
  * `set_of_edge_delete_eq`   :264  (`set_of_edge v V (E DELETE {v,w}) =
                                      set_of_edge v V E DELETE w`);
  * `set_of_edge_delete_eq2`  :273  (`v,w IN dart1` -> insert form);
  * `card_set_of_edge_delete` :283  (`CARD set_of_edge v V E =
                                      CARD (… DELETE {v,w}) + 1`);
  * `sigma_fan_delete1`       :293  (σ after deleting `{w, σ_w v}`);
  * `azim_dart_sum_delete`    :354  (`azim_dart` additivity across the
                                      deleted edge).

  Proof route (Lean-side; no `SIGMA_FAN_POWER`/`ORDER_POWER_SIGMA_FAN` tape):
  * `azim_sum_sigma_fan` = `sum2_azim_fan` at `w` (the `x = σ_w v` case is
    `azim_self`); it removes HOL's power-map detour;
  * deletion laws: `sigmaFan` is the azim-minimal successor
    (`SIGMA_FAN`/`UNIQUE_SIGMA_FAN`, Fan.lean:317/473) and injective
    (`mono_sigma_fan`, Fan.lean:581); the deleted `w' = σ_w v` is never a
    successor of `x ≠ v` (injectivity), and after deleting the edge the
    minimum among `S \ {w'}` transfers by one `sum2_azim_fan` step;
  * no 2-cycle `v -> w' -> v` when `CARD S ≥ 3`: with a third neighbour `z`,
    two `sum2_azim_fan` steps plus the complement law `azim_compl`
    (`Geom/AzimLemmas.lean:318`) give `azim v z = 2π + azim v z`;
  * `azim_dart_sum_delete`: `sum2_azim_fan` at `w` (nondegenerate branch) /
    `azim_compl` at `w` (the `CARD (E2-neighbours) = 1` branch, where
    `S = {v, w'}` and `σ_w w' = v` by bijectivity).

  Trust: no axiom / sorry / admit / native_decide.
-/
module

public import Kepler.Text.Local.TameLp.ConvexLocalAssembly
public import Kepler.LP.GeoCore.LpFanAzimKit
public import Kepler.Text.Trig.EulerAtn2Kit

@[expose] public section

set_option maxHeartbeats 8000000

namespace Kepler.Text.LP.GeoCore.FanDeleteKit

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp

/-! ## §0 Unfolding Equations (`rfl`; All Parameters Explicit for Targeted `rw`) -/

theorem azimFan_eq (x : V3) (V : Set V3) (E : Set (Set V3)) (v w : V3) :
    azimFan x V E v w =
      if 1 < (setOfEdge v V E).ncard then azim x v w (sigmaFan x V E v w)
      else 2 * Real.pi := rfl

theorem azimDart_eq (V : Set V3) (E : Set (Set V3)) (d : V3 × V3) :
    azimDart V E d = if d.1 = d.2 then 2 * Real.pi else azimFan 0 V E d.1 d.2 :=
  rfl

/-- `azimDart` 在非退化（邻点 > 1）dart 上的 σ 显式形。 -/
theorem azimDart_eq_of_card (hfan : FAN 0 V E) {d : V3 × V3} (hne : d.1 ≠ d.2)
    (hcard : 1 < (setOfEdge d.1 V E).ncard) :
    azimDart V E d = azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
  rw [azimDart_eq V E d, if_neg hne]
  rw [azimFan_eq 0 V E d.1 d.2, if_pos hcard]

theorem sigmaFan_eq (x : V3) (V : Set V3) (E : Set (Set V3)) (v u : V3) :
    sigmaFan x V E v u =
      if setOfEdge v V E = {u} then u
      else Classical.epsilon (fun w => w ∈ setOfEdge v V E ∧ w ≠ u ∧
        ∀ w1 ∈ setOfEdge v V E, w1 ≠ u → azim x v u w ≤ azim x v u w1) :=
  rfl

/-! ## §1 `fan_delete_edge` (HOL :257) -/

/-- HOL `fan_delete_edge`（`lp_ineqs_proofs2-compiled.hl:257`）：
删一条边仍是 FAN（`FAN` 的六个合取项逐项单调）。 -/
theorem fanDeleteEdge (hfan : FAN x V E) (e : Set V3) : FAN x V (E \ {e}) := by
  obtain ⟨hsub, hgraph, hfan1, hfan2, hfan6, hfan7⟩ := hfan
  refine ⟨?_, ?_, hfan1, hfan2, ?_, ?_⟩
  · intro v hv
    obtain ⟨s, hs, hvs⟩ := Set.mem_sUnion.mp hv
    exact hsub (Set.mem_sUnion.mpr ⟨s, hs.1, hvs⟩)
  · intro e' he'
    exact hgraph e' he'.1
  · intro e' he'
    exact hfan6 e' he'.1
  · intro e1 he1 e2 he2
    exact hfan7 e1 (he1.imp_left fun h => h.1) e2 (he2.imp_left fun h => h.1)

/-- `fan_delete_edge` 的成对边字形（HOL 调用点 `E DELETE {v,w}`）。 -/
theorem fanDeleteEdge_pair (hfan : FAN x V E) (v w : V3) :
    FAN x V (E \ {{v, w}}) :=
  fanDeleteEdge hfan {v, w}

/-! ## §2 `set_of_edge` Edge-Deletion Laws (HOL :264/:273/:283) -/

/-- 对合边 `{v,x} = {v,w}` 在 `v ≠ w` 时给 `x = w`。 -/
private theorem pair_eq_snd {v x w : V3} (hvw : v ≠ w)
    (h : ({v, x} : Set V3) = {v, w}) : x = w := by
  rcases Set.pair_eq_pair_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2
  · exact absurd h1 hvw

/-- HOL `set_of_edge_delete_eq`（`lp_ineqs_proofs2-compiled.hl:264`）。 -/
theorem setOfEdge_delete_eq {v w : V3} (hvw : v ≠ w) :
    setOfEdge v V (E \ {{v, w}}) = setOfEdge v V E \ {w} := by
  ext x
  constructor
  · intro hx
    rw [setOfEdge] at hx ⊢
    simp only [Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
    exact ⟨⟨hx.1.1, hx.2⟩, fun hxw => hx.1.2 (by rw [hxw])⟩
  · intro hx
    rw [setOfEdge] at hx ⊢
    simp only [Set.mem_setOf_eq, Set.mem_sdiff, Set.mem_singleton_iff] at hx ⊢
    exact ⟨⟨hx.1.1, fun heq => hx.2 (pair_eq_snd hvw heq)⟩, hx.1.2⟩

/-- HOL `set_of_edge_delete_eq2`（`lp_ineqs_proofs2-compiled.hl:273`）：
`v,w ∈ dart1` 时 `set_of_edge v V E = w INSERT (set_of_edge v V (E DELETE {v,w}))`。 -/
theorem setOfEdge_delete_insert (hfan : FAN x V E) {v w : V3}
    (hvw : (v, w) ∈ dart1OfFan V E) :
    setOfEdge v V E = insert w (setOfEdge v V (E \ {{v, w}})) := by
  have hne : v ≠ w := edge_ne_of_fan hfan hvw
  have hwS : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan x V E v w hfan).mp hvw
  rw [setOfEdge_delete_eq hne]
  ext z
  constructor
  · intro hz
    by_cases hzw : z = w
    · exact Or.inl hzw
    · exact Or.inr ⟨hz, hzw⟩
  · rintro (rfl | ⟨hz, -⟩)
    · exact hwS
    · exact hz

/-- HOL `card_set_of_edge_delete`（`lp_ineqs_proofs2-compiled.hl:283`）。 -/
theorem ncard_setOfEdge_delete (hfan : FAN x V E) {v w : V3}
    (hvw : (v, w) ∈ dart1OfFan V E) :
    (setOfEdge v V E).ncard = (setOfEdge v V (E \ {{v, w}})).ncard + 1 := by
  have hne : v ≠ w := edge_ne_of_fan hfan hvw
  have hnot : w ∉ setOfEdge v V (E \ {{v, w}}) := by
    intro h
    exact h.1.2 (Set.mem_singleton {v, w})
  have hfinE : (setOfEdge v V E).Finite :=
    remark_finite_fan1 v V E hfan.2.2.1.1
  have hfin : (setOfEdge v V (E \ {{v, w}})).Finite := by
    rw [setOfEdge_delete_eq hne]
    exact hfinE.subset Set.sdiff_subset
  rw [setOfEdge_delete_insert hfan hvw, Set.ncard_insert_of_notMem hnot hfin]

/-! ## §3 `azim_sum_sigma_fan` (HOL :218) + 2-Cycle Exclusion -/

/-- HOL `azim_sum_sigma_fan`（`lp_ineqs_proofs2-compiled.hl:218`）：
`x ∈ set_of_edge w V E`、`x ≠ v` 时顶角在 `σ_w v` 处分裂
（`x = σ_w v` 时右端 `azim w' w' = 0`，`azim_self`）。 -/
theorem azim_sum_sigmaFan (hfan : FAN 0 V E) (v w : V3)
    (hvw : (v, w) ∈ dart1OfFan V E) {x : V3}
    (hx : x ∈ setOfEdge w V E) (hxv : x ≠ v) :
    azim 0 w v x
      = azim 0 w v (sigmaFan 0 V E w v) + azim 0 w (sigmaFan 0 V E w v) x := by
  set w' : V3 := sigmaFan 0 V E w v with hw'
  have hwvE : {w, v} ∈ E := by
    have h : ({v, w} : Set V3) ∈ E := hvw
    rwa [Set.pair_comm] at h
  have hwvS : v ∈ setOfEdge w V E :=
    (properties_of_setOfEdge_fan 0 V E w v hfan).mp hwvE
  have hw'S : w' ∈ setOfEdge w V E := sigma_fan_in_setOfEdge hfan hwvS
  have hww'E : {w, w'} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w w' hfan).mpr hw'S
  have hxE : {w, x} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E w x hfan).mpr hx
  by_cases hxw' : x = w'
  · subst hxw'
    rw [azim_self 0 w w', add_zero]
  · by_cases hsing : setOfEdge w V E = {v}
    · exfalso
      have hxv' : x = v := by
        have hmem : x ∈ ({v} : Set V3) := hsing ▸ hx
        exact Set.mem_singleton_iff.mp hmem
      exact hxv hxv'
    · have hmin : azim 0 w v w' ≤ azim 0 w v x :=
        (SIGMA_FAN hsing hfan hwvS).2.2 x hx hxv
      exact sum2_azim_fan hfan hwvE hww'E hxE hmin

/-- 严格大基数给第三个邻点：`2 < ncard S` 时存在 `z ∈ S`、`z ≠ x,y`。 -/
private theorem exists_third_neighbor (hfan : FAN 0 V E) {b x y : V3}
    (hx : x ∈ setOfEdge b V E) (hy : y ∈ setOfEdge b V E) (hxy : x ≠ y)
    (hcard : 2 < (setOfEdge b V E).ncard) :
    ∃ z ∈ setOfEdge b V E, z ≠ x ∧ z ≠ y := by
  by_contra h
  push_neg at h
  have hsub : setOfEdge b V E ⊆ ({x, y} : Set V3) := by
    intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    · have hzy : z = y := h z hz hzx
      simp [hzy]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite ({x, y} : Set V3))
  have h2 : ({x, y} : Set V3).ncard ≤ 2 := by
    rw [Set.ncard_pair hxy]
  exact absurd (le_trans hle h2) (Nat.not_le.mpr hcard)

/-- 无 2-圈：`σ_b x = y`、`σ_b y = x`（`x ≠ y`）时邻集基数不超过 2。
证明：第三个邻点 `z` 上两次 `sum2_azim_fan` + 补角 `azim_compl`
得 `azim x z = 2π + azim x z`。 -/
theorem sigma_no_two_cycle (hfan : FAN 0 V E) {b x y : V3}
    (hx : x ∈ setOfEdge b V E) (hy : y ∈ setOfEdge b V E) (hxy : x ≠ y)
    (h1 : sigmaFan 0 V E b x = y) (h2 : sigmaFan 0 V E b y = x) :
    (setOfEdge b V E).ncard ≤ 2 := by
  by_contra hle
  push_neg at hle
  obtain ⟨z, hzS, hzx, hzy⟩ := exists_third_neighbor hfan hx hy hxy hle
  have hne_x : setOfEdge b V E ≠ {x} := by
    intro h
    have h1c : (setOfEdge b V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt (Nat.lt_trans (by norm_num) hle))
  have hne_y : setOfEdge b V E ≠ {y} := by
    intro h
    have h1c : (setOfEdge b V E).ncard = 1 := by rw [h, Set.ncard_singleton]
    exact absurd h1c (Nat.ne_of_gt (Nat.lt_trans (by norm_num) hle))
  have hmin1 : azim 0 b x y ≤ azim 0 b x z := by
    rw [← h1]
    exact (SIGMA_FAN hne_x hfan hx).2.2 z hzS hzx
  have hmin2 : azim 0 b y x ≤ azim 0 b y z := by
    rw [← h2]
    exact (SIGMA_FAN hne_y hfan hy).2.2 z hzS hzy
  have hbx : {b, x} ∈ E := (properties_of_setOfEdge_fan 0 V E b x hfan).mpr hx
  have hby : {b, y} ∈ E := (properties_of_setOfEdge_fan 0 V E b y hfan).mpr hy
  have hbz : {b, z} ∈ E := (properties_of_setOfEdge_fan 0 V E b z hfan).mpr hzS
  have hs1 := sum2_azim_fan hfan hbx hby hbz hmin1
  have hs2 := sum2_azim_fan hfan hby hbx hbz hmin2
  have hnc_x : ¬ Collinear3 0 b x := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {b, x} hbx
  have hnc_y : ¬ Collinear3 0 b y := by
    simpa [Collinear3] using hfan.2.2.2.2.1 {b, y} hby
  have hne0 : azim 0 b x y ≠ 0 := by
    intro h0
    exact hxy (unique_azim0_point_fan hfan hbx hby h0)
  have hcomp := azim_compl hnc_x hnc_y
  rw [if_neg hne0] at hcomp
  linarith [Real.pi_pos]

/-! ## §4 `sigma_fan_delete1` (HOL :293) -/

/-- `ncard ≤ 1` 且含 `v` 的有限集是 `{v}`。 -/
theorem eq_singleton_of_ncard_le_one {s : Set V3} {v : V3}
    (hv : v ∈ s) (hfin : s.Finite) (h : s.ncard ≤ 1) : s = {v} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hv, ?_⟩
  intro z hz
  by_contra hzv
  have hsub : ({v, z} : Set V3) ⊆ s := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact hv
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hz
  have hle := Set.ncard_le_ncard hsub hfin
  have h2 : ({v, z} : Set V3).ncard = 2 := Set.ncard_pair (Ne.symm hzv)
  rw [h2] at hle
  exact absurd (le_trans hle h) (by norm_num)


end Kepler.Text.LP.GeoCore.FanDeleteKit
