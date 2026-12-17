/-
  Kepler.Text.LP.GeoCore.LpIsoBridge — the U1 iso-extraction bridge (CK1b),
  lane `lp-u1-geoport-w1` (2026-12-08).

  Goal: feed the copied `lp_cond` layer (`Kepler.Text.LP.GeoCore.LpCond`)
  from the Assembly-side iso predicate.  HOL `contravening_lp_cond`
  (`lp_ineqs_proofs.vhl:348`) consumes
  `hyp_iso f (hypermap_of_fan (V,ESTD V), hypermap_of_list L)`; the Lean
  acceptance statement (`Kepler.Assembly.FanHypermapIsoList`,
  `TextCapstone.lean:850`) instead carries
  `∃ H, IsHypermapOfList L H ∧ HypermapIso (hypermapOfFan …) H`.  This
  module re-extracts the `contraveningLpCond` premises
  (`hisoDart`/`hisoComm` over `hypermapOfFanTl`/`hypermapOfList`) from that
  shape, through two bridges:

  * `hypermapOfFan` ↔ `hypermapOfFanTl` — definitional (`TameLp.Part01:38-44`
    packs the same four fields with explicit instance labels), so the
    `HypermapIso` domain side transports by `rfl`-level conversions;
  * `H` ↔ `hypermapOfList L hL` — via `IsHypermapOfList` (dart set =
    `listOfDarts L`, maps = `eList`/`nList`/`fList` on darts) and the
    construction lemmas `darts_hypermapOfList` / `edgeMap_hypermapOfList` /
    `nodeMap_hypermapOfList` / `faceMap_hypermapOfList`
    (`TameLp.Part01:5191-5211`).

  Main theorems:
  * `isoCommOfFanIso` — the premise pair (`hisoDart`/`hisoComm`) itself;
  * `contraveningLpCondOfFanIso` — `Contravening + FanHypermapIsoList +
    GoodList + GoodListNodesTl ⟹ the eleven-fold `lp_cond` witness
    (∃ h' g h) — the P-construction entry of the geo core.

  Trust: no `axiom` / `sorry` / `admit` / `native_decide`; axiom probes at
  the bottom.
-/
module

public import Kepler.LP.GeoCore.LpCond
public import Kepler.LP.LPCoverBridge

@[expose] public section

set_option maxHeartbeats 1000000

namespace Kepler.Text.LP.GeoCore.Iso

open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (listOfDarts GoodList HypermapIso IsHypermapOfList)
open Kepler.Graphs

/-! ## §1 Membership helpers for the constructed list hypermap -/

/-- Dart membership in the constructed list hypermap (the dart Finset is
definitionally `(listOfDarts L).toFinset`). -/
theorem mem_darts_hmList {L : fgraph ℕ} {hL : GoodList L} {d : ℕ × ℕ}
    (hd : d ∈ listOfDarts L) : d ∈ (hypermapOfList L hL).darts :=
  List.mem_toFinset.mpr hd

/-- `IsHypermapOfList` dart membership → `listOfDarts` membership. -/
theorem mem_listOfDarts_of_isH {L : fgraph ℕ} {H : Hypermap (ℕ × ℕ)}
    (hIs : Kepler.Assembly.IsHypermapOfList L H) {d : ℕ × ℕ}
    (hd : d ∈ H.darts) : d ∈ listOfDarts L := by
  have h1 : d ∈ (↑H.darts : Set (ℕ × ℕ)) := Finset.mem_coe.mpr hd
  rw [hIs.darts_eq] at h1
  exact h1

/-! ## §2 The extraction: `FanHypermapIsoList → contraveningLpCond` premises -/

/-- **CK1b 主件**：Assembly 形同构谓词给出 `contraveningLpCond` 的两前提
（`hisoDart`/`hisoComm`，`hypermapOfFanTl`/`hypermapOfList` 世界）。
domain 侧 `hypermapOfFanTl V (ESTD V) hfan` 与 `hypermapOfFan 0 V (ESTD V) hfan`
同体（`TameLp.Part01:38-44`，仅实例标签）；codomain 侧 dart 集经
`IsHypermapOfList.darts_eq`/`darts_hypermapOfList` 搬运，三映射经
`edgeMap/nodeMap/faceMap_hypermapOfList` 与 `IsHypermapOfList` 的三件搬运。 -/
theorem isoCommOfFanIso {V : Set V3} {hfan : FAN 0 V (Kepler.Assembly.ESTD V)}
    {L : fgraph ℕ} {hL : GoodList L}
    (hiso : Kepler.Assembly.FanHypermapIsoList V hfan L) :
    ∃ f : V3 × V3 → ℕ × ℕ,
      Set.BijOn f ↑(hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).darts
        ↑(hypermapOfList L hL).darts ∧
      ∀ d ∈ (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).darts,
        (hypermapOfList L hL).edgeMap (f d) =
          f ((hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).edgeMap d) ∧
        (hypermapOfList L hL).nodeMap (f d) =
          f ((hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).nodeMap d) ∧
        (hypermapOfList L hL).faceMap (f d) =
          f ((hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).faceMap d) := by
  obtain ⟨H, hIs, f, hbij, hcomm⟩ := hiso
  -- codomain dart-set 搬运表：↑H.darts = {listOfDarts} = ↑(hypermapOfList).darts
  have hdartL : (↑H.darts : Set (ℕ × ℕ)) =
      (↑(hypermapOfList L hL).darts : Set (ℕ × ℕ)) := by
    rw [hIs.darts_eq, darts_hypermapOfList]
  refine ⟨f, ?_, ?_⟩
  · -- BijOn 的三支
    refine ⟨?_, ?_, ?_⟩
    · -- mapsTo：像点从 ↑H.darts 搬到 ↑(hypermapOfList).darts
      intro d hd
      have h1 : f d ∈ (↑H.darts : Set (ℕ × ℕ)) := hbij.mapsTo hd
      rw [hdartL] at h1
      exact h1
    · -- injOn：直接沿用（domain 未动）
      intro a ha b hb hEq
      exact hbij.injOn ha hb hEq
    · -- surjOn：原像从 ↑H.darts 搬回
      intro e he
      have he1 : e ∈ (↑H.darts : Set (ℕ × ℕ)) := hdartL.symm ▸ he
      exact hbij.surjOn he1
  · -- 交换律：把 H.edgeMap/nodeMap/faceMap 换成 hypermapOfList 的三映射
    intro d hd
    have hfd : f d ∈ H.darts := by
      have h1 : f d ∈ (↑H.darts : Set (ℕ × ℕ)) := hbij.mapsTo hd
      exact Finset.mem_coe.mpr h1
    have hfdL : f d ∈ listOfDarts L := mem_listOfDarts_of_isH hIs hfd
    refine ⟨?_, ?_, ?_⟩
    · rw [edgeMap_hypermapOfList L hL (mem_darts_hmList hfdL), ← hIs.edgeMap_eq (f d) hfd]
      exact (hcomm d hd).1
    · rw [nodeMap_hypermapOfList L hL (mem_darts_hmList hfdL), ← hIs.nodeMap_eq (f d) hfd]
      exact (hcomm d hd).2.1
    · rw [faceMap_hypermapOfList L hL (mem_darts_hmList hfdL), ← hIs.faceMap_eq (f d) hfd]
      exact (hcomm d hd).2.2

/-! ## §3 The geo-core entry point (`lp_cond` witness from the iso) -/

/-- **`contravening_lp_cond`（lp_ineqs_proofs.vhl:348）的 Lean 装配完成形**：
`Contravening V` + `FanHypermapIsoList V hfan L` + archive 的两层 goodness
（`GoodList` 由 `Kepler.Assembly.goodListArchiveAll` 全量真证；
`GoodListNodesTl` 的 archive 级供给 = 本道 CK1d 数据校验件，此处作前提）
⟹ 十一合取 `lp_cond` 见证（`h'`/`g`/`h`）。P 构造（CK1c）的入口。 -/
theorem contraveningLpCondOfFanIso {V : Set V3} (hc : Kepler.Assembly.Contravening V)
    {hfan : FAN 0 V (Kepler.Assembly.ESTD V)} {L : fgraph ℕ} {hL : GoodList L}
    (hnodes : Kepler.Text.TameLp.GoodListNodesTl L hL)
    (hiso : Kepler.Assembly.FanHypermapIsoList V hfan L) :
    ∃ h' : V3 → ℕ, ∃ g : ℕ × ℕ → V3 × V3, ∃ h : ℕ → V3,
      LpFan V (Kepler.Assembly.ESTD V) ∧ GoodList L ∧
      Kepler.Text.TameLp.GoodListNodesTl L hL ∧
      Set.BijOn g ↑(hypermapOfList L hL).darts
        ↑(hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).darts ∧
      (∀ d ∈ (hypermapOfList L hL).darts,
          (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).edgeMap (g d) =
            g ((hypermapOfList L hL).edgeMap d) ∧
          (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).nodeMap (g d) =
            g ((hypermapOfList L hL).nodeMap d) ∧
          (hypermapOfFanTl V (Kepler.Assembly.ESTD V) hfan).faceMap (g d) =
            g ((hypermapOfList L hL).faceMap d)) ∧
      Set.BijOn h (Kepler.Text.TameLp.elementsOfList L) V ∧
      (∀ d : ℕ × ℕ, g d = (h d.1, h d.2)) ∧
      (∀ x, x ∈ Kepler.Text.TameLp.elementsOfList L ↔ h x ∈ V) ∧
      (∀ x ∈ Kepler.Text.TameLp.elementsOfList L, h' (h x) = x) ∧
      (∀ v ∈ V, h (h' v) = v) ∧
      (∀ x, x ∉ Kepler.Text.TameLp.elementsOfList L → h x = 0) := by
  have hpre := isoCommOfFanIso (V := V) (hfan := hfan) (L := L) (hL := hL) hiso
  obtain ⟨f, hbij, hcomm⟩ := hpre
  exact Kepler.Text.LP.GeoCore.Cond.contraveningLpCond (hnodes := hnodes)
    hc hbij hcomm

/-! ## §4 Axiom probes -/


end Kepler.Text.LP.GeoCore.Iso
