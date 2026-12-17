/-
Kepler 2.0 `B7` Unified Vertex-Star Atoms (`Kepler.Text.Tame.Tight.StarAtoms`).

Replaces the legacy 9-file `Nli/Kc/*` + `KcArithKit` + `T0Atoms` + `Tame9aSupply` stack
with direct, zero-`KcblrqcIneqDef` geometric atoms built from `LpIneqs`, `lp_main_estimate`,
`Kepler.Nli.Kc.AzimBridge`, `LP.GeoCore.Quad`, `LP.GeoCore.SplitFan`, and `LP.GeoCore.HeadSupply`.

Provides:
- `kcH`, `dartOfFan_mem_darts`, `node_mem_darts`, `kcTame9a`, `kcTausumHi`
- `kcAzimTriLo`, `kcAzimTriHi`, `kcAzimNontri`
- `kcQ3PerDart` (`ineq120TauVEF`), `kcQ4PerDart` (`ineq119TauVEF`)
- `kcCase50` (`(5, 0, 0)` node tau sum ≥ `0.04` via `2.1771` bisection on LP #124/#125)

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.Tight.FloorUnif
public import Kepler.Nli.Certs.Kc.AzimBridge
public import Kepler.LP.GeoCore.LpGeoHeadSupply
public import Kepler.LP.GeoCore.LpGeoQuadSupply
public import Kepler.LP.GeoCore.LpGeoD1Assembly
public import Kepler.LP.GeoCore.LpGeoYBridge
public import Kepler.LP.GeoCore.LpGeoOrbitSums

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Tame.Tight

open Classical
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Text.TameLp
open Kepler.Assembly (LpIneqs idsLpIneqs lpIneqProp)
open Kepler.Text.LP.GeoCore.HeadSupply (contravening_tame9a)
open Kepler.Text.LP.GeoCore.Quad (ineq119TauVEF ineq120TauVEF)
open Kepler.Text.LP.GeoCore.SplitFan (dart4_tauVEF_eq_tauq dart4_azim_cross_split)
open Kepler.Text.LP.GeoCore.YBridge (azimDart_eq_dihY_clean dart3_tauFan_eq_taum)
open Kepler.Text.LP.GeoCore.OrbitSums (lp_tau_estd)

noncomputable section

/-- Shorthand for the `hypermapOfFanTl` of a contravening ESTD fan. -/
abbrev kcH (V : Set V3) (hfan : FAN 0 V (ESTD V)) : Hypermap (V3 × V3) :=
  hypermapOfFanTl V (ESTD V) hfan

/-- Every dart of `dartOfFan V (ESTD V)` lies in `(kcH V hfan).darts`. -/
theorem dartOfFan_mem_darts (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {d : V3 × V3} (hd : d ∈ dartOfFan V (ESTD V)) : d ∈ (kcH V hfan).darts := by
  have hfs : FullySurrounded V (ESTD V) := (contravening_lp_fan_of_fan V hfan hc).2.1
  have hd1 : d ∈ dart1OfFan V (ESTD V) := (yk_dart1_eq hfan hfs).symm ▸ hd
  exact mem_dartsTl hd1

/-- Node orbit closure inside `H.darts`. -/
theorem node_mem_darts {α : Type*} [DecidableEq α] (H : Hypermap α) {d y : α}
    (hd : d ∈ H.darts) (hy : y ∈ H.node d) : y ∈ H.darts :=
  H.node_subset_darts hd hy

/-- Unconditional `Tame9a (kcH V hfan)` (direct from `PolarPerimeter` + `FullySurroundedSlice`). -/
theorem kcTame9a (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V) :
    Tame9a (kcH V hfan) :=
  contravening_tame9a V hfan hc

/-- Direct `LpIneqs` lookup helper. -/
theorem lpIneq_get_sa (hlpineq : LpIneqs) (id : String) (hid : id ∈ idsLpIneqs) :
    lpIneqProp id := hlpineq id hid

/-! ## §1 Azimuth Bounds (Direct from `AzimBridge` + `LpIneqs`, Zero `KcblrqcIneqDef`) -/

theorem kcAzimTriLo (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) {y : V3 × V3} (hy : y ∈ dartOfFan V (ESTD V))
    (h3 : ((kcH V hfan).face y).ncard = 3) :
    (0.852 : ℝ) < azimDart V (ESTD V) y := by
  have h573 : Kepler.Assembly.lpIneqStatement_090 := lpIneq_get_sa hlpineq "5735387903" (by decide)
  exact Kepler.Nli.Kc.kcAzimTriLo_of_lp573 h573 V hfan y hc hy h3

theorem kcAzimTriHi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {y : V3 × V3} (hy : y ∈ dartOfFan V (ESTD V))
    (h3 : ((kcH V hfan).face y).ncard = 3) :
    azimDart V (ESTD V) y < (1.893 : ℝ) :=
  Kepler.Nli.Kc.kcAzimTriHi V hfan y hc hy h3

theorem kcAzimNontri (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    {y : V3 × V3} (hy : y ∈ dartOfFan V (ESTD V))
    (hgt3 : 3 < ((kcH V hfan).face y).ncard) :
    (1.15 : ℝ) < azimDart V (ESTD V) y :=
  Kepler.Nli.Kc.kcAzimNontri V hfan y hc hy hgt3

/-! ## §2 Total Node Tau Upper Bound (`≤ 1.541`) -/

theorem kcTausumHi (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hmain : lp_main_estimate) (d : V3 × V3) :
    setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) ≤ 1.541 := by
  have hlpfan : LpFan V (ESTD V) := contravening_lp_fan_of_fan V hfan hc
  have hfinF : (kcH V hfan).faceSet.Finite := (kcH V hfan).faceSet_finite
  have hfinN : (setOfFaceMeetingNode (kcH V hfan) d).Finite :=
    finiteSetOfFaceMeetingNode (kcH V hfan) d
  have hsub : setOfFaceMeetingNode (kcH V hfan) d ⊆ (kcH V hfan).faceSet := by
    rintro f ⟨y, hy, rfl, _⟩
    exact ((kcH V hfan).mem_darts_iff_face_mem y).mp hy
  have hnn : ∀ f ∈ (kcH V hfan).faceSet, 0 ≤ tauVEF_p2 V (ESTD V) f :=
    lp_tau_estd hlpfan hc hmain
  have hle : setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) ≤
      setSum (kcH V hfan).faceSet (fun f => tauVEF_p2 V (ESTD V) f) := by
    rw [setSum, dif_pos hfinN, setSum, dif_pos hfinF]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => hfinF.mem_toFinset.mpr (hsub (hfinN.mem_toFinset.mp hx)))
      (fun x hx _ => hnn x (hfinF.mem_toFinset.mp hx))
  have hsum := sum_tauVEF_upper_bound V (ESTD V) hlpfan.1 hlpfan.2.1 (le_of_lt hc.2.2.1)
  have htgt := four_pi_sub_20_sol0_lt_tgt
  have htgt_val : tgt = (1.541 : ℝ) := rfl
  linarith

/-! ## §3 Quad Per-Dart Atoms (`Q3` = `ineq120`, `Q4` = `ineq119`) via `hlpineq` -/

private theorem dart4Box252_sa {V : Set V3} (hfan : FAN 0 V (ESTD V))
    {y : V3 × V3} (hyd : y ∈ dart1OfFan V (ESTD V)) :
    y5Fan V (ESTD V) y ≤ 2.52 ∧ y6Fan y ≤ 2.52 ∧
      y8Fan V (ESTD V) y ≤ 2.52 ∧ y9Fan V (ESTD V) y ≤ 2.52 := by
  have hh0 : (2 : ℝ) * h0 = 2.52 := by norm_num [h0]
  exact ⟨by linarith [y5_hi_std2 hfan rfl hyd],
    by linarith [y6_hi_std2 rfl hyd],
    by linarith [y8_hi_std hfan rfl hyd],
    by linarith [y9_hi_std hfan rfl hyd]⟩

/-- Per-dart `Q3` (`1.433 ≤ tauVEF + 0.7573 * azimDart`) directly from `ineq120TauVEF`. -/
theorem kcQ3_per_dart (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {y : V3 × V3} (hyd : y ∈ dart1OfFan V (ESTD V))
    (h4 : ((kcH V hfan).face y).ncard = 4) :
    (1.433 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y) +
      0.7573 * azimDart V (ESTD V) y := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  obtain ⟨hb5, hb6, hb8, hb9⟩ := dart4Box252_sa hfan hyd
  have h := ineq120TauVEF (V := V) hlpfan hlpineq hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9
    (dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hyd h4)
  linarith

/-- Per-dart `Q4` (`-0.777 ≤ tauVEF - 0.453 * azimDart`) directly from `ineq119TauVEF`. -/
theorem kcQ4_per_dart (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {y : V3 × V3} (hyd : y ∈ dart1OfFan V (ESTD V))
    (h4 : ((kcH V hfan).face y).ncard = 4) :
    (-0.777 : ℝ) ≤ tauVEF_p2 V (ESTD V) ((kcH V hfan).face y) -
      0.453 * azimDart V (ESTD V) y := by
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  obtain ⟨hb5, hb6, hb8, hb9⟩ := dart4Box252_sa hfan hyd
  have hfd : fFanPairExt 0 V (ESTD V) y ∈ dart1OfFan V (ESTD V) := yk_fd_in hlpfan.1 hyd
  have hface_eq : (kcH V hfan).face (fFanPairExt 0 V (ESTD V) y) = (kcH V hfan).face y := by
    have hmem1 : fFanPairExt 0 V (ESTD V) y ∈ orbitMap (kcH V hfan).faceMap y := by
      refine ⟨1, ?_⟩
      rw [pow_one, faceMapTl_apply hyd]
      simp only [fFanPairExt, if_pos hyd]
    exact orbitMap_eq_of_mem (kcH V hfan).faceMap_permutes hmem1
  have h4f : ((kcH V hfan).face (fFanPairExt 0 V (ESTD V) y)).ncard = 4 := by
    rw [hface_eq]; exact h4
  have htauq_f := dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hfd h4f
  rw [hface_eq] at htauq_f
  have h := ineq119TauVEF (V := V) hlpfan hlpineq hmain
    (v := y.1) (w := y.2) hyd h4 hb5 hb6 hb8 hb9
    (dart4_tauVEF_eq_tauq hlpfan.1 hlpfan.2.1 hlpfan.2.2.2.1 hyd h4)
    htauq_f
    (dart4_azim_cross_split hlpfan.1 hlpfan.2.1 hyd h4)
  linarith

/-! ## §4 The `(5, 0, 0)` Bisection Atom (`0.04 ≤ ∑_{face meeting d} tauVEF`) -/

private theorem ybox6_sa {V : Set V3} (hlpfan : LpFan V (ESTD V)) {y : V3 × V3}
    (hy1 : y ∈ dart1OfFan V (ESTD V)) :
    ((2 : ℝ) ≤ y1Fan y ∧ y1Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y2Fan y ∧ y2Fan y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y3Fan V (ESTD V) y ∧ y3Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y4Fan V (ESTD V) y ∧ y4Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y5Fan V (ESTD V) y ∧ y5Fan V (ESTD V) y ≤ 2.52) ∧
    ((2 : ℝ) ≤ y6Fan y ∧ y6Fan y ≤ 2.52) := by
  have hfan := hlpfan.1; have hsub := hlpfan.2.2.2.1; have hpack := hlpfan.2.2.2.2
  have hh0 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  exact ⟨⟨by linarith [y1_lo hfan hsub hy1], by linarith [y1_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y2_lo hfan hsub hy1], by linarith [y2_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y3_lo hfan hsub hy1], by linarith [y3_hi hfan hsub hy1, hh0]⟩,
    ⟨by linarith [y4_lo hfan hpack hy1], by linarith [y4_hi_std2 hfan rfl hy1, hh0]⟩,
    ⟨by linarith [y5_lo hfan hpack hy1], by linarith [y5_hi_std2 hfan rfl hy1, hh0]⟩,
    ⟨by linarith [y6_lo hfan hpack hy1], by linarith [y6_hi_std2 rfl hy1, hh0]⟩⟩

/-- Direct `(5, 0, 0)` node tau lower bound (`0.04 ≤ setSum (setOfFaceMeetingNode H d) tauVEF`)
via `2.1771` bisection on LP #125 (`4652969746 1`) and LP #124 (`4652969746 2`). -/
theorem kcCase50_sum (V : Set V3) (hfan : FAN 0 V (ESTD V)) (hc : Contravening V)
    (hlpineq : LpIneqs) (hmain : lp_main_estimate)
    {d : V3 × V3} (hd : d ∈ (kcH V hfan).darts)
    (h5 : ((kcH V hfan).node d).ncard = 5)
    (hall3 : ∀ y ∈ (kcH V hfan).node d, ((kcH V hfan).face y).ncard = 3) :
    (0.04 : ℝ) ≤ setSum (setOfFaceMeetingNode (kcH V hfan) d) (fun f => tauVEF_p2 V (ESTD V) f) := by
  set H := kcH V hfan
  have hlpfan := contravening_lp_fan_of_fan V hfan hc
  have hfs := hlpfan.2.1
  have hsub := hlpfan.2.2.2.1
  have hsimple : H.Simple := JGTDEBU4 V hc hfan
  have hfinN : (H.node d).Finite := orbitMap_finite H.nodeMap_permutes d
  have hfinF : (setOfFaceMeetingNode H d).Finite := finiteSetOfFaceMeetingNode H d
  have hsum_eq : setSum (setOfFaceMeetingNode H d) (fun f => tauVEF_p2 V (ESTD V) f) =
      ∑ y ∈ hfinN.toFinset, tauVEF_p2 V (ESTD V) (H.face y) := by
    rw [setSum, dif_pos hfinF]
    symm
    refine Finset.sum_bij (fun y _ => H.face y) ?_ ?_ ?_ ?_
    · intro y hy
      have hyn := hfinN.mem_toFinset.mp hy
      exact hfinF.mem_toFinset.mpr ⟨y, node_mem_darts H hd hyn, rfl, hyn⟩
    · intro a ha b hb hab
      have han := hfinN.mem_toFinset.mp ha
      have hbn := hfinN.mem_toFinset.mp hb
      exact faceInjOn_of_node hsimple d hd han hbn hab
    · intro f hf
      obtain ⟨y, _, rfl, hyn⟩ := hfinF.mem_toFinset.mp hf
      exact ⟨y, hfinN.mem_toFinset.mpr hyn, rfl⟩
    · intro _ _; rfl
  have htau_eq : ∀ y ∈ H.node d, tauVEF_p2 V (ESTD V) (H.face y) =
      taum (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
        (y5Fan V (ESTD V) y) (y6Fan y) := by
    intro y hyn
    have hyk : y ∈ dartsK 3 H := ⟨node_mem_darts H hd hyn, hall3 y hyn⟩
    have hnn := ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y hyk
    have h1 := dart3_tauFan_eq_taum hfan hfs hsub hyk hnn
    have h2 : tauVEF_p2 V (ESTD V) (H.face y) =
        Kepler.Text.LP.GeoCore.Point.lptauFan V (ESTD V) (H.face y) := by
      unfold Kepler.Text.LP.GeoCore.Point.lptauFan; rw [abs_of_nonneg hnn]
    rw [h2]; exact h1
  have haz_eq : ∀ y ∈ H.node d, azimDart V (ESTD V) y =
      dihY (y1Fan y) (y2Fan y) (y3Fan V (ESTD V) y) (y4Fan V (ESTD V) y)
        (y5Fan V (ESTD V) y) (y6Fan y) := by
    intro y hyn
    have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem (node_mem_darts H hd hyn)
    have hyk : y ∈ dartsK 3 H := ⟨node_mem_darts H hd hyn, hall3 y hyn⟩
    rw [azimDart_eq_dihY_clean hfan hfs hyd1, y4p_eq_y4 hfan hyk]
  rw [hsum_eq]
  by_cases hex : ∃ y ∈ H.node d, (2.1771 : ℝ) < y4Fan V (ESTD V) y
  · obtain ⟨y0, hy0n, hy0gt⟩ := hex
    have hy0d1 : y0 ∈ dart1OfFan V (ESTD V) := dartsTl_mem (node_mem_darts H hd hy0n)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6_sa hlpfan hy0d1
    have h125 : Kepler.Assembly.lpIneqStatement_125 := lpIneq_get_sa hlpineq "4652969746 1" (by decide)
    have hlp := h125 _ _ _ _ _ _ b1 b2 b3 ⟨le_of_lt hy0gt, b4.2⟩ b5 b6
    rw [← htau_eq y0 hy0n] at hlp
    have hnn : ∀ y ∈ hfinN.toFinset, 0 ≤ tauVEF_p2 V (ESTD V) (H.face y) := fun y hy => by
      have hyn := hfinN.mem_toFinset.mp hy
      exact ineq_tau3_tauVEF_std V hlpfan hmain.2.1 y ⟨node_mem_darts H hd hyn, hall3 y hyn⟩
    have hge : tauVEF_p2 V (ESTD V) (H.face y0) ≤
        ∑ y ∈ hfinN.toFinset, tauVEF_p2 V (ESTD V) (H.face y) :=
      Finset.single_le_sum hnn (hfinN.mem_toFinset.mpr hy0n)
    linarith
  · push Not at hex
    have h124 : Kepler.Assembly.lpIneqStatement_124 := lpIneq_get_sa hlpineq "4652969746 2" (by decide)
    have hpt : ∀ y ∈ hfinN.toFinset,
        (0.04 : ℝ) / 5 + 0.312 * (azimDart V (ESTD V) y - 2 * Real.pi / 5) ≤
          tauVEF_p2 V (ESTD V) (H.face y) := by
      intro y hy
      have hyn := hfinN.mem_toFinset.mp hy
      have hyd1 : y ∈ dart1OfFan V (ESTD V) := dartsTl_mem (node_mem_darts H hd hyn)
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ybox6_sa hlpfan hyd1
      have hlp := h124 _ _ _ _ _ _ b1 b2 b3 ⟨b4.1, hex y hyn⟩ b5 b6
      rw [htau_eq y hyn, haz_eq y hyn]; linarith
    have hsum_le := Finset.sum_le_sum hpt
    have hsum_az : ∑ y ∈ hfinN.toFinset, azimDart V (ESTD V) y = 2 * Real.pi := by
      have h1 := SUM_AZIM_DART_NODE_TL hfan (dartsTl_mem hd) (fun y hy _ => hfs y hy)
      rwa [setSum, dif_pos hfinN] at h1
    have hcard : hfinN.toFinset.card = 5 := by
      rw [← Set.ncard_eq_toFinset_card _ hfinN]; exact h5
    have hlhs : ∑ y ∈ hfinN.toFinset,
        ((0.04 : ℝ) / 5 + 0.312 * (azimDart V (ESTD V) y - 2 * Real.pi / 5)) = 0.04 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hsum_az, Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast; ring
    linarith

end

end Kepler.Text.Tame.Tight
