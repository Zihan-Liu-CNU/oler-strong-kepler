/-
  Pure-Additive General `maxFace ≤ 6` Bridge (`Kepler.Text.Tame.Static.TameFgraphBridgeAll`).
  Extends `TameFgraphBridge` to arbitrary `maxFace ≤ 6` (`Tri` / `Quad` / `Pent` / `Hex`)
  using `tameTightS7_fgraph_of_hypermap_s7`, with ZERO edits to `TameFgraphBridge.lean` and
  ZERO banned imports (`PlaneGraphs`, `TameSpine`, `Reduction`, `Jcajydu`, `TameList10..65`,
  `Hypermap.Part02`, `FaceDivision`, `InvariantsA/B/C`, `GoodGraphV4`).
  True Standard Three: ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticPeel.TameFgraphBridge

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text.Tame.Static

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

/-- Full `S7`-admissible tame planar hypermap predicate (for ALL 4 families `Tri`/`Quad`/`Pent`/`Hex`).
For `maxFace ≤ 4` (`Tri`/`Quad`), `StaticTamePlanarHypermap H` automatically implies this via
`admissibleS7Hypermap_of_tamePlanar_le4`; for `Contravening V`, `mqmsmab` + `admissibleS7_hypermap`
directly supplies both components. -/
def StaticTamePlanarS7Hypermap {α : Type*} [DecidableEq α] (H : Hypermap α) : Prop :=
  StaticTamePlanarHypermap H ∧ ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH

private theorem iso_orbit_image_all {α β : Type*} [DecidableEq α] [DecidableEq β]
    {p : Equiv.Perm α} {q : Equiv.Perm β} {S : Finset α} {f : α → β}
    (hp : ∀ a, a ∉ S → p a = a) (hcomm : ∀ x ∈ S, q (f x) = f (p x)) {x : α} (hx : x ∈ S) :
    orbitMap q (f x) = f '' orbitMap p x := by
  have hpow : ∀ n, (q ^ n) (f x) = f ((p ^ n) x) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      have hmem : (p ^ n) x ∈ S := by
        clear ih
        induction n with
        | zero => simpa using hx
        | succ k ihk =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          by_contra hnot
          have hfix : p (p ((p ^ k) x)) = p ((p ^ k) x) := hp _ hnot
          exact hnot ((p.injective hfix).symm ▸ ihk)
      exact hcomm _ hmem
  ext y
  simp only [orbitMap, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨(p ^ n) x, ⟨n, rfl⟩, (hpow n).symm⟩
  · rintro ⟨a, ⟨n, rfl⟩, rfl⟩; exact ⟨n, hpow n⟩

private theorem listPairs_set_ncard_all {L : fgraph ℕ} (hL : GoodList L) {f : List ℕ} (hf : f ∈ L) :
    ({d : ℕ × ℕ | d ∈ listPairs f}).ncard = f.length := by
  have hcoe : ({d : ℕ × ℕ | d ∈ listPairs f} : Set (ℕ × ℕ)) = ↑(listPairs f).toFinset := by
    ext x; simp
  have hnd : (listPairs f).Nodup :=
    (List.nodup_flatten.mp hL.1).1 (listPairs f) (List.mem_map.mpr ⟨f, hf, rfl⟩)
  rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, listPairs_length]

/-- Transport existence of a face of exact length `k` from `H` to `L` along `H.Iso (HL L hL)`. -/
theorem exists_face_length_of_iso {α : Type*} [DecidableEq α]
    {H : Hypermap α} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hiso : H.Iso (HL L hL)) {k : ℕ}
    (hex : ∃ x ∈ H.darts, (H.face x).ncard = k) :
    ∃ F ∈ L, F.length = k := by
  obtain ⟨x, hx, hxk⟩ := hex
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hfxD : f x ∈ (HL L hL).darts := hbij.1 hx
  obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp ((mem_darts_HL_iff hL).mp hfxD)
  have hfi : (HL L hL).face (f x) = f '' H.face x :=
    iso_orbit_image_all H.faceMap_permutes (fun a ha => (hcomm a ha).2.2) hx
  have hfc : (H.face x).ncard = F.length := by
    rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi,
      face_HL_eq_listPairs hL hFL (hUniq F hFL) hdF, listPairs_set_ncard_all hL hFL]
  exact ⟨F, hFL, hfc.symm.trans hxk⟩

/-- **General `S7` Extraction (`tamePlanarS7_to_staticFgraph`)**:
From ANY `StaticTamePlanarHypermap H` + `∃ wH, AdmissibleS7Hypermap H wH` with
`∀ x ∈ H.darts, (H.face x).ncard ≤ maxFace` (for ANY `maxFace`, in particular `5` or `6`),
extracts `L : fgraph ℕ` with `GoodList L`, `AllUniq L`, `GoodListNodesStatic L hL`,
`H.Iso (HL L hL)`, `StaticIsRestricted (HL L hL)`, `tameTightS7_fgraph L`, and
`∀ F ∈ L, F.length ≤ maxFace`! -/
theorem tamePlanarS7_to_staticFgraph {α : Type*} [DecidableEq α]
    {H : Hypermap α} (htp : StaticTamePlanarHypermap H)
    (hS7 : ∃ wH : Set α → ℕ, AdmissibleS7Hypermap H wH)
    {maxFace : ℕ} (hmaxF_H : ∀ x ∈ H.darts, (H.face x).ncard ≤ maxFace) :
    ∃ (L : fgraph ℕ) (hL : GoodList L),
      AllUniq L ∧ GoodListNodesStatic L hL ∧
      H.Iso (HL L hL) ∧
      StaticIsRestricted (HL L hL) ∧
      tameTightS7_fgraph L ∧
      (∀ F ∈ L, F.length ≤ maxFace) := by
  obtain ⟨wH, hadm⟩ := hS7
  have hres := staticTamePlanar_isRestricted htp
  obtain ⟨L, hL, hUniq, hGN, hiso, hresL⟩ := isRestricted_to_staticFgraph H hres
  have htameL := tameTightS7_fgraph_of_hypermap_s7 htp hadm hUniq hGN hiso
  refine ⟨L, hL, hUniq, hGN, hiso, hresL, htameL, fun face hface => ?_⟩
  obtain ⟨f, hbij, hcomm⟩ := hiso
  have hlp_ne : listPairs face ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by rw [listPairs_length]; exact List.length_pos_iff_ne_nil.mpr (hL.2.1 face hface))
  obtain ⟨d, hdlp⟩ := List.exists_mem_of_ne_nil _ hlp_ne
  obtain ⟨x, hx, hfx⟩ := hbij.2.2 ((mem_darts_HL_iff hL).mpr (rxMemListDarts.mpr ⟨face, hface, hdlp⟩))
  have hfc : (H.face x).ncard = face.length := by
    have hfi : (HL L hL).face (f x) = f '' H.face x :=
      iso_orbit_image_all H.faceMap_permutes (fun a ha => (hcomm a ha).2.2) hx
    rw [← (hbij.2.1.mono (H.face_subset_darts hx)).ncard_image, ← hfi, hfx,
      face_HL_eq_listPairs hL hface (hUniq face hface) hdlp, listPairs_set_ncard_all hL hface]
  rw [← hfc]; exact hmaxF_H x hx

end Kepler.Text.Tame.Static
