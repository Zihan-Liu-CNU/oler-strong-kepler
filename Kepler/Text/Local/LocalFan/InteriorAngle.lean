module

public import Kepler.Text.Local.LocalFan.WedgeAzimOrder

@[expose] public section

/-!
# Local Fan Dart Bijections and Interior Angles (`local_lemmas.hl` Part 3, `OZQVSFF`)

Port of the dart-set decomposition, vertex-orbit bijection, and half-plane
interior-angle theorems from Flyspeck `local/local_lemmas.hl`:
* `WEDGE_GE_AZIM_LE`, `LOFA_DARTS_FF_UNION_SWITCH_FF`, `SELF_CYCLIC_IMP_BIJ`.
* `LOFA_IMP_EE_TWO_ELMS`, `LOFA_IMP_BIJ_VV`, `MOST_EXPAND_IN_WEDGE_GE`.
* `OZQVSFF` and `IN_CONV0`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- HOL `WEDGE_GE_AZIM_LE` (local_lemmas.hl:1741). -/
theorem WEDGE_GE_AZIM_LE (x v0 v1 w1 w2 : V3) :
    x ∈ wedgeGe_p2 v0 v1 w1 w2 ↔ azim v0 v1 w1 x ≤ azim v0 v1 w1 w2 := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨azim_nonneg v0 v1 w1 x, h⟩

/-- HOL `IN_WEDGE_IMP_AZIM_LE` (local_lemmas.hl:1747). -/
theorem IN_WEDGE_IMP_AZIM_LE {v0 v1 w1 w2 x y : V3} (hy : y ∈ wedgeGe_p2 v0 v1 w1 w2)
    (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
    (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
    (hy2 : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3)) :
    azim v0 v1 x y ≤ azim v0 v1 w1 w2 := by
  have hv10 : (v1:V3) ≠ v0 := fun h => hw1 (collinear3_of_eq h)
  have e1 := sum4_azim_fan hv10 hw1 hx hy2 hxy
  have hn : 0 ≤ azim v0 v1 w1 x := azim_nonneg v0 v1 w1 x
  calc azim v0 v1 x y ≤ azim v0 v1 w1 y := by linarith
    _ ≤ azim v0 v1 w1 w2 := hy.2

/-- HOL `LOFA_IMAGE_RHO_NODE_IDE` (local_lemmas.hl:1762) — filled (LA5
downstream wave 2026-10-08): rho preserves `V` (orbit) and the cycle
predecessor `rho^[p-1] x` maps onto `x` (`la5_orbit_cycle` minimal period). -/
theorem LOFA_IMAGE_RHO_NODE_IDE (h : localFan_p2 V E FF) :
    Set.image (rhoNode1_p2 FF) V = V := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h1 : rhoNode1_p2 FF y ∈ orbitF_p2 (rhoNode1_p2 FF) y := ⟨1, rfl⟩
    rwa [LOCAL_FAN_ORBIT_MAP_V h hy] at h1
  · intro hx
    obtain ⟨p, hp0, hpx, -, -, -⟩ :=
      la5_orbit_cycle (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) hx
    have hmem : (rhoNode1_p2 FF)^[p - 1] x ∈ orbitF_p2 (rhoNode1_p2 FF) x := ⟨p - 1, rfl⟩
    rw [LOCAL_FAN_ORBIT_MAP_V h hx] at hmem
    refine ⟨(rhoNode1_p2 FF)^[p - 1] x, hmem, ?_⟩
    have h2 : (rhoNode1_p2 FF)^[p - 1 + 1] x
        = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[p - 1] x) :=
      Function.iterate_succ_apply' _ _ _
    rw [← h2, show p - 1 + 1 = p by omega]
    exact hpx

/-- HOL `EXISTS_INVERSE_OF_V` (local_lemmas.hl:1769) — filled (LA5
downstream wave 2026-10-08): same cycle-predecessor witness. -/
theorem EXISTS_INVERSE_OF_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∃ vv : V3, vv ∈ V ∧ rhoNode1_p2 FF vv = v := by
  obtain ⟨p, hp0, hpx, -, -, -⟩ :=
    la5_orbit_cycle (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) hv
  have hmem : (rhoNode1_p2 FF)^[p - 1] v ∈ orbitF_p2 (rhoNode1_p2 FF) v := ⟨p - 1, rfl⟩
  rw [LOCAL_FAN_ORBIT_MAP_V h hv] at hmem
  refine ⟨(rhoNode1_p2 FF)^[p - 1] v, hmem, ?_⟩
  have h2 : (rhoNode1_p2 FF)^[p - 1 + 1] v
      = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[p - 1] v) :=
    Function.iterate_succ_apply' _ _ _
  rw [← h2, show p - 1 + 1 = p by omega]
  exact hpx

/-- HOL `LOFA_IN_V_SO_DO_RHO_NODE_V` (local_lemmas.hl:1776) — filled (LA5
downstream wave 2026-10-08): one-step orbit membership. -/
theorem LOFA_IN_V_SO_DO_RHO_NODE_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF v ∈ V := by
  have h1 : rhoNode1_p2 FF v ∈ orbitF_p2 (rhoNode1_p2 FF) v := ⟨1, rfl⟩
  rwa [LOCAL_FAN_ORBIT_MAP_V h hv] at h1

/-- HOL `HYP_MAPS_INVERSABLE` (local_lemmas.hl:1784): the hypermap maps are
invertible; in the Lean encoding the maps are `Equiv.Perm`s, so this is
mechanical. -/
theorem HYP_MAPS_INVERABLE {α : Type*} [DecidableEq α] (H : Hypermap α) :
    H.faceMap.symm.trans H.faceMap = Equiv.refl α ∧
      H.nodeMap.symm.trans H.nodeMap = Equiv.refl α ∧
      H.edgeMap.symm.trans H.edgeMap = Equiv.refl α ∧
      H.faceMap.trans H.faceMap.symm = Equiv.refl α ∧
      H.nodeMap.trans H.nodeMap.symm = Equiv.refl α ∧
      H.edgeMap.trans H.edgeMap.symm = Equiv.refl α := by
  refine ⟨Equiv.symm_trans_self _, Equiv.symm_trans_self _, Equiv.symm_trans_self _,
    ?_, ?_, ?_⟩
  · ext z
    simp
  · ext z
    simp
  · ext z
    simp

/-- HOL `LOFA_DARTS_FF_UNION_SWITCH_FF` (local_lemmas.hl:1795) — filled
(EE-chain wave 2026-10-08): `dih2k` gives `dart = face x ∪ nodeMap '' face x`
at the face generator, and the `Equiv.Perm` identities do the rest:
`nodeMap * faceMap = edgeMap⁻¹` (Hypermap) reads `nodeMap` on `FF` as
`swap ∘ faceMap.symm` (`faceMap.symm u` stays in the face orbit by the new
generic `Hypermap.face_symm_mem`), and `edgeMap`/`edgeMap.symm` read the
swap on darts (`eeOfHyp_p2` on `dartsOfHyp_p2`, HOL `ELMS_OF_HYPERMAP_HYP`).
Hence `nodeMap '' FF = {p | swap p ∈ FF}` and the union is the dart set. -/
theorem LOFA_DARTS_FF_UNION_SWITCH_FF (h : localFan_p2 V E FF) :
    dartsOfHyp_p2 E V = FF ∪ {p : V3 × V3 | (p.2, p.1) ∈ FF} := by
  have hkeep := h
  obtain ⟨HS, hd, hE, hN, hF, hfan, ⟨x, hx, hFx⟩, hdih⟩ := h
  obtain ⟨-, hunion, -, -, -⟩ := hdih
  -- `edgeMap` reads the swap on darts (HOL `ELMS_OF_HYPERMAP_HYP` core)
  have hswap : ∀ d ∈ (↑HS.darts : Set (V3 × V3)),
      (HS.edgeMap : V3 × V3 → V3 × V3) d = (d.2, d.1) := by
    intro d hdD
    have hd2 : d ∈ dartsOfHyp_p2 E V := by rw [← hd]; exact hdD
    rw [hE]
    simp only [eeOfHyp_p2, if_pos hd2]
  -- so does `edgeMap.symm`
  have hswapSymm : ∀ d ∈ (↑HS.darts : Set (V3 × V3)),
      (HS.edgeMap.symm : V3 × V3 → V3 × V3) d = (d.2, d.1) := by
    intro d hdD
    have he : (HS.edgeMap.symm : V3 × V3 → V3 × V3) d ∈ (↑HS.darts : Set (V3 × V3)) :=
      Finset.mem_coe.mpr (HS.edgeMap_symm_apply_mem (Finset.mem_coe.mp hdD))
    have h1 : (HS.edgeMap : V3 × V3 → V3 × V3) ((HS.edgeMap.symm : V3 × V3 → V3 × V3) d)
        = (((HS.edgeMap.symm : V3 × V3 → V3 × V3) d).2,
           ((HS.edgeMap.symm : V3 × V3 → V3 × V3) d).1) := hswap _ he
    rw [Equiv.apply_symm_apply] at h1
    have hf : d.1 = ((HS.edgeMap.symm : V3 × V3 → V3 × V3) d).2 := congrArg Prod.fst h1
    have hg : d.2 = ((HS.edgeMap.symm : V3 × V3 → V3 × V3) d).1 := congrArg Prod.snd h1
    exact Prod.ext hg.symm hf.symm
  -- `nodeMap` reads `swap ∘ faceMap.symm` on the face
  have hnode : ∀ u ∈ FF, (HS.nodeMap : V3 × V3 → V3 × V3) u
      = (((HS.faceMap.symm : V3 × V3 → V3 × V3) u).2,
         ((HS.faceMap.symm : V3 × V3 → V3 × V3) u).1) := by
    intro u huF
    have huFx : u ∈ HS.face x := by rw [← hFx]; exact huF
    have hsymmD : (HS.faceMap.symm : V3 × V3 → V3 × V3) u ∈ dartsOfHyp_p2 E V := by
      refine la5_FF_subset_darts hkeep ?_
      rw [hFx]
      exact HS.face_symm_mem huFx
    have hNF : (HS.nodeMap : V3 × V3 → V3 × V3) u
        = (HS.edgeMap.symm : V3 × V3 → V3 × V3) ((HS.faceMap.symm : V3 × V3 → V3 × V3) u) := by
      have h0 := congrArg (fun (p : Equiv.Perm (V3 × V3)) =>
        (p : V3 × V3 → V3 × V3) ((HS.faceMap.symm : V3 × V3 → V3 × V3) u))
        HS.nodeMap_mul_faceMap
      rw [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at h0
      exact h0
    rw [hNF, hswapSymm _ (by rw [hd]; exact hsymmD)]
  ext d
  constructor
  · intro dmem
    rw [← hd] at dmem
    rw [hunion x hx, ← hFx] at dmem
    rcases Set.mem_or_mem_of_mem_union dmem with h1 | ⟨u, huF, hdu⟩
    · exact Set.mem_union_left _ h1
    · refine Set.mem_union_right _ ?_
      show (d.2, d.1) ∈ FF
      have hnu := hnode u huF
      have hde : (d.2, d.1) = (HS.faceMap.symm : V3 × V3 → V3 × V3) u := by
        rw [← hdu, hnu]
      rw [hde, hFx]
      exact HS.face_symm_mem (by rw [← hFx]; exact huF)
  · intro dmem
    rcases Set.mem_or_mem_of_mem_union dmem with h1 | h2
    · exact la5_FF_subset_darts hkeep h1
    · have hsd : (d.2, d.1) ∈ (↑HS.darts : Set (V3 × V3)) := by
        rw [hd]
        exact la5_FF_subset_darts hkeep h2
      have hed : (HS.edgeMap : V3 × V3 → V3 × V3) (d.2, d.1) = d := by
        rw [hswap (d.2, d.1) hsd]
      rw [← hed, ← hd]
      exact Finset.mem_coe.mpr (HS.edgeMap_apply_mem (Finset.mem_coe.mp hsd))

/-- Lane support (LA5 r2): every point of a self-cyclic set is periodic. -/
private theorem la5_orbit_period {α : Type*} (f : α → α) {S : Set α}
    (h : ∀ x ∈ S, S = orbitF_p2 f x) {x : α} (hx : x ∈ S) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x := by
  have hfx : f x ∈ S := by
    rw [h x hx]
    exact ⟨1, rfl⟩
  have h2 := h (f x) hfx
  have hxmem : x ∈ orbitF_p2 f (f x) := by rw [← h2]; exact hx
  obtain ⟨n, hn⟩ := hxmem
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  rw [Function.iterate_succ_apply f n x]
  exact hn

/-- Lane support (LA5 r2): the least period of a periodic point. -/
private theorem la5_min_period {α : Type*} (f : α → α) {x : α} {p : ℕ}
    (hp : 0 < p) (hpx : f^[p] x = x) :
    ∃ q : ℕ, 0 < q ∧ q ≤ p ∧ f^[q] x = x ∧ ∀ i : ℕ, 0 < i → i < q → f^[i] x ≠ x := by
  have hex : ∃ n, 0 < n ∧ f^[n] x = x := ⟨p, hp, hpx⟩
  have hspec : 0 < Nat.find hex ∧ f^[Nat.find hex] x = x := Nat.find_spec hex
  refine ⟨Nat.find hex, hspec.1, Nat.find_le ⟨hp, hpx⟩, hspec.2, ?_⟩
  intro i hi0 hilt hcon
  exact Nat.find_min hex hilt ⟨hi0, hcon⟩

/-- Lane support (LA5 r2): `q`-periodic points have `q`-multiple periods. -/
private theorem la5_iterate_mul {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (k : ℕ) : f^[k * q] x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]

/-- Lane support (LA5 r2): index reduction modulo a period. -/
private theorem la5_iterate_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hsplit : n / q * q + n % q = n := Nat.div_add_mod' n q
  have hqx' : f^[q] (f^[n % q] x) = f^[n % q] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqx]
  calc f^[n] x = f^[n / q * q + n % q] x := by rw [hsplit]
    _ = f^[n / q * q] (f^[n % q] x) := Function.iterate_add_apply f (n / q * q) (n % q) x
    _ = f^[n % q] x := la5_iterate_mul f hqx' (n / q)


/-- Lane support (LA5 r2): a self-cyclic set is finite (placed before
`LOOP_MAP_IMP_DIFF_FIRST_ELMS`, which sits earlier in the file). -/
private theorem la5_self_cyclic_finite {α : Type*} (f : α → α) (V : Set α)
    (h : ∀ x ∈ V, V = orbitF_p2 f x) : V.Finite := by
  by_cases hV : V = ∅
  · rw [hV]
    exact Set.finite_empty
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hV
    obtain ⟨p, hp0, hper⟩ := la5_orbit_period f h hx₀
    have hsub : V ⊆ ({f^[i] x₀ | i < p} : Set α) := by
      rw [h x₀ hx₀]
      intro y hy
      obtain ⟨m, hm⟩ := hy
      have hr : m % p < p := Nat.mod_lt _ hp0
      refine ⟨m % p, hr, ?_⟩
      exact (la5_iterate_mod f hper m).symm.trans hm
    exact (FINTE_OF_N_FIRST_ELMS2 f x₀ p).subset hsub

/-- HOL `SELF_CYCLIC_IMP_FINITE` (local_lemmas.hl:1843): the orbit condition
forces finiteness (in HOL via the cyclic-orbit machinery; the plain-function
rendering keeps the statement, see the HL proof's `ITER_CYCLIC_ORBIT`). -/
theorem SELF_CYCLIC_IMP_FINITE {α : Type*} (f : α → α) (V : Set α)
    (h : ∀ x ∈ V, V = orbitF_p2 f x) : V.Finite :=
  la5_self_cyclic_finite f V h


/-- HOL `SELF_CYCLIC_IMP_BIJ` (local_lemmas.hl:1879). -/
theorem SELF_CYCLIC_IMP_BIJ {α : Type*} (f : α → α) (S : Set α)
    (h : ∀ x ∈ S, S = orbitF_p2 f x) : Set.BijOn f S S := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [h y hy]
    exact ⟨1, rfl⟩
  · -- InjOn: least-period argument; only iterate_add/succ identities, no
    -- stripping of `f` (f need not be injective off `S`)
    intro a ha b hb hab
    obtain ⟨q0, hq0, hqb⟩ := la5_orbit_period f h hb
    obtain ⟨q, hqpos, -, hqb', hmin⟩ := la5_min_period f hq0 hqb
    have hxmem : a ∈ orbitF_p2 f b := by rw [← h b hb]; exact ha
    obtain ⟨m, hm⟩ := hxmem
    have hage : a = f^[m % q] b := by rw [← hm, la5_iterate_mod f hqb' m]
    by_cases hr0 : m % q = 0
    · rw [hage, hr0, Function.iterate_zero_apply]
    · have hr1 : 0 < m % q := Nat.pos_of_ne_zero hr0
      have hrq : m % q < q := Nat.mod_lt _ hqpos
      have hstep : f (f^[m % q] b) = f b := by rw [← hage, hab]
      have hc : f^[m % q] (f b) = f b := by
        rw [← Function.iterate_succ_apply f (m % q) b,
          Function.iterate_succ_apply' f (m % q) b]
        exact hstep
      have hbq : b = f^[q - 1] (f b) := calc
        b = f^[q] b := hqb'.symm
        _ = f^[(q - 1) + 1] b := by rw [show (q - 1) + 1 = q from by omega]
        _ = f^[q - 1] (f b) := Function.iterate_add_apply f (q - 1) 1 b
      have hra : f^[m % q] b = b := by
        rw [hbq, ← Function.iterate_add_apply, Nat.add_comm,
          Function.iterate_add_apply, hc]
      rw [hage, hra]
  · intro z hz
    obtain ⟨q, hq0, hqz⟩ := la5_orbit_period f h hz
    refine ⟨f^[q - 1] z, ?_, ?_⟩
    · rw [h z hz]
      exact ⟨q - 1, rfl⟩
    · rw [← Function.iterate_succ_apply' f (q - 1) z,
        show (q - 1).succ = q from by omega, hqz]

/-- Lane support (LA5 r2): under the least period the first `p` iterates are
pairwise distinct (backward-orbit commutation, no stripping of `f`). -/
private theorem la5_min_period_inj {α : Type*} (f : α → α) {x : α} {p : ℕ}
    (hpx : f^[p] x = x) (hmin : ∀ i : ℕ, 0 < i → i < p → f^[i] x ≠ x) :
    Set.InjOn (fun n => f^[n] x) (Set.Iio p) := by
  have key : ∀ i j : ℕ, i < j → j < p → f^[i] x = f^[j] x → False := by
    intro i j hij hjp hcon
    have hd1 : 0 < j - i := by omega
    have hdp : j - i < p := by omega
    have hcd : f^[j - i] (f^[i] x) = f^[i] x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hij),
        ← hcon]
    have hxback : x = f^[p - i] (f^[i] x) := by
      have e1 : f^[p - i] (f^[i] x) = f^[(p - i) + i] x :=
        (Function.iterate_add_apply f (p - i) i x).symm
      rw [e1, show (p - i) + i = p from by omega, hpx]
    have hdx : f^[j - i] x = x := by
      rw [hxback, ← Function.iterate_add_apply, Nat.add_comm,
        Function.iterate_add_apply, hcd, ← hxback]
    exact absurd hdx (hmin (j - i) hd1 hdp)
  intro i hi j hj hcon
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hcon (key i j h hj)
  · exact h
  · exact absurd hcon.symm (key j i h hi)

/-- HOL `LOFA_IN_E_IMP_IN_FF` (local_lemmas.hl:1887) — filled (EE-chain wave
2026-10-08): `{a, b} ∈ E` puts the dart `(a, b)` into `ordPairs_p2 E`, hence
into `dartsOfHyp_p2 E V`, and `LOFA_DARTS_FF_UNION_SWITCH_FF` splits the dart
set into `FF` and its swap. -/
theorem LOFA_IN_E_IMP_IN_FF (h : localFan_p2 V E FF) {a b : V3}
    (he : ({a, b} : Set V3) ∈ E) : (a, b) ∈ FF ∨ (b, a) ∈ FF := by
  have h1 : (a, b) ∈ dartsOfHyp_p2 E V := by
    refine Set.mem_union_left _ ?_
    exact he
  rw [LOFA_DARTS_FF_UNION_SWITCH_FF h] at h1
  rcases Set.mem_or_mem_of_mem_union h1 with hF | hS
  · exact Or.inl hF
  · exact Or.inr hS

/-- HOL `LOFA_IMP_EE_TWO_ELMS` (local_lemmas.hl:1899) — filled (EE-chain wave
2026-10-08). (⊆) `{v, w} ∈ E` splits via `LOFA_IN_E_IMP_IN_FF`: the `v`-dart
reads `w = ρ v` (LOCAL_FAN_RHO_NODE_PROS.2), the `w`-dart gives `v = ρ w`
with `w ∈ V`, so `w = vv` by rho-injectivity on `V` — `SELF_CYCLIC_IMP_BIJ`
on the orbit identity `LOCAL_FAN_ORBIT_MAP_V` (the HOL route). (⊇) both
`(v, ρ v)` and `(vv, ρ vv) = (vv, v)` lie in `FF`, so `LOCAL_FAN_IN_FF_
IN_ORD_PAIRS` + `Set.pair_comm` give the two memberships. -/
theorem LOFA_IMP_EE_TWO_ELMS (h : localFan_p2 V E FF) {vv v : V3} (hvv : vv ∈ V)
    (hr : rhoNode1_p2 FF vv = v) : EE_p2 v E = {rhoNode1_p2 FF v, vv} := by
  have hvV : v ∈ V := by rw [← hr]; exact LOFA_IN_V_SO_DO_RHO_NODE_V h hvv
  have hpro := LOCAL_FAN_RHO_NODE_PROS h
  have hinj : Set.InjOn (rhoNode1_p2 FF) V :=
    (SELF_CYCLIC_IMP_BIJ (rhoNode1_p2 FF) V
      (fun x hx => (LOCAL_FAN_ORBIT_MAP_V h hx).symm)).2.1
  ext w
  simp only [EE_p2, Set.mem_setOf_eq, Set.mem_insert_iff]
  constructor
  · intro hw
    rcases LOFA_IN_E_IMP_IN_FF h hw with hF | hF
    · left
      have hd : (v, w) = ((v, w).1, rhoNode1_p2 FF (v, w).1) := hpro.2 (v, w) hF
      exact congrArg Prod.snd hd
    · right
      have hwV : w ∈ V := (LOCAL_FAN_IMP_IN_V h hF hF).1
      have hrw : v = rhoNode1_p2 FF w := by
        have hd : (w, v) = ((w, v).1, rhoNode1_p2 FF (w, v).1) := hpro.2 (w, v) hF
        exact congrArg Prod.snd hd
      exact hinj hwV hvv (by rw [hr, hrw])
  · intro hw
    rcases hw with hc | hc2
    · rw [hc]
      exact LOCAL_FAN_IN_FF_IN_ORD_PAIRS h (hpro.1 v hvV)
    · rw [hc2]
      have h2 : ({vv, rhoNode1_p2 FF vv} : Set V3) ∈ E :=
        LOCAL_FAN_IN_FF_IN_ORD_PAIRS h (hpro.1 vv hvv)
      rwa [hr, Set.pair_comm] at h2

/-- HOL `LOFA_CARD_EE_V_2` (local_lemmas.hl:1959). -/
theorem LOFA_CARD_EE_V_2 (h : localFan_p2 V E FF) {vv v : V3} (hvv : vv ∈ V)
    (hr : rhoNode1_p2 FF vv = v) : (EE_p2 v E).ncard = 2 := by
  have hne : rhoNode1_p2 FF v ≠ vv := by
    rw [← hr]
    exact LOCAL_FAN_IMP_NOT_SEMI_IDE h hvv
  rw [LOFA_IMP_EE_TWO_ELMS h hvv hr]
  have h2 : ({rhoNode1_p2 FF v, vv} : Set V3)
      = insert (rhoNode1_p2 FF v) ({vv} : Set V3) := rfl
  rw [h2, Set.ncard_insert_of_notMem (by simp [hne])]
  simp

/-- HOL `LOFA_CARD_EE_V_1` (local_lemmas.hl:1967) — filled (EE-chain wave
2026-10-08): the HOL route `EXISTS_INVERSE_OF_V` + `LOFA_CARD_EE_V_2`
(the rho-predecessor `vv` exists in `V` by the cycle argument). -/
theorem LOFA_CARD_EE_V_1 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (EE_p2 v E).ncard = 2 := by
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h hv
  exact LOFA_CARD_EE_V_2 h hvv hrv

/-- HOL `RHO_NODE_INVERSE_POINT` (local_lemmas.hl:1976). -/
theorem RHO_NODE_INVERSE_POINT {w v : V3} (hw : (w, v) ∈ FF)
    (hun : ∀ ww : V3, (ww, v) ∈ FF → ww = w) : ivsRhoNode1_p2 FF v = w :=
  epsilonFixed hw hun

/-- HOL `AZIM_CYCLE_TWO_POINT_SET` (local_lemmas.hl:1982). -/
theorem AZIM_CYCLE_TWO_POINT_SET (a b v w : V3) :
    azimCycle_p2 ({a, b} : Set V3) v w a = b := by
  by_cases hab : a = b
  · subst hab
    rw [azimCycle_p2]
    exact if_pos (by simp)
  · have hcond : ¬(({a, b} : Set V3) ⊆ ({a} : Set V3)) := by
      intro hsub
      exact hab (hsub (Set.mem_insert_of_mem a rfl : b ∈ ({a, b} : Set V3))).symm
    rw [azimCycle_p2, if_neg hcond]
    refine epsilonFixed ?_ ?_
    · refine ⟨fun h => hab h.symm, by simp, ?_⟩
      intro q hq hqa
      rcases Set.mem_insert_iff.mp hq with h | h
      · exact absurd h hqa
      · rw [h]
        exact Or.inr ⟨rfl, le_rfl⟩
    · intro u hu
      rcases Set.mem_insert_iff.mp hu.2.1 with h | h
      · exact absurd h hu.1
      · exact h

/-- HOL `LOFA_IMP_BIJ_VV` (local_lemmas.hl:2016) — filled (orbit wave
2026-10-08) from `LOCAL_FAN_ORBIT_MAP_V`: MapsTo is orbit closure, InjOn
reads `rho a = rho b` through the minimal cycle (`la5_orbit_cycle`,
`la5_period_mod`; the wrap case `ib + 1 = p` gives `rho^[1] a = a` and a
period-1 reduction), SurjOn takes the `p - 1`-th iterate via
`LOFA_IMP_ITER`-style periodicity `rho^[p] w = w`. -/
theorem LOFA_IMP_BIJ_VV (h : localFan_p2 V E FF) :
    Set.BijOn (rhoNode1_p2 FF) V V := by
  have horb : ∀ x ∈ V, orbitF_p2 (rhoNode1_p2 FF) x = V :=
    fun x hx => LOCAL_FAN_ORBIT_MAP_V h hx
  have hmaps : ∀ x ∈ V, rhoNode1_p2 FF x ∈ V := by
    intro x hx
    have h1 : rhoNode1_p2 FF x ∈ orbitF_p2 (rhoNode1_p2 FF) x := ⟨1, rfl⟩
    rwa [horb x hx] at h1
  refine ⟨hmaps, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨p, hp0, hpx, hdis, hcover, -⟩ := la5_orbit_cycle horb ha
    rw [← hcover] at hb
    obtain ⟨ib, hiblt, hib⟩ := hb
    by_cases hib0 : ib = 0
    · rw [hib0, Function.iterate_zero_apply] at hib
      exact hib
    · have hp1 : 1 ≤ ib := by omega
      have hap : (rhoNode1_p2 FF)^[ib + 1] a
          = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[ib] a) :=
        Function.iterate_succ_apply' _ _ _
      have hstep : rhoNode1_p2 FF a = (rhoNode1_p2 FF)^[ib + 1] a := by
        rw [hap]
        rw [← hib] at hab
        exact hab
      by_cases hlt : ib + 1 < p
      · exact absurd hstep (hdis 1 (ib + 1) (by omega) hlt)
      · have heqp : ib + 1 = p := by omega
        rw [heqp] at hstep
        rw [hpx] at hstep
        have hq1 : (rhoNode1_p2 FF)^[1] a = a := hstep
        have h9 : (rhoNode1_p2 FF)^[ib] a
            = (rhoNode1_p2 FF)^[ib % 1] a := la5_period_mod _ hq1 ib
        rw [← hib, h9, Nat.mod_one, Function.iterate_zero_apply]
  · intro w hw
    obtain ⟨p, hp0, hpx, -, -, -⟩ := la5_orbit_cycle horb hw
    have hp1 : p - 1 + 1 = p := by omega
    have hrun : (rhoNode1_p2 FF)^[p] w
        = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[p - 1] w) := by
      rw [← hp1]
      exact Function.iterate_succ_apply' _ _ _
    refine ⟨(rhoNode1_p2 FF)^[p - 1] w, LOCAL_FAN_ITER_RHO_NODE_IN_V h hw (p - 1), ?_⟩
    rw [← hrun, hpx]

/-- HOL `MOST_EXPAND_IN_WEDGE_GE` (local_lemmas.hl:2027). -/
theorem MOST_EXPAND_IN_WEDGE_GE {v0 v1 w1 w2 x y : V3}
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3))
    (hx : ¬ Collinear ℝ ({v0, v1, x} : Set V3))
    (hy : ¬ Collinear ℝ ({v0, v1, y} : Set V3))
    (hyw : y ∈ wedgeGe_p2 v0 v1 w1 w2)
    (hxy : azim v0 v1 w1 x ≤ azim v0 v1 w1 y)
    (heq : azim v0 v1 x y = azim v0 v1 w1 w2) :
    azim v0 v1 w1 x = 0 ∧ azim v0 v1 y w2 = 0 := by
  have hv10 : (v1:V3) ≠ v0 := fun h => hw1 (collinear3_of_eq h)
  have e1 := sum4_azim_fan hv10 hw1 hx hy hxy
  have e2 := sum4_azim_fan hv10 hw1 hy hw2 hyw.2
  have hn1 : 0 ≤ azim v0 v1 w1 x := azim_nonneg v0 v1 w1 x
  have hn2 : 0 ≤ azim v0 v1 y w2 := azim_nonneg v0 v1 y w2
  exact ⟨by linarith, by linarith⟩

/-- Copy of LA5-private `la5_conv02_extract` (later in file, not importable
from the probe). -/
private theorem ozq_conv02_extract {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ x = α • a + β • b := by
  obtain ⟨f, hfin, hvec, hpos, hsum⟩ := hx
  by_cases hab : a = b
  · subst hab
    have hEq : hfin.toFinset = ({a} : Finset V3) := by ext w; simp
    rw [hEq] at hvec hsum
    simp only [Finset.sum_singleton] at hvec hsum
    have hfa : f a = 1 := hsum
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hvec, hfa]
    module
  · have hEq : hfin.toFinset = ({a, b} : Finset V3) := by ext w; simp [hab]
    rw [hEq] at hvec hsum
    simp only [Finset.sum_insert (by simp [hab] : ¬(a ∈ ({b} : Finset V3))),
      Finset.sum_singleton] at hvec hsum
    exact ⟨f a, f b, hpos a (by simp), hpos b (by simp), by linarith, hvec⟩

/-- Lane support (OZQVSFF wave): a positive combination of `w` and `u`
landing on the axis line `0v` forces the azimuth `w→u` around `0v` to be a
half turn (LDURDPN core, frame computation). -/
private theorem ozq_azim_pi_of_pos_combo {v w u : V3}
    (hw : ¬ Collinear ℝ ({0, v, w} : Set V3)) (hu : ¬ Collinear ℝ ({0, v, u} : Set V3))
    {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hcombo : α • w + β • u = t • v) :
    azim 0 v w u = Real.pi := by
  have hv0 : v ≠ 0 := by
    intro hcon
    exact hw ((collinear_triple_iff (x := 0) (v := v) (u := w)).mpr (Or.inr hcon.symm))
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv0)
  have hax : (v - 0 : V3) = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  have hvaxis : v = dist v 0 • e3 := by rw [← hax, sub_zero]
  obtain ⟨hd11, hd22, hd33, hd12, hd13, hd23, -⟩ := id hon
  have he21 : e2 ⬝ᵥ e1 = 0 := by rw [dotProduct_comm]; exact hd12
  have hvz1 : v ⬝ᵥ e1 = 0 := by
    rw [hvaxis, WithLp.ofLp_smul 2, smul_dotProduct, dotProduct_comm]
    rw [hd13]; ring
  have hvz2 : v ⬝ᵥ e2 = 0 := by
    rw [hvaxis, WithLp.ofLp_smul 2, smul_dotProduct, dotProduct_comm]
    rw [hd23]; ring
  -- dots distribute over two-term combinations
  have lin1 : ∀ (r s : ℝ) (x y : V3), (r • x + s • y) ⬝ᵥ e1 = r * (x ⬝ᵥ e1) + s * (y ⬝ᵥ e1) := by
    intro r s x y
    rw [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, WithLp.ofLp_smul 2, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have lin2 : ∀ (r s : ℝ) (x y : V3), (r • x + s • y) ⬝ᵥ e2 = r * (x ⬝ᵥ e2) + s * (y ⬝ᵥ e2) := by
    intro r s x y
    rw [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, WithLp.ofLp_smul 2, add_dotProduct,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  -- dots of a frame representation
  have lin3 : ∀ (r s t : ℝ) (x y z : V3),
      (r • x + s • y + t • z) ⬝ᵥ e1 = r * (x ⬝ᵥ e1) + s * (y ⬝ᵥ e1) + t * (z ⬝ᵥ e1) := by
    intro r s t x y z
    rw [WithLp.ofLp_add 2, add_dotProduct, lin1 r s x y, WithLp.ofLp_smul 2, smul_dotProduct,
      smul_eq_mul]
  have lin3e2 : ∀ (r s t : ℝ) (x y z : V3),
      (r • x + s • y + t • z) ⬝ᵥ e2 = r * (x ⬝ᵥ e2) + s * (y ⬝ᵥ e2) + t * (z ⬝ᵥ e2) := by
    intro r s t x y z
    rw [WithLp.ofLp_add 2, add_dotProduct, lin2 r s x y, WithLp.ofLp_smul 2, smul_dotProduct,
      smul_eq_mul]
  have dotOf : ∀ (p : V3) (a b c : ℝ), p = a • e1 + b • e2 + c • v →
      p ⬝ᵥ e1 = a ∧ p ⬝ᵥ e2 = b := by
    intro p a b c hp
    constructor
    · rw [hp, lin3 a b c e1 e2 v, hd11, he21, hvz1]; ring
    · rw [hp, lin3e2 a b c e1 e2 v, hd22, hd12, hvz2]; ring
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 v w u
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ :=
    hframes e1 e2 e3 hon hax (by simpa using hv0)
  have hr1' : 0 < r1 := hr1 hw
  have hr2' : 0 < r2 := hr2 hu
  have hw' : w = (r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2 + h1f • v := by
    have hw'' := hrep1
    simp only [sub_zero] at hw''
    exact hw''
  have hu' : u = (r2 * Real.cos (ψ + azim 0 v w u)) • e1 +
      (r2 * Real.sin (ψ + azim 0 v w u)) • e2 + h2f • v := by
    have hu'' := hrep2
    simp only [sub_zero] at hu''
    exact hu''
  obtain ⟨hw1, hw2⟩ := dotOf w _ _ _ hw'
  obtain ⟨hu1, hu2⟩ := dotOf u _ _ _ hu'
  set θ := azim 0 v w u with hθdef
  -- the combo dotted with the frame vectors kills the axis term
  have d1 : α * (w ⬝ᵥ e1) + β * (u ⬝ᵥ e1) = 0 := by
    have hd : (α • w + β • u) ⬝ᵥ e1 = (t • v) ⬝ᵥ e1 :=
      congrArg (fun x : V3 => x ⬝ᵥ e1) hcombo
    rw [lin1 α β w u, WithLp.ofLp_smul 2, smul_dotProduct, smul_eq_mul, hvz1, mul_zero] at hd
    linarith
  have d2 : α * (w ⬝ᵥ e2) + β * (u ⬝ᵥ e2) = 0 := by
    have hd : (α • w + β • u) ⬝ᵥ e2 = (t • v) ⬝ᵥ e2 :=
      congrArg (fun x : V3 => x ⬝ᵥ e2) hcombo
    rw [lin2 α β w u, WithLp.ofLp_smul 2, smul_dotProduct, smul_eq_mul, hvz2, mul_zero] at hd
    linarith
  rw [hw1, hu1] at d1
  rw [hw2, hu2] at d2
  -- Pythagoras on d1, d2 gives β * r2 = α * r1
  have hcsq : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hc2 : Real.cos (ψ + θ) ^ 2 + Real.sin (ψ + θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have e1 : (β * r2) ^ 2
      = (β * r2 * Real.cos (ψ + θ)) ^ 2 + (β * r2 * Real.sin (ψ + θ)) ^ 2 := by
    calc (β * r2) ^ 2
        = (β * r2) ^ 2 * (Real.cos (ψ + θ) ^ 2 + Real.sin (ψ + θ) ^ 2) := by rw [hc2, mul_one]
      _ = (β * r2 * Real.cos (ψ + θ)) ^ 2 + (β * r2 * Real.sin (ψ + θ)) ^ 2 := by ring
  have e2 : (α * r1) ^ 2 = (α * r1 * Real.cos ψ) ^ 2 + (α * r1 * Real.sin ψ) ^ 2 := by
    calc (α * r1) ^ 2 = (α * r1) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by rw [hcsq, mul_one]
      _ = (α * r1 * Real.cos ψ) ^ 2 + (α * r1 * Real.sin ψ) ^ 2 := by ring
  have e3 : (β * r2 * Real.cos (ψ + θ)) ^ 2 + (β * r2 * Real.sin (ψ + θ)) ^ 2
      = (α * r1 * Real.cos ψ) ^ 2 + (α * r1 * Real.sin ψ) ^ 2 := by
    have h2 : β * r2 * Real.cos (ψ + θ) = -(α * r1 * Real.cos ψ) := by linarith
    have h3 : β * r2 * Real.sin (ψ + θ) = -(α * r1 * Real.sin ψ) := by linarith
    rw [h2, h3]; ring
  have hsqeq : (β * r2) ^ 2 = (α * r1) ^ 2 := by linarith [e1, e2, e3]
  have hβr2eq : β * r2 = α * r1 := by
    have hp : (0:ℝ) < β * r2 := mul_pos hβ hr2'
    have hq : (0:ℝ) < α * r1 := mul_pos hα hr1'
    rcases lt_trichotomy (β * r2) (α * r1) with h | h | h
    · exact absurd hsqeq (by nlinarith)
    · exact h
    · exact absurd hsqeq (by nlinarith)
  -- so cos(ψ+θ) = −cosψ and sin(ψ+θ) = −sinψ; expanding at ψ gives cosθ = −1
  have hαr1 : (α * r1 : ℝ) ≠ 0 := ne_of_gt (mul_pos hα hr1')
  have dd1 : Real.cos ψ + Real.cos (ψ + θ) = 0 := by
    have h2 := d1
    simp only [← mul_assoc] at h2
    rw [hβr2eq] at h2
    have hsum : (α * r1) * (Real.cos ψ + Real.cos (ψ + θ)) = 0 := by
      rw [mul_add]; linarith
    rw [mul_eq_zero] at hsum
    rcases hsum with h0 | h0
    · exact absurd h0 hαr1
    · exact h0
  have dd2 : Real.sin ψ + Real.sin (ψ + θ) = 0 := by
    have h2 := d2
    simp only [← mul_assoc] at h2
    rw [hβr2eq] at h2
    have hsum : (α * r1) * (Real.sin ψ + Real.sin (ψ + θ)) = 0 := by
      rw [mul_add]; linarith
    rw [mul_eq_zero] at hsum
    rcases hsum with h0 | h0
    · exact absurd h0 hαr1
    · exact h0
  have ex1 : Real.cos ψ * (Real.cos θ + 1) - Real.sin ψ * Real.sin θ = 0 := by
    rw [Real.cos_add] at dd1
    linarith
  have ex2 : Real.sin ψ * (Real.cos θ + 1) + Real.cos ψ * Real.sin θ = 0 := by
    rw [Real.sin_add] at dd2
    linarith
  have hcosm1 : Real.cos θ = -1 := by
    have h1 : (Real.cos ψ * (Real.cos θ + 1) - Real.sin ψ * Real.sin θ) * Real.cos ψ
        + (Real.sin ψ * (Real.cos θ + 1) + Real.cos ψ * Real.sin θ) * Real.sin ψ
        = (Real.cos θ + 1) * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
    rw [ex1, ex2, Real.cos_sq_add_sin_sq ψ] at h1
    linarith
  -- sin θ = 0, then θ ∈ [0, 2π) with cos θ = −1 forces θ = π
  have hsin0 : Real.sin θ = 0 := by
    have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [hcosm1] at hsq
    norm_num at hsq
    exact hsq
  rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
  have hr0 : 0 ≤ (k:ℝ) * Real.pi := by rw [hk]; exact azim_nonneg 0 v w u
  have hr1lt : (k:ℝ) * Real.pi < 2 * Real.pi := by rw [hk]; exact azim_lt_two_pi 0 v w u
  have hk01 : k = 0 ∨ k = 1 := by
    have hpos : (0:ℝ) < Real.pi := Real.pi_pos
    have hk0 : 0 ≤ k := by
      by_contra hneg
      have hz : (k:ℤ) ≤ -1 := by omega
      have hle : ((k:ℤ) : ℝ) ≤ ((-1:ℤ) : ℝ) := by exact_mod_cast hz
      have hle' : (k:ℝ) ≤ -1 := by simpa using hle
      nlinarith [hr0, hle', hpos]
    have hk2 : k ≤ 1 := by
      by_contra hge
      have hz : (2:ℤ) ≤ k := by omega
      have hge2 : ((2:ℤ) : ℝ) ≤ ((k:ℤ) : ℝ) := by exact_mod_cast hz
      have hge' : (2:ℝ) ≤ k := by simpa using hge2
      nlinarith [hr1lt, hge', hpos]
    omega
  rcases hk01 with rfl | rfl
  · have hθ0 : θ = 0 := by rw [← hk]; ring
    rw [hθ0, Real.cos_zero] at hcosm1
    linarith
  · rw [← hk]; ring

/-- Lane support (OZQVSFF wave): an azimuth of `0` or `π` around the axis
`0v` pins the second point into the linear span of the axis and the first
point. -/
private theorem ozq_affCombo_of_azim_0_or_pi {v a b : V3}
    (ha : ¬ Collinear ℝ ({0, v, a} : Set V3)) (hb : ¬ Collinear ℝ ({0, v, b} : Set V3))
    (hz : azim 0 v a b = 0 ∨ azim 0 v a b = Real.pi) :
    ∃ c d : ℝ, b = c • a + d • v := by
  have hv0 : v ≠ 0 := by
    intro hcon
    exact ha ((collinear_triple_iff (x := 0) (v := v) (u := a)).mpr (Or.inr hcon.symm))
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (v - 0) (by simpa using hv0)
  have hax : (v - 0 : V3) = dist v 0 • e3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨-, -, h1f, h2f, hframes⟩ := azim_master 0 v a b
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ :=
    hframes e1 e2 e3 hon hax (by simpa using hv0)
  have hr1' : 0 < r1 := hr1 ha
  have hr2' : 0 < r2 := hr2 hb
  have ha' : a = (r1 * Real.cos ψ) • e1 + (r1 * Real.sin ψ) • e2 + h1f • v := by
    have ha'' := hrep1
    simp only [sub_zero] at ha''
    exact ha''
  rcases hz with hz0 | hzπ
  · refine ⟨r2 / r1, h2f - r2 / r1 * h1f, ?_⟩
    have hr1ne : r1 ≠ 0 := ne_of_gt hr1'
    have k1 : r1 * (r2 / r1) = r2 := by
      rw [mul_comm, div_mul_eq_mul_div]
      exact mul_div_cancel_right₀ r2 hr1ne
    have k2 : r1 * (r2 / r1 * h1f) = r2 * h1f := by rw [← mul_assoc, k1]
    have k3 : r1 * (h2f - r2 / r1 * h1f) = r1 * h2f - r2 * h1f := by rw [mul_sub, k2]
    have hmul : r1 • ((r2 / r1) • a + (h2f - r2 / r1 * h1f) • v) = r1 • b := by
      have hb'' := hrep2
      rw [hz0, add_zero] at hb''
      simp only [sub_zero] at hb''
      rw [ha', hb'', smul_add, smul_smul, k1, smul_smul, k3]
      module
    exact (smul_right_injective (M := V3) hr1ne) hmul.symm
  · refine ⟨-(r2 / r1), h2f + r2 / r1 * h1f, ?_⟩
    have hr1ne : r1 ≠ 0 := ne_of_gt hr1'
    have k1 : r1 * (r2 / r1) = r2 := by
      rw [mul_comm, div_mul_eq_mul_div]
      exact mul_div_cancel_right₀ r2 hr1ne
    have k2 : r1 * (r2 / r1 * h1f) = r2 * h1f := by rw [← mul_assoc, k1]
    have k3 : r1 * (h2f + r2 / r1 * h1f) = r1 * h2f + r2 * h1f := by rw [mul_add, k2]
    have hmul : r1 • (-(r2 / r1) • a + (h2f + r2 / r1 * h1f) • v) = r1 • b := by
      have hb'' := hrep2
      rw [hzπ, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi] at hb''
      simp only [sub_zero] at hb''
      have k1n : r1 * -(r2 / r1) = -r2 := by rw [mul_neg, k1]
      rw [ha', hb'', smul_add, smul_smul, k1n, smul_smul, k3]
      module
    exact (smul_right_injective (M := V3) hr1ne) hmul.symm

/-- HOL `OZQVSFF`: a plane passing through `0, u, v, w` separating `u, w` across line `0v` forces `interiorAngle1_p2 0 FF v = π`. -/
theorem OZQVSFF (h : convexLocalFan_p2 V E FF) {u v w : V3} {P : Set V3}
    (hsub : ({u, v, w} : Set V3) ⊆ V) (hP : plane_p2 P)
    (hsub2 : ({0, u, v, w} : Set V3) ⊆ P)
    (hdis : ({u, w} : Set V3) ∩ affineSpan ℝ ({0, v} : Set V3) = ∅)
    (hne : ¬ (((affineSpan ℝ ({v, 0} : Set V3) : Set V3) ∩
      conv0_p2 ({w, u} : Set V3)) = ∅)) :
    interiorAngle1_p2 0 FF v = Real.pi ∧
      rhoNode1_p2 FF v ∈ P ∧ ivsRhoNode1_p2 FF v ∈ P := by
  obtain ⟨hlo, hcvx⟩ := h
  have hlo' : localFan_p2 V E FF := hlo
  obtain ⟨H, hdart, -, hnn, hff, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := hlo
  have hvV : v ∈ V := hsub (by simp)
  have huV : u ∈ V := hsub (by simp)
  have hwV : w ∈ V := hsub (by simp)
  have hv0 : v ≠ 0 := by
    intro hcon
    exact hfan.2.2.2.1 (hcon ▸ hvV)
  -- the rho-dart `(v, ρ)`
  have hbij : Set.BijOn Prod.fst FF V := WRGCVDR_BIJ hlo'
  have hd0 : (v, rhoNode1_p2 FF v) ∈ FF := by
    obtain ⟨d, hdF, hdfst⟩ := hbij.2.2 hvV
    have hmem : (v, d.2) ∈ FF := by rw [← hdfst]; exact hdF
    simp only [rhoNode1_p2]
    exact Classical.epsilon_spec (p := fun w : V3 => (v, w) ∈ FF) ⟨d.2, hmem⟩
  set ρ : V3 := rhoNode1_p2 FF v with hrho
  have hfaceSub : H.face z ⊆ (↑H.darts : Set (V3 × V3)) := H.face_subset_darts hzd
  have hV : ∀ d ∈ FF, d ∈ (dartsOfHyp_p2 E V : Set (V3 × V3)) := by
    intro d hdF
    have hsub' : d ∈ (↑H.darts : Set (V3 × V3)) := hfaceSub (by rw [← hFF]; exact hdF)
    rw [hdart] at hsub'
    exact hsub'
  -- convexity facts for the dart `(v, ρ)`
  obtain ⟨hinfan, hwedge⟩ := hcvx (v, ρ) hd0
  set dstar : V3 := azimCycle_p2 (EE_p2 v E) 0 v ρ with hdstar
  have hAI : azimInFan_p2 (v, ρ) E
      = if 1 < (EE_p2 v E).ncard then azim 0 v ρ dstar else 2 * Real.pi := rfl
  have hWF : wedgeInFanGe_p2 (v, ρ) E
      = if 1 < (EE_p2 v E).ncard then wedgeGe_p2 0 v ρ dstar else Set.univ := rfl
  by_cases hcond : 1 < (EE_p2 v E).ncard
  · rw [hAI, if_pos hcond] at hinfan
    rw [hWF, if_pos hcond] at hwedge
    have hord : (v, ρ) ∈ ordPairs_p2 E := by
      rcases hV (v, ρ) hd0 with h1 | h2
      · exact h1
      · exfalso
        obtain ⟨-, -, hEE⟩ := h2
        have hEE' : EE_p2 v E = ∅ := hEE
        rw [hEE'] at hcond
        simp at hcond
    have hρEE : ρ ∈ EE_p2 v E := hord
    have hcolρ : ¬ Collinear ℝ ({0, v, ρ} : Set V3) :=
      hfan.2.2.2.2.1 ({v, ρ} : Set V3) hord
    have hθu : azim 0 v ρ u ≤ azim 0 v ρ dstar := (hwedge huV).2
    have hθw : azim 0 v ρ w ≤ azim 0 v ρ dstar := (hwedge hwV).2
    have hcolU : ¬ Collinear ℝ ({0, v, u} : Set V3) := by
      intro hcol
      rcases (collinear_triple_iff (x := 0) (v := v) (u := u)).mp hcol with hmem | hzero
      · exact absurd
          (Set.mem_inter (by simp : u ∈ ({u, w} : Set V3)) hmem)
          (by rw [hdis]; simp)
      · exact hfan.2.2.2.1 (hzero ▸ hvV)
    have hcolW : ¬ Collinear ℝ ({0, v, w} : Set V3) := by
      intro hcol
      rcases (collinear_triple_iff (x := 0) (v := v) (u := w)).mp hcol with hmem | hzero
      · exact absurd
          (Set.mem_inter (by simp : w ∈ ({u, w} : Set V3)) hmem)
          (by rw [hdis]; simp)
      · exact hfan.2.2.2.1 (hzero ▸ hvV)
    -- the intersection point forces `azim 0 v w u = π`
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨α, β, hα, hβ, hsumαβ, hxcombo⟩ := ozq_conv02_extract hx.2
    have hxline : ∃ s : ℝ, x = s • v := by
      have hcol : Collinear ℝ ({v, 0, x} : Set V3) :=
        (collinear_triple_iff (x := v) (v := 0) (u := x)).mpr (Or.inl hx.1)
      obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := v) (w := 0) (w1 := x)
        (Ne.symm hv0)).mp hcol
      refine ⟨1 - c, ?_⟩
      have hx'' : x = c • (0 - v) + v := sub_eq_iff_eq_add.mp hc
      rw [hx'']
      module
    obtain ⟨s, hxs⟩ := hxline
    have hapi : azim 0 v w u = Real.pi :=
      ozq_azim_pi_of_pos_combo hcolW hcolU hα hβ (by rw [← hxs]; exact hxcombo.symm)
    -- the sector through `ρ` and `dstar` has full half-turn width
    obtain ⟨hθdπ, hsector⟩ :
        azim 0 v ρ dstar = Real.pi ∧
          (azim 0 v ρ u = Real.pi ∧ azim 0 v ρ w = 0 ∨
            azim 0 v ρ u = 0 ∧ azim 0 v ρ w = Real.pi) := by
      rcases le_total (azim 0 v ρ w) (azim 0 v ρ u) with hcase | hcase
      · have hsum := sum4_azim_fan (x := 0) (v := v) (u := ρ) (w1 := w) (w2 := u) hv0
          hcolρ hcolW hcolU hcase
        rw [hsum, hapi] at hθu
        have h1 : (0:ℝ) ≤ azim 0 v ρ w := azim_nonneg 0 v ρ w
        refine ⟨?_, Or.inl ⟨by linarith, by linarith⟩⟩
        linarith
      · have hcompl : azim 0 v u w = Real.pi := by
          have h2 := azim_compl hcolW hcolU
          rw [hapi, if_neg (by norm_num : ¬((Real.pi:ℝ) = 0))] at h2
          linarith
        have hsum := sum4_azim_fan (x := 0) (v := v) (u := ρ) (w1 := u) (w2 := w) hv0
          hcolρ hcolU hcolW hcase
        rw [hsum, hcompl] at hθw
        have h1 : (0:ℝ) ≤ azim 0 v ρ u := azim_nonneg 0 v ρ u
        refine ⟨?_, Or.inr ⟨by linarith, by linarith⟩⟩
        linarith
    have hρdstar : ρ ≠ dstar := by
      intro hcon
      rw [← hcon, azim_self] at hθdπ
      exact absurd hθdπ (by linarith [Real.pi_pos])
    have hneEE : ¬(EE_p2 v E = ∅) := by
      intro h
      rw [h] at hcond
      simp at hcond
    have hdstarEE : dstar ∈ EE_p2 v E := by
      have hd0dart : (v, ρ) ∈ (↑H.darts : Set (V3 × V3)) := by
        rw [hdart]; exact hV (v, ρ) hd0
      have h1 : (H.nodeMap : V3 × V3 → V3 × V3) (v, ρ) ∈ (dartsOfHyp_p2 E V : Set (V3 × V3)) := by
        rw [← hdart]
        exact H.nodeMap_apply_mem (Finset.mem_coe.mpr hd0dart)
      have h2 : (H.nodeMap : V3 × V3 → V3 × V3) (v, ρ) = (v, dstar) := by
        rw [hnn]
        simp only [nnOfHyp_p2, if_pos (hV (v, ρ) hd0)]
        rfl
      rw [h2] at h1
      rcases h1 with h3 | h3
      · exact h3
      · exfalso
        obtain ⟨-, -, hEE⟩ := h3
        have hEE' : EE_p2 v E = ∅ := hEE
        rw [hEE'] at hcond
        simp at hcond
    -- every E-neighbour of `v` is `ρ` or `dstar`
    have hdartsUnion : (dartsOfHyp_p2 E V : Set (V3 × V3))
        = FF ∪ (H.nodeMap : V3 × V3 → V3 × V3) '' FF := by
      have hzz := hdih.2.1 z hzd
      rw [← hFF] at hzz
      rw [← hdart]
      exact hzz
    have hEEsub : ∀ z' ∈ EE_p2 v E, z' = ρ ∨ z' = dstar := by
      intro z' hz'E
      have hz'E' : ((v, z') : V3 × V3) ∈ ordPairs_p2 E := hz'E
      have hdartmem : ((v, z') : V3 × V3) ∈ (dartsOfHyp_p2 E V : Set (V3 × V3)) :=
        Set.mem_union_left _ hz'E'
      rw [hdartsUnion] at hdartmem
      rcases hdartmem with h1 | ⟨d', hd'F, hd'eq⟩
      · have hpair : ((v, z') : V3 × V3) = (v, ρ) := hbij.2.1 h1 hd0 (by simp)
        exact Or.inl (congrArg Prod.snd hpair)
      · have hd'darts : d' ∈ (dartsOfHyp_p2 E V : Set (V3 × V3)) := hV d' hd'F
        have hd'eq' : ((v, z') : V3 × V3)
            = (d'.1, azimCycle_p2 (EE_p2 d'.1 E) 0 d'.1 d'.2) := by
          rw [← hd'eq, hnn]
          simp only [nnOfHyp_p2, if_pos hd'darts]
        have hd'1 : v = d'.1 := congrArg Prod.fst hd'eq'
        have hd'2 : z' = azimCycle_p2 (EE_p2 d'.1 E) 0 d'.1 d'.2 := congrArg Prod.snd hd'eq'
        have hd'is : d' = (v, ρ) := hbij.2.1 hd'F hd0 (by exact hd'1.symm)
        refine Or.inr ?_
        rw [hd'2, ← hd'1, hd'is]
    have hEEset : EE_p2 v E = {ρ, dstar} := by
      ext q
      constructor
      · intro hq
        rcases hEEsub q hq with hq' | hq'
        · simp [hq']
        · simp [hq']
      · rintro (rfl | rfl)
        · exact hρEE
        · exact hdstarEE
    -- exactly one dart of `FF` has second component `v`, namely `(dstar, v)`
    have hfinFF : FF.Finite :=
      (H.darts.finite_toSet).subset fun d hdF => by rw [hdart]; exact hV d hdF
    have hkpos : 0 < FF.ncard := Set.ncard_pos (hs := hfinFF).mpr ⟨(v, ρ), hd0⟩
    have hIter : ∀ x : V3 × V3, (H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard] x = x := by
      intro x
      rw [hdih.2.2.1.2]; rfl
    have hpreFace : (H.faceMap : V3 × V3 → V3 × V3)
        ((H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard - 1] (v, ρ)) = (v, ρ) := by
      have hsplit : (H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard] (v, ρ)
          = (H.faceMap : V3 × V3 → V3 × V3)
            ((H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard - 1] (v, ρ)) := by
        conv in (H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard] =>
          rw [show FF.ncard = FF.ncard - 1 + 1 from by omega]
        exact Function.iterate_succ_apply' _ _ _
      rw [← hsplit]; exact hIter (v, ρ)
    have hpreMemFace : (H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard - 1] (v, ρ) ∈ H.face z := by
      have hmem0 : (v, ρ) ∈ H.face z := by rw [← hFF]; exact hd0
      obtain ⟨n0, hn0⟩ := hmem0
      have hstep : (H.faceMap ^ (FF.ncard - 1)) (v, ρ)
          = (H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard - 1] (v, ρ) :=
        congrFun (Equiv.Perm.coe_pow H.faceMap (FF.ncard - 1)) (v, ρ)
      refine ⟨FF.ncard - 1 + n0, ?_⟩
      rw [← hstep, pow_add, Equiv.Perm.mul_apply, hn0]
    have hpreMem : (H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard - 1] (v, ρ) ∈ FF :=
      hFF.symm ▸ hpreMemFace
    obtain ⟨pre, hpreMem, hpreFace⟩ :
        ∃ p, p ∈ FF ∧ (H.faceMap : V3 × V3 → V3 × V3) p = (v, ρ) :=
      ⟨(H.faceMap : V3 × V3 → V3 × V3)^[FF.ncard - 1] (v, ρ), hpreMem, hpreFace⟩
    have hpre2v : pre.2 = v := by
      have h1 := hpreFace
      rw [hff] at h1
      simp only [ffOfHyp_p2, if_pos (hV pre hpreMem)] at h1
      exact congrArg Prod.fst h1
    have hpre1EE : pre.1 ∈ EE_p2 v E := by
      show ({v, pre.1} : Set V3) ∈ E
      rw [Set.pair_comm]
      have hpd := hV pre hpreMem
      rcases hpd with h3 | h3
      · simp only [ordPairs_p2, Set.mem_setOf_eq] at h3
        rw [hpre2v] at h3
        exact h3
      · exfalso
        obtain ⟨hp12, -, hEE⟩ := h3
        rw [hpre2v] at hp12
        have hEE' : EE_p2 v E = ∅ := by rw [← hp12]; exact hEE
        rw [hEE'] at hcond
        simp at hcond
    have hFstSnd : ∀ a : V3, (a, v) ∈ FF → a = dstar := by
      intro a ha
      have hfv : (H.faceMap : V3 × V3 → V3 × V3) (a, v) ∈ FF := by
        have hmem0 : (a, v) ∈ H.face z := by rw [← hFF]; exact ha
        obtain ⟨m, hm⟩ := hmem0
        have hm' : (H.faceMap : V3 × V3 → V3 × V3)^[m] z = (a, v) := by
          rw [← Equiv.Perm.coe_pow]
          exact hm
        have h2' : (H.faceMap : V3 × V3 → V3 × V3)^[m + 1] z
            = (H.faceMap : V3 × V3 → V3 × V3) (a, v) := by
          rw [Function.iterate_succ_apply', hm']
        exact hFF ▸ ⟨m + 1, h2'⟩
      have hdartsav := hV (a, v) ha
      have h2 : (H.faceMap : V3 × V3 → V3 × V3) (a, v)
          = (v, ivsAzimCycle_p2 (EE_p2 v E) 0 v a) := by
        rw [hff]
        simp only [ffOfHyp_p2, if_pos hdartsav]
      have hfvEq : (H.faceMap : V3 × V3 → V3 × V3) (a, v) = (v, ρ) :=
        hbij.2.1 hfv hd0 (by rw [h2])
      rw [h2, ivsAzimCycle_p2, if_neg hneEE] at hfvEq
      -- hfvEq : (v, ε (fun x => x ∈ EE ∧ azimCycle (EE) 0 v x = a)) = (v, ρ)
      have haEE : a ∈ EE_p2 v E := by
        show ({v, a} : Set V3) ∈ E
        rw [Set.pair_comm]
        have hpd := hV (a, v) ha
        rcases hpd with h3 | h3
        · exact h3
        · exfalso
          obtain ⟨hp12, -, hEE⟩ := h3
          have hav : a = v := hp12
          have hEE' : EE_p2 v E = ∅ := by rw [← hav]; exact hEE
          rw [hEE'] at hcond
          simp at hcond
      rcases hEEsub a haEE with hcase | hcase
      · -- a = ρ: then the ε must pick `dstar`, forcing dstar = ρ
        rw [hcase] at hfvEq
        have hnonempty : ∃ x, x ∈ EE_p2 v E ∧ azimCycle_p2 (EE_p2 v E) 0 v x = ρ := by
          refine ⟨dstar, hdstarEE, ?_⟩
          rw [hEEset, Set.pair_comm]
          exact AZIM_CYCLE_TWO_POINT_SET dstar ρ 0 v
        have hspec := Classical.epsilon_spec
          (p := fun x : V3 => x ∈ EE_p2 v E ∧ azimCycle_p2 (EE_p2 v E) 0 v x = ρ) hnonempty
        have heps : (Classical.epsilon fun x : V3 => x ∈ EE_p2 v E ∧
            azimCycle_p2 (EE_p2 v E) 0 v x = ρ) = ρ := congrArg Prod.snd hfvEq
        rw [heps] at hspec
        exact absurd hspec.2.symm hρdstar
      · exact hcase
    have hprePair : (pre.1, v) = pre := by rw [← hpre2v]
    have hvivs : ivsRhoNode1_p2 FF v = dstar := by
      have hspec := Classical.epsilon_spec (p := fun a : V3 => (a, v) ∈ FF)
        ⟨pre.1, by rw [hprePair]; exact hpreMem⟩
      simp only [ivsRhoNode1_p2]
      exact hFstSnd _ hspec
    -- plane memberships
    obtain ⟨p1, p2, p3, -, hPeq⟩ := hP
    have h0Q : (0:V3) ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := by
      rw [← hPeq]; exact hsub2 (by simp)
    have hvQ : v ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := by
      rw [← hPeq]; exact hsub2 (by simp)
    have huQ : u ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := by
      rw [← hPeq]; exact hsub2 (by simp)
    -- ρ = c • u + d • v (same half-plane line as the axis)
    have huρ : azim 0 v u ρ = 0 ∨ azim 0 v u ρ = Real.pi := by
      have h2 := azim_compl hcolρ hcolU
      rcases hsector with h1 | h1
      · rw [h1.1, if_neg (by norm_num : ¬((Real.pi:ℝ) = 0)),
          show (2:ℝ) * Real.pi - Real.pi = Real.pi from by ring] at h2
        exact Or.inr h2
      · rw [h1.1, if_pos rfl] at h2
        exact Or.inl h2
    obtain ⟨c, d, hρcombo⟩ := ozq_affCombo_of_azim_0_or_pi hcolU hcolρ huρ
    have hpt : (d • (v -ᵥ (0:V3)) +ᵥ (c • (u -ᵥ (0:V3)) +ᵥ (0:V3)) : V3) = ρ := by
      rw [hρcombo]
      simp only [vadd_eq_add, vsub_eq_sub, sub_zero]
      module
    have hρQ : ρ ∈ (affineSpan ℝ ({p1, p2, p3} : Set V3) : Set V3) := by
      have hmem := AffineSubspace.smul_vsub_vadd_mem
        (affineSpan ℝ ({p1, p2, p3} : Set V3)) d hvQ h0Q
        (AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({p1, p2, p3} : Set V3)) c huQ h0Q h0Q)
      rw [hpt] at hmem
      exact hmem
    refine ⟨?_, ?_, ?_⟩
    · show azim 0 v ρ (ivsRhoNode1_p2 FF v) = Real.pi
      rw [hvivs]; exact hθdπ
    · rw [hPeq]
      exact SetLike.mem_coe.mpr hρQ
    · -- ivs = dstar lies in the span of `ρ` and `v`
      have hcolD : ¬ Collinear ℝ ({0, v, dstar} : Set V3) := by
        intro hcol
        have hz : azim 0 v ρ dstar = 0 := by
          simp only [azim]
          split
          · rfl
          · rename_i hnc
            exact (hnc (Or.inr hcol)).elim
        rw [hz] at hθdπ
        exact absurd hθdπ (by linarith [Real.pi_pos])
      obtain ⟨c2, d2, hdcombo⟩ := ozq_affCombo_of_azim_0_or_pi hcolρ hcolD (Or.inr hθdπ)
      have hpt2 : (d2 • (v -ᵥ (0:V3)) +ᵥ (c2 • (ρ -ᵥ (0:V3)) +ᵥ (0:V3)) : V3) = dstar := by
        rw [hdcombo]
        simp only [vadd_eq_add, vsub_eq_sub, sub_zero]
        module
      have hmem2 := AffineSubspace.smul_vsub_vadd_mem
        (affineSpan ℝ ({p1, p2, p3} : Set V3)) d2 hvQ h0Q
        (AffineSubspace.smul_vsub_vadd_mem (affineSpan ℝ ({p1, p2, p3} : Set V3)) c2 hρQ h0Q h0Q)
      rw [hpt2] at hmem2
      rw [hPeq, hvivs]
      exact SetLike.mem_coe.mpr hmem2
  · -- degenerate branch: azimInFan = 2π > π contradicts convexity
    rw [hAI, if_neg hcond] at hinfan
    nlinarith [Real.pi_pos]


/-- HOL `REAL_LT_DIV_NEG` (local_lemmas.hl:2230). -/
theorem REAL_LT_DIV_NEG {a b : ℝ} (ha : a < 0) (hb : b < 0) : 0 < a / b :=
  div_pos_of_neg_of_neg ha hb

/-- HOL `IN_CONV0` (local_lemmas.hl:2235). -/
theorem IN_CONV0 {x y : V3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((1 / (a + b)) • (a • x + b • y) : V3) ∈ conv0_p2 ({x, y} : Set V3) := by
  have habs : 0 < a + b := by linarith
  have hfin : ((∅ ∪ ({x, y} : Set V3) : Set V3)).Finite := by simp
  unfold conv0_p2
  by_cases hxy : x = y
  · subst hxy
    have hEq : hfin.toFinset = ({x} : Finset V3) := by
      ext w
      simp [Set.Finite.mem_toFinset]
    refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_singleton]
      have hsc : 1 / (a + b) * a + 1 / (a + b) * b = 1 := by field_simp
      rw [smul_add, smul_smul, smul_smul, ← add_smul, hsc, one_smul]
      simp
    · intro w hw
      have hw2 : w = x := by simpa using hw
      rw [hw2]
      simp
    · rw [hEq, Finset.sum_singleton]
      simp
  · have hxN : y ≠ x := fun h => hxy h.symm
    have hEq : hfin.toFinset = ({x, y} : Finset V3) := by
      ext w
      simp [Set.Finite.mem_toFinset]
    refine ⟨fun w => if w = x then a / (a + b) else if w = y then b / (a + b) else 0,
      hfin, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_insert (by simp [hxy] : x ∉ ({y} : Finset V3)),
        Finset.sum_singleton]
      simp [hxy, hxN]
      rw [show a / (a + b) = (a + b)⁻¹ * a from by field_simp,
          show b / (a + b) = (a + b)⁻¹ * b from by field_simp]
      rw [smul_smul, smul_smul]
    · intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw | hw
      · rw [hw]; simp [hxy, hxN]; exact div_pos ha habs
      · rw [hw]; simp [hxy, hxN]; exact div_pos hb habs
    · rw [hEq, Finset.sum_insert (by simp [hxy] : x ∉ ({y} : Finset V3)),
        Finset.sum_singleton]
      simp [hxy, hxN]
      field_simp


end Kepler.Text
