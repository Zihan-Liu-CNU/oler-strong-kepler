/-
Kepler.Nli.RestCompact.CombinatorsW0 — Reusable Multi-Axis Downward-Fermat
Combinators for `CloseW0A`, `CloseW0B`, and future `W1-W3` lanes.

Provides:
1. `fermat_v4_norad2_face_eval`: `cgs = []`, `symGrp = .v4`, `specs.length ≥ 2`.
2. `fermat_sym_rad2_face_eval`: `cgs = [.rad2Gt2]`, ANY `symGrp ∈ {.id, .z2_12_45, .z2_14_25, .z2_15_24, .v4}`!
3. `rad2_id_pin_step`: single-axis sequential downward-Fermat pinning step (`cgs = [.rad2Gt2]`, `symGrp = .id`).
4. `fermat_cube3_rad2`: universal 3-axis `{a, b, c}` downward-Fermat cube (`cgs = [.rad2Gt2]`).
5. `fermat_cube3_z2_rad2`: `Z2`-orbit-reduced 3-axis cube (`p a = b`, `p c = c`).
6. `v4_fermat_cascade_5`: 5-wing `{1, 2, 3, 4, 5}` `V4` cascade (`cgs = []`) for `BIXPCGW9455898160`.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.SharedW0

@[expose] public section

namespace Kepler.Nli.RestCompact.CombinatorsW0

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

/-! ## 1. Universal `V4` Non-`rad2` Face Evaluator (`cgs = []`, `specs.length ≥ 2`) -/

theorem fermat_v4_norad2_face_eval (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [] [] .v4 root tree)
    (hlen : 2 ≤ specs.length)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → (∀ k ∈ S, 2 < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x)) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
     (∃ k ∈ S, 0 < restDerivTarget k cfg x))
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := by
    intro p hp i
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
      simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp x _ hpx hGp
    have hp_invol : ∀ i : Fin 6, p (p i) = i := by
      intro i; rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
    have hp_fix3 : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
    have hp_wing : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) →
        (p i = 1 ∨ p i = 2 ∨ p i = 4 ∨ p i = 5) := by
      intro i hi; rcases hp with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;>
        simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6]
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩)
      · exact Or.inr (Or.inr ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp (hlm_p p hp) x] at hD⟩)
    · push Not at hpres
      obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hk_ne3 : k ≠ 3 := by
        intro hk3; subst hk3; rw [hp_fix3] at hpk_not; exact hpk_not hkS
      have hk_wing : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
        rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hk_ne3
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hpk_wing := hp_wing k hk_wing
      have hhi_pk := hpin (p k) hpk_wing hpk_not
      have hpx_pk := (hpx (p k)).2
      have hval : permAct p x (p k) = x k := by unfold permAct; rw [hp_invol k]
      rw [hval] at hpx_pk
      exact Or.inl ⟨k, hkS, le_trans hpx_pk hhi_pk⟩
  have hmain := restSpec_tree_sound_goal_any specs [] [] .v4 root tree Goal hchk
    (fun h => absurd rfl h)
    (tBox_pos_of_ge2 hlo)
    (tBox_del_of_wide8001 h0l h0h hlo hhi)
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | gamma3f _ _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h
      | cosDih _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨_, hcg, _⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr ⟨k, hkS, hFpos⟩)
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · cases hcg
      · cases hp)
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)),
     hsym_step cOxIdx3 (Or.inr (Or.inr rfl))⟩
    (fun F _ _ hEq => by
      have h1 : (specs.map RestDagSpec.target).length = 1 := by rw [hEq]; rfl
      rw [List.length_map] at h1; omega)
  intro x hx hgt
  rcases hmain x hx (fun h => absurd rfl h) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

/-- Universal `V4` non-`rad2` face evaluator (`cgs = []`, arbitrary `ords`, `specs.length ≥ 1`
when `restTreeNoMonoConcave tree = true`, generic `hdel` so it also works on Tsk boxes!). -/
theorem fermat_v4_norad2_face_eval_noMC (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (ords : List (Fin 6 × Fin 6))
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [] ords .v4 root tree)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hord_inv : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (∃ q ∈ ords, permAct p x q.1 < permAct p x q.2) → (∃ q ∈ ords, x q.1 < x q.2))
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hdel : ∀ x : Fin 6 → ℝ, (tBox root).mem x → 0 < deltaXY x)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → (∀ k ∈ S, 2 < x k) →
      ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       (∃ q ∈ ords, x q.1 < x q.2)) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    ((.gamma4 cfg ∈ specs ∧ 0 < restGamma4F cfg x) ∨
     (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
     (∃ q ∈ ords, x q.1 < x q.2))
  have hlm_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i := by
    intro p hp i
    rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
      simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
  have hsym_step : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp x _ hpx hGp
    have hp_invol : ∀ i : Fin 6, p (p i) = i := by
      intro i; rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
    have hp_fix3 : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
    have hp_wing : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) →
        (p i = 1 ∨ p i = 2 ∨ p i = 4 ∨ p i = 5) := by
      intro i hi; rcases hp with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl | rfl <;>
        simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6]
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | ⟨hmem, hF⟩ | ⟨k, hkS, hD⟩ | hord
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl ⟨hmem, by rwa [restGamma4F_perm_V4 cfg p hp x] at hF⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp (hlm_p p hp) x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (hord_inv p hp x hord)))
    · push Not at hpres
      obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hk_ne3 : k ≠ 3 := by
        intro hk3; subst hk3; rw [hp_fix3] at hpk_not; exact hpk_not hkS
      have hk_wing : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
        rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl hk_ne3
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      have hpk_wing := hp_wing k hk_wing
      have hhi_pk := hpin (p k) hpk_wing hpk_not
      have hpx_pk := (hpx (p k)).2
      have hval : permAct p x (p k) = x k := by unfold permAct; rw [hp_invol k]
      rw [hval] at hpx_pk
      exact Or.inl ⟨k, hkS, le_trans hpx_pk hhi_pk⟩
  have hmain := restSpec_tree_sound_goal_noMC_any specs [] ords .v4 root tree Goal hchk hnoMC
    (fun h => absurd rfl h) (tBox_pos_of_ge2 hlo) hdel
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | gamma3f _ _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h
      | cosDih _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨_, hcg, _⟩ | hord
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl ⟨hs, hFpos⟩)
      · cases hcg
      · exact Or.inr (Or.inr (Or.inr hord)))
    ⟨hsym_step cOxIdx1 (Or.inl rfl), hsym_step cOxIdx2 (Or.inr (Or.inl rfl)),
     hsym_step cOxIdx3 (Or.inr (Or.inr rfl))⟩
  intro x hx hgt
  rcases hmain x hx (fun h => absurd rfl h) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

/-! ## 2. Universal `Z2` / `ID` `rad2 > 2` Face Evaluator (`cgs = [.rad2Gt2]`) -/

theorem fermat_sym_rad2_face_eval (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (symGrp : SymGroupKind) (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] symGrp root tree)
    (hpin : ∀ p : Fin 6 → Fin 6,
      ((symGrp = .z2_12_45 ∧ p = cOxIdx1) ∨
       (symGrp = .z2_14_25 ∧ p = cOxIdx2) ∨
       (symGrp = .z2_15_24 ∧ p = cOxIdx3) ∨
       (symGrp = .v4 ∧ (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3))) →
      (∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) ∧
      (∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2))
    (hspecs_ok : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
      (0 < restGamma4F cfg x ∨
       (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
       yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) := by
  let Goal : (Fin 6 → ℝ) → Prop := fun x =>
    (∃ k ∈ S, x k ≤ 2) ∨
    (0 < restGamma4F cfg x ∨
     (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
     yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
  have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      (∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i) →
      (∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2) →
      ∀ x : Fin 6 → ℝ, (tBox root).mem x → (tBox root).mem (permAct p x) → Goal (permAct p x) → Goal x := by
    intro p hp hlm_p hpin_p x _ hpx hGp
    have hp_invol : ∀ i : Fin 6, p (p i) = i := by
      intro i; rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl
    by_cases hpres : ∀ k ∈ S, p k ∈ S
    · rcases hGp with ⟨k, hkS, hle⟩ | hF | ⟨k, hkS, hD⟩ | hrad
      · exact Or.inl ⟨p k, hpres k hkS, hle⟩
      · exact Or.inr (Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF))
      · exact Or.inr (Or.inr (Or.inl ⟨p k, hpres k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg p hp hlm_p x] at hD⟩))
      · exact Or.inr (Or.inr (Or.inr (by rwa [(v4_perm_invariants p hp x).2.1] at hrad)))
    · push Not at hpres
      obtain ⟨k, hkS, hpk_not⟩ := hpres
      have hhi_pk := hpin_p k hkS hpk_not
      have hpx_pk := (hpx (p k)).2
      have hval : permAct p x (p k) = x k := by unfold permAct; rw [hp_invol k]
      rw [hval] at hpx_pk
      exact Or.inl ⟨k, hkS, le_trans hpx_pk hhi_pk⟩
  have hsymOn : SymInvariantOn symGrp (tBox root).mem Goal := by
    cases symGrp with
    | id => trivial
    | z2_12_45 =>
      have h := hpin cOxIdx1 (Or.inl ⟨rfl, rfl⟩)
      exact hsym_p cOxIdx1 (Or.inl rfl) h.1 h.2
    | z2_14_25 =>
      have h := hpin cOxIdx2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      exact hsym_p cOxIdx2 (Or.inr (Or.inl rfl)) h.1 h.2
    | z2_15_24 =>
      have h := hpin cOxIdx3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      exact hsym_p cOxIdx3 (Or.inr (Or.inr rfl)) h.1 h.2
    | v4 =>
      have h1 := hpin cOxIdx1 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
      have h2 := hpin cOxIdx2 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)))
      have h3 := hpin cOxIdx3 (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩)))
      exact ⟨hsym_p cOxIdx1 (Or.inl rfl) h1.1 h1.2,
             hsym_p cOxIdx2 (Or.inr (Or.inl rfl)) h2.1 h2.2,
             hsym_p cOxIdx3 (Or.inr (Or.inr rfl)) h3.1 h3.2⟩
  have hmain := restSpec_tree_sound_goal_any specs [.rad2Gt2] [] symGrp root tree Goal hchk
    (fun _ => restBoxDom_of_rat h0l hlo)
    (tBox_pos_of_ge2 hlo)
    (tBox_del_of_wide8001 h0l h0h hlo hhi)
    (fun s hs => by
      have := hlm_root s hs
      cases s with
      | gamma4 _ => exact this
      | deriv _ _ => trivial
      | gamma3f _ _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h
      | cosDih _ _ => rcases hspecs_ok _ hs with ⟨_, _, h⟩ | h <;> cases h)
    (fun x _ htg => by
      rcases htg with ⟨F, hFmem, hFpos⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, hp, _⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hFmem
        rcases hspecs_ok s hs with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨k, hkS, hFpos⟩))
        · exact Or.inr (Or.inl hFpos)
      · simp only [List.mem_singleton] at hcg; subst hcg
        exact Or.inr (Or.inr (Or.inr hcgp))
      · cases hp)
    hsymOn
    (fun _ _ _ _ hc => by cases hc)
  intro x hx hdom hgt
  rcases hmain x hx (fun _ => hdom) with ⟨k, hkS, hle⟩ | hrest
  · exact absurd (hgt k hkS) (not_lt.mpr hle)
  · exact hrest

/-! ## 3. Single-Axis Sequential Downward-Fermat Step (`cgs = [.rad2Gt2]`, `sym = .id`) -/

/-- Pins axis `k` (with `cfg.lmMask k = true`, `a k = 2`, `b k = 2 * hminus`) down to `2`
using a `.id` `rad2 > 2` tree whose DAGs are in `{.deriv k cfg, .gamma4 cfg}`! -/
theorem rad2_id_pin_step (k : Fin 6) (cfg : RestFormulaCfg)
    {a b : Fin 6 → ℝ}
    (hak : a k = 2) (hlmk : cfg.lmMask k = true)
    (hdom : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → RestCornerDom y)
    (hlm : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → ∀ i : Fin 6,
      if cfg.lmMask i then y i ≤ 2 * h0 else 2 * h0 ≤ y i)
    (specs : List RestDagSpec) (root : CBox6) (tree : RestTree)
    (hchk : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .id root tree)
    (hspecs_ok : ∀ s ∈ specs, s = .deriv k cfg ∨ s = .gamma4 cfg)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (root.lo 0) : ℝ))
    (h0h : (qrToQ (root.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (root.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (root.hi i) : ℝ) ≤ 22627417 / 8000000)
    (hlm_root : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox root).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True)
    (hsub : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → (tBox root).mem y)
    (hface : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) → y k = 2 →
      0 < restGamma4F cfg y ∨ yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2) :
    ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ b i) →
      0 < restGamma4F cfg y ∨ yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2 := by
  have hev := fermat_sym_rad2_face_eval cfg {k} .id specs root tree hchk
    (by intro p hp; rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
    (fun s hs => by rcases hspecs_ok s hs with h | h; exact Or.inl ⟨k, Finset.mem_singleton_self k, h⟩; exact Or.inr h)
    h0l h0h hlo hhi hlm_root
  have hres := pin_axis_down_left k cfg (c_const := 0) (a := a) (b := b)
    (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
    (fun y hy i => by linarith [((hdom y hy).2.2.1 i).1])
    (fun y hy => (hdom y hy).2.2.2)
    hlm
    (fun _ _ _ h => by rw [hlmk] at h; cases h)
    (fun y z hzy hyb _ hGz =>
      rad2Gt2_downward (hdom y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
        (hdom z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy i).2) hGz)
    (fun y hy hyk => by
      simpa only [add_zero] using hface y hy (by rwa [hak] at hyk))
    (fun y hy hltk => by
      have hgt : ∀ j ∈ ({k} : Finset (Fin 6)), 2 < y j := by
        intro j hj; rw [Finset.mem_singleton.mp hj]; rwa [hak] at hltk
      rcases hev y (hsub y hy) (hdom y hy) hgt with hF | ⟨j, hj, hD⟩ | hR
      · exact Or.inl (by simpa only [add_zero] using hF)
      · rw [Finset.mem_singleton.mp hj] at hD; exact Or.inr (Or.inr hD)
      · exact Or.inr (Or.inl hR))
  intro y hy
  simpa only [add_zero] using hres y hy

/-! ## 4. Universal 3-Axis `{a, b, c}` Downward-Fermat Cube (`cgs = [.rad2Gt2]`) -/

/-- Universal 3-axis `{a, b, c}` downward-Fermat cube for `0 < restGamma4F cfg ∨ rad2 > 2`
where `a, b, c : Fin 6` are distinct, `cfg.lmMask` is `true` on `{a, b, c}`, and the
cube spans `[2, 2*hminus]` on `{a, b, c}` while all other coordinates are fixed at `base`. -/
theorem fermat_cube3_rad2 (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6)
    (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h000 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → x ax2 = 2 → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h100 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax1 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h010 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 < x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax2 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → x ax2 = 2 → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax3 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → 2 < x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h101 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 < x ax2 → x ax2 ≤ 2 * hminus → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h111 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → 2 < x ax2 → x ax2 ≤ 2 * hminus →
      2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  let P : (Fin 6 → ℝ) → Prop := fun x =>
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
  have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hstep : ∀ (S : Finset (Fin 6)),
      (∀ k ∈ S, k = ax1 ∨ k = ax2 ∨ k = ax3) →
      (∀ k ∈ S, ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j : Fin 6, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) →
        x k = 2 → P x) →
      (∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j : Fin 6, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) →
        (∀ k ∈ S, 2 < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
          yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) →
      ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j : Fin 6, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) →
        P x := by
    intro S hS_sub hfaces hbulk x hfix hbox
    let lo : Fin 6 → ℝ := fun i => if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i
    let hi : Fin 6 → ℝ := fun i =>
      if i = ax1 ∨ i = ax2 ∨ i = ax3 then (if i ∈ S then 2 * hminus else 2) else base i
    have hsub_all : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, lo i ≤ z i ∧ z i ≤ hi i) →
        ∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ z i ∧
          z i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i) := fun z hz i => by
      have hzi := hz i
      by_cases h : i = ax1 ∨ i = ax2 ∨ i = ax3
      · simp only [lo, hi, h, ↓reduceIte] at hzi ⊢
        refine ⟨hzi.1, le_trans hzi.2 ?_⟩
        split_ifs <;> linarith
      · simp only [lo, hi, h, ↓reduceIte] at hzi ⊢; exact hzi
    have hfix_z : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, lo i ≤ z i ∧ z i ≤ hi i) →
        ∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → z i = base i := fun z hz i h1 h2 h3 => by
      have hn : ¬(i = ax1 ∨ i = ax2 ∨ i = ax3) := by tauto
      have hzi := hz i; simp only [lo, hi, hn, ↓reduceIte] at hzi; exact le_antisymm hzi.2 hzi.1
    have hbox_z : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, lo i ≤ z i ∧ z i ≤ hi i) →
        ∀ j : Fin 6, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ z j ∧ z j ≤ (if j ∈ S then 2 * hminus else 2) :=
      fun z hz j hj => by have hzj := hz j; simpa only [lo, hi, hj, ↓reduceIte] using hzj
    refine pos_of_downward_fermat_left (S := S) (a := lo) (b := hi)
      (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2)
      (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (lo i) (hi i))
        (fun z hz i => by linarith [((hdom_all z (hsub_all z (fun j => hz j (Set.mem_univ j)))).2.2.1 i).1])
        (fun z hz => (hdom_all z (hsub_all z (fun j => hz j (Set.mem_univ j)))).2.2.2))
      ?_ ?_ ?_ x ?_
    · intro y z hzy hyb _ hGz
      exact rad2Gt2_downward
        (hdom_all y (hsub_all y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩)))
        (hdom_all z (hsub_all z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)))
        (fun i => (hzy i).2) hGz
    · intro k hkS z hz hzk
      have hlk : lo k = 2 := by simp [lo, hS_sub k hkS]
      exact hfaces k hkS z (hfix_z z hz) (hbox_z z hz) (by rwa [hlk] at hzk)
    · intro z hz hgt
      have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by
        have hlk : lo k = 2 := by simp [lo, hS_sub k hkS]
        have := hgt k hkS; rwa [hlk] at this
      rcases hbulk z (hfix_z z hz) (hbox_z z hz) hgt2 with hF | ⟨k, hkS, hD⟩ | hR
      · exact Or.inl hF
      · right; right
        have hlmk : cfg.lmMask k = true := by
          rcases hS_sub k hkS with rfl | rfl | rfl
          · exact hlm123.1
          · exact hlm123.2.1
          · exact hlm123.2.2
        have hdz := hdom_all z (hsub_all z hz)
        refine ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z), ?_, ?_⟩
        · exact restGamma4F_hasDerivWithinAt_axis k cfg z
            (fun i => by linarith [(hdz.2.2.1 i).1]) hdz.2.2.2
            (hlm_all z (hsub_all z hz)) (fun h => by rw [hlmk] at h; cases h)
        · exact div_pos hD (Real.sqrt_pos.mpr hdz.2.2.2)
      · exact Or.inr (Or.inl hR)
    · intro i
      by_cases h : i = ax1 ∨ i = ax2 ∨ i = ax3
      · simp only [lo, hi, h, ↓reduceIte]; exact hbox i h
      · simp only [lo, hi, h, ↓reduceIte]
        have hi_eq : x i = base i := hfix i (by tauto) (by tauto) (by tauto)
        exact ⟨le_of_eq hi_eq.symm, le_of_eq hi_eq⟩
  -- Layer 1: 1D edges {ax1}, {ax2}, {ax3}
  have e1 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → x ax3 = 2 → P x := by
    intro x hfix h1l h1h h2e h3e
    refine hstep {ax1} (by intro k hk; simp at hk; exact Or.inl hk)
      (fun k hk z hfz hbz hzk => by
        simp at hk; subst hk
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp [h12.symm] at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp [h13.symm] at hz3
        exact h000 z hfz hzk (le_antisymm hz2.2 hz2.1) (le_antisymm hz3.2 hz3.1))
      (fun z hfz hbz hgt => by
        have hz1 := hbz ax1 (Or.inl rfl); simp at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp [h12.symm] at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp [h13.symm] at hz3
        rcases h100 z hfz (hgt ax1 (by simp)) hz1.2 (le_antisymm hz2.2 hz2.1) (le_antisymm hz3.2 hz3.1) with hF | hD | hR
        · exact Or.inl hF
        · exact Or.inr (Or.inl ⟨ax1, by simp, hD⟩)
        · exact Or.inr (Or.inr hR))
      x hfix (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · simpa using ⟨h1l, h1h⟩
        · simp [h12.symm, h2e]
        · simp [h13.symm, h3e])
  have e2 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → P x := by
    intro x hfix h1e h2l h2h h3e
    refine hstep {ax2} (by intro k hk; simp at hk; exact Or.inr (Or.inl hk))
      (fun k hk z hfz hbz hzk => by
        simp at hk; subst hk
        have hz1 := hbz ax1 (Or.inl rfl); simp [h12] at hz1
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp [h23.symm] at hz3
        exact h000 z hfz (le_antisymm hz1.2 hz1.1) hzk (le_antisymm hz3.2 hz3.1))
      (fun z hfz hbz hgt => by
        have hz1 := hbz ax1 (Or.inl rfl); simp [h12] at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp [h23.symm] at hz3
        rcases h010 z hfz (le_antisymm hz1.2 hz1.1) (hgt ax2 (by simp)) hz2.2 (le_antisymm hz3.2 hz3.1) with hF | hD | hR
        · exact Or.inl hF
        · exact Or.inr (Or.inl ⟨ax2, by simp, hD⟩)
        · exact Or.inr (Or.inr hR))
      x hfix (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · simp [h12, h1e]
        · simpa using ⟨h2l, h2h⟩
        · simp [h23.symm, h3e])
  have e3 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → P x := by
    intro x hfix h1e h2e h3l h3h
    refine hstep {ax3} (by intro k hk; simp at hk; exact Or.inr (Or.inr hk))
      (fun k hk z hfz hbz hzk => by
        simp at hk; subst hk
        have hz1 := hbz ax1 (Or.inl rfl); simp [h13] at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp [h23] at hz2
        exact h000 z hfz (le_antisymm hz1.2 hz1.1) (le_antisymm hz2.2 hz2.1) hzk)
      (fun z hfz hbz hgt => by
        have hz1 := hbz ax1 (Or.inl rfl); simp [h13] at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp [h23] at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp at hz3
        rcases h001 z hfz (le_antisymm hz1.2 hz1.1) (le_antisymm hz2.2 hz2.1) (hgt ax3 (by simp)) hz3.2 with hF | hD | hR
        · exact Or.inl hF
        · exact Or.inr (Or.inl ⟨ax3, by simp, hD⟩)
        · exact Or.inr (Or.inr hR))
      x hfix (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · simp [h13, h1e]
        · simp [h23, h2e]
        · simpa using ⟨h3l, h3h⟩)
  -- Layer 2: 2D faces {ax1, ax2}, {ax1, ax3}, {ax2, ax3}
  have f12 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → P x := by
    intro x hfix h1l h1h h2l h2h h3e
    refine hstep {ax1, ax2} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> tauto)
      (fun k hk z hfz hbz hzk => by
        have hz1 := hbz ax1 (Or.inl rfl); simp at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp [h13.symm, h23.symm] at hz3
        simp at hk; rcases hk with rfl | rfl
        · exact e2 z hfz hzk hz2.1 hz2.2 (le_antisymm hz3.2 hz3.1)
        · exact e1 z hfz hz1.1 hz1.2 hzk (le_antisymm hz3.2 hz3.1))
      (fun z hfz hbz hgt => by
        have hz1 := hbz ax1 (Or.inl rfl); simp at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp [h13.symm, h23.symm] at hz3
        exact h110 z hfz (hgt ax1 (by simp)) hz1.2 (hgt ax2 (by simp)) hz2.2 (le_antisymm hz3.2 hz3.1))
      x hfix (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · simpa using ⟨h1l, h1h⟩
        · simpa using ⟨h2l, h2h⟩
        · simp [h13.symm, h23.symm, h3e])
  have f13 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → P x := by
    intro x hfix h1l h1h h2e h3l h3h
    refine hstep {ax1, ax3} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> tauto)
      (fun k hk z hfz hbz hzk => by
        have hz1 := hbz ax1 (Or.inl rfl); simp at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp [h12.symm, h23] at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp at hz3
        simp at hk; rcases hk with rfl | rfl
        · exact e3 z hfz hzk (le_antisymm hz2.2 hz2.1) hz3.1 hz3.2
        · exact e1 z hfz hz1.1 hz1.2 (le_antisymm hz2.2 hz2.1) hzk)
      (fun z hfz hbz hgt => by
        have hz1 := hbz ax1 (Or.inl rfl); simp at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp [h12.symm, h23] at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp at hz3
        exact h101 z hfz (hgt ax1 (by simp)) hz1.2 (le_antisymm hz2.2 hz2.1) (hgt ax3 (by simp)) hz3.2)
      x hfix (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · simpa using ⟨h1l, h1h⟩
        · simp [h12.symm, h23, h2e]
        · simpa using ⟨h3l, h3h⟩)
  have f23 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → P x := by
    intro x hfix h1e h2l h2h h3l h3h
    refine hstep {ax2, ax3} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> tauto)
      (fun k hk z hfz hbz hzk => by
        have hz1 := hbz ax1 (Or.inl rfl); simp [h12, h13] at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp at hz3
        simp at hk; rcases hk with rfl | rfl
        · exact e3 z hfz (le_antisymm hz1.2 hz1.1) hzk hz3.1 hz3.2
        · exact e2 z hfz (le_antisymm hz1.2 hz1.1) hz2.1 hz2.2 hzk)
      (fun z hfz hbz hgt => by
        have hz1 := hbz ax1 (Or.inl rfl); simp [h12, h13] at hz1
        have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp at hz2
        have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp at hz3
        exact h011 z hfz (le_antisymm hz1.2 hz1.1) (hgt ax2 (by simp)) hz2.2 (hgt ax3 (by simp)) hz3.2)
      x hfix (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · simp [h12, h13, h1e]
        · simpa using ⟨h2l, h2h⟩
        · simpa using ⟨h3l, h3h⟩)
  -- Layer 3: full 3D cube {ax1, ax2, ax3}
  intro x hfix h1l h1h h2l h2h h3l h3h
  refine hstep {ax1, ax2, ax3} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> tauto)
    (fun k hk z hfz hbz hzk => by
      have hz1 := hbz ax1 (Or.inl rfl); simp at hz1
      have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp at hz2
      have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp at hz3
      simp at hk; rcases hk with rfl | rfl | rfl
      · exact f23 z hfz hzk hz2.1 hz2.2 hz3.1 hz3.2
      · exact f13 z hfz hz1.1 hz1.2 hzk hz3.1 hz3.2
      · exact f12 z hfz hz1.1 hz1.2 hz2.1 hz2.2 hzk)
    (fun z hfz hbz hgt => by
      have hz1 := hbz ax1 (Or.inl rfl); simp at hz1
      have hz2 := hbz ax2 (Or.inr (Or.inl rfl)); simp at hz2
      have hz3 := hbz ax3 (Or.inr (Or.inr rfl)); simp at hz3
      exact h111 z hfz (hgt ax1 (by simp)) hz1.2 (hgt ax2 (by simp)) hz2.2 (hgt ax3 (by simp)) hz3.2)
    x hfix (fun j hj => by
      rcases hj with rfl | rfl | rfl
      · simpa using ⟨h1l, h1h⟩
      · simpa using ⟨h2l, h2h⟩
      · simpa using ⟨h3l, h3h⟩)

/-! ## 5. 5-Wing `{1, 2, 3, 4, 5}` `V4` Downward-Fermat Cascade (`cgs = []`) -/

/-- Universal 5-wing `{1, 2, 3, 4, 5}` `V4` Downward-Fermat cascade (used by `BIXPCGW9455898160`).
The `y4 = 2` face is handled by `v4_fermat_cascade_4` (`7` faces), and the `y4 > 2` half
adds the `7` `y4`-free orbit representatives:
`p2356 (S={3})`, `p235 (S={3,5})`, `p23 (S={3,4,5})`, `p25 (S={2,3,5})`, `p26 (S={2,3,4})`,
`p2 (S={2,3,4,5})`, `pnone (S={1,2,3,4,5})`. -/
theorem v4_fermat_cascade_5 (cfg : RestFormulaCfg) (y1 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hy4eq2 : ∀ y2 y3 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 y6))
    (hp2356 : ∀ y4, 2 < y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2))
    (hp235 : ∀ y4 y6, 2 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨
      (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6)))
    (hp23 : ∀ y4 y5 y6, 2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) ∨
      (∃ k ∈ ({3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)))
    (hp25 : ∀ y3 y4 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) ∨
      (∃ k ∈ ({2, 3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)))
    (hp26 : ∀ y3 y4 y5, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) ∨
      (∃ k ∈ ({2, 3, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)))
    (hp2 : ∀ y3 y4 y5 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus →
      2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)))
    (hpnone : ∀ y2 y3 y4 y5 y6, 2 < y2 → y2 ≤ 2 * hminus → 2 < y3 → y3 ≤ 2 * hminus →
      2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6))) :
    ∀ y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) := by
  have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, 0 < restGamma4F cfg (permAct p x) → 0 < restGamma4F cfg x := fun p hp x h => by
    rwa [restGamma4F_perm_V4 cfg p hp x] at h
  have hrun : ∀ (S : Finset (Fin 6)),
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) →
      (∀ k ∈ S, ∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 2 ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else 2)) →
        x k = 2 → 0 < restGamma4F cfg x) →
      (∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 2 ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else 2)) →
        (∀ k ∈ S, 2 < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x)) →
      ∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 2 ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else 2)) →
        0 < restGamma4F cfg x := by
    intro S hS_sub hfaces hbulk x hx0 hbox
    let lo : Fin 6 → ℝ := fun i => if i = 0 then y1 else 2
    let hi : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then 2 * hminus else 2
    have hdom_z : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, lo i ≤ z i ∧ z i ≤ hi i) → RestCornerDom z := fun z hz => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
      refine restCornerDom_of_bounds (by linarith) (by linarith) (fun i => ?_)
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨by linarith [hz0], by linarith [hz0, two_hplus_le_sqrt8, two_hplus_eq]⟩
      · have hzi := hz i; simp only [lo, hi, hi0, ↓reduceIte] at hzi
        exact ⟨hzi.1, le_trans hzi.2 (by split_ifs <;> linarith [two_hminus_le_sqrt8, nb17_two_hminus_bounds.1])⟩
    have hlm_z : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, lo i ≤ z i ∧ z i ≤ hi i) →
        ∀ i : Fin 6, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun z hz i => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · rwa [hz0]
      · simp only [hlm_w.1, ↓reduceIte]; have hzi := (hz 1).2; simp only [hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.1, ↓reduceIte]; have hzi := (hz 2).2; simp only [hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.2.1, ↓reduceIte]; have hzi := (hz 3).2; simp only [hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.2.2.1, ↓reduceIte]; have hzi := (hz 4).2; simp only [hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.2.2.2, ↓reduceIte]; have hzi := (hz 5).2; simp only [hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
    have hres := pos_of_downward_fermat_left (S := S) (a := lo) (b := hi) (G := fun _ => False)
      (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (lo i) (hi i))
        (fun z hz i => by linarith [((hdom_z z (fun j => hz j (Set.mem_univ j))).2.2.1 i).1])
        (fun z hz => (hdom_z z (fun j => hz j (Set.mem_univ j))).2.2.2))
      (fun _ _ _ _ _ h => False.elim h)
      (fun k hkS z hz hzk => by
        have hlk : lo k = 2 := by rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl <;> rfl
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
        exact Or.inl (hfaces k hkS z hz0 (fun i hi' => by
          have hi0 : i ≠ 0 := by fin_cases i <;> simp at hi' ⊢
          simpa [lo, hi, hi0] using hz i) (by rwa [hlk] at hzk)))
      (fun z hz hgt => by
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz 0).1)
        have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by
          have hlk : lo k = 2 := by rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl <;> rfl
          have := hgt k hkS; rwa [hlk] at this
        rcases hbulk z hz0 (fun i hi' => by
          have hi0 : i ≠ 0 := by fin_cases i <;> simp at hi' ⊢
          simpa [lo, hi, hi0] using hz i) hgt2 with hF | ⟨k, hkS, hD⟩
        · exact Or.inl hF
        · right; right
          have hlmk : cfg.lmMask k = true := by
            rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl
            · exact hlm_w.1
            · exact hlm_w.2.1
            · exact hlm_w.2.2.1
            · exact hlm_w.2.2.2.1
            · exact hlm_w.2.2.2.2
          have hdz := hdom_z z hz
          refine ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z), ?_, ?_⟩
          · exact restGamma4F_hasDerivWithinAt_axis k cfg z
              (fun i => by linarith [(hdz.2.2.1 i).1]) hdz.2.2.2
              (hlm_z z hz) (fun h => by rw [hlmk] at h; cases h)
          · exact div_pos hD (Real.sqrt_pos.mpr hdz.2.2.2))
      x (fun i => by
        by_cases hi0 : i = 0
        · subst hi0; simp [lo, hi, hx0]
        · have hi_mem : i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)) := by
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hi0
            all_goals decide
          simpa [lo, hi, hi0] using hbox i hi_mem)
    rcases hres with hF | hFalse
    · exact hF
    · exact False.elim hFalse
  have hvec : ∀ z : Fin 6 → ℝ, z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z => by
    funext i; fin_cases i <;> rfl
  -- Layer 1: S = {3}
  have c3 : ∀ y4, 2 ≤ y4 → y4 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) := by
    intro y4 h4l h4h
    refine hrun {3} (by intro k hk; simp at hk; exact Or.inr (Or.inr (Or.inl hk)))
      (fun k hk z hz0 hbz hzk => by
        simp at hk; subst hk
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, hzk, le_antisymm h4.2 h4.1, le_antisymm h5.2 h5.1]
        exact hy4eq2 2 2 2 2 le_rfl h2m le_rfl h2m le_rfl h2m le_rfl h2m)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3
        have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1, le_antisymm h5.2 h5.1]
        rcases hp2356 (z 3) (hgt 3 (by simp)) h3.2 with hF | hD
        · exact Or.inl hF
        · exact Or.inr ⟨3, by simp, hD⟩)
      (vec6 y1 2 2 y4 2 2) rfl (fun i hi => by
        fin_cases i <;> simp at hi <;> simp [vec6, h4l, h4h])
  -- Layer 2: S = {3, 5} and its V4 orbit ({3,4}, {3,2}, {3,1})
  have c35 : ∀ y4 y6, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) := by
    intro y4 y6 h4l h4h h6l h6h
    refine hrun {3, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> tauto)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3
        have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
        simp at hk; rcases hk with rfl | rfl
        · rw [hzk]; exact hy4eq2 2 2 2 (z 5) le_rfl h2m le_rfl h2m le_rfl h2m h5.1 h5.2
        · rw [hzk]; exact c3 (z 3) h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3
        have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
        exact hp235 (z 3) (z 5) (hgt 3 (by simp)) h3.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 2 y4 2 y6) rfl (fun i hi => by
        fin_cases i <;> simp at hi <;> simp [vec6, h4l, h4h, h6l, h6h])
  have c34 : ∀ y4 y5, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 2) := fun y4 y5 h4l h4h h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) (vec6 y1 2 2 y4 y5 2) (by
      have heq : permAct cOxIdx1 (vec6 y1 2 2 y4 y5 2) = vec6 y1 2 2 y4 2 y5 := by
        funext i; fin_cases i <;> rfl
      rw [heq]; exact c35 y4 y5 h4l h4h h5l h5h)
  have c23 : ∀ y3 y4, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 2) := fun y3 y4 h3l h3h h4l h4h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 2 y3 y4 2 2) (by
      have heq : permAct cOxIdx2 (vec6 y1 2 y3 y4 2 2) = vec6 y1 2 2 y4 2 y3 := by
        funext i; fin_cases i <;> rfl
      rw [heq]; exact c35 y4 y3 h4l h4h h3l h3h)
  -- Layer 3: S = {3,4,5}, {2,3,5}, {2,3,4} and their V4 orbits
  have c345 : ∀ y4 y5 y6, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) := by
    intro y4 y5 y6 h4l h4h h5l h5h h6l h6h
    refine hrun {3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> tauto)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact hy4eq2 2 2 (z 4) (z 5) le_rfl h2m le_rfl h2m h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        exact hp23 (z 3) (z 4) (z 5) (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 2 y4 y5 y6) rfl (fun i hi => by
        fin_cases i <;> simp at hi <;> simp [vec6, h4l, h4h, h5l, h5h, h6l, h6h])
  have c235 : ∀ y3 y4 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) := by
    intro y3 y4 y6 h3l h3h h4l h4h h6l h6h
    refine hrun {2, 3, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> tauto)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact hy4eq2 2 (z 2) 2 (z 5) le_rfl h2m h2.1 h2.2 le_rfl h2m h5.1 h5.2
        · rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        exact hp25 (z 2) (z 3) (z 5) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 y3 y4 2 y6) rfl (fun i hi => by
        fin_cases i <;> simp at hi <;> simp [vec6, h3l, h3h, h4l, h4h, h6l, h6h])
  have c234 : ∀ y3 y4 y5, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) := by
    intro y3 y4 y5 h3l h3h h4l h4h h5l h5h
    refine hrun {2, 3, 4} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> tauto)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2
        · rw [hzk]; exact hy4eq2 2 (z 2) (z 4) 2 le_rfl h2m h2.1 h2.2 h4.1 h4.2 le_rfl h2m
        · rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        exact hp26 (z 2) (z 3) (z 4) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2)
      (vec6 y1 2 y3 y4 y5 2) rfl (fun i hi => by
        fin_cases i <;> simp at hi <;> simp [vec6, h3l, h3h, h4l, h4h, h5l, h5h])
  -- Layer 4: S = {2,3,4,5} and its V4 orbit (any one wing = 2)
  have c2345 : ∀ y3 y4 y5 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) := by
    intro y3 y4 y5 y6 h3l h3h h4l h4h h5l h5h h6l h6h
    refine hrun {2, 3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> tauto)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1]
        simp at hk; rcases hk with rfl | rfl | rfl | rfl
        · rw [hzk]; exact c345 (z 3) (z 4) (z 5) h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact hy4eq2 2 (z 2) (z 4) (z 5) le_rfl h2m h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact c235 (z 2) (z 3) (z 5) h2.1 h2.2 h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact c234 (z 2) (z 3) (z 4) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
        have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1]
        exact hp2 (z 2) (z 3) (z 4) (z 5) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 y3 y4 y5 y6) rfl (fun i hi => by
        fin_cases i <;> simp at hi <;> simp [vec6, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h])
  -- Layer 5: full 5-wing {1,2,3,4,5}
  intro y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  refine hrun {1, 2, 3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> tauto)
    (fun k hk z hz0 hbz hzk => by
      have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
      have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
      rw [hvec z, hz0]
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [hzk]; exact c2345 (z 2) (z 3) (z 4) (z 5) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
      · rw [hzk]
        refine hP_v4 cOxIdx1 (Or.inl rfl) (vec6 y1 (z 1) 2 (z 3) (z 4) (z 5)) (by
          have heq : permAct cOxIdx1 (vec6 y1 (z 1) 2 (z 3) (z 4) (z 5)) = vec6 y1 2 (z 1) (z 3) (z 5) (z 4) := by
            funext i; fin_cases i <;> rfl
          rw [heq]; exact c2345 (z 1) (z 3) (z 5) (z 4) h1.1 h1.2 h3.1 h3.2 h5.1 h5.2 h4.1 h4.2)
      · rw [hzk]; exact hy4eq2 (z 1) (z 2) (z 4) (z 5) h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
      · rw [hzk]
        refine hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) (vec6 y1 (z 1) (z 2) (z 3) 2 (z 5)) (by
          have heq : permAct cOxIdx2 (vec6 y1 (z 1) (z 2) (z 3) 2 (z 5)) = vec6 y1 2 (z 5) (z 3) (z 1) (z 2) := by
            funext i; fin_cases i <;> rfl
          rw [heq]; exact c2345 (z 5) (z 3) (z 1) (z 2) h5.1 h5.2 h3.1 h3.2 h1.1 h1.2 h2.1 h2.2)
      · rw [hzk]
        refine hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 (z 1) (z 2) (z 3) (z 4) 2) (by
          have heq : permAct cOxIdx3 (vec6 y1 (z 1) (z 2) (z 3) (z 4) 2) = vec6 y1 2 (z 4) (z 3) (z 2) (z 1) := by
            funext i; fin_cases i <;> rfl
          rw [heq]; exact c2345 (z 4) (z 3) (z 2) (z 1) h4.1 h4.2 h3.1 h3.2 h2.1 h2.2 h1.1 h1.2))
    (fun z hz0 hbz hgt => by
      have h1 := hbz 1 (by decide); simp at h1; have h2 := hbz 2 (by decide); simp at h2
      have h3 := hbz 3 (by decide); simp at h3; have h4 := hbz 4 (by decide); simp at h4; have h5 := hbz 5 (by decide); simp at h5
      rw [hvec z, hz0]
      exact hpnone (z 1) (z 2) (z 3) (z 4) (z 5) (hgt 1 (by simp)) h1.2 (hgt 2 (by simp)) h2.2
        (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp)) h5.2)
    (vec6 y1 y2 y3 y4 y5 y6) rfl (fun i hi => by
      fin_cases i <;> simp at hi <;> simp [vec6, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h])

end Kepler.Nli.RestCompact.CombinatorsW0
