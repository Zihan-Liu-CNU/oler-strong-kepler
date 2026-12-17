/-
Kepler.Nli.RestCompact.CloseW0B — Unconditional True-Standard-Three Closure
of W0 Group B (12 `Rest` debts: 7 active cert packs + 5 L0 symmetry closures):

Active (7):
1. `nliRestQITNPEA1_2_0`
2. `nliRestQITNPEA1_1_0`
3. `nliRestQITNPEA1_1_1`
4. `nliRestZTGIJCF4_1_0_0_0`
5. `nliRestZTGIJCF4_1_1_0_0`
6. `nliRestZTGIJCF4_0_0_1_1`
7. `nliRestZTGIJCF4_1_0_0_1`

L0 (5):
8. `nliRestGLFVCVK4y4crit`
9. `nliRestZTGIJCF4_0_0_0_1`
10. `nliRestZTGIJCF4_0_0_1_0`
11. `nliRestZTGIJCF4_0_1_0_1`
12. `nliRestZTGIJCF4_0_1_1_0`

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.CombinatorsW0
public import Kepler.Nli.Certs.RestCompact.Shards.nliRestQITNPEA1_1_1
public import Kepler.Nli.Certs.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_0

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW0B

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 400000

/-! ## 0. Shared Helpers for Sequential 1D Chains & 3-Axis Cubes (`cgs = [.rad2Gt2]`) -/

private theorem two_le_two_hminus : (2 : ℝ) ≤ 2 * hminus := by
  linarith [nb17_two_hminus_bounds.1]

/-- Universal box-bound checker for `CBox6` with `y1 ∈ [2.4635, 2.6508]` and `y_i ∈ [2, 22627417/8000000]`. -/
def BoxOK (b : CBox6) : Prop :=
  (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ) ∧
  (qrToQ (b.hi 0) : ℝ) ≤ 2.6508 ∧
  (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) ∧
  (∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 22627417 / 8000000)

/-- Universal `lmMask` checker on a `CBox6`. -/
def BoxLmOK (cfg : RestFormulaCfg) (b : CBox6) : Prop :=
  ∀ x : Fin 6 → ℝ, (tBox b).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i

theorem boxOK_of_decide (b : CBox6)
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ))
    (h0h : (qrToQ (b.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 22627417 / 8000000) : BoxOK b :=
  ⟨h0l, h0h, hlo, hhi⟩

theorem eval_gamma4_sym_rad2 (cfg : RestFormulaCfg) (sym : SymGroupKind)
    (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2] [] sym b t)
    (hb : BoxOK b) (hlm : BoxLmOK cfg b)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hdom : RestCornerDom x) :
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hsym : SymInvariant sym (RestTreeGoal [restGamma4F cfg] [.rad2Gt2] []) := by
    have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
        ∀ z : Fin 6 → ℝ, RestTreeGoal [restGamma4F cfg] [.rad2Gt2] [] (permAct p z) →
          RestTreeGoal [restGamma4F cfg] [.rad2Gt2] [] z := fun p hp z hz => by
      rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF
        exact Or.inl ⟨restGamma4F cfg, List.mem_singleton.mpr rfl,
          by rwa [restGamma4F_perm_V4 cfg p hp z] at hFp⟩
      · simp only [List.mem_singleton] at hcg; subst hcg
        exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl,
          by dsimp only [cornerGuardProp] at hcgp ⊢; rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
      · cases ho
    cases sym with
    | id => trivial
    | v4 => exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
    | z2_12_45 => exact hp cOxIdx1 (Or.inl rfl)
    | z2_14_25 => exact hp cOxIdx2 (Or.inr (Or.inl rfl))
    | z2_15_24 => exact hp cOxIdx3 (Or.inr (Or.inr rfl))
  have h := gamma4_tree_sound_any cfg [.rad2Gt2] [] sym b t hok
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2) hlm hsym x hx (fun _ => hdom)
  rcases h with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl hFp
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

/-- 1-axis pinning helper for a fixed base point `x`: pins axis `k` down from `[2, 2*hminus]` to `2`
keeping all other coordinates fixed at `x`. -/
private theorem pin_one_id (cfg : RestFormulaCfg) (k : Fin 6) (hlmk : cfg.lmMask k = true)
    (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b t)
    (hs : ∀ s ∈ specs, s = .deriv k cfg ∨ s = .gamma4 cfg)
    (hb : BoxOK b) (hlm_b : BoxLmOK cfg b)
    (x : Fin 6 → ℝ) (hxk : 2 ≤ x k ∧ x k ≤ 2 * hminus)
    (hdom_line : ∀ v, 2 ≤ v → v ≤ 2 * hminus → RestCornerDom (Function.update x k v))
    (hlm_line : ∀ v, 2 ≤ v → v ≤ 2 * hminus → ∀ i : Fin 6,
      if cfg.lmMask i then Function.update x k v i ≤ 2 * h0 else 2 * h0 ≤ Function.update x k v i)
    (hsub_line : ∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b).mem (Function.update x k v))
    (hface : 0 < restGamma4F cfg (Function.update x k 2) ∨
      yOfX rad2X (Function.update x k 2 0) (Function.update x k 2 1) (Function.update x k 2 2)
        (Function.update x k 2 3) (Function.update x k 2 4) (Function.update x k 2 5) > 2) :
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  let a : Fin 6 → ℝ := Function.update x k 2
  let hi : Fin 6 → ℝ := Function.update x k (2 * hminus)
  have hupd : ∀ y : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ y i ∧ y i ≤ hi i) → y = Function.update x k (y k) := by
    intro y hy; funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp only [Function.update_of_ne hik]
      have h1 := (hy i).1; have h2 := (hy i).2
      simp only [a, hi, Function.update_of_ne hik] at h1 h2
      exact le_antisymm h2 h1
  have hres := rad2_id_pin_step k cfg (a := a) (b := hi) (by simp [a]) hlmk
    (fun y hy => by rw [hupd y hy]; exact hdom_line (y k) (by simpa [a] using (hy k).1) (by simpa [hi] using (hy k).2))
    (fun y hy => by rw [hupd y hy]; exact hlm_line (y k) (by simpa [a] using (hy k).1) (by simpa [hi] using (hy k).2))
    specs b t hok hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    (fun s hsm => by rcases hs s hsm with rfl | rfl; trivial; exact hlm_b)
    (fun y hy => by rw [hupd y hy]; exact hsub_line (y k) (by simpa [a] using (hy k).1) (by simpa [hi] using (hy k).2))
    (fun y hy hyk => by rw [hupd y hy, hyk]; exact hface)
    x (fun i => by
      by_cases hik : i = k
      · subst hik; simpa [a, hi] using hxk
      · simp [a, hi, Function.update_of_ne hik])
  exact hres

/-- Universal 3-axis `.id` cube band closer (8 trees, `cgs = [.rad2Gt2]`, `sym = .id`). -/
theorem close_cube3_id_band (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6)
    (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    -- 8 trees: 000, 100, 010, 001, 110, 101, 011, 111
    (b000 : CBox6) (t000 : RestTree)
    (ok000 : checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2] [] .id b000 t000)
    (hb000 : BoxOK b000) (hlm000 : BoxLmOK cfg b000)
    (hsub000 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 = 2 → x ax2 = 2 → x ax3 = 2 → (tBox b000).mem x)
    (s100 : List RestDagSpec) (b100 : CBox6) (t100 : RestTree)
    (ok100 : checkRestTreeAny (s100.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b100 t100)
    (hs100 : ∀ s ∈ s100, (∃ k ∈ ({ax1} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb100 : BoxOK b100) (hlm100 : BoxLmOK cfg b100)
    (hsub100 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → x ax3 = 2 → (tBox b100).mem x)
    (s010 : List RestDagSpec) (b010 : CBox6) (t010 : RestTree)
    (ok010 : checkRestTreeAny (s010.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b010 t010)
    (hs010 : ∀ s ∈ s010, (∃ k ∈ ({ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb010 : BoxOK b010) (hlm010 : BoxLmOK cfg b010)
    (hsub010 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b010).mem x)
    (s001 : List RestDagSpec) (b001 : CBox6) (t001 : RestTree)
    (ok001 : checkRestTreeAny (s001.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b001 t001)
    (hs001 : ∀ s ∈ s001, (∃ k ∈ ({ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb001 : BoxOK b001) (hlm001 : BoxLmOK cfg b001)
    (hsub001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 = 2 → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b001).mem x)
    (s110 : List RestDagSpec) (b110 : CBox6) (t110 : RestTree)
    (ok110 : checkRestTreeAny (s110.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b110 t110)
    (hs110 : ∀ s ∈ s110, (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb110 : BoxOK b110) (hlm110 : BoxLmOK cfg b110)
    (hsub110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b110).mem x)
    (s101 : List RestDagSpec) (b101 : CBox6) (t101 : RestTree)
    (ok101 : checkRestTreeAny (s101.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b101 t101)
    (hs101 : ∀ s ∈ s101, (∃ k ∈ ({ax1, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb101 : BoxOK b101) (hlm101 : BoxLmOK cfg b101)
    (hsub101 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b101).mem x)
    (s011 : List RestDagSpec) (b011 : CBox6) (t011 : RestTree)
    (ok011 : checkRestTreeAny (s011.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b011 t011)
    (hs011 : ∀ s ∈ s011, (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb011 : BoxOK b011) (hlm011 : BoxLmOK cfg b011)
    (hsub011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b011).mem x)
    (s111 : List RestDagSpec) (b111 : CBox6) (t111 : RestTree)
    (ok111 : checkRestTreeAny (s111.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b111 t111)
    (hs111 : ∀ s ∈ s111, (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb111 : BoxOK b111) (hlm111 : BoxLmOK cfg b111)
    (hsub111 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b111).mem x) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hdom_pt : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus → RestCornerDom x := fun x hfix h1l h1h h2l h2h h3l h3h =>
    hdom_all x (fun i => by
      by_cases h1 : i = ax1; · subst h1; simp [h1l, h1h]
      by_cases h2 : i = ax2; · subst h2; simp [h2l, h2h]
      by_cases h3 : i = ax3; · subst h3; simp [h3l, h3h]
      have heq := hfix i h1 h2 h3; simp [h1, h2, h3, heq])
  have hev := fun (S : Finset (Fin 6)) (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
      (hok : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .id b t)
      (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
      (hb : BoxOK b) (hlm : BoxLmOK cfg b) =>
    fermat_sym_rad2_face_eval cfg S .id specs b t hok
      (by intro p hp; rcases hp with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
      hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      (fun s hsm => by rcases hs s hsm with ⟨_, _, rfl⟩ | rfl; trivial; exact hlm)
  refine fermat_cube3_rad2 cfg ax1 ax2 ax3 h12 h13 h23 hlm123 base hdom_all hlm_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hfix h1 h2 h3
    exact eval_gamma4_sym_rad2 cfg .id b000 t000 ok000 hb000 hlm000 x (hsub000 x hfix h1 h2 h3)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]))
  · intro x hfix h1l h1h h2 h3
    rcases hev {ax1} s100 b100 t100 ok100 hs100 hb100 hlm100 x
      (hsub100 x hfix (le_of_lt h1l) h1h h2 h3)
      (hdom_pt x hfix (le_of_lt h1l) h1h (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]))
      (by intro k hk; simp at hk; subst hk; exact h1l) with hF | ⟨k, hk, hD⟩ | hR
    · exact Or.inl hF
    · simp at hk; subst hk; exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr hR)
  · intro x hfix h1 h2l h2h h3
    rcases hev {ax2} s010 b010 t010 ok010 hs010 hb010 hlm010 x
      (hsub010 x hfix h1 (le_of_lt h2l) h2h h3)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h2l) h2h (by linarith) (by linarith [two_le_two_hminus]))
      (by intro k hk; simp at hk; subst hk; exact h2l) with hF | ⟨k, hk, hD⟩ | hR
    · exact Or.inl hF
    · simp at hk; subst hk; exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr hR)
  · intro x hfix h1 h2 h3l h3h
    rcases hev {ax3} s001 b001 t001 ok001 hs001 hb001 hlm001 x
      (hsub001 x hfix h1 h2 (le_of_lt h3l) h3h)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h3l) h3h)
      (by intro k hk; simp at hk; subst hk; exact h3l) with hF | ⟨k, hk, hD⟩ | hR
    · exact Or.inl hF
    · simp at hk; subst hk; exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr hR)
  · intro x hfix h1l h1h h2l h2h h3
    exact hev {ax1, ax2} s110 b110 t110 ok110 hs110 hb110 hlm110 x
      (hsub110 x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h h3)
      (hdom_pt x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h (by linarith) (by linarith [two_le_two_hminus]))
      (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x hfix h1l h1h h2 h3l h3h
    exact hev {ax1, ax3} s101 b101 t101 ok101 hs101 hb101 hlm101 x
      (hsub101 x hfix (le_of_lt h1l) h1h h2 (le_of_lt h3l) h3h)
      (hdom_pt x hfix (le_of_lt h1l) h1h (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h3l) h3h)
      (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x hfix h1 h2l h2h h3l h3h
    exact hev {ax2, ax3} s011 b011 t011 ok011 hs011 hb011 hlm011 x
      (hsub011 x hfix h1 (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
  · intro x hfix h1l h1h h2l h2h h3l h3h
    exact hev {ax1, ax2, ax3} s111 b111 t111 ok111 hs111 hb111 hlm111 x
      (hsub111 x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (hdom_pt x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption)

/-- Universal 3-axis `Z2`-symmetric cube band closer (6 trees, `cgs = [.rad2Gt2]`):
`p ∈ {cOxIdx1, cOxIdx2}` swaps `ax1 ↔ ax2` and fixes `ax3` (and preserves `base`'s box!). -/
theorem close_cube3_z2_band (cfg : RestFormulaCfg)
    (sym : SymGroupKind) (p : Fin 6 → Fin 6)
    (hp_sym : (sym = .z2_12_45 ∧ p = cOxIdx1) ∨ (sym = .z2_14_25 ∧ p = cOxIdx2))
    (ax1 ax2 ax3 : Fin 6)
    (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hp_ax : p ax1 = ax2 ∧ p ax2 = ax1 ∧ p ax3 = ax3)
    (hlm_p : ∀ i : Fin 6, cfg.lmMask (p i) = cfg.lmMask i)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    -- 6 orbit-representative trees: 000, 010 (p24/p25), 001 (p23/p24?), 110 (p4), 011 (p2), 111 (pnone)
    -- Wait: in our certs:
    --   000 = fbase (S=∅)
    --   010 = S={ax2} (p_ax1_ax3)
    --   001 = S={ax3} (p_ax1_ax2)
    --   110 = S={ax1, ax2} (p_ax3)
    --   011 = S={ax2, ax3} (p_ax1)
    --   111 = S={ax1, ax2, ax3} (pnone)
    -- (and S={ax1} is mirror of S={ax2} via p; S={ax1,ax3} is mirror of S={ax2,ax3} via p!)
    (b000 : CBox6) (t000 : RestTree)
    (ok000 : checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2] [] sym b000 t000)
    (hb000 : BoxOK b000) (hlm000 : BoxLmOK cfg b000)
    (hsub000 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 = 2 → x ax2 = 2 → x ax3 = 2 → (tBox b000).mem x)
    (s010 : List RestDagSpec) (b010 : CBox6) (t010 : RestTree)
    (ok010 : checkRestTreeAny (s010.map RestDagSpec.mkFn) [.rad2Gt2] [] sym b010 t010)
    (hs010 : ∀ s ∈ s010, (∃ k ∈ ({ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb010 : BoxOK b010) (hlm010 : BoxLmOK cfg b010) (hpin010 : (qrToQ (b010.hi ax1) : ℝ) ≤ 2)
    (hsub010 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → (x i = base i ∨ x i = base (p i))) →
      x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b010).mem x)
    (s001 : List RestDagSpec) (b001 : CBox6) (t001 : RestTree)
    (ok001 : checkRestTreeAny (s001.map RestDagSpec.mkFn) [.rad2Gt2] [] sym b001 t001)
    (hs001 : ∀ s ∈ s001, (∃ k ∈ ({ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb001 : BoxOK b001) (hlm001 : BoxLmOK cfg b001)
    (hsub001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → x ax1 = 2 → x ax2 = 2 → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b001).mem x)
    (s110 : List RestDagSpec) (b110 : CBox6) (t110 : RestTree)
    (ok110 : checkRestTreeAny (s110.map RestDagSpec.mkFn) [.rad2Gt2] [] sym b110 t110)
    (hs110 : ∀ s ∈ s110, (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb110 : BoxOK b110) (hlm110 : BoxLmOK cfg b110)
    (hsub110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 → (tBox b110).mem x)
    (s011 : List RestDagSpec) (b011 : CBox6) (t011 : RestTree)
    (ok011 : checkRestTreeAny (s011.map RestDagSpec.mkFn) [.rad2Gt2] [] sym b011 t011)
    (hs011 : ∀ s ∈ s011, (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb011 : BoxOK b011) (hlm011 : BoxLmOK cfg b011) (hpin011 : (qrToQ (b011.hi ax1) : ℝ) ≤ 2)
    (hsub011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → (x i = base i ∨ x i = base (p i))) →
      x ax1 = 2 → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b011).mem x)
    (s111 : List RestDagSpec) (b111 : CBox6) (t111 : RestTree)
    (ok111 : checkRestTreeAny (s111.map RestDagSpec.mkFn) [.rad2Gt2] [] sym b111 t111)
    (hs111 : ∀ s ∈ s111, (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb111 : BoxOK b111) (hlm111 : BoxLmOK cfg b111)
    (hsub111 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) → 2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus → 2 ≤ x ax3 → x ax3 ≤ 2 * hminus → (tBox b111).mem x) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  have hp_v4 : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3 := by
    rcases hp_sym with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  have hp_invol : ∀ i : Fin 6, p (p i) = i := fun i => by
    rcases hp_sym with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> fin_cases i <;> rfl
  have hp_ne_ax : ∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → p i ≠ ax1 ∧ p i ≠ ax2 ∧ p i ≠ ax3 := by
    intro i h1 h2 h3
    refine ⟨fun heq => h2 (by rw [← hp_invol i, heq, hp_ax.1]),
            fun heq => h1 (by rw [← hp_invol i, heq, hp_ax.2.1]),
            fun heq => h3 (by rw [← hp_invol i, heq, hp_ax.2.2])⟩
  have hdom_pt : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus → RestCornerDom x := fun x hfix h1l h1h h2l h2h h3l h3h =>
    hdom_all x (fun i => by
      by_cases h1 : i = ax1; · subst h1; simp [h1l, h1h]
      by_cases h2 : i = ax2; · subst h2; simp [h2l, h2h]
      by_cases h3 : i = ax3; · subst h3; simp [h3l, h3h]
      have heq := hfix i h1 h2 h3; simp [h1, h2, h3, heq])
  have hev := fun (S : Finset (Fin 6)) (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
      (hok : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] sym b t)
      (hpinS : ∀ k ∈ S, p k ∉ S → (qrToQ (b.hi (p k)) : ℝ) ≤ 2)
      (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
      (hb : BoxOK b) (hlm : BoxLmOK cfg b) =>
    fermat_sym_rad2_face_eval cfg S sym specs b t hok
      (fun q hq => by
        have hqp : q = p := by
          rcases hp_sym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ <;> cases h1 <;> exact h2
        subst hqp; exact ⟨hlm_p, hpinS⟩)
      hs hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      (fun s hsm => by rcases hs s hsm with ⟨_, _, rfl⟩ | rfl; trivial; exact hlm)
  refine fermat_cube3_rad2 cfg ax1 ax2 ax3 h12 h13 h23 hlm123 base hdom_all hlm_all ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hfix h1 h2 h3
    exact eval_gamma4_sym_rad2 cfg sym b000 t000 ok000 hb000 hlm000 x (hsub000 x hfix h1 h2 h3)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]))
  · -- S = {ax1}: apply p to reduce to S = {ax2} (b010)!
    intro x hfix h1l h1h h2 h3
    have hpx_dom : RestCornerDom (permAct p x) := by
      have hd := hdom_pt x hfix (le_of_lt h1l) h1h (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus])
      have hinv := restCornerDom_symInv_all .v4
      have hx_eq : x = permAct p (permAct p x) := by funext i; simp [permAct, hp_invol]
      rcases hp_v4 with rfl | rfl | rfl
      · exact hinv.1 (permAct cOxIdx1 x) (by rwa [← hx_eq])
      · exact hinv.2.1 (permAct cOxIdx2 x) (by rwa [← hx_eq])
      · exact hinv.2.2 (permAct cOxIdx3 x) (by rwa [← hx_eq])
    rcases hev {ax2} s010 b010 t010 ok010
      (by intro k hk _; simp at hk; subst hk; rwa [hp_ax.2.1]) hs010 hb010 hlm010
      (permAct p x)
      (hsub010 (permAct p x)
        (fun i hi1 hi2 hi3 => Or.inr (by
          have hn := hp_ne_ax i hi1 hi2 hi3
          exact hfix (p i) hn.1 hn.2.1 hn.2.2))
        (by unfold permAct; rw [hp_ax.1]; exact h2)
        (by unfold permAct; rw [hp_ax.2.1]; exact le_of_lt h1l)
        (by unfold permAct; rw [hp_ax.2.1]; exact h1h)
        (by unfold permAct; rw [hp_ax.2.2]; exact h3))
      hpx_dom
      (by intro k hk; simp at hk; subst hk; unfold permAct; rw [hp_ax.2.1]; exact h1l) with hF | ⟨k, hk, hD⟩ | hR
    · rw [restGamma4F_perm_V4 cfg p hp_v4 x] at hF; exact Or.inl hF
    · simp at hk; subst k
      rw [restDerivTarget_perm_V4_all ax2 cfg p hp_v4 hlm_p x, hp_ax.2.1] at hD
      exact Or.inr (Or.inl hD)
    · rw [(v4_perm_invariants p hp_v4 x).2.1] at hR; exact Or.inr (Or.inr hR)
  · -- S = {ax2} directly via b010
    intro x hfix h1 h2l h2h h3
    rcases hev {ax2} s010 b010 t010 ok010
      (by intro k hk _; simp at hk; subst hk; rwa [hp_ax.2.1]) hs010 hb010 hlm010
      x (hsub010 x (fun i hi1 hi2 hi3 => Or.inl (hfix i hi1 hi2 hi3)) h1 (le_of_lt h2l) h2h h3)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h2l) h2h (by linarith) (by linarith [two_le_two_hminus]))
      (by intro k hk; simp at hk; subst hk; exact h2l) with hF | ⟨k, hk, hD⟩ | hR
    · exact Or.inl hF
    · simp at hk; subst hk; exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr hR)
  · -- S = {ax3} directly via b001
    intro x hfix h1 h2 h3l h3h
    rcases hev {ax3} s001 b001 t001 ok001
      (by intro k hk hnk; simp at hk; subst hk; rw [hp_ax.2.2] at hnk; exact absurd (by simp) hnk)
      hs001 hb001 hlm001 x (hsub001 x hfix h1 h2 (le_of_lt h3l) h3h)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h3l) h3h)
      (by intro k hk; simp at hk; subst hk; exact h3l) with hF | ⟨k, hk, hD⟩ | hR
    · exact Or.inl hF
    · simp at hk; subst hk; exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr hR)
  · -- S = {ax1, ax2} directly via b110
    intro x hfix h1l h1h h2l h2h h3
    exact hev {ax1, ax2} s110 b110 t110 ok110
      (by intro k hk hnk; simp at hk; rcases hk with rfl | rfl
          · rw [hp_ax.1] at hnk; exact absurd (by simp) hnk
          · rw [hp_ax.2.1] at hnk; exact absurd (by simp) hnk)
      hs110 hb110 hlm110 x (hsub110 x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h h3)
      (hdom_pt x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h (by linarith) (by linarith [two_le_two_hminus]))
      (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
  · -- S = {ax1, ax3}: apply p to reduce to S = {ax2, ax3} (b011)!
    intro x hfix h1l h1h h2 h3l h3h
    have hpx_dom : RestCornerDom (permAct p x) := by
      have hd := hdom_pt x hfix (le_of_lt h1l) h1h (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h3l) h3h
      have hinv := restCornerDom_symInv_all .v4
      have hx_eq : x = permAct p (permAct p x) := by funext i; simp [permAct, hp_invol]
      rcases hp_v4 with rfl | rfl | rfl
      · exact hinv.1 (permAct cOxIdx1 x) (by rwa [← hx_eq])
      · exact hinv.2.1 (permAct cOxIdx2 x) (by rwa [← hx_eq])
      · exact hinv.2.2 (permAct cOxIdx3 x) (by rwa [← hx_eq])
    rcases hev {ax2, ax3} s011 b011 t011 ok011
      (by intro k hk hnk; simp at hk; rcases hk with rfl | rfl
          · rwa [hp_ax.2.1]
          · rw [hp_ax.2.2] at hnk; exact absurd (by simp) hnk)
      hs011 hb011 hlm011 (permAct p x)
      (hsub011 (permAct p x)
        (fun i hi1 hi2 hi3 => Or.inr (by have hn := hp_ne_ax i hi1 hi2 hi3; exact hfix (p i) hn.1 hn.2.1 hn.2.2))
        (by unfold permAct; rw [hp_ax.1]; exact h2)
        (by unfold permAct; rw [hp_ax.2.1]; exact le_of_lt h1l)
        (by unfold permAct; rw [hp_ax.2.1]; exact h1h)
        (by unfold permAct; rw [hp_ax.2.2]; exact le_of_lt h3l)
        (by unfold permAct; rw [hp_ax.2.2]; exact h3h))
      hpx_dom
      (by intro k hk; simp at hk; rcases hk with rfl | rfl
          · unfold permAct; rw [hp_ax.2.1]; exact h1l
          · unfold permAct; rw [hp_ax.2.2]; exact h3l) with hF | ⟨k, hk, hD⟩ | hR
    · rw [restGamma4F_perm_V4 cfg p hp_v4 x] at hF; exact Or.inl hF
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with hk | hk
      · rw [hk] at hD
        rw [restDerivTarget_perm_V4_all ax2 cfg p hp_v4 hlm_p x, hp_ax.2.1] at hD
        exact Or.inr (Or.inl ⟨ax1, by simp, hD⟩)
      · rw [hk] at hD
        rw [restDerivTarget_perm_V4_all ax3 cfg p hp_v4 hlm_p x, hp_ax.2.2] at hD
        exact Or.inr (Or.inl ⟨ax3, by simp, hD⟩)
    · rw [(v4_perm_invariants p hp_v4 x).2.1] at hR; exact Or.inr (Or.inr hR)
  · -- S = {ax2, ax3} directly via b011
    intro x hfix h1 h2l h2h h3l h3h
    exact hev {ax2, ax3} s011 b011 t011 ok011
      (by intro k hk hnk; simp at hk; rcases hk with rfl | rfl
          · rwa [hp_ax.2.1]
          · rw [hp_ax.2.2] at hnk; exact absurd (by simp) hnk)
      hs011 hb011 hlm011 x (hsub011 x (fun i hi1 hi2 hi3 => Or.inl (hfix i hi1 hi2 hi3)) h1 (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (hdom_pt x hfix (by linarith) (by linarith [two_le_two_hminus]) (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
  · -- S = {ax1, ax2, ax3} directly via b111
    intro x hfix h1l h1h h2l h2h h3l h3h
    exact hev {ax1, ax2, ax3} s111 b111 t111 ok111
      (by intro k hk hnk; simp at hk; rcases hk with rfl | rfl | rfl
          · rw [hp_ax.1] at hnk; exact absurd (by simp) hnk
          · rw [hp_ax.2.1] at hnk; exact absurd (by simp) hnk
          · rw [hp_ax.2.2] at hnk; exact absurd (by simp) hnk)
      hs111 hb111 hlm111 x (hsub111 x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (hdom_pt x hfix (le_of_lt h1l) h1h (le_of_lt h2l) h2h (le_of_lt h3l) h3h)
      (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption)

/-! ## 1. `nliRestQITNPEA1_2_0` (2 bands × 4 sequential 1D pins + 2D F) -/

private noncomputable def cfgQ1 (d : Nat) (lm : Fin 6 → Bool) : RestFormulaCfg :=
  ⟨⟨1, d⟩, lm, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩

private theorem cfgQ1_eq (d : Nat) (lm : Fin 6 → Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgQ1 d lm) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / ((d + 1 : Nat) : ℝ) - 0.0057 := by
  unfold restGamma4F cfgQ1; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

/-! ## 3. `nliRestQITNPEA1_1_1` (6 bands × 3 sequential 1D pins + `s4Swap14b` for `b011`/`b001`) -/

set_option maxHeartbeats 1600000 in
theorem nliRestQITNPEA1_1_1 : bank_QITNPEA1_1_1 := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA1_1_1 in
  unfold bank_QITNPEA1_1_1 bank_QITNPEA1tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_QITNPEA1lo, bank_QITNPEA1hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide] at h3l h3h h4l h4h ⊢
  have hband : ∀ (b0 b2 b3 : Bool) (a1 a2 a3 a4 a5 a6 : ℝ),
      (if b0 then 2 * hminus ≤ a1 ∧ a1 ≤ 2 * h0 else 2 * h0 ≤ a1 ∧ a1 ≤ 2 * hplus) →
      (if b2 then 2 * hminus ≤ a3 ∧ a3 ≤ 2 * h0 else 2 * h0 ≤ a3 ∧ a3 ≤ 2 * hplus) →
      (if b3 then 2 * hminus ≤ a4 ∧ a4 ≤ 2 * h0 else 2 * h0 ≤ a4 ∧ a4 ≤ 2 * hplus) →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      ∀ (b_d2 : CBox6) (t_d2 : RestTree) (b_d5 : CBox6) (t_d5 : RestTree)
        (b_d6 : CBox6) (t_d6 : RestTree) (b_3d : CBox6) (t_3d : RestTree),
      let cfg := cfgQ1 2 (vec6 b0 true b2 b3 true true)
      checkRestTreeAny ([.deriv 1 cfg].map RestDagSpec.mkFn) [.rad2Gt2] [] .id b_d2 t_d2 →
      checkRestTreeAny ([.deriv 4 cfg].map RestDagSpec.mkFn) [.rad2Gt2] [] .id b_d5 t_d5 →
      checkRestTreeAny ([.deriv 5 cfg].map RestDagSpec.mkFn) [.rad2Gt2] [] .id b_d6 t_d6 →
      checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2] [] .id b_3d t_3d →
      BoxOK b_d2 → BoxLmOK cfg b_d2 → BoxOK b_d5 → BoxLmOK cfg b_d5 →
      BoxOK b_d6 → BoxLmOK cfg b_d6 → BoxOK b_3d → BoxLmOK cfg b_3d →
      (∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b_d2).mem (vec6 a1 v a3 a4 a5 a6)) →
      (∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b_d5).mem (vec6 a1 2 a3 a4 v a6)) →
      (∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b_d6).mem (vec6 a1 2 a3 a4 2 v)) →
      (tBox b_3d).mem (vec6 a1 2 a3 a4 2 2) →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 1) > 0.0057 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 := by
    intro b0 b2 b3 a1 a2 a3 a4 a5 a6 hb0 hb2 hb3 ha2l ha2h ha5l ha5h ha6l ha6h
      b_d2 t_d2 b_d5 t_d5 b_d6 t_d6 b_3d t_3d cfg ok2 ok5 ok6 ok3
      hb2' hlm2 hb5' hlm5 hb6' hlm6 hb3' hlm3 hsub2 hsub5 hsub6 hsub3
    have ha1_rng : 2 * hminus ≤ a1 ∧ a1 ≤ 2 * hplus := by cases b0 <;> simp at hb0 <;> exact ⟨by linarith [two_hminus_lt_two_h0], by linarith [two_h0_lt_two_hplus]⟩
    have ha3_rng : 2 * hminus ≤ a3 ∧ a3 ≤ 2 * hplus := by cases b2 <;> simp at hb2 <;> exact ⟨by linarith [two_hminus_lt_two_h0], by linarith [two_h0_lt_two_hplus]⟩
    have ha4_rng : 2 * hminus ≤ a4 ∧ a4 ≤ 2 * hplus := by cases b3 <;> simp at hb3 <;> exact ⟨by linarith [two_hminus_lt_two_h0], by linarith [two_h0_lt_two_hplus]⟩
    have hdom_mk : ∀ c2 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus →
        2 ≤ c6 → c6 ≤ 2 * hminus → RestCornerDom (vec6 a1 c2 a3 a4 c5 c6) :=
      fun c2 c5 c6 hc2l hc2h hc5l hc5h hc6l hc6h =>
        restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq])
          (fun i => by fin_cases i <;> simp only [vec6] <;>
            first | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha1_rng.2 two_hplus_le_sqrt8⟩
                  | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha3_rng.2 two_hplus_le_sqrt8⟩
                  | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans ha4_rng.2 two_hplus_le_sqrt8⟩
                  | exact ⟨by assumption, le_trans (by assumption) two_hminus_le_sqrt8⟩)
    have hlm_mk : ∀ c2 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus →
        2 ≤ c6 → c6 ≤ 2 * hminus →
        ∀ i : Fin 6, if cfg.lmMask i then vec6 a1 c2 a3 a4 c5 c6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 a1 c2 a3 a4 c5 c6 i :=
      fun c2 c5 c6 hc2l hc2h hc5l hc5h hc6l hc6h i => by
        fin_cases i <;> simp [cfg, cfgQ1, vec6]
        · cases b0 <;> simp at hb0 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · cases b2 <;> simp at hb2 ⊢ <;> linarith
        · cases b3 <;> simp at hb3 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0]
    have h3 := eval_gamma4_sym_rad2 cfg .id b_3d t_3d ok3 hb3' hlm3 (vec6 a1 2 a3 a4 2 2) hsub3
      (hdom_mk 2 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
    have h6 := pin_one_id cfg 5 rfl [.deriv 5 cfg] b_d6 t_d6 ok6 (by intro s hs; simp at hs; exact Or.inl hs)
      hb6' hlm6 (vec6 a1 2 a3 a4 2 a6) ⟨ha6l, ha6h⟩
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 2 a3 a4 2 a6) 5 v = vec6 a1 2 a3 a4 2 v := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hdom_mk 2 2 v le_rfl two_le_two_hminus le_rfl two_le_two_hminus hvl hvh)
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 2 a3 a4 2 a6) 5 v = vec6 a1 2 a3 a4 2 v := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hlm_mk 2 2 v le_rfl two_le_two_hminus le_rfl two_le_two_hminus hvl hvh)
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 2 a3 a4 2 a6) 5 v = vec6 a1 2 a3 a4 2 v := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hsub6 v hvl hvh)
      (by have heq : Function.update (vec6 a1 2 a3 a4 2 a6) 5 2 = vec6 a1 2 a3 a4 2 2 := by funext i; fin_cases i <;> rfl
          rw [heq]; exact h3)
    have h5 := pin_one_id cfg 4 rfl [.deriv 4 cfg] b_d5 t_d5 ok5 (by intro s hs; simp at hs; exact Or.inl hs)
      hb5' hlm5 (vec6 a1 2 a3 a4 a5 a6) ⟨ha5l, ha5h⟩
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 2 a3 a4 a5 a6) 4 v = vec6 a1 2 a3 a4 v a6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hdom_mk 2 v a6 le_rfl two_le_two_hminus hvl hvh ha6l ha6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 2 a3 a4 a5 a6) 4 v = vec6 a1 2 a3 a4 v a6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hlm_mk 2 v a6 le_rfl two_le_two_hminus hvl hvh ha6l ha6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 2 a3 a4 a5 a6) 4 v = vec6 a1 2 a3 a4 v a6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hsub5 v hvl hvh)
      (by have heq : Function.update (vec6 a1 2 a3 a4 a5 a6) 4 2 = vec6 a1 2 a3 a4 2 a6 := by funext i; fin_cases i <;> rfl
          rw [heq]; exact h6)
    have h2 := pin_one_id cfg 1 rfl [.deriv 1 cfg] b_d2 t_d2 ok2 (by intro s hs; simp at hs; exact Or.inl hs)
      hb2' hlm2 (vec6 a1 a2 a3 a4 a5 a6) ⟨ha2l, ha2h⟩
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 a2 a3 a4 a5 a6) 1 v = vec6 a1 v a3 a4 a5 a6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hdom_mk v a5 a6 hvl hvh ha5l ha5h ha6l ha6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 a2 a3 a4 a5 a6) 1 v = vec6 a1 v a3 a4 a5 a6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hlm_mk v a5 a6 hvl hvh ha5l ha5h ha6l ha6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 a1 a2 a3 a4 a5 a6) 1 v = vec6 a1 v a3 a4 a5 a6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hsub2 v hvl hvh)
      (by have heq : Function.update (vec6 a1 a2 a3 a4 a5 a6) 1 2 = vec6 a1 2 a3 a4 a5 a6 := by funext i; fin_cases i <;> rfl
          rw [heq]; exact h5)
    rcases h2 with hF | hR
    · rw [cfgQ1_eq] at hF; left; norm_num at hF ⊢; linarith
    · exact Or.inr hR
  have hb110 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 → 2 * hminus ≤ a3 → a3 ≤ 2 * h0 →
      2 * h0 ≤ a4 → a4 ≤ 2 * hplus → 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 1) > 0.0057 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 :=
    fun a1 a2 a3 a4 a5 a6 ha1l ha1h ha3l ha3h ha4l ha4h ha2l ha2h ha5l ha5h ha6l ha6h =>
      hband true true false a1 a2 a3 a4 a5 a6 ⟨ha1l, ha1h⟩ ⟨ha3l, ha3h⟩ ⟨ha4l, ha4h⟩ ha2l ha2h ha5l ha5h ha6l ha6h
        b110_d2F_box b110_d2F_tree b110_d5F_box b110_d5F_tree b110_d6F_box b110_d6F_tree b110_3D_F_box b110_3D_F_tree
        b110_d2F_ok_any b110_d5F_ok_any b110_d6F_ok_any b110_3D_F_ok_any
        (boxOK_of_decide _ (by simp [b110_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b110_d2F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b110_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b110_d2F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b110_d2F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b110_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b110_d5F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b110_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b110_d5F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b110_d5F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b110_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b110_d6F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b110_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b110_d6F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b110_d6F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b110_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b110_3D_F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b110_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b110_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b110_3D_F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b110_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b110_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b110_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun i => by fin_cases i <;> simp [tBox, b110_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
  have hb100 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 → 2 * h0 ≤ a3 → a3 ≤ 2 * hplus →
      2 * h0 ≤ a4 → a4 ≤ 2 * hplus → 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun / (1 + 1 + 1) > 0.0057 ∨ yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 :=
    fun a1 a2 a3 a4 a5 a6 ha1l ha1h ha3l ha3h ha4l ha4h ha2l ha2h ha5l ha5h ha6l ha6h =>
      hband true false false a1 a2 a3 a4 a5 a6 ⟨ha1l, ha1h⟩ ⟨ha3l, ha3h⟩ ⟨ha4l, ha4h⟩ ha2l ha2h ha5l ha5h ha6l ha6h
        b100_d2F_box b100_d2F_tree b100_d5F_box b100_d5F_tree b100_d6F_box b100_d6F_tree b100_3D_F_box b100_3D_F_tree
        b100_d2F_ok_any b100_d5F_ok_any b100_d6F_ok_any b100_3D_F_ok_any
        (boxOK_of_decide _ (by simp [b100_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b100_d2F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b100_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b100_d2F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b100_d2F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b100_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b100_d5F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b100_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b100_d5F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b100_d5F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b100_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b100_d6F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b100_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b100_d6F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b100_d6F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b100_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b100_3D_F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b100_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b100_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b100_3D_F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b100_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b100_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b100_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun i => by fin_cases i <;> simp [tBox, b100_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
  by_cases hy1 : y1 ≤ 2 * h0
  · by_cases hy3 : y3 ≤ 2 * h0
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact hband true true true y1 y2 y3 y4 y5 y6 ⟨h1l, hy1⟩ ⟨h3l, hy3⟩ ⟨h4l, hy4⟩ h2l h2h h5l h5h h6l h6h
          b111_d2F_box b111_d2F_tree b111_d5F_box b111_d5F_tree b111_d6F_box b111_d6F_tree b111_3D_F_box b111_3D_F_tree
          b111_d2F_ok_any b111_d5F_ok_any b111_d6F_ok_any b111_3D_F_ok_any
          (boxOK_of_decide _ (by simp [b111_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b111_d2F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b111_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b111_d2F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b111_d2F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b111_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b111_d5F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b111_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b111_d5F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b111_d5F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b111_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b111_d6F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b111_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b111_d6F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b111_d6F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b111_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b111_3D_F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b111_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b111_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b111_3D_F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b111_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b111_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b111_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (fun i => by fin_cases i <;> simp [tBox, b111_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat])
      · exact hb110 y1 y2 y3 y4 y5 y6 h1l hy1 h3l hy3 (le_of_not_ge hy4) h4h h2l h2h h5l h5h h6l h6h
    · by_cases hy4 : y4 ≤ 2 * h0
      · exact hband true false true y1 y2 y3 y4 y5 y6 ⟨h1l, hy1⟩ ⟨le_of_not_ge hy3, h3h⟩ ⟨h4l, hy4⟩ h2l h2h h5l h5h h6l h6h
          b101_d2F_box b101_d2F_tree b101_d5F_box b101_d5F_tree b101_d6F_box b101_d6F_tree b101_3D_F_box b101_3D_F_tree
          b101_d2F_ok_any b101_d5F_ok_any b101_d6F_ok_any b101_3D_F_ok_any
          (boxOK_of_decide _ (by simp [b101_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b101_d2F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b101_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b101_d2F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b101_d2F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b101_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b101_d5F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b101_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b101_d5F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b101_d5F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b101_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b101_d6F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b101_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b101_d6F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b101_d6F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b101_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b101_3D_F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b101_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b101_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b101_3D_F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b101_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b101_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b101_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun i => by fin_cases i <;> simp [tBox, b101_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
      · exact hb100 y1 y2 y3 y4 y5 y6 h1l hy1 (le_of_not_ge hy3) h3h (le_of_not_ge hy4) h4h h2l h2h h5l h5h h6l h6h
  · by_cases hy3 : y3 ≤ 2 * h0
    · by_cases hy4 : y4 ≤ 2 * h0
      · -- b011 → b110 via s4Swap14b (y4, y5, y3, y1, y2, y6)
        have hr := hb110 y4 y5 y3 y1 y2 y6 h4l hy4 h3l hy3 (le_of_not_ge hy1) h1h h5l h5h h2l h2h h6l h6h
        rwa [gamma4fgcy_s4Swap14b, rad2X_s4Swap14b] at hr
      · exact hband false true false y1 y2 y3 y4 y5 y6 ⟨le_of_not_ge hy1, h1h⟩ ⟨h3l, hy3⟩ ⟨le_of_not_ge hy4, h4h⟩ h2l h2h h5l h5h h6l h6h
          b010_d2F_box b010_d2F_tree b010_d5F_box b010_d5F_tree b010_d6F_box b010_d6F_tree b010_3D_F_box b010_3D_F_tree
          b010_d2F_ok_any b010_d5F_ok_any b010_d6F_ok_any b010_3D_F_ok_any
          (boxOK_of_decide _ (by simp [b010_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b010_d2F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b010_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b010_d2F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b010_d2F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b010_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b010_d5F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b010_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b010_d5F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b010_d5F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b010_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b010_d6F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b010_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b010_d6F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b010_d6F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b010_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b010_3D_F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b010_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b010_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b010_3D_F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b010_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b010_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b010_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun i => by fin_cases i <;> simp [tBox, b010_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat])
    · by_cases hy4 : y4 ≤ 2 * h0
      · -- b001 → b100 via s4Swap14b
        have hr := hb100 y4 y5 y3 y1 y2 y6 h4l hy4 (le_of_not_ge hy3) h3h (le_of_not_ge hy1) h1h h5l h5h h2l h2h h6l h6h
        rwa [gamma4fgcy_s4Swap14b, rad2X_s4Swap14b] at hr
      · exact hband false false false y1 y2 y3 y4 y5 y6 ⟨le_of_not_ge hy1, h1h⟩ ⟨le_of_not_ge hy3, h3h⟩ ⟨le_of_not_ge hy4, h4h⟩ h2l h2h h5l h5h h6l h6h
          b000_d2F_box b000_d2F_tree b000_d5F_box b000_d5F_tree b000_d6F_box b000_d6F_tree b000_3D_F_box b000_3D_F_tree
          b000_d2F_ok_any b000_d5F_ok_any b000_d6F_ok_any b000_3D_F_ok_any
          (boxOK_of_decide _ (by simp [b000_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b000_d2F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b000_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b000_d2F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b000_d2F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b000_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b000_d5F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b000_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b000_d5F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b000_d5F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b000_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b000_d6F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b000_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b000_d6F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b000_d6F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [b000_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b000_3D_F_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [b000_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b000_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b000_3D_F_box, cfgQ1, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b000_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b000_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b000_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
          (fun i => by fin_cases i <;> simp [tBox, b000_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat])

/-! ## 4. `nliRestZTGIJCF4_1_0_0_0` (4 bands × 4 sequential 1D pins `d4 → d2 → d5 → d6 → 2D_F`) -/

noncomputable def cfgZ (d : Nat) (lm : Fin 6 → Bool) : RestFormulaCfg :=
  ⟨⟨1, d⟩, lm, ⟨445813, 9999999⟩, ⟨-112061, 1999999⟩, false⟩

theorem cfgZ_eq (d : Nat) (lm : Fin 6 → Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgZ d lm) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / ((d + 1 : Nat) : ℝ) -
        (aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6) := by
  unfold restGamma4F cfgZ aSpine5 bSpine5
  simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

set_option maxHeartbeats 1200000 in
theorem nliRestZTGIJCF4_1_0_0_0 : bank_ZTGIJCF4_1_0_0_0 := by
  open Kepler.Nli.RestCompact.Shards.nliRestZTGIJCF4_1_0_0_0 in
  unfold bank_ZTGIJCF4_1_0_0_0 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  have hband : ∀ (b0 b2 : Bool)
      (b_d4 : CBox6) (t_d4 : RestTree) (b_d2 : CBox6) (t_d2 : RestTree)
      (b_d5 : CBox6) (t_d5 : RestTree) (b_d6 : CBox6) (t_d6 : RestTree)
      (b_2d : CBox6) (t_2d : RestTree),
      (if b0 then 2 * hminus ≤ y1 ∧ y1 ≤ 2 * h0 else 2 * h0 ≤ y1 ∧ y1 ≤ 2 * hplus) →
      (if b2 then 2 * hminus ≤ y3 ∧ y3 ≤ 2 * h0 else 2 * h0 ≤ y3 ∧ y3 ≤ Real.sqrt 8) →
      let cfg := cfgZ 1 (vec6 b0 true b2 true true true)
      checkRestTreeAny ([.deriv 3 cfg].map RestDagSpec.mkFn) [.rad2Gt2] [] .id b_d4 t_d4 →
      checkRestTreeAny ([.deriv 1 cfg].map RestDagSpec.mkFn) [.rad2Gt2] [] .id b_d2 t_d2 →
      checkRestTreeAny ([.deriv 4 cfg, .gamma4 cfg].map RestDagSpec.mkFn) [.rad2Gt2] [] .id b_d5 t_d5 →
      checkRestTreeAny ([.deriv 5 cfg, .gamma4 cfg].map RestDagSpec.mkFn) [.rad2Gt2] [] .id b_d6 t_d6 →
      checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2] [] .id b_2d t_2d →
      BoxOK b_d4 → BoxLmOK cfg b_d4 → BoxOK b_d2 → BoxLmOK cfg b_d2 →
      BoxOK b_d5 → BoxLmOK cfg b_d5 → BoxOK b_d6 → BoxLmOK cfg b_d6 →
      BoxOK b_2d → BoxLmOK cfg b_2d →
      (∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b_d4).mem (vec6 y1 y2 y3 v y5 y6)) →
      (∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b_d2).mem (vec6 y1 v y3 2 y5 y6)) →
      (∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b_d5).mem (vec6 y1 2 y3 2 v y6)) →
      (∀ v, 2 ≤ v → v ≤ 2 * hminus → (tBox b_d6).mem (vec6 y1 2 y3 2 2 v)) →
      (tBox b_2d).mem (vec6 y1 2 y3 2 2 2) →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
    intro b0 b2 b_d4 t_d4 b_d2 t_d2 b_d5 t_d5 b_d6 t_d6 b_2d t_2d hb0 hb2 cfg
      ok4 ok2 ok5 ok6 ok2d hb4 hlm4 hb2' hlm2 hb5 hlm5 hb6 hlm6 hb2d hlm2d
      hsub4 hsub2 hsub5 hsub6 hsub2d
    have hdom_mk : ∀ c2 c4 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c4 → c4 ≤ 2 * hminus →
        2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → RestCornerDom (vec6 y1 c2 y3 c4 c5 c6) :=
      fun c2 c4 c5 c6 hc2l hc2h hc4l hc4h hc5l hc5h hc6l hc6h =>
        restCornerDom_of_bounds (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_hplus_eq])
          (fun i => by fin_cases i <;> simp only [vec6] <;>
            first | exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans h1h two_hplus_le_sqrt8⟩
                  | exact ⟨by linarith [nb17_two_hminus_bounds.1], h3h⟩
                  | exact ⟨by assumption, le_trans (by assumption) two_hminus_le_sqrt8⟩)
    have hlm_mk : ∀ c2 c4 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c4 → c4 ≤ 2 * hminus →
        2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus →
        ∀ i : Fin 6, if cfg.lmMask i then vec6 y1 c2 y3 c4 c5 c6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 y1 c2 y3 c4 c5 c6 i :=
      fun c2 c4 c5 c6 hc2l hc2h hc4l hc4h hc5l hc5h hc6l hc6h i => by
        fin_cases i <;> simp [cfg, cfgZ, vec6]
        · cases b0 <;> simp at hb0 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · cases b2 <;> simp at hb2 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0]
    have hf := eval_gamma4_sym_rad2 cfg .id b_2d t_2d ok2d hb2d hlm2d (vec6 y1 2 y3 2 2 2) hsub2d
      (hdom_mk 2 2 2 2 le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
    have h6 := pin_one_id cfg 5 rfl [.deriv 5 cfg, .gamma4 cfg] b_d6 t_d6 ok6 (by intro s hs; simp at hs; exact hs)
      hb6 hlm6 (vec6 y1 2 y3 2 2 y6) ⟨h6l, h6h⟩
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 2 y3 2 2 y6) 5 v = vec6 y1 2 y3 2 2 v := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hdom_mk 2 2 2 v le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus hvl hvh)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 2 y3 2 2 y6) 5 v = vec6 y1 2 y3 2 2 v := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hlm_mk 2 2 2 v le_rfl two_le_two_hminus le_rfl two_le_two_hminus le_rfl two_le_two_hminus hvl hvh)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 2 y3 2 2 y6) 5 v = vec6 y1 2 y3 2 2 v := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hsub6 v hvl hvh)
      (by have heq : Function.update (vec6 y1 2 y3 2 2 y6) 5 2 = vec6 y1 2 y3 2 2 2 := by funext i; fin_cases i <;> rfl
          rw [heq]; exact hf)
    have h5 := pin_one_id cfg 4 rfl [.deriv 4 cfg, .gamma4 cfg] b_d5 t_d5 ok5 (by intro s hs; simp at hs; exact hs)
      hb5 hlm5 (vec6 y1 2 y3 2 y5 y6) ⟨h5l, h5h⟩
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 2 y3 2 y5 y6) 4 v = vec6 y1 2 y3 2 v y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hdom_mk 2 2 v y6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus hvl hvh h6l h6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 2 y3 2 y5 y6) 4 v = vec6 y1 2 y3 2 v y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hlm_mk 2 2 v y6 le_rfl two_le_two_hminus le_rfl two_le_two_hminus hvl hvh h6l h6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 2 y3 2 y5 y6) 4 v = vec6 y1 2 y3 2 v y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hsub5 v hvl hvh)
      (by have heq : Function.update (vec6 y1 2 y3 2 y5 y6) 4 2 = vec6 y1 2 y3 2 2 y6 := by funext i; fin_cases i <;> rfl
          rw [heq]; exact h6)
    have h2 := pin_one_id cfg 1 rfl [.deriv 1 cfg] b_d2 t_d2 ok2 (by intro s hs; simp at hs; exact Or.inl hs)
      hb2' hlm2 (vec6 y1 y2 y3 2 y5 y6) ⟨h2l, h2h⟩
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 y2 y3 2 y5 y6) 1 v = vec6 y1 v y3 2 y5 y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hdom_mk v 2 y5 y6 hvl hvh le_rfl two_le_two_hminus h5l h5h h6l h6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 y2 y3 2 y5 y6) 1 v = vec6 y1 v y3 2 y5 y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hlm_mk v 2 y5 y6 hvl hvh le_rfl two_le_two_hminus h5l h5h h6l h6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 y2 y3 2 y5 y6) 1 v = vec6 y1 v y3 2 y5 y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hsub2 v hvl hvh)
      (by have heq : Function.update (vec6 y1 y2 y3 2 y5 y6) 1 2 = vec6 y1 2 y3 2 y5 y6 := by funext i; fin_cases i <;> rfl
          rw [heq]; exact h5)
    exact pin_one_id cfg 3 rfl [.deriv 3 cfg] b_d4 t_d4 ok4 (by intro s hs; simp at hs; exact Or.inl hs)
      hb4 hlm4 (vec6 y1 y2 y3 y4 y5 y6) ⟨h4l, h4h⟩
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 y2 y3 y4 y5 y6) 3 v = vec6 y1 y2 y3 v y5 y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hdom_mk y2 v y5 y6 h2l h2h hvl hvh h5l h5h h6l h6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 y2 y3 y4 y5 y6) 3 v = vec6 y1 y2 y3 v y5 y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hlm_mk y2 v y5 y6 h2l h2h hvl hvh h5l h5h h6l h6h)
      (fun v hvl hvh => by have heq : Function.update (vec6 y1 y2 y3 y4 y5 y6) 3 v = vec6 y1 y2 y3 v y5 y6 := by funext i; fin_cases i <;> rfl
                           rw [heq]; exact hsub4 v hvl hvh)
      (by have heq : Function.update (vec6 y1 y2 y3 y4 y5 y6) 3 2 = vec6 y1 y2 y3 2 y5 y6 := by funext i; fin_cases i <;> rfl
          rw [heq]; exact h2)
  have hdone : ∀ (b0 b2 : Bool),
      (0 < restGamma4F (cfgZ 1 (vec6 b0 true b2 true true true)) (vec6 y1 y2 y3 y4 y5 y6) ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2) →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / (1 + 1 + 0 + 0 + 0) +
        (if 1 + 1 + 0 + 0 + 0 = (2 : ℝ) ∧ False then 1 else 0) * betaBumpLb >
        aSpine5 + bSpine5 * dihY y1 y2 y3 y4 y5 y6 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
    intro b0 b2 hr; rcases hr with hF | hR
    · rw [cfgZ_eq] at hF; left; norm_num at hF ⊢; linarith
    · exact Or.inr hR
  by_cases hy1 : y1 ≤ 2 * h0
  · by_cases hy3 : y3 ≤ 2 * h0
    · exact hdone true true (hband true true b11_d4F_box b11_d4F_tree b11_d2F_box b11_d2F_tree
        b11_d5F_box b11_d5F_tree b11_d6F_box b11_d6F_tree b11_2D_F_box b11_2D_F_tree ⟨h1l, hy1⟩ ⟨h3l, hy3⟩
        b11_d4F_ok_any b11_d2F_ok_any b11_d5F_ok_any b11_d6F_ok_any b11_2D_F_ok_any
        (boxOK_of_decide _ (by simp [b11_d4F_box, vec6, qrToQ_toR]; norm_num) (by simp [b11_d4F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b11_d4F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b11_d4F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b11_d4F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b11_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b11_d2F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b11_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b11_d2F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b11_d2F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b11_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b11_d5F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b11_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b11_d5F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b11_d5F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b11_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b11_d6F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b11_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b11_d6F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b11_d6F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b11_2D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b11_2D_F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b11_2D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b11_2D_F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b11_2D_F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b11_d4F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b11_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b11_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b11_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun i => by fin_cases i <;> simp [tBox, b11_2D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat]))
    · exact hdone true false (hband true false b10_d4F_box b10_d4F_tree b10_d2F_box b10_d2F_tree
        b10_d5F_box b10_d5F_tree b10_d6F_box b10_d6F_tree b10_2D_F_box b10_2D_F_tree ⟨h1l, hy1⟩ ⟨le_of_not_ge hy3, h3h⟩
        b10_d4F_ok_any b10_d2F_ok_any b10_d5F_ok_any b10_d6F_ok_any b10_2D_F_ok_any
        (boxOK_of_decide _ (by simp [b10_d4F_box, vec6, qrToQ_toR]; norm_num) (by simp [b10_d4F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b10_d4F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b10_d4F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b10_d4F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b10_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b10_d2F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b10_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b10_d2F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b10_d2F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b10_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b10_d5F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b10_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b10_d5F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b10_d5F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b10_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b10_d6F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b10_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b10_d6F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b10_d6F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b10_2D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b10_2D_F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b10_2D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b10_2D_F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b10_2D_F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b10_d4F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b10_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b10_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b10_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun i => by fin_cases i <;> simp [tBox, b10_2D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, sqrt8_le_rat]))
  · by_cases hy3 : y3 ≤ 2 * h0
    · exact hdone false true (hband false true b01_d4F_box b01_d4F_tree b01_d2F_box b01_d2F_tree
        b01_d5F_box b01_d5F_tree b01_d6F_box b01_d6F_tree b01_2D_F_box b01_2D_F_tree ⟨le_of_not_ge hy1, h1h⟩ ⟨h3l, hy3⟩
        b01_d4F_ok_any b01_d2F_ok_any b01_d5F_ok_any b01_d6F_ok_any b01_2D_F_ok_any
        (boxOK_of_decide _ (by simp [b01_d4F_box, vec6, qrToQ_toR]; norm_num) (by simp [b01_d4F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b01_d4F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b01_d4F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b01_d4F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b01_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b01_d2F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b01_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b01_d2F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b01_d2F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b01_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b01_d5F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b01_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b01_d5F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b01_d5F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b01_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b01_d6F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b01_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b01_d6F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b01_d6F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b01_2D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b01_2D_F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b01_2D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b01_2D_F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b01_2D_F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b01_d4F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b01_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b01_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b01_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat])
        (fun i => by fin_cases i <;> simp [tBox, b01_2D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_h0_rat, two_hplus_rat]))
    · exact hdone false false (hband false false b00_d4F_box b00_d4F_tree b00_d2F_box b00_d2F_tree
        b00_d5F_box b00_d5F_tree b00_d6F_box b00_d6F_tree b00_2D_F_box b00_2D_F_tree ⟨le_of_not_ge hy1, h1h⟩ ⟨le_of_not_ge hy3, h3h⟩
        b00_d4F_ok_any b00_d2F_ok_any b00_d5F_ok_any b00_d6F_ok_any b00_2D_F_ok_any
        (boxOK_of_decide _ (by simp [b00_d4F_box, vec6, qrToQ_toR]; norm_num) (by simp [b00_d4F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b00_d4F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b00_d4F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b00_d4F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b00_d2F_box, vec6, qrToQ_toR]; norm_num) (by simp [b00_d2F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b00_d2F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b00_d2F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b00_d2F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b00_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [b00_d5F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b00_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b00_d5F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b00_d5F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b00_d6F_box, vec6, qrToQ_toR]; norm_num) (by simp [b00_d6F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b00_d6F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b00_d6F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b00_d6F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [b00_2D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [b00_2D_F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [b00_2D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [b00_2D_F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, b00_2D_F_box, cfgZ, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b00_d4F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b00_d2F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b00_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (fun v hvl hvh i => by fin_cases i <;> simp [tBox, b00_d6F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
        (fun i => by fin_cases i <;> simp [tBox, b00_2D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, sqrt8_le_rat]))

end Kepler.Nli.RestCompact.CloseW0B
