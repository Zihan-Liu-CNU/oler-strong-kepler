/-
Kepler.Nli.RestCompact.CloseW3 — Unconditional True-Standard-Three Closure
of ALL 3 W3 Debts (+ reusable `rad2 > 2 ∨ eta126^2 < 1.34^2` sequential
`3 → 5 → 4 → 3D` combinators shared with `CloseW1B`):

1. `nliRestFHBVYXZv2a : bank_FHBVYXZv2a`
2. `nliRestGLFVCVK4y4supercrit : bank_GLFVCVK4y4supercrit`
3. `nliRestQITNPEA5400790175a : bank_QITNPEA5400790175a`

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.CloseW0B
public import Kepler.Nli.Certs.RestCompact.FhbM0Close
public import Kepler.Nli.Certs.RestCompact.Shards.nliRestFHBVYXZv2a
public import Kepler.Nli.Certs.RestCompact.Shards.nliRestQITNPEA5400790175a

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW3

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B (BoxOK BoxLmOK boxOK_of_decide)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

/-! ## 0. Universal `[.rad2Gt2, .eta126Lt]` Tree Evaluators & Sequential `3 → 5 → 4` Combinators -/

private theorem eta_symm_w3 (a b c : ℝ) : eta_y a c b ^ 2 = eta_y a b c ^ 2 := by
  unfold eta_y etaY etaX upsX; ring_nf

/-- Evaluates a `[.rad2Gt2, .eta126Lt]` tree with `sym ∈ {.id, .z2_15_24}` whose DAG specs are
in `{.deriv k cfg | k ∈ S} ∪ {.gamma4 cfg}` where `S ⊆ {2, 3, 4}` is preserved by `cOxIdx3` when
`sym = .z2_15_24`. -/
theorem eval_rad2_eta_tree (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (sym : SymGroupKind) (hsym : sym = .id ∨ sym = .z2_15_24)
    (hS_inv : sym = .z2_15_24 → ∀ k ∈ S, cOxIdx3 k ∈ S)
    (hlm_z2 : sym = .z2_15_24 → ∀ i : Fin 6, cfg.lmMask (cOxIdx3 i) = cfg.lmMask i)
    (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
    (hok : checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2, .eta126Lt] [] sym b t)
    (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb : BoxOK b) (hlm : BoxLmOK cfg b)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x) (hdom : RestCornerDom x) :
    0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
      yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 ∨ eta_y (x 0) (x 1) (x 5) ^ 2 < 1.34 ^ 2 := by
  let Goal : (Fin 6 → ℝ) → Prop := fun z =>
    0 < restGamma4F cfg z ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg z) ∨
      yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨ eta_y (z 0) (z 1) (z 5) ^ 2 < 1.34 ^ 2
  have hsymOn : SymInvariantOn sym (tBox b).mem Goal := by
    rcases hsym with rfl | rfl
    · trivial
    · intro z _ _ hGp
      rcases hGp with hF | ⟨k, hkS, hD⟩ | hR | hE
      · exact Or.inl (by rwa [restGamma4F_perm_V4 cfg cOxIdx3 (Or.inr (Or.inr rfl)) z] at hF)
      · exact Or.inr (Or.inl ⟨cOxIdx3 k, hS_inv rfl k hkS, by
          rwa [restDerivTarget_perm_V4_all k cfg cOxIdx3 (Or.inr (Or.inr rfl)) (hlm_z2 rfl) z] at hD⟩)
      · exact Or.inr (Or.inr (Or.inl (by rwa [(v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) z).2.1] at hR)))
      · exact Or.inr (Or.inr (Or.inr (by
          have : eta_y (permAct cOxIdx3 z 0) (permAct cOxIdx3 z 1) (permAct cOxIdx3 z 5) ^ 2 =
              eta_y (z 0) (z 1) (z 5) ^ 2 := by unfold permAct cOxIdx3 vec6; exact eta_symm_w3 _ _ _
          linarith [hE])))
  exact restSpec_tree_sound_goal_any specs [.rad2Gt2, .eta126Lt] [] sym b t Goal hok
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    (fun s hsm => by rcases hs s hsm with ⟨_, _, rfl⟩ | rfl; trivial; exact hlm)
    (fun z _ htg => by
      rcases htg with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hF
        rcases hs s hsm with ⟨k, hkS, rfl⟩ | rfl
        · exact Or.inr (Or.inl ⟨k, hkS, hFp⟩)
        · exact Or.inl hFp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcg
        rcases hcg with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl hcgp))
        · exact Or.inr (Or.inr (Or.inr hcgp))
      · cases ho)
    hsymOn (fun _ _ _ _ hc => by cases hc) x hx (fun _ => hdom)

/-- Single-axis downward pin for `k ∈ {2, 3, 4}` with guard `rad2 > 2 ∨ eta126^2 < 1.34^2`
(note `eta_y (z 0) (z 1) (z 5)` does NOT depend on `k ∈ {2, 3, 4}`!). -/
theorem pin_axis_rad2_eta (cfg : RestFormulaCfg) (k : Fin 6) (hk : k = 2 ∨ k = 3 ∨ k = 4)
    (a b : Fin 6 → ℝ) (hdom : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → RestCornerDom z)
    (hlm : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → ∀ i : Fin 6,
      if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i)
    (hgt : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → a k < z k → cfg.lmMask k = false → 2 * h0 < z k)
    (hface : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → z k = a k →
      0 < restGamma4F cfg z ∨ yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨
        eta_y (z 0) (z 1) (z 5) ^ 2 < 1.34 ^ 2)
    (hbulk : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ b i) → a k < z k →
      0 < restGamma4F cfg z ∨ 0 < restDerivTarget k cfg z ∨
        yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨ eta_y (z 0) (z 1) (z 5) ^ 2 < 1.34 ^ 2)
    (x : Fin 6 → ℝ) (hx : ∀ i : Fin 6, a i ≤ x i ∧ x i ≤ b i) :
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 ∨
      eta_y (x 0) (x 1) (x 5) ^ 2 < 1.34 ^ 2 := by
  have hk0 : (0 : Fin 6) ≠ k := by rcases hk with rfl | rfl | rfl <;> decide
  have hk1 : (1 : Fin 6) ≠ k := by rcases hk with rfl | rfl | rfl <;> decide
  have hk5 : (5 : Fin 6) ≠ k := by rcases hk with rfl | rfl | rfl <;> decide
  have hres := pin_axis_down_left k cfg (c_const := 0) (a := a) (b := b)
    (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨ eta_y (z 0) (z 1) (z 5) ^ 2 < 1.34 ^ 2)
    (fun z hz i => by linarith [((hdom z hz).2.2.1 i).1])
    (fun z hz => (hdom z hz).2.2.2) hlm hgt
    (fun y z hzy hyb heq hGz => by
      rcases hGz with hR | hE
      · exact Or.inl (rad2Gt2_downward (hdom y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
          (hdom z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy i).2) hR)
      · exact Or.inr (by rw [← heq 0 hk0, ← heq 1 hk1, ← heq 5 hk5]; exact hE))
    (fun z hz hzk => by simpa only [add_zero] using hface z hz hzk)
    (fun z hz hltk => by
      rcases hbulk z hz hltk with hF | hD | hR | hE
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr hD)
      · exact Or.inr (Or.inl (Or.inl hR))
      · exact Or.inr (Or.inl (Or.inr hE)))
    x hx
  simpa only [add_zero] using hres

/-- Universal `.id` sequential `3 → 5 → 4` closer for `[.rad2Gt2, .eta126Lt]`
(used by `GLFVCVK4y4supercrit` and `GLFVCVK4y4subcrit`!). -/
theorem close_seq354_id_rad2_eta (cfg : RestFormulaCfg)
    (hlm2 : cfg.lmMask 2 = true) (hlm4 : cfg.lmMask 4 = true)
    (y1 y2 y3 y4 y5 y6 lo4 : ℝ)
    (h1l : 2.4635 ≤ y1) (h1h : y1 ≤ 2.6508)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ Real.sqrt 8)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4lo2 : 2 ≤ lo4) (h4l : lo4 ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ Real.sqrt 8)
    (hlm_pt : ∀ b3 b4 b5 : ℝ, 2 ≤ b3 → b3 ≤ y3 → lo4 ≤ b4 → b4 ≤ y4 → 2 ≤ b5 → b5 ≤ y5 →
      ∀ i : Fin 6, if cfg.lmMask i then vec6 y1 y2 b3 b4 b5 y6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 y1 y2 b3 b4 b5 y6 i)
    (hgt4 : ∀ b4 : ℝ, lo4 < b4 → b4 ≤ y4 → cfg.lmMask 3 = false → 2 * h0 < b4)
    (hface4 : 0 < restGamma4F cfg (vec6 y1 y2 2 lo4 2 y6) ∨
      yOfX rad2X y1 y2 2 lo4 2 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2)
    (hs3 : ∀ b4 : ℝ, lo4 < b4 → b4 ≤ y4 →
      0 < restGamma4F cfg (vec6 y1 y2 2 b4 2 y6) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 y2 2 b4 2 y6) ∨
      yOfX rad2X y1 y2 2 b4 2 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2)
    (hs2 : ∀ b5 : ℝ, 2 < b5 → b5 ≤ y5 →
      0 < restGamma4F cfg (vec6 y1 y2 2 y4 b5 y6) ∨ 0 < restDerivTarget 4 cfg (vec6 y1 y2 2 y4 b5 y6) ∨
      yOfX rad2X y1 y2 2 y4 b5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2)
    (hs1 : ∀ b3 : ℝ, 2 < b3 → b3 ≤ y3 →
      0 < restGamma4F cfg (vec6 y1 y2 b3 y4 y5 y6) ∨ 0 < restDerivTarget 2 cfg (vec6 y1 y2 b3 y4 y5 y6) ∨
      yOfX rad2X y1 y2 b3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2) :
    0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
  have hdom_mk : ∀ b3 b4 b5 : ℝ, 2 ≤ b3 → b3 ≤ y3 → lo4 ≤ b4 → b4 ≤ y4 → 2 ≤ b5 → b5 ≤ y5 →
      RestCornerDom (vec6 y1 y2 b3 b4 b5 y6) := fun b3 b4 b5 hb3l hb3h hb4l hb4h hb5l hb5h =>
    restCornerDom_of_bounds h1l h1h (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_hminus_le_sqrt8, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  -- Step A: pin y4 ∈ [lo4, y4] down to lo4 on (y3 = 2, y5 = 2)
  have hA : 0 < restGamma4F cfg (vec6 y1 y2 2 y4 2 y6) ∨
      yOfX rad2X y1 y2 2 y4 2 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
    have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1 y2 2 lo4 2 y6 i ≤ z i ∧ z i ≤ vec6 y1 y2 2 y4 2 y6 i) →
        z = vec6 y1 y2 2 (z 3) 2 y6 := fun z hz => by
      funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
    exact pin_axis_rad2_eta cfg 3 (Or.inr (Or.inl rfl))
      (vec6 y1 y2 2 lo4 2 y6) (vec6 y1 y2 2 y4 2 y6)
      (fun z hz => by rw [hEqz z hz]; exact hdom_mk 2 (z 3) 2 le_rfl h3l (hz 3).1 (hz 3).2 le_rfl h5l)
      (fun z hz => by rw [hEqz z hz]; exact hlm_pt 2 (z 3) 2 le_rfl h3l (hz 3).1 (hz 3).2 le_rfl h5l)
      (fun z hz hlt hlm3 => hgt4 (z 3) hlt (hz 3).2 hlm3)
      (fun z hz hz3 => by rw [hEqz z hz, hz3]; exact hface4)
      (fun z hz hlt => by rw [hEqz z hz]; exact hs3 (z 3) hlt (hz 3).2)
      (vec6 y1 y2 2 y4 2 y6) (fun i => by fin_cases i <;> simp [vec6, h4l])
  -- Step B: pin y5 ∈ [2, y5] down to 2 on (y3 = 2)
  have hB : 0 < restGamma4F cfg (vec6 y1 y2 2 y4 y5 y6) ∨
      yOfX rad2X y1 y2 2 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
    have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1 y2 2 y4 2 y6 i ≤ z i ∧ z i ≤ vec6 y1 y2 2 y4 y5 y6 i) →
        z = vec6 y1 y2 2 y4 (z 4) y6 := fun z hz => by
      funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
    exact pin_axis_rad2_eta cfg 4 (Or.inr (Or.inr rfl))
      (vec6 y1 y2 2 y4 2 y6) (vec6 y1 y2 2 y4 y5 y6)
      (fun z hz => by rw [hEqz z hz]; exact hdom_mk 2 y4 (z 4) le_rfl h3l h4l le_rfl (hz 4).1 (hz 4).2)
      (fun z hz => by rw [hEqz z hz]; exact hlm_pt 2 y4 (z 4) le_rfl h3l h4l le_rfl (hz 4).1 (hz 4).2)
      (fun _ _ _ h => by rw [hlm4] at h; cases h)
      (fun z hz hz4 => by rw [hEqz z hz, hz4]; exact hA)
      (fun z hz hlt => by rw [hEqz z hz]; exact hs2 (z 4) hlt (hz 4).2)
      (vec6 y1 y2 2 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6, h5l])
  -- Step C: pin y3 ∈ [2, y3] down to 2
  have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1 y2 2 y4 y5 y6 i ≤ z i ∧ z i ≤ vec6 y1 y2 y3 y4 y5 y6 i) →
      z = vec6 y1 y2 (z 2) y4 y5 y6 := fun z hz => by
    funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
  exact pin_axis_rad2_eta cfg 2 (Or.inl rfl)
    (vec6 y1 y2 2 y4 y5 y6) (vec6 y1 y2 y3 y4 y5 y6)
    (fun z hz => by rw [hEqz z hz]; exact hdom_mk (z 2) y4 y5 (hz 2).1 (hz 2).2 h4l le_rfl h5l le_rfl)
    (fun z hz => by rw [hEqz z hz]; exact hlm_pt (z 2) y4 y5 (hz 2).1 (hz 2).2 h4l le_rfl h5l le_rfl)
    (fun _ _ _ h => by rw [hlm2] at h; cases h)
    (fun z hz hz2 => by rw [hEqz z hz, hz2]; exact hB)
    (fun z hz hlt => by rw [hEqz z hz]; exact hs1 (z 2) hlt (hz 2).2)
    (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6, h3l])

/-- Universal `Z2_15_24` 2D `{2, 4}` + `4`-pin closer for `[.rad2Gt2, .eta126Lt]`
(used by `FHBVYXZv2a` and all 4 bands of `QITNPEA5400790175a`!). -/
theorem close_z2_35_4_rad2_eta (cfg : RestFormulaCfg)
    (hlm_z2 : ∀ i : Fin 6, cfg.lmMask (cOxIdx3 i) = cfg.lmMask i)
    (hlm2 : cfg.lmMask 2 = true) (hlm4 : cfg.lmMask 4 = true)
    (y1 y2 y3 y4 y5 y6 lo4 : ℝ)
    (h1l : 2.4635 ≤ y1) (h1h : y1 ≤ 2.6508)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4lo2 : 2 ≤ lo4) (h4l : lo4 ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hlm_pt : ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      lo4 ≤ a4 → a4 ≤ y4 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      ∀ i : Fin 6, if cfg.lmMask i then vec6 y1 a2 a3 a4 a5 a6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 y1 a2 a3 a4 a5 a6 i)
    (hgt4 : ∀ b4 : ℝ, lo4 < b4 → b4 ≤ y4 → cfg.lmMask 3 = false → 2 * h0 < b4)
    (hface4 : ∀ a2 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 a2 2 lo4 2 a6) ∨
      yOfX rad2X y1 a2 2 lo4 2 a6 > 2 ∨ eta_y y1 a2 a6 ^ 2 < 1.34 ^ 2)
    (hs3 : ∀ a2 b4 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → lo4 < b4 → b4 ≤ y4 → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 a2 2 b4 2 a6) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 a2 2 b4 2 a6) ∨
      yOfX rad2X y1 a2 2 b4 2 a6 > 2 ∨ eta_y y1 a2 a6 ^ 2 < 1.34 ^ 2)
    (hs2 : ∀ a2 b5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 < b5 → b5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 a2 2 y4 b5 a6) ∨ 0 < restDerivTarget 4 cfg (vec6 y1 a2 2 y4 b5 a6) ∨
      yOfX rad2X y1 a2 2 y4 b5 a6 > 2 ∨ eta_y y1 a2 a6 ^ 2 < 1.34 ^ 2)
    (hs1 : ∀ b3 b5 : ℝ, 2 < b3 → b3 ≤ y3 → 2 < b5 → b5 ≤ y5 →
      0 < restGamma4F cfg (vec6 y1 y2 b3 y4 b5 y6) ∨
      (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 b3 y4 b5 y6)) ∨
      yOfX rad2X y1 y2 b3 y4 b5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2) :
    0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
  have hdom_mk : ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      lo4 ≤ a4 → a4 ≤ y4 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      RestCornerDom (vec6 y1 a2 a3 a4 a5 a6) := fun a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    restCornerDom_of_bounds h1l h1h (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_hminus_le_sqrt8, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  -- Step A: y3 = 2, y5 = 2 for arbitrary (a2, a6)
  have hA : ∀ a2 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 a2 2 y4 2 a6) ∨
      yOfX rad2X y1 a2 2 y4 2 a6 > 2 ∨ eta_y y1 a2 a6 ^ 2 < 1.34 ^ 2 := by
    intro a2 a6 ha2l ha2h ha6l ha6h
    have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1 a2 2 lo4 2 a6 i ≤ z i ∧ z i ≤ vec6 y1 a2 2 y4 2 a6 i) →
        z = vec6 y1 a2 2 (z 3) 2 a6 := fun z hz => by
      funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
    exact pin_axis_rad2_eta cfg 3 (Or.inr (Or.inl rfl))
      (vec6 y1 a2 2 lo4 2 a6) (vec6 y1 a2 2 y4 2 a6)
      (fun z hz => by rw [hEqz z hz]; exact hdom_mk a2 2 (z 3) 2 a6 ha2l ha2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (hz 3).1 (hz 3).2 le_rfl (by linarith [nb17_two_hminus_bounds.1]) ha6l ha6h)
      (fun z hz => by rw [hEqz z hz]; exact hlm_pt a2 2 (z 3) 2 a6 ha2l ha2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (hz 3).1 (hz 3).2 le_rfl (by linarith [nb17_two_hminus_bounds.1]) ha6l ha6h)
      (fun z hz hlt hlm3 => hgt4 (z 3) hlt (hz 3).2 hlm3)
      (fun z hz hz3 => by rw [hEqz z hz, hz3]; exact hface4 a2 a6 ha2l ha2h ha6l ha6h)
      (fun z hz hlt => by rw [hEqz z hz]; exact hs3 a2 (z 3) a6 ha2l ha2h hlt (hz 3).2 ha6l ha6h)
      (vec6 y1 a2 2 y4 2 a6) (fun i => by fin_cases i <;> simp [vec6, h4l])
  -- Step B: y3 = 2, arbitrary b5 ∈ [2, 2*hminus], arbitrary (a2, a6)
  have hB : ∀ a2 b5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ b5 → b5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 a2 2 y4 b5 a6) ∨
      yOfX rad2X y1 a2 2 y4 b5 a6 > 2 ∨ eta_y y1 a2 a6 ^ 2 < 1.34 ^ 2 := by
    intro a2 b5 a6 ha2l ha2h hb5l hb5h ha6l ha6h
    have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1 a2 2 y4 2 a6 i ≤ z i ∧ z i ≤ vec6 y1 a2 2 y4 b5 a6 i) →
        z = vec6 y1 a2 2 y4 (z 4) a6 := fun z hz => by
      funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
    exact pin_axis_rad2_eta cfg 4 (Or.inr (Or.inr rfl))
      (vec6 y1 a2 2 y4 2 a6) (vec6 y1 a2 2 y4 b5 a6)
      (fun z hz => by rw [hEqz z hz]; exact hdom_mk a2 2 y4 (z 4) a6 ha2l ha2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) h4l le_rfl (hz 4).1 (le_trans (hz 4).2 hb5h) ha6l ha6h)
      (fun z hz => by rw [hEqz z hz]; exact hlm_pt a2 2 y4 (z 4) a6 ha2l ha2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) h4l le_rfl (hz 4).1 (le_trans (hz 4).2 hb5h) ha6l ha6h)
      (fun _ _ _ h => by rw [hlm4] at h; cases h)
      (fun z hz hz4 => by rw [hEqz z hz, hz4]; exact hA a2 a6 ha2l ha2h ha6l ha6h)
      (fun z hz hlt => by rw [hEqz z hz]; exact hs2 a2 (z 4) a6 ha2l ha2h hlt (le_trans (hz 4).2 hb5h) ha6l ha6h)
      (vec6 y1 a2 2 y4 b5 a6) (fun i => by fin_cases i <;> simp [vec6, hb5l])
  -- Step B': y5 = 2, arbitrary b3 ∈ [2, 2*hminus] by cOxIdx3 mirror of hB!
  have hB' : ∀ b3 : ℝ, 2 ≤ b3 → b3 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 b3 y4 2 y6) ∨
      yOfX rad2X y1 y2 b3 y4 2 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
    intro b3 hb3l hb3h
    have heq : permAct cOxIdx3 (vec6 y1 y2 b3 y4 2 y6) = vec6 y1 y6 2 y4 b3 y2 := by
      funext i; fin_cases i <;> rfl
    rcases hB y6 b3 y2 h6l h6h hb3l hb3h h2l h2h with hF | hR | hE
    · rw [← heq, restGamma4F_perm_V4 cfg cOxIdx3 (Or.inr (Or.inr rfl))] at hF; exact Or.inl hF
    · have := (v4_perm_invariants cOxIdx3 (Or.inr (Or.inr rfl)) (vec6 y1 y2 b3 y4 2 y6)).2.1
      simp only [permAct, cOxIdx3, vec6] at this; exact Or.inr (Or.inl (by linarith))
    · rw [eta_symm_w3] at hE; exact Or.inr (Or.inr hE)
  -- Step C: 2D downward Fermat on S = {2, 4} over [2, y3] × [2, y5]!
  let lo : Fin 6 → ℝ := vec6 y1 y2 2 y4 2 y6
  let hi : Fin 6 → ℝ := vec6 y1 y2 y3 y4 y5 y6
  have hEqz : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, lo i ≤ z i ∧ z i ≤ hi i) → z = vec6 y1 y2 (z 2) y4 (z 4) y6 := fun z hz => by
    funext i; have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | (simp only [lo, hi, vec6] at hzi; exact le_antisymm hzi.2 hzi.1)
  exact pos_of_downward_fermat_left (S := {2, 4}) (a := lo) (b := hi)
    (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2 ∨ eta_y (z 0) (z 1) (z 5) ^ 2 < 1.34 ^ 2)
    (restGamma4F_continuousOn cfg
      (fun z hz i => by
        have hdomz := hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2 (Set.mem_univ 2)).1 (le_trans (hz 2 (Set.mem_univ 2)).2 h3h)
          h4l le_rfl (hz 4 (Set.mem_univ 4)).1 (le_trans (hz 4 (Set.mem_univ 4)).2 h5h) h6l h6h
        rw [hEqz z (fun j => hz j (Set.mem_univ j))]; linarith [(hdomz.2.2.1 i).1])
      (fun z hz => by
        rw [hEqz z (fun j => hz j (Set.mem_univ j))]
        exact (hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2 (Set.mem_univ 2)).1 (le_trans (hz 2 (Set.mem_univ 2)).2 h3h)
          h4l le_rfl (hz 4 (Set.mem_univ 4)).1 (le_trans (hz 4 (Set.mem_univ 4)).2 h5h) h6l h6h).2.2.2))
    (fun y z hzy hyb heq hGz => by
      have hdom_y := hdom_mk y2 (y 2) y4 (y 4) y6 h2l h2h (le_trans (hzy 2).1 (hzy 2).2) (le_trans (hyb 2) h3h)
        h4l le_rfl (le_trans (hzy 4).1 (hzy 4).2) (le_trans (hyb 4) h5h) h6l h6h
      have hdom_z := hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hzy 2).1 (le_trans (le_trans (hzy 2).2 (hyb 2)) h3h)
        h4l le_rfl (hzy 4).1 (le_trans (le_trans (hzy 4).2 (hyb 4)) h5h) h6l h6h
      have hyeq := hEqz y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩)
      have hzeq := hEqz z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)
      rcases hGz with hR | hE
      · exact Or.inl (rad2Gt2_downward (by rwa [hyeq]) (by rwa [hzeq]) (fun i => (hzy i).2) hR)
      · exact Or.inr (by rw [← heq 0 (by decide), ← heq 1 (by decide), ← heq 5 (by decide)]; exact hE))
    (fun k hk z hz hzk => by
      rw [hEqz z hz]
      simp at hk; rcases hk with rfl | rfl
      · simp [lo, vec6] at hzk; rw [hzk]; exact hB y2 (z 4) y6 h2l h2h (hz 4).1 (le_trans (hz 4).2 h5h) h6l h6h
      · simp [lo, vec6] at hzk; rw [hzk]; exact hB' (z 2) (hz 2).1 (le_trans (hz 2).2 h3h))
    (fun z hz hgt => by
      rw [hEqz z hz]
      have hdomz := hdom_mk y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2).1 (le_trans (hz 2).2 h3h)
        h4l le_rfl (hz 4).1 (le_trans (hz 4).2 h5h) h6l h6h
      rcases hs1 (z 2) (z 4) (hgt 2 (by simp)) (hz 2).2 (hgt 4 (by simp)) (hz 4).2 with hF | ⟨k, hk, hD⟩ | hR | hE
      · exact Or.inl hF
      · right; right
        have hlmk : cfg.lmMask k = true := by simp at hk; rcases hk with rfl | rfl; exact hlm2; exact hlm4
        refine ⟨k, hk, restDerivTarget k cfg (vec6 y1 y2 (z 2) y4 (z 4) y6) / Real.sqrt (deltaXY (vec6 y1 y2 (z 2) y4 (z 4) y6)), ?_, ?_⟩
        · exact restGamma4F_hasDerivWithinAt_axis k cfg _ (fun i => by linarith [(hdomz.2.2.1 i).1]) hdomz.2.2.2
            (hlm_pt y2 (z 2) y4 (z 4) y6 h2l h2h (hz 2).1 (le_trans (hz 2).2 h3h)
              h4l le_rfl (hz 4).1 (le_trans (hz 4).2 h5h) h6l h6h)
            (fun h => by rw [hlmk] at h; cases h)
        · exact div_pos hD (Real.sqrt_pos.mpr hdomz.2.2.2)
      · exact Or.inr (Or.inl (Or.inl hR))
      · exact Or.inr (Or.inl (Or.inr hE)))
    (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [lo, hi, vec6, h3l, h5l])

/-! ## 1. `nliRestFHBVYXZv2a` -/

private noncomputable def cfgFhb (b0 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 true true true true true, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩

private theorem cfgFhb_eq (b0 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgFhb b0) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.0057 := by
  unfold restGamma4F cfgFhb; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

theorem nliRestFHBVYXZv2a : bank_FHBVYXZv2a := by
  open Kepler.Nli.RestCompact.Shards.nliRestFHBVYXZv2a in
  unfold bank_FHBVYXZv2a
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  -- Apply `cOxIdx1` (`y2 ↔ y3`, `y5 ↔ y6`) so `eta135^2 < 1.34^2` becomes `eta126^2 < 1.34^2`!
  have hperm_core : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus → 2 ≤ a4 → a4 ≤ 2 * hminus →
      2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun > 0.0057 ∨
        yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 ∨ eta_y a1 a2 a6 ^ 2 < 1.34 ^ 2 := by
    intro a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h
    have hband : ∀ (b0 : Bool) (s1 s2 s3 : List RestDagSpec)
        (b1 b2 b3 b4 : CBox6) (t1 t2 t3 t4 : RestTree),
        (if b0 then 2 * hminus ≤ a1 ∧ a1 ≤ 2 * h0 else 2 * h0 ≤ a1 ∧ a1 ≤ 2 * hplus) →
        let cfg := cfgFhb b0
        checkRestTreeAny (s1.map RestDagSpec.mkFn) [.rad2Gt2, .eta126Lt] [] .z2_15_24 b1 t1 →
        checkRestTreeAny (s2.map RestDagSpec.mkFn) [.rad2Gt2, .eta126Lt] [] .id b2 t2 →
        checkRestTreeAny (s3.map RestDagSpec.mkFn) [.rad2Gt2, .eta126Lt] [] .z2_15_24 b3 t3 →
        checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2, .eta126Lt] [] .z2_15_24 b4 t4 →
        (∀ s ∈ s1, (∃ k ∈ ({2, 4} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg) →
        (∀ s ∈ s2, (∃ k ∈ ({4} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg) →
        (∀ s ∈ s3, (∃ k ∈ ({3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg) →
        BoxOK b1 → BoxLmOK cfg b1 → BoxOK b2 → BoxLmOK cfg b2 →
        BoxOK b3 → BoxLmOK cfg b3 → BoxOK b4 → BoxLmOK cfg b4 →
        (∀ c3 c5, 2 ≤ c3 → c3 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → (tBox b1).mem (vec6 a1 a2 c3 a4 c5 a6)) →
        (∀ c2 c5 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → (tBox b2).mem (vec6 a1 c2 2 a4 c5 c6)) →
        (∀ c2 c4 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c4 → c4 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → (tBox b3).mem (vec6 a1 c2 2 c4 2 c6)) →
        (∀ c2 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → (tBox b4).mem (vec6 a1 c2 2 2 2 c6)) →
        gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun > 0.0057 ∨
          yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 ∨ eta_y a1 a2 a6 ^ 2 < 1.34 ^ 2 := by
      intro b0 s1 s2 s3 b1 b2 b3 b4 t1 t2 t3 t4 hb0 cfg ok1 ok2 ok3 ok4 hs1 hs2 hs3 hb1 hlm1 hb2 hlm2 hb3 hlm3 hb4 hlm4 hsub1 hsub2 hsub3 hsub4
      have hdom_mk : ∀ c2 c3 c4 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c3 → c3 ≤ 2 * hminus →
          2 ≤ c4 → c4 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus →
          RestCornerDom (vec6 a1 c2 c3 c4 c5 c6) := fun c2 c3 c4 c5 c6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h =>
        restCornerDom_of_hminus ha1l ha1h (fun i => by fin_cases i <;> simp [vec6] <;> constructor <;> linarith [two_hminus_le_sqrt8, two_hplus_le_sqrt8])
      have hr := close_z2_35_4_rad2_eta cfg
        (fun i => by fin_cases i <;> rfl) rfl rfl a1 a2 a3 a4 a5 a6 2
        (by linarith [two_hminus_lo_rat]) (by linarith [two_hplus_eq])
        ha2l ha2h ha3l ha3h le_rfl ha4l (le_trans ha4h two_hminus_le_sqrt8) ha5l ha5h ha6l ha6h
        (fun c2 c3 c4 c5 c6 _ h2h _ h3h _ h4h _ h5h _ h6h i => by
          fin_cases i <;> simp [cfg, cfgFhb, vec6]
          · cases b0 <;> simp at hb0 ⊢ <;> linarith
          all_goals linarith [two_hminus_lt_two_h0])
        (fun _ _ _ h => by cases h)
        (fun c2 c6 h2l h2h h6l h6h => by
          rcases eval_rad2_eta_tree cfg ∅ .z2_15_24 (Or.inr rfl) (by intro _ _ h; cases h) (fun _ i => by fin_cases i <;> rfl)
            [.gamma4 cfg] b4 t4 ok4 (by intro s hs; simp at hs; exact Or.inr hs) hb4 hlm4
            (vec6 a1 c2 2 2 2 c6) (hsub4 c2 c6 h2l h2h h6l h6h)
            (hdom_mk c2 2 2 2 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) le_rfl (by linarith [nb17_two_hminus_bounds.1]) le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l h6h) with hF | ⟨_, h, _⟩ | hR | hE
          · exact Or.inl hF
          · cases h
          · exact Or.inr (Or.inl hR)
          · exact Or.inr (Or.inr hE))
        (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h => by
          rcases eval_rad2_eta_tree cfg {3} .z2_15_24 (Or.inr rfl) (by intro _ k hk; simp at hk; subst hk; simp [cOxIdx3, vec6])
            (fun _ i => by fin_cases i <;> rfl) s3 b3 t3 ok3 hs3 hb3 hlm3
            (vec6 a1 c2 2 c4 2 c6) (hsub3 c2 c4 c6 h2l h2h (le_of_lt h4l) (le_trans h4h ha4h) h6l h6h)
            (hdom_mk c2 2 c4 2 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt h4l) (le_trans h4h ha4h) le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l h6h) with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
        (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h => by
          rcases eval_rad2_eta_tree cfg {4} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
            s2 b2 t2 ok2 hs2 hb2 hlm2
            (vec6 a1 c2 2 a4 c5 c6) (hsub2 c2 c5 c6 h2l h2h (le_of_lt h5l) h5h h6l h6h)
            (hdom_mk c2 2 a4 c5 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) ha4l ha4h (le_of_lt h5l) h5h h6l h6h) with hF | ⟨k, hk, hD⟩ | hR | hE
          · exact Or.inl hF
          · simp at hk; subst hk; exact Or.inr (Or.inl hD)
          · exact Or.inr (Or.inr (Or.inl hR))
          · exact Or.inr (Or.inr (Or.inr hE)))
        (fun c3 c5 h3l h3h h5l h5h =>
          eval_rad2_eta_tree cfg {2, 4} .z2_15_24 (Or.inr rfl)
            (by intro _ k hk; simp at hk; rcases hk with rfl | rfl <;> simp [cOxIdx3, vec6])
            (fun _ i => by fin_cases i <;> rfl) s1 b1 t1 ok1 hs1 hb1 hlm1
            (vec6 a1 a2 c3 a4 c5 a6) (hsub1 c3 c5 (le_of_lt h3l) (le_trans h3h ha3h) (le_of_lt h5l) (le_trans h5h ha5h))
            (hdom_mk a2 c3 a4 c5 a6 ha2l ha2h (le_of_lt h3l) (le_trans h3h ha3h) ha4l ha4h (le_of_lt h5l) (le_trans h5h ha5h) ha6l ha6h))
      rcases hr with hF | hR | hE
      · rw [cfgFhb_eq] at hF; exact Or.inl (by linarith)
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr hE)
    by_cases ha1 : a1 ≤ 2 * h0
    · let cfg := cfgFhb true
      exact hband true [.deriv 2 cfg, .deriv 4 cfg] [.deriv 4 cfg, .gamma4 cfg] [.deriv 3 cfg, .gamma4 cfg]
        m1_s1_z2_d35F_box m1_s2_d5F_box m1_s3_z2_d4F_box m1_s4_3D_F_box
        m1_s1_z2_d35F_tree m1_s2_d5F_tree m1_s3_z2_d4F_tree m1_s4_3D_F_tree ⟨ha1l, ha1⟩
        m1_s1_z2_d35F_ok_any m1_s2_d5F_ok_any m1_s3_z2_d4F_ok_any m1_s4_3D_F_ok_any
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
        (boxOK_of_decide _ (by simp [m1_s1_z2_d35F_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_s1_z2_d35F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_s1_z2_d35F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_s1_z2_d35F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_s1_z2_d35F_box, cfg, cfgFhb, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m1_s2_d5F_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_s2_d5F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_s2_d5F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_s2_d5F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_s2_d5F_box, cfg, cfgFhb, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m1_s3_z2_d4F_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_s3_z2_d4F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_s3_z2_d4F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_s3_z2_d4F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_s3_z2_d4F_box, cfg, cfgFhb, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m1_s4_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_s4_3D_F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_s4_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_s4_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_s4_3D_F_box, cfg, cfgFhb, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun c3 c5 h3l h3h h5l h5h i => by fin_cases i <;> simp [tBox, m1_s1_z2_d35F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h i => by fin_cases i <;> simp [tBox, m1_s2_d5F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h i => by fin_cases i <;> simp [tBox, m1_s3_z2_d4F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun c2 c6 h2l h2h h6l h6h i => by fin_cases i <;> simp [tBox, m1_s4_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
    · exact Kepler.Nli.RestCompact.FhbM0.fhb_m0_close a1 a2 a3 a4 a5 a6
        (le_of_not_ge ha1) ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h
  -- Invoke `hperm_core` at `cOxIdx1 (y1, y2, y3, y4, y5, y6) = (y1, y3, y2, y4, y6, y5)`!
  have hinv := v4_perm_invariants cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6)
  rcases hperm_core y1 y3 y2 y4 y6 y5 h1l h1h h3l h3h h2l h2h h4l h4h h6l h6h h5l h5h with hF | hR | hE
  · left; have hg := restGamma4F_perm_V4 (cfgFhb true) cOxIdx1 (Or.inl rfl) (vec6 y1 y2 y3 y4 y5 y6)
    rw [permAct_cOxIdx1_vec6] at hg; simp only [cfgFhb_eq] at hg; linarith
  · exact Or.inr (Or.inl (by have := hinv.2.1; simp only [permAct, cOxIdx1, vec6] at this; linarith))
  · exact Or.inr (Or.inr hE)

/-! ## 3. `nliRestQITNPEA5400790175a` -/

private noncomputable def cfg54a (b0 b3 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 1⟩, vec6 b0 true true b3 true true, ⟨0, 0⟩, ⟨-107, 9999⟩, false⟩

private theorem cfg54a_eq (b0 b3 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfg54a b0 b3) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb - 0.0057 := by
  unfold restGamma4F cfg54a betaBumpLb
  simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

theorem nliRestQITNPEA5400790175a : bank_QITNPEA5400790175a := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA5400790175a in
  unfold bank_QITNPEA5400790175a
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hband_M : ∀ (b0 : Bool) (b1 b2 b3 b4 : CBox6) (t1 t2 t3 t4 : RestTree),
      (if b0 then 2 * hminus ≤ y1 ∧ y1 ≤ 2 * h0 else 2 * h0 ≤ y1 ∧ y1 ≤ 2 * hplus) →
      let cfg := cfg54a b0 true
      checkRestTreeAny [mkRestDerivNodes 2 cfg, mkRestDerivNodes 4 cfg] [.rad2Gt2, .eta126Lt] [] .z2_15_24 b1 t1 →
      checkRestTreeAny [mkRestDerivNodes 4 cfg] [.rad2Gt2, .eta126Lt] [] .id b2 t2 →
      checkRestTreeAny [mkRestGamma4Nodes cfg, mkRestDerivNodes 3 cfg] [.rad2Gt2, .eta126Lt] [] .z2_15_24 b3 t3 →
      checkRestTreeAny [mkRestGamma4Nodes cfg] [.rad2Gt2, .eta126Lt] [] .z2_15_24 b4 t4 →
      BoxOK b1 → BoxLmOK cfg b1 → BoxOK b2 → BoxLmOK cfg b2 →
      BoxOK b3 → BoxLmOK cfg b3 → BoxOK b4 → BoxLmOK cfg b4 →
      (∀ a2 a3 a4 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
        (4927 / 2000 : ℝ) ≤ a4 → a4 ≤ 2 * h0 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        (tBox b1).mem (vec6 y1 a2 a3 a4 a5 a6)) →
      (∀ a2 a4 a5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → (4927 / 2000 : ℝ) ≤ a4 → a4 ≤ 2 * h0 →
        2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus → (tBox b2).mem (vec6 y1 a2 2 a4 a5 a6)) →
      (∀ a2 a4 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → (4927 / 2000 : ℝ) ≤ a4 → a4 ≤ 2 * h0 →
        2 ≤ a6 → a6 ≤ 2 * hminus → (tBox b3).mem (vec6 y1 a2 2 a4 2 a6)) →
      (∀ a2 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus → (tBox b4).mem (vec6 y1 a2 2 (4927 / 2000) 2 a6)) →
      ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
        2 * hminus ≤ a4 → a4 ≤ 2 * h0 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        gamma4fgcy y1 a2 a3 a4 a5 a6 lmfun / 2 + betaBumpLb > 0.0057 ∨
          yOfX rad2X y1 a2 a3 a4 a5 a6 > 2 ∨ eta_y y1 a2 a6 ^ 2 < 1.34 ^ 2 := by
    intro b0 b1 b2 b3 b4 t1 t2 t3 t4 hb0 cfg ok1 ok2 ok3 ok4 hb1 hlm1 hb2 hlm2 hb3 hlm3 hb4 hlm4 hsub1 hsub2 hsub3 hsub4
      a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h
    have hdom_mk : ∀ c2 c3 c4 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c3 → c3 ≤ 2 * hminus →
        (4927 / 2000 : ℝ) ≤ c4 → c4 ≤ 2 * h0 → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus →
        RestCornerDom (vec6 y1 c2 c3 c4 c5 c6) := fun c2 c3 c4 c5 c6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h =>
      restCornerDom_of_hminus h1l h1h (fun i => by
        fin_cases i <;> simp [vec6] <;> constructor <;>
          linarith [two_hminus_le_sqrt8, two_hplus_le_sqrt8, two_h0_lt_two_hplus])
    have hr := close_z2_35_4_rad2_eta cfg (fun i => by fin_cases i <;> rfl) rfl rfl
      y1 a2 a3 a4 a5 a6 (4927 / 2000) (by linarith [two_hminus_lo_rat]) (by linarith [two_hplus_eq])
      ha2l ha2h ha3l ha3h (by norm_num) (by linarith [two_hminus_lo_rat]) (by linarith [two_h0_lt_two_hplus, two_hplus_le_sqrt8])
      ha5l ha5h ha6l ha6h
      (fun c2 c3 c4 c5 c6 _ h2h _ h3h _ h4h _ h5h _ h6h i => by
        fin_cases i <;> simp [cfg, cfg54a, vec6]
        · cases b0 <;> simp at hb0 ⊢ <;> linarith
        all_goals linarith [two_hminus_lt_two_h0])
      (fun _ _ _ h => by cases h)
      (fun c2 c6 h2l h2h h6l h6h => by
        rcases eval_rad2_eta_tree cfg ∅ .z2_15_24 (Or.inr rfl) (by intro _ _ h; cases h) (fun _ i => by fin_cases i <;> rfl)
          [.gamma4 cfg] b4 t4 ok4 (by intro s hs; simp at hs; exact Or.inr hs) hb4 hlm4
          (vec6 y1 c2 2 (4927 / 2000) 2 c6) (hsub4 c2 c6 h2l h2h h6l h6h)
          (hdom_mk c2 2 (4927 / 2000) 2 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) le_rfl (by linarith [two_h0_eq]) le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l h6h) with hF | ⟨_, h, _⟩ | hR | hE
        · exact Or.inl hF
        · cases h
        · exact Or.inr (Or.inl hR)
        · exact Or.inr (Or.inr hE))
      (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h => by
        rcases eval_rad2_eta_tree cfg {3} .z2_15_24 (Or.inr rfl) (by intro _ k hk; simp at hk; subst hk; simp [cOxIdx3, vec6])
          (fun _ i => by fin_cases i <;> rfl) [.gamma4 cfg, .deriv 3 cfg] b3 t3 ok3
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inr rfl; exact Or.inl ⟨3, by decide, rfl⟩)
          hb3 hlm3 (vec6 y1 c2 2 c4 2 c6) (hsub3 c2 c4 c6 h2l h2h (le_of_lt h4l) (le_trans h4h ha4h) h6l h6h)
          (hdom_mk c2 2 c4 2 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt h4l) (le_trans h4h ha4h) le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l h6h) with hF | ⟨k, hk, hD⟩ | hR | hE
        · exact Or.inl hF
        · simp at hk; subst hk; exact Or.inr (Or.inl hD)
        · exact Or.inr (Or.inr (Or.inl hR))
        · exact Or.inr (Or.inr (Or.inr hE)))
      (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h => by
        rcases eval_rad2_eta_tree cfg {4} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
          [.deriv 4 cfg] b2 t2 ok2 (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
          hb2 hlm2 (vec6 y1 c2 2 a4 c5 c6) (hsub2 c2 a4 c5 c6 h2l h2h (by linarith [two_hminus_lo_rat]) ha4h (le_of_lt h5l) h5h h6l h6h)
          (hdom_mk c2 2 a4 c5 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (by linarith [two_hminus_lo_rat]) ha4h (le_of_lt h5l) h5h h6l h6h) with hF | ⟨k, hk, hD⟩ | hR | hE
        · exact Or.inl hF
        · simp at hk; subst hk; exact Or.inr (Or.inl hD)
        · exact Or.inr (Or.inr (Or.inl hR))
        · exact Or.inr (Or.inr (Or.inr hE)))
      (fun c3 c5 h3l h3h h5l h5h =>
        eval_rad2_eta_tree cfg {2, 4} .z2_15_24 (Or.inr rfl)
          (by intro _ k hk; simp at hk; rcases hk with rfl | rfl <;> simp [cOxIdx3, vec6])
          (fun _ i => by fin_cases i <;> rfl) [.deriv 2 cfg, .deriv 4 cfg] b1 t1 ok1
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
          hb1 hlm1 (vec6 y1 a2 c3 a4 c5 a6) (hsub1 a2 c3 a4 c5 a6 ha2l ha2h (le_of_lt h3l) (le_trans h3h ha3h) (by linarith [two_hminus_lo_rat]) ha4h (le_of_lt h5l) (le_trans h5h ha5h) ha6l ha6h)
          (hdom_mk a2 c3 a4 c5 a6 ha2l ha2h (le_of_lt h3l) (le_trans h3h ha3h) (by linarith [two_hminus_lo_rat]) ha4h (le_of_lt h5l) (le_trans h5h ha5h) ha6l ha6h))
    rcases hr with hF | hR | hE
    · rw [cfg54a_eq] at hF; exact Or.inl (by linarith)
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inr hE)
  have hband_L : ∀ (b0 : Bool) (b1 b2 b3 : CBox6) (t1 t2 t3 : RestTree),
      (if b0 then 2 * hminus ≤ y1 ∧ y1 ≤ 2 * h0 else 2 * h0 ≤ y1 ∧ y1 ≤ 2 * hplus) →
      2 * h0 ≤ y4 →
      (∀ a2 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        gamma4fgcy y1 a2 2 (2 * h0) 2 a6 lmfun / 2 + betaBumpLb > 0.0057 ∨
          yOfX rad2X y1 a2 2 (2 * h0) 2 a6 > 2 ∨ eta_y y1 a2 a6 ^ 2 < 1.34 ^ 2) →
      let cfg := cfg54a b0 false
      checkRestTreeAny [mkRestDerivNodes 2 cfg, mkRestDerivNodes 4 cfg] [.rad2Gt2, .eta126Lt] [] .z2_15_24 b1 t1 →
      checkRestTreeAny [mkRestDerivNodes 4 cfg] [.rad2Gt2, .eta126Lt] [] .id b2 t2 →
      checkRestTreeAny [mkRestDerivNodes 3 cfg, mkRestGamma4Nodes cfg] [.rad2Gt2, .eta126Lt] [] .z2_15_24 b3 t3 →
      BoxOK b1 → BoxLmOK cfg b1 → BoxOK b2 → BoxLmOK cfg b2 → BoxOK b3 → BoxLmOK cfg b3 →
      (∀ c3 c5, 2 ≤ c3 → c3 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → (tBox b1).mem (vec6 y1 y2 c3 y4 c5 y6)) →
      (∀ a2 c5 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus → (tBox b2).mem (vec6 y1 a2 2 y4 c5 a6)) →
      (∀ a2 c4 a6, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 * h0 ≤ c4 → c4 ≤ Real.sqrt 8 → 2 ≤ a6 → a6 ≤ 2 * hminus → (tBox b3).mem (vec6 y1 a2 2 c4 2 a6)) →
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb > 0.0057 ∨
        yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
    intro b0 b1 b2 b3 t1 t2 t3 hb0 hy4ge h2h0 cfg ok1 ok2 ok3 hb1 hlm1 hb2 hlm2 hb3 hlm3 hsub1 hsub2 hsub3
    have hdom_mk : ∀ c2 c3 c4 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c3 → c3 ≤ 2 * hminus →
        2 * h0 ≤ c4 → c4 ≤ Real.sqrt 8 → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus →
        RestCornerDom (vec6 y1 c2 c3 c4 c5 c6) := fun c2 c3 c4 c5 c6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h =>
      restCornerDom_of_hminus h1l h1h (fun i => by
        fin_cases i <;> simp [vec6] <;> constructor <;>
          linarith [two_hminus_le_sqrt8, two_hplus_le_sqrt8, two_h0_eq])
    have hr := close_z2_35_4_rad2_eta cfg (fun i => by fin_cases i <;> rfl) rfl rfl
      y1 y2 y3 y4 y5 y6 (2 * h0) (by linarith [two_hminus_lo_rat]) (by linarith [two_hplus_eq])
      h2l h2h h3l h3h (by linarith [two_h0_eq]) hy4ge h4h h5l h5h h6l h6h
      (fun c2 c3 c4 c5 c6 _ h2h _ h3h h4l _ _ h5h _ h6h i => by
        fin_cases i <;> simp [cfg, cfg54a, vec6]
        · cases b0 <;> simp at hb0 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0]
        · exact h4l
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0])
      (fun _ hlt _ _ => hlt)
      (fun c2 c6 h2l' h2h' h6l' h6h' => by
        rcases h2h0 c2 c6 h2l' h2h' h6l' h6h' with hF | hR | hE
        · left; rw [cfg54a_eq]; linarith
        · exact Or.inr (Or.inl hR)
        · exact Or.inr (Or.inr hE))
      (fun c2 c4 c6 h2l' h2h' h4l' h4h' h6l' h6h' => by
        rcases eval_rad2_eta_tree cfg {3} .z2_15_24 (Or.inr rfl) (by intro _ k hk; simp at hk; subst hk; simp [cOxIdx3, vec6])
          (fun _ i => by fin_cases i <;> rfl) [.deriv 3 cfg, .gamma4 cfg] b3 t3 ok3
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
          hb3 hlm3 (vec6 y1 c2 2 c4 2 c6) (hsub3 c2 c4 c6 h2l' h2h' (le_of_lt h4l') (le_trans h4h' h4h) h6l' h6h')
          (hdom_mk c2 2 c4 2 c6 h2l' h2h' le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt h4l') (le_trans h4h' h4h) le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l' h6h') with hF | ⟨k, hk, hD⟩ | hR | hE
        · exact Or.inl hF
        · simp at hk; subst hk; exact Or.inr (Or.inl hD)
        · exact Or.inr (Or.inr (Or.inl hR))
        · exact Or.inr (Or.inr (Or.inr hE)))
      (fun c2 c5 c6 h2l' h2h' h5l' h5h' h6l' h6h' => by
        rcases eval_rad2_eta_tree cfg {4} .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
          [.deriv 4 cfg] b2 t2 ok2 (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
          hb2 hlm2 (vec6 y1 c2 2 y4 c5 c6) (hsub2 c2 c5 c6 h2l' h2h' (le_of_lt h5l') h5h' h6l' h6h')
          (hdom_mk c2 2 y4 c5 c6 h2l' h2h' le_rfl (by linarith [nb17_two_hminus_bounds.1]) hy4ge h4h (le_of_lt h5l') h5h' h6l' h6h') with hF | ⟨k, hk, hD⟩ | hR | hE
        · exact Or.inl hF
        · simp at hk; subst hk; exact Or.inr (Or.inl hD)
        · exact Or.inr (Or.inr (Or.inl hR))
        · exact Or.inr (Or.inr (Or.inr hE)))
      (fun c3 c5 h3l' h3h' h5l' h5h' =>
        eval_rad2_eta_tree cfg {2, 4} .z2_15_24 (Or.inr rfl)
          (by intro _ k hk; simp at hk; rcases hk with rfl | rfl <;> simp [cOxIdx3, vec6])
          (fun _ i => by fin_cases i <;> rfl) [.deriv 2 cfg, .deriv 4 cfg] b1 t1 ok1
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
          hb1 hlm1 (vec6 y1 y2 c3 y4 c5 y6) (hsub1 c3 c5 (le_of_lt h3l') (le_trans h3h' h3h) (le_of_lt h5l') (le_trans h5h' h5h))
          (hdom_mk y2 c3 y4 c5 y6 h2l h2h (le_of_lt h3l') (le_trans h3h' h3h) hy4ge h4h (le_of_lt h5l') (le_trans h5h' h5h) h6l h6h))
    rcases hr with hF | hR | hE
    · rw [cfg54a_eq] at hF; exact Or.inl (by linarith)
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inr hE)
  by_cases hy1 : y1 ≤ 2 * h0
  · let cfgM := cfg54a true true
    have hM := hband_M true m1_M_s1_z2_d35_box m1_M_s2_d5_box m1_M_s3_z2_d4F_box m1_M_s4_3D_F_box
      m1_M_s1_z2_d35_tree m1_M_s2_d5_tree m1_M_s3_z2_d4F_tree m1_M_s4_3D_F_tree ⟨h1l, hy1⟩
      m1_M_s1_z2_d35_ok_any m1_M_s2_d5_ok_any m1_M_s3_z2_d4F_ok_any m1_M_s4_3D_F_ok_any
      (boxOK_of_decide _ (by simp [m1_M_s1_z2_d35_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_M_s1_z2_d35_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_M_s1_z2_d35_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_M_s1_z2_d35_box, vec6, qrToQ_toR] <;> norm_num))
      (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_M_s1_z2_d35_box, cfgM, cfg54a, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
      (boxOK_of_decide _ (by simp [m1_M_s2_d5_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_M_s2_d5_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_M_s2_d5_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_M_s2_d5_box, vec6, qrToQ_toR] <;> norm_num))
      (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_M_s2_d5_box, cfgM, cfg54a, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
      (boxOK_of_decide _ (by simp [m1_M_s3_z2_d4F_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_M_s3_z2_d4F_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_M_s3_z2_d4F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_M_s3_z2_d4F_box, vec6, qrToQ_toR] <;> norm_num))
      (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_M_s3_z2_d4F_box, cfgM, cfg54a, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
      (boxOK_of_decide _ (by simp [m1_M_s4_3D_F_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_M_s4_3D_F_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_M_s4_3D_F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_M_s4_3D_F_box, vec6, qrToQ_toR] <;> norm_num))
      (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_M_s4_3D_F_box, cfgM, cfg54a, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
      (fun a2 a3 a4 a5 a6 h2l' h2h' h3l' h3h' h4l' h4h' h5l' h5h' h6l' h6h' i => by fin_cases i <;> simp [tBox, m1_M_s1_z2_d35_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (fun a2 a4 a5 a6 h2l' h2h' h4l' h4h' h5l' h5h' h6l' h6h' i => by fin_cases i <;> simp [tBox, m1_M_s2_d5_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (fun a2 a4 a6 h2l' h2h' h4l' h4h' h6l' h6h' i => by fin_cases i <;> simp [tBox, m1_M_s3_z2_d4F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
      (fun a2 a6 h2l' h2h' h6l' h6h' i => by fin_cases i <;> simp [tBox, m1_M_s4_3D_F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
    by_cases hy4 : y4 ≤ 2 * h0
    · exact hM y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h
    · let cfgL := cfg54a true false
      exact hband_L true m1_L_s1_z2_d35_box m1_L_s2_d5_box m1_L_s3_z2_d4F_box
        m1_L_s1_z2_d35_tree m1_L_s2_d5_tree m1_L_s3_z2_d4F_tree ⟨h1l, hy1⟩ (le_of_not_ge hy4)
        (fun a2 a6 h2l' h2h' h6l' h6h' => hM a2 2 (2 * h0) 2 a6 h2l' h2h' le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt two_hminus_lt_two_h0) le_rfl le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l' h6h')
        m1_L_s1_z2_d35_ok_any m1_L_s2_d5_ok_any m1_L_s3_z2_d4F_ok_any
        (boxOK_of_decide _ (by simp [m1_L_s1_z2_d35_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_L_s1_z2_d35_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_L_s1_z2_d35_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_L_s1_z2_d35_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_L_s1_z2_d35_box, cfgL, cfg54a, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m1_L_s2_d5_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_L_s2_d5_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_L_s2_d5_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_L_s2_d5_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_L_s2_d5_box, cfgL, cfg54a, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m1_L_s3_z2_d4F_box, vec6, qrToQ_toR]; norm_num) (by simp [m1_L_s3_z2_d4F_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_L_s3_z2_d4F_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m1_L_s3_z2_d4F_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m1_L_s3_z2_d4F_box, cfgL, cfg54a, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun c3 c5 h3l' h3h' h5l' h5h' i => by fin_cases i <;> simp [tBox, m1_L_s1_z2_d35_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun a2 c5 a6 h2l' h2h' h5l' h5h' h6l' h6h' i => by fin_cases i <;> simp [tBox, m1_L_s2_d5_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun a2 c4 a6 h2l' h2h' h4l' h4h' h6l' h6h' i => by fin_cases i <;> simp [tBox, m1_L_s3_z2_d4F_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
  · exact Kepler.Nli.RestCompact.FhbM0.q5400_m0_close y1 y2 y3 y4 y5 y6
      (le_of_not_ge hy1) h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h

end Kepler.Nli.RestCompact.CloseW3
