/-
Kepler.Nli.RestCompact.CloseW0A2 — Unconditional True-Standard-Three Closure
of W0 Group A2 (3 active `Rest` debts + 4 L0 algebraic/convex-combo debts):
1. `nliRestBIXPCGW9455898160`
2. `nliRestQITNPEA2134082733`
3. `nliRestBIXPCGW7274157868a`
4. `nliRestFHBVYXZb` (L0)
5. `nliRestQITNPEA5814748276` (L0)
6. `nliRestZTGIJCF4_0_0_0_0` (L0)
7. `nliRestZTGIJCF4_0_1_0_0` (L0)

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.CloseW0A1
public import Kepler.Nli.Masters.RM1_RestQ6
public import Kepler.Nli.Masters.RM2_RestHQB0
public import Kepler.Nli.Certs.RestCompact.Shards.nliRestQITNPEA2134082733
public import Kepler.Nli.Certs.RestCompact.Shards.nliRestBIXPCGW7274157868a

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW0A2

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0A1

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 800000

/-! ## 6. `nliRestQITNPEA2134082733` -/

private noncomputable def cfg2134 (b0 b3 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 1⟩, vec6 b0 true true b3 true true, ⟨59741, 499999⟩, ⟨-218849, 999999⟩, false⟩

private theorem cfg2134_eq (b0 b3 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfg2134 b0 b3) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
        0.119482 * dihY y1 y2 y3 y4 y5 y6 := by
  unfold restGamma4F cfg2134 betaBumpLb
  simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

theorem nliRestQITNPEA2134082733 : bank_QITNPEA2134082733 := by
  open Kepler.Nli.RestCompact.Shards.nliRestQITNPEA2134082733 in
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hdom_gen : ∀ a1 a2 a3 a4 a5 a6 : ℝ, 4927 / 2000 ≤ a1 → a1 ≤ 2 * hplus →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      4927 / 2000 ≤ a4 → a4 ≤ Real.sqrt 8 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      RestCornerDom (vec6 a1 a2 a3 a4 a5 a6) := fun a1 a2 a3 a4 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h =>
    restCornerDom_of_bounds (by simp only [vec6]; linarith) (by simp only [vec6]; linarith [two_hplus_eq])
      (fun i => by fin_cases i <;> simp only [vec6] <;>
        first
        | exact ⟨by linarith, le_trans ha1h two_hplus_le_sqrt8⟩
        | exact ⟨by linarith, ha4h⟩
        | exact ⟨by assumption, le_trans (by assumption) two_hminus_le_sqrt8⟩)
  -- Step 1: m1 at y4 = 4927/2000 via 7-tree V4 cascade
  have hm1_lo : ∀ a1 a2 a3 a5 a6 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * h0 →
      2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
      2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
      0 < restGamma4F (cfg2134 true true) (vec6 a1 a2 a3 (4927 / 2000) a5 a6) ∨
        yOfX rad2X a1 a2 a3 (4927 / 2000) a5 a6 > 2 := by
    intro a1 a2 a3 a5 a6 ha1l ha1h ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
    have ha1_r : (4927 / 2000 : ℝ) ≤ a1 := le_trans two_hminus_lo_rat ha1l
    have ha1_hp : a1 ≤ 2 * hplus := le_trans ha1h (le_of_lt two_h0_lt_two_hplus)
    have h4_s8 : (4927 / 2000 : ℝ) ≤ Real.sqrt 8 := by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]
    have hrun : ∀ (S : Finset (Fin 6)) (specs : List RestDagSpec) (box : CBox6) (tree : RestTree),
        checkRestTreeAny (specs.map RestDagSpec.mkFn) [.rad2Gt2] [] .v4 box tree →
        (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
        (∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (box.hi i) : ℝ) ≤ 2) →
        (∀ s ∈ specs, (∃ k ∈ S, s = .deriv k (cfg2134 true true)) ∨ s = .gamma4 (cfg2134 true true)) →
        (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ) → (qrToQ (box.hi 0) : ℝ) ≤ 2.6508 →
        (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ)) →
        (∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 63 / 25) →
        ∀ (x : Fin 6 → ℝ), (tBox box).mem x → RestCornerDom x → (∀ k ∈ S, 2 < x k) →
        0 < restGamma4F (cfg2134 true true) x + 0 ∨ (∃ k ∈ S, 0 < restDerivTarget k (cfg2134 true true) x) ∨
          (true = true ∧ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :=
      fun S specs box tree hok hS hpin hs h0l' h0h' hlo' hhi' x hx hd hgt => by
      have hev := fermat_v4_rad2_face_eval (cfg2134 true true) S specs box tree hok hS hpin
        ⟨rfl, rfl, rfl, rfl⟩ hs h0l' h0h' hlo' (fun i => le_trans (hhi' i) (by norm_num))
        (fun s hsm => by
          rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
          · trivial
          · intro z hz i
            have hi : (cfg2134 true true).lmMask i = true := by fin_cases i <;> rfl
            rw [hi, if_pos rfl]
            exact le_trans (hz i).2 (le_trans (hhi' i) (by linarith [two_h0_eq])))
        x hx hd hgt
      rcases hev with ⟨_, hF⟩ | hD | hR
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr ⟨rfl, hR⟩)
    have hbase : 0 < restGamma4F (cfg2134 true true) (vec6 a1 2 2 (4927 / 2000) 2 2) + 0 ∨
        (true = true ∧ yOfX rad2X a1 2 2 (4927 / 2000) 2 2 > 2) := by
      have hev := gamma4_tree_sound_any (cfg2134 true true) [.rad2Gt2] [] .v4
        m1_y4lo_p2356_fbase_box m1_y4lo_p2356_fbase_tree m1_y4lo_p2356_fbase_ok_any
        (fun _ => restBoxDom_of_rat (by simp [m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num))
        (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num))
        (tBox_del_of_wide8001 (by simp [m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by
          have hxi := hx i; fin_cases i <;> simp [tBox, m1_y4lo_p2356_fbase_box, cfg2134, vec6, qrToQ_toR] at hxi ⊢ <;>
            linarith [two_h0_rat])
        (by
          have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
              ∀ z : Fin 6 → ℝ, RestTreeGoal [restGamma4F (cfg2134 true true)] [.rad2Gt2] [] (permAct p z) →
                RestTreeGoal [restGamma4F (cfg2134 true true)] [.rad2Gt2] [] z := fun p hp z hz => by
            rcases hz with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
            · simp only [List.mem_singleton] at hF; subst hF
              exact Or.inl ⟨restGamma4F (cfg2134 true true), List.mem_singleton.mpr rfl,
                by rwa [restGamma4F_perm_V4 (cfg2134 true true) p hp z] at hFp⟩
            · simp only [List.mem_singleton] at hcg; subst hcg
              exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl,
                by dsimp only [cornerGuardProp] at hcgp ⊢; rwa [(v4_perm_invariants p hp z).2.1] at hcgp⟩)
            · cases ho
          exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩)
        (vec6 a1 2 2 (4927 / 2000) 2 2)
        (fun i => by fin_cases i <;> simp [tBox, m1_y4lo_p2356_fbase_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_h0_rat])
        (fun _ => hdom_gen a1 2 2 (4927 / 2000) 2 2 ha1_r ha1_hp le_rfl two_le_two_hminus le_rfl two_le_two_hminus
          le_rfl h4_s8 le_rfl two_le_two_hminus le_rfl two_le_two_hminus)
      rcases hev with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl (by linarith)
      · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr ⟨rfl, hcgp⟩
      · cases ho
    have hcas := v4_fermat_cascade_4 (cfg2134 true true) true (fun _ _ => 0) a1 (4927 / 2000)
      (by linarith) (by linarith [two_h0_eq]) (by norm_num) h4_s8
      (by simp [cfg2134, vec6]; exact ha1h) (by simp [cfg2134, vec6]; linarith [two_h0_eq])
      ⟨rfl, rfl, rfl, rfl⟩ hbase
      (fun b6 hb6l hb6h => by
        have r := hrun {5} [.deriv 5 (cfg2134 true true), .gamma4 (cfg2134 true true)]
          m1_y4lo_p235_f6_box m1_y4lo_p235_f6_tree m1_y4lo_p235_f6_ok_any
          (by intro k hk; simp at hk; simp [hk])
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4lo_p235_f6_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
          (by simp [m1_y4lo_p235_f6_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4lo_p235_f6_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p235_f6_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p235_f6_box, vec6, qrToQ_toR] <;> norm_num)
          (vec6 a1 2 2 (4927 / 2000) 2 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4lo_p235_f6_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (hdom_gen a1 2 2 (4927 / 2000) 2 b6 ha1_r ha1_hp le_rfl two_le_two_hminus le_rfl two_le_two_hminus
            le_rfl h4_s8 le_rfl two_le_two_hminus (le_of_lt hb6l) hb6h)
          (by intro k hk; simp at hk; subst hk; exact hb6l)
        rcases r with hF | ⟨k, hk, hD⟩ | hR
        · exact Or.inl hF
        · simp at hk; subst hk; exact Or.inr (Or.inl hD)
        · exact Or.inr (Or.inr hR))
      (fun b5 b6 hb5l hb5h hb6l hb6h =>
        hrun {4, 5} [.deriv 4 (cfg2134 true true)] m1_y4lo_p23_f56_box m1_y4lo_p23_f56_tree m1_y4lo_p23_f56_ok_any
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4lo_p23_f56_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
          (by simp [m1_y4lo_p23_f56_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4lo_p23_f56_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p23_f56_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p23_f56_box, vec6, qrToQ_toR] <;> norm_num)
          (vec6 a1 2 2 (4927 / 2000) b5 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4lo_p23_f56_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (hdom_gen a1 2 2 (4927 / 2000) b5 b6 ha1_r ha1_hp le_rfl two_le_two_hminus le_rfl two_le_two_hminus
            le_rfl h4_s8 (le_of_lt hb5l) hb5h (le_of_lt hb6l) hb6h)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b6 hb3l hb3h hb6l hb6h =>
        hrun {2, 5} [.deriv 2 (cfg2134 true true), .gamma4 (cfg2134 true true)]
          m1_y4lo_p25_f36_box m1_y4lo_p25_f36_tree m1_y4lo_p25_f36_ok_any
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4lo_p25_f36_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inr rfl)
          (by simp [m1_y4lo_p25_f36_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4lo_p25_f36_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p25_f36_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p25_f36_box, vec6, qrToQ_toR] <;> norm_num)
          (vec6 a1 2 b3 (4927 / 2000) 2 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4lo_p25_f36_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (hdom_gen a1 2 b3 (4927 / 2000) 2 b6 ha1_r ha1_hp le_rfl two_le_two_hminus (le_of_lt hb3l) hb3h
            le_rfl h4_s8 le_rfl two_le_two_hminus (le_of_lt hb6l) hb6h)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b5 hb3l hb3h hb5l hb5h =>
        hrun {2, 4} [.deriv 2 (cfg2134 true true), .gamma4 (cfg2134 true true)]
          m1_y4lo_p26_f35_box m1_y4lo_p26_f35_tree m1_y4lo_p26_f35_ok_any
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4lo_p26_f35_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inr rfl)
          (by simp [m1_y4lo_p26_f35_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4lo_p26_f35_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p26_f35_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p26_f35_box, vec6, qrToQ_toR] <;> norm_num)
          (vec6 a1 2 b3 (4927 / 2000) b5 2)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4lo_p26_f35_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (hdom_gen a1 2 b3 (4927 / 2000) b5 2 ha1_r ha1_hp le_rfl two_le_two_hminus (le_of_lt hb3l) hb3h
            le_rfl h4_s8 (le_of_lt hb5l) hb5h le_rfl two_le_two_hminus)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b5 b6 hb3l hb3h hb5l hb5h hb6l hb6h =>
        hrun {2, 4, 5} [.deriv 2 (cfg2134 true true), .deriv 4 (cfg2134 true true), .deriv 5 (cfg2134 true true)]
          m1_y4lo_p2_f356_box m1_y4lo_p2_f356_tree m1_y4lo_p2_f356_ok_any
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [m1_y4lo_p2_f356_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩)
          (by simp [m1_y4lo_p2_f356_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4lo_p2_f356_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p2_f356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p2_f356_box, vec6, qrToQ_toR] <;> norm_num)
          (vec6 a1 2 b3 (4927 / 2000) b5 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4lo_p2_f356_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (hdom_gen a1 2 b3 (4927 / 2000) b5 b6 ha1_r ha1_hp le_rfl two_le_two_hminus (le_of_lt hb3l) hb3h
            le_rfl h4_s8 (le_of_lt hb5l) hb5h (le_of_lt hb6l) hb6h)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption))
      (fun b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h =>
        hrun {1, 2, 4, 5} [.deriv 1 (cfg2134 true true), .deriv 2 (cfg2134 true true)]
          m1_y4lo_pnone_f2356_box m1_y4lo_pnone_f2356_tree m1_y4lo_pnone_f2356_ok_any
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [m1_y4lo_pnone_f2356_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m1_y4lo_pnone_f2356_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_pnone_f2356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m1_y4lo_p2_f356_box, m1_y4lo_pnone_f2356_box, vec6, qrToQ_toR] <;> norm_num)
          (vec6 a1 b2 b3 (4927 / 2000) b5 b6)
          (fun i => by fin_cases i <;> simp [tBox, m1_y4lo_pnone_f2356_box, vec6, qrToQ_toR] <;>
            constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
          (hdom_gen a1 b2 b3 (4927 / 2000) b5 b6 ha1_r ha1_hp (le_of_lt hb2l) hb2h (le_of_lt hb3l) hb3h
            le_rfl h4_s8 (le_of_lt hb5l) hb5h (le_of_lt hb6l) hb6h)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption))
      a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
    rcases hcas with hF | ⟨_, hR⟩
    · exact Or.inl (by simpa only [add_zero] using hF)
    · exact Or.inr hR
  -- Step 2: all y1 ∈ [2*hminus, 2*hplus] at y4 = 4927/2000 (pin y1 ↓ 2*h0 via m0_y4lo_d1)
  have hy4_lo : ∀ a1 : ℝ, 2 * hminus ≤ a1 → a1 ≤ 2 * hplus →
      gamma4fgcy a1 y2 y3 (4927 / 2000) y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
        0.119482 * dihY a1 y2 y3 (4927 / 2000) y5 y6 > 0 ∨
      yOfX rad2X a1 y2 y3 (4927 / 2000) y5 y6 > 2 := by
    intro a1 ha1l ha1h
    by_cases h1m : a1 ≤ 2 * h0
    · rcases hm1_lo a1 y2 y3 y5 y6 ha1l h1m h2l h2h h3l h3h h5l h5h h6l h6h with hF | hR
      · rw [cfg2134_eq] at hF; exact Or.inl hF
      · exact Or.inr hR
    · have hpin := pin_axis_down_left 0 (cfg2134 false true) (c_const := 0)
        (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
        (a := vec6 (2 * h0) y2 y3 (4927 / 2000) y5 y6) (b := vec6 (2 * hplus) y2 y3 (4927 / 2000) y5 y6)
        (fun y hy i => by have h1 := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1 <;> linarith [two_h0_eq])
        (fun y hy => dX_box_pos_wide8001 (by have := (hy 0).1; simp [vec6] at this; linarith [two_h0_eq])
          (by have := (hy 0).2; simp [vec6] at this; linarith [two_hplus_eq])
          (fun i => by
            have h1 := (hy i).1; have h2 := (hy i).2
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1 h2 <;>
              exact ⟨by linarith [two_h0_eq], by linarith [two_hplus_eq, two_hminus_hi_rat]⟩))
        (fun y hy i => by
          have h1 := (hy i).1; have h2 := (hy i).2
          fin_cases i <;> simp [cfg2134, vec6] at h1 h2 ⊢ <;> linarith [two_h0_eq, two_hminus_lt_two_h0])
        (fun _ _ hlt _ => by simpa [vec6] using hlt)
        (fun y z hzy hyb _ hGz =>
          have hd : ∀ w : Fin 6 → ℝ, (∀ i : Fin 6, vec6 (2 * h0) y2 y3 (4927 / 2000) y5 y6 i ≤ w i ∧ w i ≤ vec6 (2 * hplus) y2 y3 (4927 / 2000) y5 y6 i) → RestCornerDom w :=
            fun w hw => by
              have heq : w = vec6 (w 0) y2 y3 (4927 / 2000) y5 y6 := by
                funext i; fin_cases i
                · rfl
                · exact le_antisymm (hw 1).2 (hw 1).1
                · exact le_antisymm (hw 2).2 (hw 2).1
                · exact le_antisymm (hw 3).2 (hw 3).1
                · exact le_antisymm (hw 4).2 (hw 4).1
                · exact le_antisymm (hw 5).2 (hw 5).1
              have hw0l := (hw 0).1; have hw0h := (hw 0).2; simp only [vec6] at hw0l hw0h
              rw [heq]; exact hdom_gen (w 0) y2 y3 (4927 / 2000) y5 y6 (by linarith [two_h0_eq]) hw0h
                h2l h2h h3l h3h le_rfl (by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h5l h5h h6l h6h
          rad2Gt2_downward (hd y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
            (hd z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy i).2) hGz)
        (fun y hy hy0 => by
          have hvec : y = vec6 (2 * h0) y2 y3 (4927 / 2000) y5 y6 := by
            funext i; fin_cases i
            · exact hy0
            · exact le_antisymm (hy 1).2 (hy 1).1
            · exact le_antisymm (hy 2).2 (hy 2).1
            · exact le_antisymm (hy 3).2 (hy 3).1
            · exact le_antisymm (hy 4).2 (hy 4).1
            · exact le_antisymm (hy 5).2 (hy 5).1
          rw [hvec, add_zero, cfg2134_eq]
          rcases hm1_lo (2 * h0) y2 y3 y5 y6 (le_of_lt two_hminus_lt_two_h0) le_rfl h2l h2h h3l h3h h5l h5h h6l h6h with hF | hR
          · rw [cfg2134_eq] at hF; exact Or.inl hF
          · exact Or.inr hR)
        (fun y hy _ => by
          have hvec : y = vec6 (y 0) y2 y3 (4927 / 2000) y5 y6 := by
            funext i; fin_cases i
            · rfl
            · exact le_antisymm (hy 1).2 (hy 1).1
            · exact le_antisymm (hy 2).2 (hy 2).1
            · exact le_antisymm (hy 3).2 (hy 3).1
            · exact le_antisymm (hy 4).2 (hy 4).1
            · exact le_antisymm (hy 5).2 (hy 5).1
          have hy0l := (hy 0).1; have hy0h := (hy 0).2; simp only [vec6] at hy0l hy0h
          have hdy : RestCornerDom y := by
            rw [hvec]; exact hdom_gen (y 0) y2 y3 (4927 / 2000) y5 y6 (by linarith [two_h0_eq]) hy0h
              h2l h2h h3l h3h le_rfl (by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]) h5l h5h h6l h6h
          rcases eval_deriv_v4_rad2 0 (Or.inl rfl) (cfg2134 false true) ⟨rfl, rfl, rfl, rfl⟩
            m0_y4lo_d1_box m0_y4lo_d1_tree m0_y4lo_d1_ok_any
            (by simp [m0_y4lo_d1_box, vec6, qrToQ_toR]; norm_num)
            (by simp [m0_y4lo_d1_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [m0_y4lo_d1_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i => by fin_cases i <;> simp [m0_y4lo_d1_box, vec6, qrToQ_toR] <;> norm_num)
            y (by
              rw [hvec]; intro i; fin_cases i <;> simp [tBox, m0_y4lo_d1_box, vec6, qrToQ_toR] <;>
                constructor <;> linarith [hy0l, hy0h, two_h0_rat, two_hplus_rat, two_hminus_hi_rat])
            hdy with hD | hR
          · exact Or.inr (Or.inr hD)
          · exact Or.inr (Or.inl hR))
        (vec6 a1 y2 y3 (4927 / 2000) y5 y6)
        (fun i => by fin_cases i <;> simp [vec6]; exact ⟨le_of_not_ge h1m, ha1h⟩)
      rcases hpin with hF | hR
      · rw [add_zero, cfg2134_eq] at hF; exact Or.inl hF
      · exact Or.inr hR
  -- Step 3: pin y4 ↓ 4927/2000 in 2 bands ([4927/2000, 2*h0] then [2*h0, √8])
  have hpin_d4 : ∀ (b0 b3 : Bool) (lo4 hi4 : ℝ) (box : CBox6) (tree : RestTree),
      (if b0 then 2 * hminus ≤ y1 ∧ y1 ≤ 2 * h0 else 2 * h0 ≤ y1 ∧ y1 ≤ 2 * hplus) →
      (if b3 then lo4 = 4927 / 2000 ∧ hi4 = 2 * h0 else lo4 = 2 * h0 ∧ hi4 = Real.sqrt 8) →
      checkRestTreeAny [mkRestDerivNodes 3 (cfg2134 b0 b3)] [.rad2Gt2] [] .v4 box tree →
      (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ) → (qrToQ (box.hi 0) : ℝ) ≤ 2.6508 →
      (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ)) →
      (∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000) →
      (∀ t, lo4 ≤ t → t ≤ hi4 → (tBox box).mem (vec6 y1 y2 y3 t y5 y6)) →
      (gamma4fgcy y1 y2 y3 lo4 y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
          0.119482 * dihY y1 y2 y3 lo4 y5 y6 > 0 ∨ yOfX rad2X y1 y2 y3 lo4 y5 y6 > 2) →
      ∀ t, lo4 ≤ t → t ≤ hi4 →
        gamma4fgcy y1 y2 y3 t y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
          0.119482 * dihY y1 y2 y3 t y5 y6 > 0 ∨ yOfX rad2X y1 y2 y3 t y5 y6 > 2 := by
    intro b0 b3 lo4 hi4 box tree hb0 hb3 hok h0l' h0h' hlo' hhi' hsub hlo_ok t htl hth
    have hlo_ge : (4927 / 2000 : ℝ) ≤ lo4 := by cases b3 <;> simp at hb3 <;> linarith [two_h0_eq]
    have hhi_le : hi4 ≤ Real.sqrt 8 := by cases b3 <;> simp at hb3 <;> linarith [two_h0_eq, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]
    have hpin := pin_axis_down_left 3 (cfg2134 b0 b3) (c_const := 0)
      (G := fun y => yOfX rad2X (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) > 2)
      (a := vec6 y1 y2 y3 lo4 y5 y6) (b := vec6 y1 y2 y3 hi4 y5 y6)
      (fun y hy i => by have h1 := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1 <;> linarith [nb17_two_hminus_bounds.1])
      (fun y hy => by
        have hvec : y = vec6 y1 y2 y3 (y 3) y5 y6 := by
          funext i; fin_cases i
          · exact le_antisymm (hy 0).2 (hy 0).1
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · rfl
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        rw [hvec]
        exact (hdom_gen y1 y2 y3 (y 3) y5 y6 (le_trans two_hminus_lo_rat h1l) h1h
          h2l h2h h3l h3h (le_trans hlo_ge (by simpa [vec6] using (hy 3).1))
          (le_trans (by simpa [vec6] using (hy 3).2) hhi_le) h5l h5h h6l h6h).2.2.2)
      (fun y hy i => by
        have h1' := (hy i).1; have h2' := (hy i).2
        fin_cases i <;> simp [cfg2134, vec6] at h1' h2' ⊢
        · cases b0 <;> simp at hb0 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0]
        · cases b3 <;> simp at hb3 ⊢ <;> linarith
        · linarith [two_hminus_lt_two_h0]
        · linarith [two_hminus_lt_two_h0])
      (fun _ _ hlt hb3f => by
        have hlo2 : lo4 = 2 * h0 := by cases b3 <;> simp [cfg2134, vec6] at hb3 hb3f; exact hb3.1
        simpa [vec6, hlo2] using hlt)
      (fun y z hzy hyb _ hGz =>
        have hd : ∀ w : Fin 6 → ℝ, (∀ i : Fin 6, vec6 y1 y2 y3 lo4 y5 y6 i ≤ w i ∧ w i ≤ vec6 y1 y2 y3 hi4 y5 y6 i) → RestCornerDom w :=
          fun w hw => by
            have heq : w = vec6 y1 y2 y3 (w 3) y5 y6 := by
              funext i; fin_cases i
              · exact le_antisymm (hw 0).2 (hw 0).1
              · exact le_antisymm (hw 1).2 (hw 1).1
              · exact le_antisymm (hw 2).2 (hw 2).1
              · rfl
              · exact le_antisymm (hw 4).2 (hw 4).1
              · exact le_antisymm (hw 5).2 (hw 5).1
            rw [heq]; exact hdom_gen y1 y2 y3 (w 3) y5 y6 (le_trans two_hminus_lo_rat h1l) h1h
              h2l h2h h3l h3h (le_trans hlo_ge (by simpa [vec6] using (hw 3).1))
              (le_trans (by simpa [vec6] using (hw 3).2) hhi_le) h5l h5h h6l h6h
        rad2Gt2_downward (hd y (fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
          (hd z (fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy i).2) hGz)
      (fun y hy hy3 => by
        have hvec : y = vec6 y1 y2 y3 lo4 y5 y6 := by
          funext i; fin_cases i
          · exact le_antisymm (hy 0).2 (hy 0).1
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact hy3
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        rw [hvec, add_zero, cfg2134_eq]; exact hlo_ok)
      (fun y hy _ => by
        have hvec : y = vec6 y1 y2 y3 (y 3) y5 y6 := by
          funext i; fin_cases i
          · exact le_antisymm (hy 0).2 (hy 0).1
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · rfl
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        have hdy : RestCornerDom y := by
          rw [hvec]; exact hdom_gen y1 y2 y3 (y 3) y5 y6 (le_trans two_hminus_lo_rat h1l) h1h
            h2l h2h h3l h3h (le_trans hlo_ge (by simpa [vec6] using (hy 3).1))
            (le_trans (by simpa [vec6] using (hy 3).2) hhi_le) h5l h5h h6l h6h
        rcases eval_deriv_v4_rad2 3 (Or.inr rfl) (cfg2134 b0 b3) ⟨rfl, rfl, rfl, rfl⟩
          box tree hok h0l' h0h' hlo' hhi' y
          (by rw [hvec]; exact hsub (y 3) (by simpa [vec6] using (hy 3).1) (by simpa [vec6] using (hy 3).2))
          hdy with hD | hR
        · exact Or.inr (Or.inr hD)
        · exact Or.inr (Or.inl hR))
      (vec6 y1 y2 y3 t y5 y6)
      (fun i => by fin_cases i <;> simp [vec6]; exact ⟨htl, hth⟩)
    rcases hpin with hF | hR
    · rw [add_zero, cfg2134_eq] at hF; exact Or.inl hF
    · exact Or.inr hR
  by_cases hy1 : y1 ≤ 2 * h0
  · have hband1 : ∀ t, 4927 / 2000 ≤ t → t ≤ 2 * h0 →
        gamma4fgcy y1 y2 y3 t y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
          0.119482 * dihY y1 y2 y3 t y5 y6 > 0 ∨ yOfX rad2X y1 y2 y3 t y5 y6 > 2 :=
      hpin_d4 true true (4927 / 2000) (2 * h0) d4_lm11_box d4_lm11_tree ⟨h1l, hy1⟩ ⟨rfl, rfl⟩ d4_lm11_ok_any
        (by simp [d4_lm11_box, vec6, qrToQ_toR]; norm_num)
        (by simp [d4_lm11_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm11_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm11_box, vec6, qrToQ_toR] <;> norm_num)
        (fun t htl hth i => by fin_cases i <;> simp [tBox, d4_lm11_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (hy4_lo y1 h1l h1h)
    by_cases hy4 : y4 ≤ 2 * h0
    · exact hband1 y4 (le_trans two_hminus_lo_rat h4l) hy4
    · exact hpin_d4 true false (2 * h0) (Real.sqrt 8) d4_lm10_box d4_lm10_tree ⟨h1l, hy1⟩ ⟨rfl, rfl⟩ d4_lm10_ok_any
        (by simp [d4_lm10_box, vec6, qrToQ_toR]; norm_num)
        (by simp [d4_lm10_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm10_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm10_box, vec6, qrToQ_toR] <;> norm_num)
        (fun t htl hth i => by fin_cases i <;> simp [tBox, d4_lm10_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (hband1 (2 * h0) (by linarith [two_h0_eq]) le_rfl) y4 (le_of_not_ge hy4) h4h
  · have hband1 : ∀ t, 4927 / 2000 ≤ t → t ≤ 2 * h0 →
        gamma4fgcy y1 y2 y3 t y5 y6 lmfun / 2 + betaBumpLb - 0.213849 +
          0.119482 * dihY y1 y2 y3 t y5 y6 > 0 ∨ yOfX rad2X y1 y2 y3 t y5 y6 > 2 :=
      hpin_d4 false true (4927 / 2000) (2 * h0) d4_lm01_box d4_lm01_tree ⟨le_of_not_ge hy1, h1h⟩ ⟨rfl, rfl⟩ d4_lm01_ok_any
        (by simp [d4_lm01_box, vec6, qrToQ_toR]; norm_num)
        (by simp [d4_lm01_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm01_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm01_box, vec6, qrToQ_toR] <;> norm_num)
        (fun t htl hth i => by fin_cases i <;> simp [tBox, d4_lm01_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat])
        (hy4_lo y1 h1l h1h)
    by_cases hy4 : y4 ≤ 2 * h0
    · exact hband1 y4 (le_trans two_hminus_lo_rat h4l) hy4
    · exact hpin_d4 false false (2 * h0) (Real.sqrt 8) d4_lm00_box d4_lm00_tree ⟨le_of_not_ge hy1, h1h⟩ ⟨rfl, rfl⟩ d4_lm00_ok_any
        (by simp [d4_lm00_box, vec6, qrToQ_toR]; norm_num)
        (by simp [d4_lm00_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm00_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [d4_lm00_box, vec6, qrToQ_toR] <;> norm_num)
        (fun t htl hth i => by fin_cases i <;> simp [tBox, d4_lm00_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        (hband1 (2 * h0) (by linarith [two_h0_eq]) le_rfl) y4 (le_of_not_ge hy4) h4h

/-! ## 7. `nliRestBIXPCGW7274157868a` -/

private noncomputable def cfg7274 : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 false true true false true true, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩

private theorem cfg7274_eq (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F cfg7274 (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.0057 := by
  unfold restGamma4F cfg7274; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

private theorem upsX_pos_of_tri {a b c : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (ha' : a ≤ 2.6508) (hb' : b ≤ 2.4636) (hc' : c ≤ 2.4636) :
    0 < upsX (a * a) (b * b) (c * c) := by
  have heq : upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a + c - b) * (b + c - a) := by
    unfold upsX; ring
  rw [heq]
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

set_option maxHeartbeats 800000 in
theorem nliRestBIXPCGW7274157868a : bank_BIXPCGW7274157868a := by
  open Kepler.Nli.RestCompact.Shards.nliRestBIXPCGW7274157868a in
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases hy1 : y1 ≤ 2 * h0
  · -- m1 band: m1_cos_dih_lt23 ⇒ dihY < 2.3
    right
    let thr : OxI.QR := ⟨-3331380106399, 4999999999999⟩
    have hsym_p : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
        ∀ z : Fin 6 → ℝ, RestTreeGoal [cosDihCmpTarget (qrToQ thr : ℝ) false] [] [] (permAct p z) →
          RestTreeGoal [cosDihCmpTarget (qrToQ thr : ℝ) false] [] [] z := fun p hp z hz => by
      rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF
        have hEq : cosDihCmpTarget (qrToQ thr : ℝ) false (permAct p z) =
            cosDihCmpTarget (qrToQ thr : ℝ) false z := by
          unfold cosDihCmpTarget
          have hinv := v4_perm_invariants p hp z
          have hu : upsX (permAct p z 0 * permAct p z 0) (permAct p z 1 * permAct p z 1) (permAct p z 5 * permAct p z 5) *
              upsX (permAct p z 0 * permAct p z 0) (permAct p z 2 * permAct p z 2) (permAct p z 4 * permAct p z 4) =
              upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) * upsX (z 0 * z 0) (z 2 * z 2) (z 4 * z 4) := by
            rcases hp with rfl | rfl | rfl <;> simp [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6, upsX] <;> ring
          have hd4 : deltaX4 (permAct p z 0 * permAct p z 0) (permAct p z 1 * permAct p z 1)
              (permAct p z 2 * permAct p z 2) (permAct p z 3 * permAct p z 3)
              (permAct p z 4 * permAct p z 4) (permAct p z 5 * permAct p z 5) =
              deltaX4 (z 0 * z 0) (z 1 * z 1) (z 2 * z 2) (z 3 * z 3) (z 4 * z 4) (z 5 * z 5) := by
            rcases hp with rfl | rfl | rfl <;> simp [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6, deltaX4] <;> ring
          simp only [Bool.false_eq_true, ↓reduceIte, hu, hd4]
        exact Or.inl ⟨cosDihCmpTarget (qrToQ thr : ℝ) false, List.mem_singleton.mpr rfl, by rwa [hEq] at hFp⟩
      · cases hc
      · cases ho
    have hcos := restSpec_tree_sound_any [.cosDih thr false] [] [] .v4
      m1_cos_dih_lt23_box m1_cos_dih_lt23_tree m1_cos_dih_lt23_ok_any
      (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [m1_cos_dih_lt23_box, vec6, qrToQ_toR] <;> norm_num))
      (tBox_del_of_wide8001 (by simp [m1_cos_dih_lt23_box, vec6, qrToQ_toR]; norm_num)
        (by simp [m1_cos_dih_lt23_box, vec6, qrToQ_toR]; norm_num)
        (fun i => by fin_cases i <;> simp [m1_cos_dih_lt23_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [m1_cos_dih_lt23_box, vec6, qrToQ_toR] <;> norm_num))
      (fun s hs => by simp at hs; subst hs; trivial)
      ⟨hsym_p cOxIdx1 (Or.inl rfl), hsym_p cOxIdx2 (Or.inr (Or.inl rfl)), hsym_p cOxIdx3 (Or.inr (Or.inr rfl))⟩
      (vec6 y1 y2 y3 y4 y5 y6)
      (fun i => by fin_cases i <;> simp [tBox, m1_cos_dih_lt23_box, vec6, qrToQ_toR] <;>
        constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, two_hplus_rat, sqrt8_le_rat])
      (fun h => absurd rfl h)
    rcases hcos with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hF; subst hF
      have hdpos := dX_box_pos_wide8001 (x := vec6 y1 y2 y3 y4 y5 y6)
        (by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]) (by simp only [vec6]; linarith [two_h0_eq])
        (fun i => by fin_cases i <;> simp only [vec6] <;>
          exact ⟨by linarith [nb17_two_hminus_bounds.1, two_hplus_eq],
                 by linarith [two_h0_eq, two_hminus_hi_rat, sqrt8_le_rat]⟩)
      dsimp only [RestDagSpec.target] at hFp
      rw [tQR_toQ_toR] at hFp
      have hFp' : 0 < cosDihCmpTarget ((-3331380106399 : ℝ) / 5000000000000) false (vec6 y1 y2 y3 y4 y5 y6) := by
        convert hFp using 2; norm_num
      have h0p : 0 < (vec6 y1 y2 y3 y4 y5 y6) 0 := by simp only [vec6]; linarith [nb17_two_hminus_bounds.1]
      have hu1 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
        upsX_pos_of_tri (by linarith [nb17_two_hminus_bounds.1]) h2l h6l (by linarith [two_h0_eq])
          (by linarith [two_hminus_hi_rat]) (by linarith [two_hminus_hi_rat])
      have hu2 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5) :=
        upsX_pos_of_tri (by linarith [nb17_two_hminus_bounds.1]) h3l h5l (by linarith [two_h0_eq])
          (by linarith [two_hminus_hi_rat]) (by linarith [two_hminus_hi_rat])
      have hres := dihY_lt_of_cosDihCmp_pos (c := (2.3 : ℝ)) (cCos := (-3331380106399 : ℝ) / 5000000000000)
        (x := vec6 y1 y2 y3 y4 y5 y6) (by norm_num) (by linarith [Real.pi_gt_three]) cos_23_le_thr
        h0p hdpos hu1 hu2 hFp'
      simpa only [vec6] using hres
    · cases hc
    · cases ho
  · -- m0 band: pin y1 ↓ 2*h0, then pin any wing ∈ [2, 56/25] ↓ 2, then 7 V4-orbit F>0 trees!
    left
    have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
        ∀ a2 a3 a5 a6 : ℝ,
          0 < restGamma4F cfg7274 (permAct p (vec6 (2 * h0) a2 a3 y4 a5 a6)) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := fun p hp a2 a3 a5 a6 h => by
      rwa [restGamma4F_perm_V4 cfg7274 p hp _] at h
    -- Helper: evaluate any of the 7 orbit F>0 trees at y1 = 2*h0
    have hevalF : ∀ (sym : SymGroupKind) (box : CBox6) (tree : RestTree),
        checkRestTreeAny [mkRestGamma4Nodes cfg7274] [] [] sym box tree →
        (2.4635 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ) → (qrToQ (box.hi 0) : ℝ) ≤ 2.6508 →
        (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ)) →
        (∀ i : Fin 6, (qrToQ (box.hi i) : ℝ) ≤ 22627417 / 8000000) →
        (∀ x : Fin 6 → ℝ, (tBox box).mem x → ∀ i : Fin 6, if cfg7274.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) →
        ∀ a2 a3 a5 a6 : ℝ, (tBox box).mem (vec6 (2 * h0) a2 a3 y4 a5 a6) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) :=
      fun sym box tree hok h0l' h0h' hlo' hhi' hlm' a2 a3 a5 a6 hmem =>
        eval_gamma4_sym_norad2 cfg7274 sym box tree hok h0l' h0h' hlo' hhi' hlm' _ hmem
    -- All 16 {=2} vs [56/25, 2*hminus] orthants at y1 = 2*h0 via the 7 V4 orbit trees!
    have horth : ∀ b2 b3 b5 b6 : Bool, ∀ a2 a3 a5 a6 : ℝ,
        (if b2 then 56 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus else a2 = 2) →
        (if b3 then 56 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus else a3 = 2) →
        (if b5 then 56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus else a5 = 2) →
        (if b6 then 56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus else a6 = 2) →
        0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
      have hf0000 : 0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 2 y4 2 2) :=
        hevalF .v4 m0_y1eq252_f0000_box m0_y1eq252_f0000_tree m0_y1eq252_f0000_ok_any
          (by simp [m0_y1eq252_f0000_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_f0000_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0000_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0000_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m0_y1eq252_f0000_box, cfg7274, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          2 2 2 2 (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_f0000_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, sqrt8_le_rat])
      have hf0001 : ∀ a6, 56 / 25 ≤ a6 → a6 ≤ 2 * hminus → 0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 2 y4 2 a6) :=
        fun a6 h6l' h6h' =>
        hevalF .id m0_y1eq252_f0001_box m0_y1eq252_f0001_tree m0_y1eq252_f0001_ok_any
          (by simp [m0_y1eq252_f0001_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_f0001_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0001_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0001_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m0_y1eq252_f0001_box, cfg7274, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          2 2 2 a6 (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_f0001_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
      have hf0011 : ∀ a5 a6, 56 / 25 ≤ a5 → a5 ≤ 2 * hminus → 56 / 25 ≤ a6 → a6 ≤ 2 * hminus →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 2 y4 a5 a6) := fun a5 a6 h5l' h5h' h6l' h6h' =>
        hevalF .z2_12_45 m0_y1eq252_f0011_box m0_y1eq252_f0011_tree m0_y1eq252_f0011_ok_any
          (by simp [m0_y1eq252_f0011_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_f0011_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0011_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0011_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m0_y1eq252_f0011_box, cfg7274, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          2 2 a5 a6 (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_f0011_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
      have hf0101 : ∀ a3 a6, 56 / 25 ≤ a3 → a3 ≤ 2 * hminus → 56 / 25 ≤ a6 → a6 ≤ 2 * hminus →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 a3 y4 2 a6) := fun a3 a6 h3l' h3h' h6l' h6h' =>
        hevalF .z2_14_25 m0_y1eq252_f0101_box m0_y1eq252_f0101_tree m0_y1eq252_f0101_ok_any
          (by simp [m0_y1eq252_f0101_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_f0101_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0101_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0101_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m0_y1eq252_f0101_box, cfg7274, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          2 a3 2 a6 (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_f0101_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
      have hf0110 : ∀ a3 a5, 56 / 25 ≤ a3 → a3 ≤ 2 * hminus → 56 / 25 ≤ a5 → a5 ≤ 2 * hminus →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 a3 y4 a5 2) := fun a3 a5 h3l' h3h' h5l' h5h' =>
        hevalF .z2_15_24 m0_y1eq252_f0110_box m0_y1eq252_f0110_tree m0_y1eq252_f0110_ok_any
          (by simp [m0_y1eq252_f0110_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_f0110_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0110_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0110_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m0_y1eq252_f0110_box, cfg7274, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          2 a3 a5 2 (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_f0110_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
      have hf0111 : ∀ a3 a5 a6, 56 / 25 ≤ a3 → a3 ≤ 2 * hminus → 56 / 25 ≤ a5 → a5 ≤ 2 * hminus → 56 / 25 ≤ a6 → a6 ≤ 2 * hminus →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 a3 y4 a5 a6) := fun a3 a5 a6 h3l' h3h' h5l' h5h' h6l' h6h' =>
        hevalF .id m0_y1eq252_f0111_box m0_y1eq252_f0111_tree m0_y1eq252_f0111_ok_any
          (by simp [m0_y1eq252_f0111_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_f0111_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0111_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f0111_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m0_y1eq252_f0111_box, cfg7274, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          2 a3 a5 a6 (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_f0111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
      have hf1111 : ∀ a2 a3 a5 a6, 56 / 25 ≤ a2 → a2 ≤ 2 * hminus → 56 / 25 ≤ a3 → a3 ≤ 2 * hminus →
          56 / 25 ≤ a5 → a5 ≤ 2 * hminus → 56 / 25 ≤ a6 → a6 ≤ 2 * hminus →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := fun a2 a3 a5 a6 h2l' h2h' h3l' h3h' h5l' h5h' h6l' h6h' =>
        hevalF .v4 m0_y1eq252_f1111_box m0_y1eq252_f1111_tree m0_y1eq252_f1111_ok_any
          (by simp [m0_y1eq252_f1111_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_f1111_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f1111_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_f1111_box, vec6, qrToQ_toR] <;> norm_num)
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m0_y1eq252_f1111_box, cfg7274, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          a2 a3 a5 a6 (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_f1111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
      intro b2 b3 b5 b6 a2 a3 a5 a6 ha2 ha3 ha5 ha6
      cases b2 <;> cases b3 <;> cases b5 <;> cases b6 <;> simp only [Bool.false_eq_true, ↓reduceIte] at ha2 ha3 ha5 ha6
      · rw [ha2, ha3, ha5, ha6]; exact hf0000
      · rw [ha2, ha3, ha5]; exact hf0001 a6 ha6.1 ha6.2
      · rw [ha2, ha3, ha6]; refine hP_v4 cOxIdx1 (Or.inl rfl) 2 2 a5 2 ?_
        have heq : permAct cOxIdx1 (vec6 (2 * h0) 2 2 y4 a5 2) = vec6 (2 * h0) 2 2 y4 2 a5 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0001 a5 ha5.1 ha5.2
      · rw [ha2, ha3]; exact hf0011 a5 a6 ha5.1 ha5.2 ha6.1 ha6.2
      · rw [ha2, ha5, ha6]; refine hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) 2 a3 2 2 ?_
        have heq : permAct cOxIdx2 (vec6 (2 * h0) 2 a3 y4 2 2) = vec6 (2 * h0) 2 2 y4 2 a3 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0001 a3 ha3.1 ha3.2
      · rw [ha2, ha5]; exact hf0101 a3 a6 ha3.1 ha3.2 ha6.1 ha6.2
      · rw [ha2, ha6]; exact hf0110 a3 a5 ha3.1 ha3.2 ha5.1 ha5.2
      · rw [ha2]; exact hf0111 a3 a5 a6 ha3.1 ha3.2 ha5.1 ha5.2 ha6.1 ha6.2
      · rw [ha3, ha5, ha6]; refine hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) a2 2 2 2 ?_
        have heq : permAct cOxIdx3 (vec6 (2 * h0) a2 2 y4 2 2) = vec6 (2 * h0) 2 2 y4 2 a2 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0001 a2 ha2.1 ha2.2
      · rw [ha3, ha5]; refine hP_v4 cOxIdx1 (Or.inl rfl) a2 2 2 a6 ?_
        have heq : permAct cOxIdx1 (vec6 (2 * h0) a2 2 y4 2 a6) = vec6 (2 * h0) 2 a2 y4 a6 2 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0110 a2 a6 ha2.1 ha2.2 ha6.1 ha6.2
      · rw [ha3, ha6]; refine hP_v4 cOxIdx1 (Or.inl rfl) a2 2 a5 2 ?_
        have heq : permAct cOxIdx1 (vec6 (2 * h0) a2 2 y4 a5 2) = vec6 (2 * h0) 2 a2 y4 2 a5 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0101 a2 a5 ha2.1 ha2.2 ha5.1 ha5.2
      · rw [ha3]; refine hP_v4 cOxIdx1 (Or.inl rfl) a2 2 a5 a6 ?_
        have heq : permAct cOxIdx1 (vec6 (2 * h0) a2 2 y4 a5 a6) = vec6 (2 * h0) 2 a2 y4 a6 a5 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0111 a2 a6 a5 ha2.1 ha2.2 ha6.1 ha6.2 ha5.1 ha5.2
      · rw [ha5, ha6]; refine hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) a2 a3 2 2 ?_
        have heq : permAct cOxIdx2 (vec6 (2 * h0) a2 a3 y4 2 2) = vec6 (2 * h0) 2 2 y4 a2 a3 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0011 a2 a3 ha2.1 ha2.2 ha3.1 ha3.2
      · rw [ha5]; refine hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) a2 a3 2 a6 ?_
        have heq : permAct cOxIdx2 (vec6 (2 * h0) a2 a3 y4 2 a6) = vec6 (2 * h0) 2 a6 y4 a2 a3 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0111 a6 a2 a3 ha6.1 ha6.2 ha2.1 ha2.2 ha3.1 ha3.2
      · rw [ha6]; refine hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) a2 a3 a5 2 ?_
        have heq : permAct cOxIdx3 (vec6 (2 * h0) a2 a3 y4 a5 2) = vec6 (2 * h0) 2 a5 y4 a3 a2 := by funext i; fin_cases i <;> rfl
        rw [heq]; exact hf0111 a5 a3 a2 ha5.1 ha5.2 ha3.1 ha3.2 ha2.1 ha2.2
      · exact hf1111 a2 a3 a5 a6 ha2.1 ha2.2 ha3.1 ha3.2 ha5.1 ha5.2 ha6.1 ha6.2
    -- Wing derivative d2 > 0 on y2 ∈ [2, 56/25] at y1 = 2*h0!
    have hd2_pos : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 56 / 25 →
        2 ≤ a3 → a3 ≤ 2 * hminus → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        0 < restDerivTarget 1 cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
      intro a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
      have h := restDeriv_tree_sound_any 1 cfg7274 [] [] .id m0_y1eq252_d2_box m0_y1eq252_d2_tree m0_y1eq252_d2_ok_any
        (fun h => absurd rfl h)
        (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [m0_y1eq252_d2_box, vec6, qrToQ_toR] <;> norm_num))
        (tBox_del_of_wide8001 (by simp [m0_y1eq252_d2_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1eq252_d2_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_d2_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1eq252_d2_box, vec6, qrToQ_toR] <;> norm_num))
        trivial (vec6 (2 * h0) a2 a3 y4 a5 a6)
        (fun i => by fin_cases i <;> simp [tBox, m0_y1eq252_d2_box, vec6, qrToQ_toR] <;>
          constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        (fun h => absurd rfl h)
      rcases h with ⟨F, hF, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact hFp
      · cases hc
      · cases ho
    -- Pin any wing ∈ [2, 56/25] down to 2 using hd2_pos + V4!
    have hpin_w1 : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
        2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        (a2 ≤ 56 / 25 → 0 < restGamma4F cfg7274 (vec6 (2 * h0) 2 a3 y4 a5 a6) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6)) := by
      intro a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h hle hface
      have hpin := pin_axis_down_left 1 cfg7274 (c_const := 0) (G := fun _ => False)
        (a := vec6 (2 * h0) 2 a3 y4 a5 a6) (b := vec6 (2 * h0) (56 / 25) a3 y4 a5 a6)
        (fun y hy i => by have h1 := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1 <;> linarith [two_h0_eq, two_hplus_eq])
        (fun y hy => dX_box_pos_wide8001 (by have := (hy 0).1; simp [vec6] at this; linarith [two_h0_eq])
          (by have := (hy 0).2; simp [vec6] at this; linarith [two_h0_eq])
          (fun i => by
            have h1' := (hy i).1; have h2' := (hy i).2
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1' h2' <;>
              exact ⟨by linarith [two_h0_eq, two_hplus_eq], by linarith [two_h0_eq, two_hminus_hi_rat, sqrt8_le_rat]⟩))
        (fun y hy i => by
          have h1' := (hy i).1; have h2' := (hy i).2
          fin_cases i <;> simp [cfg7274, vec6] at h1' h2' ⊢ <;> linarith [two_h0_eq, two_h0_lt_two_hplus, two_hminus_lt_two_h0])
        (fun _ _ _ h => by simp [cfg7274, vec6] at h)
        (fun _ _ _ _ _ h => False.elim h)
        (fun y hy hy1 => by
          have hvec : y = vec6 (2 * h0) 2 a3 y4 a5 a6 := by
            funext i; fin_cases i
            · exact le_antisymm (hy 0).2 (hy 0).1
            · exact hy1
            · exact le_antisymm (hy 2).2 (hy 2).1
            · exact le_antisymm (hy 3).2 (hy 3).1
            · exact le_antisymm (hy 4).2 (hy 4).1
            · exact le_antisymm (hy 5).2 (hy 5).1
          rw [hvec, add_zero]; exact Or.inl hface)
        (fun y hy _ => by
          have hvec : y = vec6 (2 * h0) (y 1) a3 y4 a5 a6 := by
            funext i; fin_cases i
            · exact le_antisymm (hy 0).2 (hy 0).1
            · rfl
            · exact le_antisymm (hy 2).2 (hy 2).1
            · exact le_antisymm (hy 3).2 (hy 3).1
            · exact le_antisymm (hy 4).2 (hy 4).1
            · exact le_antisymm (hy 5).2 (hy 5).1
          rw [hvec]
          exact Or.inr (Or.inr (hd2_pos (y 1) a3 a5 a6 (by simpa [vec6] using (hy 1).1)
            (by simpa [vec6] using (hy 1).2) ha3l ha3h ha5l ha5h ha6l ha6h)))
        (vec6 (2 * h0) a2 a3 y4 a5 a6)
        (fun i => by fin_cases i <;> simp [vec6]; exact ⟨ha2l, hle⟩)
      rcases hpin with hF | hf
      · simpa only [add_zero] using hF
      · exact False.elim hf
    have hreduce : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
        2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
      -- Reduce each of y2, y3, y5, y6 either to 2 (if ≤ 56/25) or leave in [56/25, 2*hminus]
      have step4 : ∀ a2 a3 a5 a6 : ℝ,
          (a2 = 2 ∨ (56 / 25 ≤ a2 ∧ a2 ≤ 2 * hminus)) →
          (a3 = 2 ∨ (56 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
          (a5 = 2 ∨ (56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) →
          (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
        intro a2 a3 a5 a6 h2c h3c h5c h6c
        rcases h2c with h2c | h2c <;> rcases h3c with h3c | h3c <;> rcases h5c with h5c | h5c <;> rcases h6c with h6c | h6c
        · exact horth false false false false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth false false false true a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth false false true false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth false false true true a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth false true false false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth false true false true a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth false true true false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth false true true true a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true false false false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true false false true a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true false true false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true false true true a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true true false false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true true false true a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true true true false a2 a3 a5 a6 h2c h3c h5c h6c
        · exact horth true true true true a2 a3 a5 a6 h2c h3c h5c h6c
      have step3 : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus →
          (a3 = 2 ∨ (56 / 25 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
          (a5 = 2 ∨ (56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) →
          (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
        intro a2 a3 a5 a6 ha2l ha2h h3c h5c h6c
        have h3b : 2 ≤ a3 ∧ a3 ≤ 2 * hminus := by rcases h3c with rfl | ⟨h1', h2'⟩; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h2'⟩
        have h5b : 2 ≤ a5 ∧ a5 ≤ 2 * hminus := by rcases h5c with rfl | ⟨h1', h2'⟩; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h2'⟩
        have h6b : 2 ≤ a6 ∧ a6 ≤ 2 * hminus := by rcases h6c with rfl | ⟨h1', h2'⟩; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h2'⟩
        by_cases hle : a2 ≤ 56 / 25
        · exact hpin_w1 a2 a3 a5 a6 ha2l ha2h h3b.1 h3b.2 h5b.1 h5b.2 h6b.1 h6b.2 hle
            (step4 2 a3 a5 a6 (Or.inl rfl) h3c h5c h6c)
        · exact step4 a2 a3 a5 a6 (Or.inr ⟨le_of_not_ge hle, ha2h⟩) h3c h5c h6c
      have step2 : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
          (a5 = 2 ∨ (56 / 25 ≤ a5 ∧ a5 ≤ 2 * hminus)) →
          (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
        intro a2 a3 a5 a6 ha2l ha2h ha3l ha3h h5c h6c
        have h5b : 2 ≤ a5 ∧ a5 ≤ 2 * hminus := by rcases h5c with rfl | ⟨h1', h2'⟩; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h2'⟩
        have h6b : 2 ≤ a6 ∧ a6 ≤ 2 * hminus := by rcases h6c with rfl | ⟨h1', h2'⟩; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h2'⟩
        by_cases hle : a3 ≤ 56 / 25
        · refine hP_v4 cOxIdx1 (Or.inl rfl) a2 a3 a5 a6 ?_
          have heq : permAct cOxIdx1 (vec6 (2 * h0) a2 a3 y4 a5 a6) = vec6 (2 * h0) a3 a2 y4 a6 a5 := by funext i; fin_cases i <;> rfl
          rw [heq]
          refine hpin_w1 a3 a2 a6 a5 ha3l ha3h ha2l ha2h h6b.1 h6b.2 h5b.1 h5b.2 hle ?_
          have heq2 : vec6 (2 * h0) 2 a2 y4 a6 a5 = permAct cOxIdx1 (vec6 (2 * h0) a2 2 y4 a5 a6) := by funext i; fin_cases i <;> rfl
          rw [heq2, restGamma4F_perm_V4 cfg7274 cOxIdx1 (Or.inl rfl)]
          exact step3 a2 2 a5 a6 ha2l ha2h (Or.inl rfl) h5c h6c
        · exact step3 a2 a3 a5 a6 ha2l ha2h (Or.inr ⟨le_of_not_ge hle, ha3h⟩) h5c h6c
      have step1 : ∀ a2 a3 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
          2 ≤ a5 → a5 ≤ 2 * hminus → (a6 = 2 ∨ (56 / 25 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
          0 < restGamma4F cfg7274 (vec6 (2 * h0) a2 a3 y4 a5 a6) := by
        intro a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h h6c
        have h6b : 2 ≤ a6 ∧ a6 ≤ 2 * hminus := by rcases h6c with rfl | ⟨h1', h2'⟩; exact ⟨le_rfl, two_le_two_hminus⟩; exact ⟨by linarith, h2'⟩
        by_cases hle : a5 ≤ 56 / 25
        · refine hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) a2 a3 a5 a6 ?_
          have heq : permAct cOxIdx2 (vec6 (2 * h0) a2 a3 y4 a5 a6) = vec6 (2 * h0) a5 a6 y4 a2 a3 := by funext i; fin_cases i <;> rfl
          rw [heq]
          refine hpin_w1 a5 a6 a2 a3 ha5l ha5h h6b.1 h6b.2 ha2l ha2h ha3l ha3h hle ?_
          have heq2 : vec6 (2 * h0) 2 a6 y4 a2 a3 = permAct cOxIdx2 (vec6 (2 * h0) a2 a3 y4 2 a6) := by funext i; fin_cases i <;> rfl
          rw [heq2, restGamma4F_perm_V4 cfg7274 cOxIdx2 (Or.inr (Or.inl rfl))]
          exact step2 a2 a3 2 a6 ha2l ha2h ha3l ha3h (Or.inl rfl) h6c
        · exact step2 a2 a3 a5 a6 ha2l ha2h ha3l ha3h (Or.inr ⟨le_of_not_ge hle, ha5h⟩) h6c
      intro a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h ha6l ha6h
      by_cases hle : a6 ≤ 56 / 25
      · refine hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) a2 a3 a5 a6 ?_
        have heq : permAct cOxIdx3 (vec6 (2 * h0) a2 a3 y4 a5 a6) = vec6 (2 * h0) a6 a5 y4 a3 a2 := by funext i; fin_cases i <;> rfl
        rw [heq]
        refine hpin_w1 a6 a5 a3 a2 ha6l ha6h ha5l ha5h ha3l ha3h ha2l ha2h hle ?_
        have heq2 : vec6 (2 * h0) 2 a5 y4 a3 a2 = permAct cOxIdx3 (vec6 (2 * h0) a2 a3 y4 a5 2) := by funext i; fin_cases i <;> rfl
        rw [heq2, restGamma4F_perm_V4 cfg7274 cOxIdx3 (Or.inr (Or.inr rfl))]
        exact step1 a2 a3 a5 2 ha2l ha2h ha3l ha3h ha5l ha5h (Or.inl rfl)
      · exact step1 a2 a3 a5 a6 ha2l ha2h ha3l ha3h ha5l ha5h (Or.inr ⟨le_of_not_ge hle, ha6h⟩)
    -- Pin y1 ∈ [2*h0, 2*hplus] down to 2*h0 via m0_y1pin_d1!
    have hpin := pin_axis_down_left 0 cfg7274 (c_const := 0) (G := fun _ => False)
      (a := vec6 (2 * h0) y2 y3 y4 y5 y6) (b := vec6 (2 * hplus) y2 y3 y4 y5 y6)
      (fun y hy i => by have h1' := (hy i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1' <;> linarith [two_h0_eq, two_hplus_eq])
      (fun y hy => dX_box_pos_wide8001 (by have := (hy 0).1; simp [vec6] at this; linarith [two_h0_eq])
        (by have := (hy 0).2; simp [vec6] at this; linarith [two_hplus_eq])
        (fun i => by
          have h1' := (hy i).1; have h2' := (hy i).2
          rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at h1' h2' <;>
            exact ⟨by linarith [two_h0_eq, two_hplus_eq], by linarith [two_hplus_eq, two_hminus_hi_rat, sqrt8_le_rat]⟩))
      (fun y hy i => by
        have h1' := (hy i).1; have h2' := (hy i).2
        fin_cases i <;> simp [cfg7274, vec6] at h1' h2' ⊢ <;> linarith [two_h0_lt_two_hplus, two_hminus_lt_two_h0])
      (fun _ _ hlt _ => by simpa [vec6] using hlt)
      (fun _ _ _ _ _ h => False.elim h)
      (fun y hy hy0 => by
        have hvec : y = vec6 (2 * h0) y2 y3 y4 y5 y6 := by
          funext i; fin_cases i
          · exact hy0
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact le_antisymm (hy 3).2 (hy 3).1
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        rw [hvec, add_zero]
        exact Or.inl (hreduce y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h))
      (fun y hy _ => by
        have hvec : y = vec6 (y 0) y2 y3 y4 y5 y6 := by
          funext i; fin_cases i
          · rfl
          · exact le_antisymm (hy 1).2 (hy 1).1
          · exact le_antisymm (hy 2).2 (hy 2).1
          · exact le_antisymm (hy 3).2 (hy 3).1
          · exact le_antisymm (hy 4).2 (hy 4).1
          · exact le_antisymm (hy 5).2 (hy 5).1
        have hy0l := (hy 0).1; have hy0h := (hy 0).2; simp only [vec6] at hy0l hy0h
        have hd1 := eval_deriv_v4_norad2 0 (Or.inl rfl) cfg7274 ⟨rfl, rfl, rfl, rfl⟩
          m0_y1pin_d1_box m0_y1pin_d1_tree m0_y1pin_d1_ok_any
          (by simp [m0_y1pin_d1_box, vec6, qrToQ_toR]; norm_num)
          (by simp [m0_y1pin_d1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1pin_d1_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i => by fin_cases i <;> simp [m0_y1pin_d1_box, vec6, qrToQ_toR] <;> norm_num)
          y (by
            rw [hvec]; intro i; fin_cases i <;> simp [tBox, m0_y1pin_d1_box, vec6, qrToQ_toR] <;>
              constructor <;> linarith [hy0l, hy0h, two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        exact Or.inr (Or.inr hd1))
      (vec6 y1 y2 y3 y4 y5 y6)
      (fun i => by fin_cases i <;> simp [vec6]; exact ⟨le_of_not_ge hy1, h1h⟩)
    rcases hpin with hF | hf
    · rw [add_zero, cfg7274_eq] at hF; linarith
    · exact False.elim hf

/-! ## 8–11. Group A L0 Algebraic / Convex-Combo Debts (4 debts) -/

/-- 8. `nliRestFHBVYXZb`: `BIXPCGW9455898160` (`> -0.00569`) + `SH_GAMMA3F_0090` (`> 0.009`). -/
theorem nliRestFHBVYXZb : bank_FHBVYXZb := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hg4 := Kepler.Nli.Masters.RM1_RestQ6.nliRestBIXPCGW9455898160_proved y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases sh_GAMMA3F_0090 y1 y2 y6 h1l h1h h2l h2h h6l h6h with hg3 | heta
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr heta)

/-- 11. `nliRestZTGIJCF4_0_1_0_0`: convex combination of `QITNPEA2134082733` and `gamma4 > 0`
(where `gamma4 > 0` on `y4 ≤ 2*hplus` comes from averaging `GLFVCVK4a8328676778` at `y` and `s4Swap14 y`,
and on `y4 ≥ 2*hplus` from `QITNPEA9939613598` + `nliRestGCKBQEA`)! -/
theorem nliRestZTGIJCF4_0_1_0_0 : bank_ZTGIJCF4_0_1_0_0 := by
  unfold bank_ZTGIJCF4_0_1_0_0 bank_ZTGIJCF4tmpl
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  simp only [bank_ZTGIJCF4lo, bank_ZTGIJCF4hi, bankGenMid, ↓reduceIte,
    show (1 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 1 by decide] at h3l h3h h4l h4h h5l h5h h6l h6h ⊢
  rcases nliRestQITNPEA2134082733 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h with hA | hrad
  · have hg4pos : gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun > 0 ∨ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 := by
      by_cases hy4 : y4 ≤ 2 * hplus
      · rcases Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h with h1 | hr1
        · rcases Kepler.Nli.Masters.RM2_RestHQB0.nliRestGLFVCVK4a8328676778_proved y4 y2 y6 y1 y5 y3 h4l hy4 h2l h2h h6l h6h h1l h1h h5l h5h h3l h3h with h2 | hr2
          · rw [gamma4fgcy_s4Swap14, betaBumpForceY_s4Swap14] at h2
            exact Or.inl (by linarith)
          · rw [rad2X_s4Swap14] at hr2; exact Or.inr hr2
        · exact Or.inr hr1
      · have hdih := Kepler.NliBanks8.nliRestGCKBQEA y1 y2 y3 y4 y5 y6 h1l h1h
          h2l (le_trans h2h two_hminus_le_sqrt8) h3l (le_trans h3h two_hminus_le_sqrt8)
          (by linarith [two_le_two_hminus]) h4h
          h5l (le_trans h5h two_hminus_le_sqrt8) h6l (le_trans h6h two_hminus_le_sqrt8)
        rcases nliRestQITNPEA9939613598 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h
            (le_of_not_ge hy4) h4h h5l h5h h6l h6h with h99 | hr99
        · exact Or.inl (by linarith)
        · exact Or.inr hr99
    rcases hg4pos with hg4 | hrad2
    · left; unfold aSpine5 bSpine5; unfold betaBumpLb at hA ⊢; norm_num at hA ⊢; linarith
    · exact Or.inr hrad2
  · exact Or.inr hrad


end Kepler.Nli.RestCompact.CloseW0A2
