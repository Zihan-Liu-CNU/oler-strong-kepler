/-
Kepler.Nli.RestCompact.FhbM0Close — Clean `y1`-Pinned `m0` Closers for
`nliRestFHBVYXZv2a` and `nliRestQITNPEA5400790175a` (R5-PartB2).

Replaces all 46 heavy 6D `m0` shards (`18` FHB + `28` 5400, `10.82 MiB` `.olean`)
with the 24 compact zero-Mathlib `FhbM0` shards (`2` shared 0-`atan` 0-`sqrt`
`y1`-deriv trees + `22` `y1`-pinned face trees).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.FhbM0Sound
public import Kepler.Nli.Certs.RestCompact.Shards.FhbM0

@[expose] public section

namespace Kepler.Nli.RestCompact.FhbM0

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0
open Kepler.Nli.RestCompact.CloseW0B (BoxOK BoxLmOK boxOK_of_decide)
open Kepler.Nli.RestCompact.Shards.FhbM0_Defs
open Kepler.Nli.RestCompact.Shards.FhbM0

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

private noncomputable def cfgDerivLo : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 false true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private noncomputable def cfgDerivHi : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 false true true false true true, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private noncomputable def cfgFhbM0 : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 false true true true true true, ⟨0, 0⟩, ⟨-57, 9999⟩, false⟩

private noncomputable def cfg54M0 (b3 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 1⟩, vec6 false true true b3 true true, ⟨0, 0⟩, ⟨-107, 9999⟩, false⟩

private theorem cfgFhbM0_eq (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F cfgFhbM0 (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun - 0.0057 := by
  unfold restGamma4F cfgFhbM0
  simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

private theorem cfg54M0_eq (b3 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfg54M0 b3) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb - 0.0057 := by
  unfold restGamma4F cfg54M0 betaBumpLb
  simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num; ring

private theorem hy1Hi_bounds :
    ∀ q : OxI.QR, (some ⟨(6627 : Int), 2499⟩ : Option OxI.QR) = some q →
      (2 : ℝ) ≤ (qrToQ q : ℝ) ∧ (qrToQ q : ℝ) ≤ Real.sqrt 8 := by
  intro q hq; injection hq with hq; subst hq
  simp only [qrToQ_toR]
  exact ⟨by norm_num, by linarith [two_hplus_rat, two_hplus_le_sqrt8]⟩

private theorem two_hplus_eq_qr : (qrToQ ⟨(6627 : Int), 2499⟩ : ℝ) = 2 * hplus := by
  simp only [qrToQ_toR]; linarith [two_hplus_rat]

private theorem two_h0_eq_qr : (qrToQ ⟨(63 : Int), 24⟩ : ℝ) = 2 * h0 := by
  simp only [qrToQ_toR]; linarith [two_h0_rat]

/-! ## 1. Shared 0-`atan` 0-`sqrt` `∂γ4/∂y1 > 0 ∨ rad2 > 2` Evaluators -/

private theorem y1deriv_le252_pos (t y2 y3 y4 y5 y6 : ℝ)
    (htl : 2 * h0 ≤ t) (hth : t ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * h0)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    0 < restDerivTarget 0 cfgDerivLo (vec6 t y2 y3 y4 y5 y6) ∨
      yOfX rad2X t y2 y3 y4 y5 y6 > 2 := by
  have hb : BoxOK y1deriv_y4le252_box := boxOK_of_decide _
    (by simp [y1deriv_y4le252_box, vec6, qrToQ_toR]; norm_num)
    (by simp [y1deriv_y4le252_box, vec6, qrToQ_toR]; norm_num)
    (fun i => by fin_cases i <;> simp [y1deriv_y4le252_box, vec6, qrToQ_toR] <;> norm_num)
    (fun i => by fin_cases i <;> simp [y1deriv_y4le252_box, vec6, qrToQ_toR] <;> norm_num)
  have hmem : (tBox y1deriv_y4le252_box).mem (vec6 t y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> simp [tBox, y1deriv_y4le252_box, vec6, qrToQ_toR] <;>
      constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat]
  have hdom : RestCornerDom (vec6 t y2 y3 y4 y5 y6) :=
    restCornerDom_of_bounds (by simp [vec6]; linarith [two_h0_rat]) (by simp [vec6]; linarith [two_hplus_rat]) (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_h0_rat, two_hminus_le_sqrt8, two_hplus_le_sqrt8, two_h0_lt_two_hplus])
  have hsym : SymInvariant .v4 (RestTreeGoal [restDerivTarget 0 cfgDerivLo] [.rad2Gt2] []) := by
    have hperm : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → p 0 = 0 →
        (∀ i, cfgDerivLo.lmMask (p i) = cfgDerivLo.lmMask i) →
        ∀ x, RestTreeGoal [restDerivTarget 0 cfgDerivLo] [.rad2Gt2] [] (permAct p x) →
          RestTreeGoal [restDerivTarget 0 cfgDerivLo] [.rad2Gt2] [] x := by
      intro p hp hp0 hlm x hG
      rcases hG with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF
        have hpe := restDerivTarget_perm_V4_all 0 cfgDerivLo p hp hlm x
        rw [hp0] at hpe
        exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by linarith⟩
      · simp only [List.mem_singleton] at hcg; subst hcg
        have hi := (v4_perm_invariants p hp x).2.1
        unfold cornerGuardProp at hcgp
        exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl, by unfold cornerGuardProp; linarith⟩)
      · cases ho
    exact ⟨hperm cOxIdx1 (Or.inl rfl) rfl (fun i => by fin_cases i <;> rfl),
           hperm cOxIdx2 (Or.inr (Or.inl rfl)) rfl (fun i => by fin_cases i <;> rfl),
           hperm cOxIdx3 (Or.inr (Or.inr rfl)) rfl (fun i => by fin_cases i <;> rfl)⟩
  have hres := restDeriv_tree_sound_any 0 cfgDerivLo [.rad2Gt2] [] .v4
    y1deriv_y4le252_box y1deriv_y4le252_tree (Or.inl y1deriv_y4le252_ok)
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2) hsym _ hmem (fun _ => hdom)
  rcases hres with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl hFp
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

private theorem y1deriv_ge252_pos (t y2 y3 y4 y5 y6 : ℝ)
    (htl : 2 * h0 ≤ t) (hth : t ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * h0 ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    0 < restDerivTarget 0 cfgDerivHi (vec6 t y2 y3 y4 y5 y6) ∨
      yOfX rad2X t y2 y3 y4 y5 y6 > 2 := by
  have hb : BoxOK y1deriv_y4ge252_box := boxOK_of_decide _
    (by simp [y1deriv_y4ge252_box, vec6, qrToQ_toR]; norm_num)
    (by simp [y1deriv_y4ge252_box, vec6, qrToQ_toR]; norm_num)
    (fun i => by fin_cases i <;> simp [y1deriv_y4ge252_box, vec6, qrToQ_toR] <;> norm_num)
    (fun i => by fin_cases i <;> simp [y1deriv_y4ge252_box, vec6, qrToQ_toR] <;> norm_num)
  have hmem : (tBox y1deriv_y4ge252_box).mem (vec6 t y2 y3 y4 y5 y6) := fun i => by
    fin_cases i <;> simp [tBox, y1deriv_y4ge252_box, vec6, qrToQ_toR] <;>
      constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat]
  have hdom : RestCornerDom (vec6 t y2 y3 y4 y5 y6) :=
    restCornerDom_of_bounds (by simp [vec6]; linarith [two_h0_rat]) (by simp [vec6]; linarith [two_hplus_rat]) (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_h0_rat, two_hminus_le_sqrt8, two_hplus_le_sqrt8])
  have hsym : SymInvariant .v4 (RestTreeGoal [restDerivTarget 0 cfgDerivHi] [.rad2Gt2] []) := by
    have hperm : ∀ p, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → p 0 = 0 →
        (∀ i, cfgDerivHi.lmMask (p i) = cfgDerivHi.lmMask i) →
        ∀ x, RestTreeGoal [restDerivTarget 0 cfgDerivHi] [.rad2Gt2] [] (permAct p x) →
          RestTreeGoal [restDerivTarget 0 cfgDerivHi] [.rad2Gt2] [] x := by
      intro p hp hp0 hlm x hG
      rcases hG with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF
        have hpe := restDerivTarget_perm_V4_all 0 cfgDerivHi p hp hlm x
        rw [hp0] at hpe
        exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by linarith⟩
      · simp only [List.mem_singleton] at hcg; subst hcg
        have hi := (v4_perm_invariants p hp x).2.1
        unfold cornerGuardProp at hcgp
        exact Or.inr (Or.inl ⟨.rad2Gt2, List.mem_singleton.mpr rfl, by unfold cornerGuardProp; linarith⟩)
      · cases ho
    exact ⟨hperm cOxIdx1 (Or.inl rfl) rfl (fun i => by fin_cases i <;> rfl),
           hperm cOxIdx2 (Or.inr (Or.inl rfl)) rfl (fun i => by fin_cases i <;> rfl),
           hperm cOxIdx3 (Or.inr (Or.inr rfl)) rfl (fun i => by fin_cases i <;> rfl)⟩
  have hres := restDeriv_tree_sound_any 0 cfgDerivHi [.rad2Gt2] [] .v4
    y1deriv_y4ge252_box y1deriv_y4ge252_tree (Or.inl y1deriv_y4ge252_ok)
    (fun _ => restBoxDom_of_rat hb.1 hb.2.2.1) (tBox_pos_of_ge2 hb.2.2.1)
    (tBox_del_of_wide8001 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2) hsym _ hmem (fun _ => hdom)
  rcases hres with ⟨F, hF, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact Or.inl hFp
  · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
  · cases ho

/-! ## 2. Generic Face Runner Helper (Handles Both Outer `innerSkip` & Inner Branches!) -/

private theorem run_face_4 (cfg : RestFormulaCfg)
    (hlm0 : cfg.lmMask 0 = false) (hlm2 : cfg.lmMask 2 = true) (hlm3 : cfg.lmMask 3 = true) (hlm4 : cfg.lmMask 4 = true)
    (hlm_z2 : ∀ i : Fin 6, cfg.lmMask (cOxIdx3 i) = cfg.lmMask i)
    (P : ℝ → ℝ → Prop) (hP_sym : ∀ a2 a6, P a2 a6 → P a6 a2)
    (innerCut : Option OxI.QR)
    (hSkip : ∀ a2 a6, P a2 a6 →
      (match innerCut with | some c => a2 ≤ (qrToQ c : ℝ) ∧ a6 ≤ (qrToQ c : ℝ) | none => False) → False)
    (y1c lo4 : ℝ) (hy1c_l : 2.4635 ≤ y1c) (hy1c_h : y1c ≤ 2.6508) (hlo4_2 : 2 ≤ lo4)
    (s1 s2 s3 : List RestDagSpec)
    (b1 b2 b3 b4 : CBox6) (t1 t2 t3 t4 : FhbM0Tree)
    (ok1 : checkFhbM0Tree (s1.map RestDagSpec.mkFn) true (some ⟨6627, 2499⟩) innerCut .z2_15_24 b1 t1 = true)
    (ok2 : checkFhbM0Tree (s2.map RestDagSpec.mkFn) true (some ⟨6627, 2499⟩) innerCut .id b2 t2 = true)
    (ok3 : checkFhbM0Tree (s3.map RestDagSpec.mkFn) true (some ⟨6627, 2499⟩) innerCut .z2_15_24 b3 t3 = true)
    (ok4 : checkFhbM0Tree ([RestDagSpec.gamma4 cfg].map RestDagSpec.mkFn) true (some ⟨6627, 2499⟩) innerCut .z2_15_24 b4 t4 = true)
    (hs1 : ∀ s ∈ s1, (∃ k ∈ ({2, 4} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hs2 : ∀ s ∈ s2, (∃ k ∈ ({4} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hs3 : ∀ s ∈ s3, (∃ k ∈ ({3} : Finset (Fin 6)), s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (hb1 : BoxOK b1) (hlm1 : BoxLmOK cfg b1) (hb2 : BoxOK b2) (hlm2b : BoxLmOK cfg b2)
    (hb3 : BoxOK b3) (hlm3b : BoxLmOK cfg b3) (hb4 : BoxOK b4) (hlm4b : BoxLmOK cfg b4)
    (a2 a3 a4 a5 a6 : ℝ)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : lo4 ≤ a4) (ha4h : a4 ≤ 2 * h0)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 ≤ a6) (ha6h : a6 ≤ 2 * hminus)
    (hPa : P a2 a6)
    (hsub1 : ∀ c3 c5, 2 ≤ c3 → c3 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → (tBox b1).mem (vec6 y1c a2 c3 a4 c5 a6))
    (hsub2 : ∀ c2 c5 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → P c2 c6 → (tBox b2).mem (vec6 y1c c2 2 a4 c5 c6))
    (hsub3 : ∀ c2 c4 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → lo4 ≤ c4 → c4 ≤ a4 → 2 ≤ c6 → c6 ≤ 2 * hminus → P c2 c6 → (tBox b3).mem (vec6 y1c c2 2 c4 2 c6))
    (hsub4 : ∀ c2 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → P c2 c6 → (tBox b4).mem (vec6 y1c c2 2 lo4 2 c6))
    (hy1c_ge_h0 : 2 * h0 ≤ y1c) :
    0 < restGamma4F cfg (vec6 y1c a2 a3 a4 a5 a6) ∨
      yOfX rad2X y1c a2 a3 a4 a5 a6 > 2 ∨ eta_y (2 * hplus) a2 a6 ^ 2 < 1.34 ^ 2 := by
  have hdom_mk : ∀ c2 c3 c4 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c3 → c3 ≤ 2 * hminus →
      lo4 ≤ c4 → c4 ≤ a4 → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus →
      RestCornerDom (vec6 y1c c2 c3 c4 c5 c6) := fun c2 c3 c4 c5 c6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h =>
    restCornerDom_of_bounds hy1c_l hy1c_h (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_hminus_le_sqrt8, two_h0_lt_two_hplus, two_hplus_le_sqrt8,
                  Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  exact close_z2_35_4_fhbM0 cfg (2 * hplus) P hP_sym hlm_z2 hlm2 hlm4
    y1c a2 a3 a4 a5 a6 lo4 hy1c_l hy1c_h ha2l ha2h ha3l ha3h hlo4_2 ha4l
    (by linarith [two_h0_lt_two_hplus, two_hplus_le_sqrt8]) ha5l ha5h ha6l ha6h hPa
    (fun c2 c3 c4 c5 c6 _ h2h _ h3h _ h4h _ h5h _ h6h i => by
      fin_cases i
      · simp [hlm0, vec6]; exact hy1c_ge_h0
      · have : cfg.lmMask 1 = true := by
          have := hlm1 (vec6 y1c a2 a3 a4 a5 a6) (hsub1 a3 a5 ha3l ha3h ha5l ha5h) 1
          cases hm1 : cfg.lmMask 1 <;> [simp [hm1, vec6] at this; rfl]; linarith [two_hminus_lt_two_h0]
        simp [this, vec6]; linarith [two_hminus_lt_two_h0]
      · simp [hlm2, vec6]; linarith [two_hminus_lt_two_h0]
      · simp [hlm3, vec6]; linarith
      · simp [hlm4, vec6]; linarith [two_hminus_lt_two_h0]
      · have : cfg.lmMask 5 = true := by
          have := hlm1 (vec6 y1c a2 a3 a4 a5 a6) (hsub1 a3 a5 ha3l ha3h ha5l ha5h) 5
          cases hm5 : cfg.lmMask 5 <;> [simp [hm5, vec6] at this; rfl]; linarith [two_hminus_lt_two_h0]
        simp [this, vec6]; linarith [two_hminus_lt_two_h0])
    (fun _ _ _ h => by rw [hlm3] at h; cases h)
    (fun c2 c6 h2l h2h h6l h6h hPc => by
      rcases eval_fhbM0_tree cfg ∅ true (some ⟨6627, 2499⟩) innerCut hy1Hi_bounds
        .z2_15_24 (Or.inr rfl) (by intro _ _ h; cases h) (fun _ => hlm_z2)
        [.gamma4 cfg] b4 t4 ok4 (by intro s hs; simp at hs; exact Or.inr hs) hb4 hlm4b
        (vec6 y1c c2 2 lo4 2 c6) (hsub4 c2 c6 h2l h2h h6l h6h hPc)
        (hdom_mk c2 2 lo4 2 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) le_rfl ha4l le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l h6h) with
        hF | ⟨_, h, _⟩ | ⟨_, hR⟩ | hE | hI
      · exact Or.inl hF
      · cases h
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr (by simp only [fhbEtaProp, vec6, ← two_hplus_rat] at hE ⊢; norm_num at hE ⊢; exact hE))
      · exact False.elim (hSkip c2 c6 hPc hI))
    (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h hPc => by
      rcases eval_fhbM0_tree cfg {3} true (some ⟨6627, 2499⟩) innerCut hy1Hi_bounds
        .z2_15_24 (Or.inr rfl) (by intro _ k hk; simp at hk; subst hk; simp [cOxIdx3, vec6]) (fun _ => hlm_z2)
        s3 b3 t3 ok3 hs3 hb3 hlm3b
        (vec6 y1c c2 2 c4 2 c6) (hsub3 c2 c4 c6 h2l h2h (le_of_lt h4l) h4h h6l h6h hPc)
        (hdom_mk c2 2 c4 2 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt h4l) h4h le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l h6h) with
        hF | ⟨k, hk, hD⟩ | ⟨_, hR⟩ | hE | hI
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr (by simp only [fhbEtaProp, vec6, ← two_hplus_rat] at hE ⊢; norm_num at hE ⊢; exact hE)))
      · exact False.elim (hSkip c2 c6 hPc hI))
    (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h hPc => by
      rcases eval_fhbM0_tree cfg {4} true (some ⟨6627, 2499⟩) innerCut hy1Hi_bounds
        .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
        s2 b2 t2 ok2 hs2 hb2 hlm2b
        (vec6 y1c c2 2 a4 c5 c6) (hsub2 c2 c5 c6 h2l h2h (le_of_lt h5l) h5h h6l h6h hPc)
        (hdom_mk c2 2 a4 c5 c6 h2l h2h le_rfl (by linarith [nb17_two_hminus_bounds.1]) ha4l le_rfl (le_of_lt h5l) h5h h6l h6h) with
        hF | ⟨k, hk, hD⟩ | ⟨_, hR⟩ | hE | hI
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr (by simp only [fhbEtaProp, vec6, ← two_hplus_rat] at hE ⊢; norm_num at hE ⊢; exact hE)))
      · exact False.elim (hSkip c2 c6 hPc hI))
    (fun c3 c5 h3l h3h h5l h5h => by
      rcases eval_fhbM0_tree cfg {2, 4} true (some ⟨6627, 2499⟩) innerCut hy1Hi_bounds
        .z2_15_24 (Or.inr rfl) (by intro _ k hk; simp at hk; rcases hk with rfl | rfl <;> simp [cOxIdx3, vec6]) (fun _ => hlm_z2)
        s1 b1 t1 ok1 hs1 hb1 hlm1
        (vec6 y1c a2 c3 a4 c5 a6) (hsub1 c3 c5 (le_of_lt h3l) (le_trans h3h ha3h) (le_of_lt h5l) (le_trans h5h ha5h))
        (hdom_mk a2 c3 a4 c5 a6 ha2l ha2h (le_of_lt h3l) (le_trans h3h ha3h) ha4l le_rfl (le_of_lt h5l) (le_trans h5h ha5h) ha6l ha6h) with
        hF | hD | ⟨_, hR⟩ | hE | hI
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr (by simp only [fhbEtaProp, vec6, ← two_hplus_rat] at hE ⊢; norm_num at hE ⊢; exact hE)))
      · exact False.elim (hSkip a2 a6 hPa hI))

/-! ## 3. `fhb_m0_close` (Replaces All 18 Heavy `m0` Shards of `nliRestFHBVYXZv2a`) -/

theorem fhb_m0_close (a1 a2 a3 a4 a5 a6 : ℝ)
    (ha1l : 2 * h0 ≤ a1) (ha1h : a1 ≤ 2 * hplus)
    (ha2l : 2 ≤ a2) (ha2h : a2 ≤ 2 * hminus)
    (ha3l : 2 ≤ a3) (ha3h : a3 ≤ 2 * hminus)
    (ha4l : 2 ≤ a4) (ha4h : a4 ≤ 2 * hminus)
    (ha5l : 2 ≤ a5) (ha5h : a5 ≤ 2 * hminus)
    (ha6l : 2 ≤ a6) (ha6h : a6 ≤ 2 * hminus) :
    gamma4fgcy a1 a2 a3 a4 a5 a6 lmfun > 0.0057 ∨
      yOfX rad2X a1 a2 a3 a4 a5 a6 > 2 ∨ eta_y a1 a2 a6 ^ 2 < 1.34 ^ 2 := by
  have hderiv : ∀ t : ℝ, 2 * h0 ≤ t → t ≤ a1 →
      0 < restDerivTarget 0 cfgFhbM0 (vec6 t a2 a3 a4 a5 a6) ∨ yOfX rad2X t a2 a3 a4 a5 a6 > 2 := by
    intro t htl hth
    have h0 := y1deriv_le252_pos t a2 a3 a4 a5 a6 htl (le_trans hth ha1h)
      ha2l ha2h ha3l ha3h ha4l (le_trans ha4h (le_of_lt two_hminus_lt_two_h0)) ha5l ha5h ha6l ha6h
    rcases h0 with hD | hR
    · left; simpa [restDerivTarget, restDerivCoef, cfgFhbM0, cfgDerivLo] using hD
    · exact Or.inr hR
  by_cases hin : a2 ≤ 421 / 200 ∧ a6 ≤ 421 / 200
  · by_cases hy1 : a1 ≤ 521 / 200
    · exact Or.inr (Or.inr (eta_y_inner_lt_134 (by linarith [two_h0_rat]) hy1 ha2l hin.1 ha6l hin.2))
    · have hface : 0 < restGamma4F cfgFhbM0 (vec6 (521 / 200) a2 a3 a4 a5 a6) ∨
          yOfX rad2X (521 / 200) a2 a3 a4 a5 a6 > 2 ∨ eta_y (2 * hplus) a2 a6 ^ 2 < 1.34 ^ 2 :=
        run_face_4 cfgFhbM0 rfl rfl rfl rfl (fun i => by fin_cases i <;> rfl)
          (fun x y => x ≤ 421 / 200 ∧ y ≤ 421 / 200) (fun _ _ h => ⟨h.2, h.1⟩) none (fun _ _ _ h => h)
          (521 / 200) 2 (by norm_num) (by norm_num) le_rfl
          [.deriv 2 cfgFhbM0, .deriv 4 cfgFhbM0, .gamma4 cfgFhbM0]
          [.deriv 4 cfgFhbM0, .gamma4 cfgFhbM0] [.deriv 3 cfgFhbM0, .gamma4 cfgFhbM0]
          fhb_in_s1_box fhb_in_s2_box fhb_in_s3_box fhb_in_s4_box
          fhb_in_s1_tree fhb_in_s2_tree fhb_in_s3_tree fhb_in_s4_tree
          fhb_in_s1_ok fhb_in_s2_ok fhb_in_s3_ok fhb_in_s4_ok
          (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
          (boxOK_of_decide _ (by simp [fhb_in_s1_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_in_s1_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [fhb_in_s1_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_in_s1_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_in_s1_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [fhb_in_s2_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_in_s2_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [fhb_in_s2_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_in_s2_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_in_s2_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [fhb_in_s3_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_in_s3_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [fhb_in_s3_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_in_s3_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_in_s3_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [fhb_in_s4_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_in_s4_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [fhb_in_s4_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_in_s4_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_in_s4_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l (le_trans ha4h (le_of_lt two_hminus_lt_two_h0)) ha5l ha5h ha6l ha6h hin
          (fun c3 c5 h3l h3h h5l h5h i => by fin_cases i <;> simp [tBox, fhb_in_s1_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, hin.1, hin.2])
          (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h hPc i => by fin_cases i <;> simp [tBox, fhb_in_s2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, hPc.1, hPc.2])
          (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h hPc i => by fin_cases i <;> simp [tBox, fhb_in_s3_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, hPc.1, hPc.2])
          (fun c2 c6 h2l h2h h6l h6h hPc i => by fin_cases i <;> simp [tBox, fhb_in_s4_box, vec6, qrToQ_toR] <;> constructor <;> linarith [hPc.1, hPc.2])
          (by linarith [two_h0_rat])
      rcases pin_y1_m0_down cfgFhbM0 rfl (521 / 200) a1 a2 a3 a4 a5 a6
        (by linarith [two_h0_rat]) (le_of_not_ge hy1) ha1h ha2l ha2h ha3l ha3h ha4l
        (le_trans ha4h two_hminus_le_sqrt8) ha5l ha5h ha6l ha6h
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [cfgFhbM0, vec6]; linarith [two_hminus_lt_two_h0]))
        (fun t htl hth => hderiv t (by linarith [two_h0_rat]) hth) hface with hF | hR | hE
      · rw [cfgFhbM0_eq] at hF; exact Or.inl (by linarith)
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr hE)
  · have hface : 0 < restGamma4F cfgFhbM0 (vec6 (2 * h0) a2 a3 a4 a5 a6) ∨
        yOfX rad2X (2 * h0) a2 a3 a4 a5 a6 > 2 ∨ eta_y (2 * hplus) a2 a6 ^ 2 < 1.34 ^ 2 :=
      run_face_4 cfgFhbM0 rfl rfl rfl rfl (fun i => by fin_cases i <;> rfl)
        (fun x y => ¬ (x ≤ 421 / 200 ∧ y ≤ 421 / 200)) (fun _ _ h h' => h ⟨h'.2, h'.1⟩)
        (some ⟨421, 199⟩) (fun _ _ h h' => h (by norm_num [qrToQ_def] at h'; exact h'))
        (2 * h0) 2 (by linarith [two_h0_rat]) (by linarith [two_h0_rat]) le_rfl
        [.deriv 2 cfgFhbM0, .deriv 4 cfgFhbM0, .gamma4 cfgFhbM0]
        [.deriv 4 cfgFhbM0, .gamma4 cfgFhbM0] [.deriv 3 cfgFhbM0, .gamma4 cfgFhbM0]
        fhb_out_s1_box fhb_out_s2_box fhb_out_s3_box fhb_out_s4_box
        fhb_out_s1_tree fhb_out_s2_tree fhb_out_s3_tree fhb_out_s4_tree
        fhb_out_s1_ok fhb_out_s2_ok fhb_out_s3_ok fhb_out_s4_ok
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
        (boxOK_of_decide _ (by simp [fhb_out_s1_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_out_s1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [fhb_out_s1_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_out_s1_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_out_s1_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [fhb_out_s2_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_out_s2_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [fhb_out_s2_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_out_s2_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_out_s2_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [fhb_out_s3_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_out_s3_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [fhb_out_s3_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_out_s3_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_out_s3_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [fhb_out_s4_box, vec6, qrToQ_toR]; norm_num) (by simp [fhb_out_s4_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [fhb_out_s4_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [fhb_out_s4_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, fhb_out_s4_box, cfgFhbM0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l (le_trans ha4h (le_of_lt two_hminus_lt_two_h0)) ha5l ha5h ha6l ha6h hin
        (fun c3 c5 h3l h3h h5l h5h i => by fin_cases i <;> simp [tBox, fhb_out_s1_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hminus_hi_rat])
        (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h _ i => by fin_cases i <;> simp [tBox, fhb_out_s2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hminus_hi_rat])
        (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h _ i => by fin_cases i <;> simp [tBox, fhb_out_s3_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hminus_hi_rat])
        (fun c2 c6 h2l h2h h6l h6h _ i => by fin_cases i <;> simp [tBox, fhb_out_s4_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hminus_hi_rat])
        le_rfl
    rcases pin_y1_m0_down cfgFhbM0 rfl (2 * h0) a1 a2 a3 a4 a5 a6
      le_rfl ha1l ha1h ha2l ha2h ha3l ha3h ha4l
      (le_trans ha4h two_hminus_le_sqrt8) ha5l ha5h ha6l ha6h
      (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [cfgFhbM0, vec6]; linarith [two_hminus_lt_two_h0]))
      (fun t htl hth => hderiv t (le_of_lt htl) hth) hface with hF | hR | hE
    · rw [cfgFhbM0_eq] at hF; exact Or.inl (by linarith)
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inr hE)

/-! ## 4. `q5400_m0_close` (Replaces All 28 Heavy `m0_M` + `m0_L` Shards of `nliRestQITNPEA5400790175a`) -/

private theorem run_5400_L_face (P : ℝ → ℝ → Prop) (hP_sym : ∀ a2 a6, P a2 a6 → P a6 a2)
    (innerCut : Option OxI.QR)
    (hSkip : ∀ a2 a6, P a2 a6 →
      (match innerCut with | some c => a2 ≤ (qrToQ c : ℝ) ∧ a6 ≤ (qrToQ c : ℝ) | none => False) → False)
    (y1c : ℝ) (hy1c_l : 2.4635 ≤ y1c) (hy1c_h : y1c ≤ 2.6508) (hy1c_ge_h0 : 2 * h0 ≤ y1c)
    (b1 b2 b3 : CBox6) (t1 t2 t3 : FhbM0Tree)
    (ok1 : checkFhbM0Tree ([RestDagSpec.deriv 2 (cfg54M0 false), RestDagSpec.deriv 4 (cfg54M0 false)].map RestDagSpec.mkFn) true (some ⟨6627, 2499⟩) innerCut .z2_15_24 b1 t1 = true)
    (ok2 : checkFhbM0Tree ([RestDagSpec.deriv 4 (cfg54M0 false)].map RestDagSpec.mkFn) true (some ⟨6627, 2499⟩) innerCut .id b2 t2 = true)
    (ok3 : checkFhbM0Tree ([RestDagSpec.deriv 3 (cfg54M0 false), RestDagSpec.gamma4 (cfg54M0 false)].map RestDagSpec.mkFn) true (some ⟨6627, 2499⟩) innerCut .z2_15_24 b3 t3 = true)
    (hb1 : BoxOK b1) (hlm1 : BoxLmOK (cfg54M0 false) b1)
    (hb2 : BoxOK b2) (hlm2b : BoxLmOK (cfg54M0 false) b2)
    (hb3 : BoxOK b3) (hlm3b : BoxLmOK (cfg54M0 false) b3)
    (h2h0 : ∀ c2 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → P c2 c6 →
      0 < restGamma4F (cfg54M0 true) (vec6 y1c c2 2 (2 * h0) 2 c6) ∨
      yOfX rad2X y1c c2 2 (2 * h0) 2 c6 > 2 ∨ eta_y (2 * hplus) c2 c6 ^ 2 < 1.34 ^ 2)
    (y2 y3 y4 y5 y6 : ℝ)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus) (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * h0 ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus) (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hPy : P y2 y6)
    (hsub1 : ∀ c3 c5, 2 ≤ c3 → c3 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → (tBox b1).mem (vec6 y1c y2 c3 y4 c5 y6))
    (hsub2 : ∀ c2 c5 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus → P c2 c6 → (tBox b2).mem (vec6 y1c c2 2 y4 c5 c6))
    (hsub3 : ∀ c2 c4 c6, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 * h0 ≤ c4 → c4 ≤ y4 → 2 ≤ c6 → c6 ≤ 2 * hminus → P c2 c6 → (tBox b3).mem (vec6 y1c c2 2 c4 2 c6)) :
    0 < restGamma4F (cfg54M0 false) (vec6 y1c y2 y3 y4 y5 y6) ∨
      yOfX rad2X y1c y2 y3 y4 y5 y6 > 2 ∨ eta_y (2 * hplus) y2 y6 ^ 2 < 1.34 ^ 2 := by
  have hdom_mk : ∀ c2 c3 c4 c5 c6 : ℝ, 2 ≤ c2 → c2 ≤ 2 * hminus → 2 ≤ c3 → c3 ≤ 2 * hminus →
      2 * h0 ≤ c4 → c4 ≤ Real.sqrt 8 → 2 ≤ c5 → c5 ≤ 2 * hminus → 2 ≤ c6 → c6 ≤ 2 * hminus →
      RestCornerDom (vec6 y1c c2 c3 c4 c5 c6) := fun c2 c3 c4 c5 c6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h =>
    restCornerDom_of_bounds hy1c_l hy1c_h (fun i => by
      fin_cases i <;> simp [vec6] <;> constructor <;>
        linarith [two_hminus_le_sqrt8, two_h0_rat, Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1])
  exact close_z2_35_4_fhbM0 (cfg54M0 false) (2 * hplus) P hP_sym (fun i => by fin_cases i <;> rfl) rfl rfl
    y1c y2 y3 y4 y5 y6 (2 * h0) hy1c_l hy1c_h h2l h2h h3l h3h (by linarith [two_h0_rat]) h4l h4h h5l h5h h6l h6h hPy
    (fun c2 c3 c4 c5 c6 _ h2h _ h3h h4l' _ _ h5h _ h6h i => by
      fin_cases i <;> simp [cfg54M0, vec6]
      · exact hy1c_ge_h0
      · linarith [two_hminus_lt_two_h0]
      · linarith [two_hminus_lt_two_h0]
      · exact h4l'
      · linarith [two_hminus_lt_two_h0]
      · linarith [two_hminus_lt_two_h0])
    (fun _ hlt _ _ => hlt)
    (fun c2 c6 h2l' h2h' h6l' h6h' hPc => by
      rcases h2h0 c2 c6 h2l' h2h' h6l' h6h' hPc with hF | hR | hE
      · left; rw [cfg54M0_eq]; rw [cfg54M0_eq] at hF; exact hF
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr hE))
    (fun c2 c4 c6 h2l' h2h' h4l' h4h' h6l' h6h' hPc => by
      rcases eval_fhbM0_tree (cfg54M0 false) {3} true (some ⟨6627, 2499⟩) innerCut hy1Hi_bounds
        .z2_15_24 (Or.inr rfl) (by intro _ k hk; simp at hk; subst hk; simp [cOxIdx3, vec6]) (fun _ i => by fin_cases i <;> rfl)
        [.deriv 3 (cfg54M0 false), .gamma4 (cfg54M0 false)] b3 t3 ok3
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
        hb3 hlm3b (vec6 y1c c2 2 c4 2 c6) (hsub3 c2 c4 c6 h2l' h2h' (le_of_lt h4l') h4h' h6l' h6h' hPc)
        (hdom_mk c2 2 c4 2 c6 h2l' h2h' le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt h4l') (le_trans h4h' h4h) le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l' h6h') with
        hF | ⟨k, hk, hD⟩ | ⟨_, hR⟩ | hE | hI
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr (by simp only [fhbEtaProp, vec6, ← two_hplus_rat] at hE ⊢; norm_num at hE ⊢; exact hE)))
      · exact False.elim (hSkip c2 c6 hPc hI))
    (fun c2 c5 c6 h2l' h2h' h5l' h5h' h6l' h6h' hPc => by
      rcases eval_fhbM0_tree (cfg54M0 false) {4} true (some ⟨6627, 2499⟩) innerCut hy1Hi_bounds
        .id (Or.inl rfl) (by intro h; cases h) (by intro h; cases h)
        [.deriv 4 (cfg54M0 false)] b2 t2 ok2
        (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
        hb2 hlm2b (vec6 y1c c2 2 y4 c5 c6) (hsub2 c2 c5 c6 h2l' h2h' (le_of_lt h5l') h5h' h6l' h6h' hPc)
        (hdom_mk c2 2 y4 c5 c6 h2l' h2h' le_rfl (by linarith [nb17_two_hminus_bounds.1]) h4l h4h (le_of_lt h5l') h5h' h6l' h6h') with
        hF | ⟨k, hk, hD⟩ | ⟨_, hR⟩ | hE | hI
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr (by simp only [fhbEtaProp, vec6, ← two_hplus_rat] at hE ⊢; norm_num at hE ⊢; exact hE)))
      · exact False.elim (hSkip c2 c6 hPc hI))
    (fun c3 c5 h3l' h3h' h5l' h5h' => by
      rcases eval_fhbM0_tree (cfg54M0 false) {2, 4} true (some ⟨6627, 2499⟩) innerCut hy1Hi_bounds
        .z2_15_24 (Or.inr rfl) (by intro _ k hk; simp at hk; rcases hk with rfl | rfl <;> simp [cOxIdx3, vec6]) (fun _ i => by fin_cases i <;> rfl)
        [.deriv 2 (cfg54M0 false), .deriv 4 (cfg54M0 false)] b1 t1 ok1
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
        hb1 hlm1 (vec6 y1c y2 c3 y4 c5 y6) (hsub1 c3 c5 (le_of_lt h3l') (le_trans h3h' h3h) (le_of_lt h5l') (le_trans h5h' h5h))
        (hdom_mk y2 c3 y4 c5 y6 h2l h2h (le_of_lt h3l') (le_trans h3h' h3h) h4l h4h (le_of_lt h5l') (le_trans h5h' h5h) h6l h6h) with
        hF | hD | ⟨_, hR⟩ | hE | hI
      · exact Or.inl hF
      · exact Or.inr (Or.inl hD)
      · exact Or.inr (Or.inr (Or.inl hR))
      · exact Or.inr (Or.inr (Or.inr (by simp only [fhbEtaProp, vec6, ← two_hplus_rat] at hE ⊢; norm_num at hE ⊢; exact hE)))
      · exact False.elim (hSkip y2 y6 hPy hI))

theorem q5400_m0_close (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 + betaBumpLb > 0.0057 ∨
      yOfX rad2X y1 y2 y3 y4 y5 y6 > 2 ∨ eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2 := by
  have hderivM : ∀ t a4 : ℝ, 2 * h0 ≤ t → t ≤ y1 → 2 * hminus ≤ a4 → a4 ≤ 2 * h0 →
      0 < restDerivTarget 0 (cfg54M0 true) (vec6 t y2 y3 a4 y5 y6) ∨ yOfX rad2X t y2 y3 a4 y5 y6 > 2 := by
    intro t a4 htl hth ha4l ha4h
    rcases y1deriv_le252_pos t y2 y3 a4 y5 y6 htl (le_trans hth h1h)
      h2l h2h h3l h3h (by linarith [nb17_two_hminus_bounds.1]) ha4h h5l h5h h6l h6h with hD | hR
    · exact Or.inl (restDerivTarget_half_pos hD)
    · exact Or.inr hR
  have hderivL : ∀ t : ℝ, 2 * h0 ≤ t → t ≤ y1 → 2 * h0 ≤ y4 →
      0 < restDerivTarget 0 (cfg54M0 false) (vec6 t y2 y3 y4 y5 y6) ∨ yOfX rad2X t y2 y3 y4 y5 y6 > 2 := by
    intro t htl hth hy4
    rcases y1deriv_ge252_pos t y2 y3 y4 y5 y6 htl (le_trans hth h1h)
      h2l h2h h3l h3h hy4 h4h h5l h5h h6l h6h with hD | hR
    · exact Or.inl (restDerivTarget_half_pos hD)
    · exact Or.inr hR
  by_cases hin : y2 ≤ 421 / 200 ∧ y6 ≤ 421 / 200
  · by_cases hy1 : y1 ≤ 521 / 200
    · exact Or.inr (Or.inr (eta_y_inner_lt_134 (by linarith [two_h0_rat]) hy1 h2l hin.1 h6l hin.2))
    · have hM_in : ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
          2 * hminus ≤ a4 → a4 ≤ 2 * h0 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
          a2 ≤ 421 / 200 ∧ a6 ≤ 421 / 200 →
          0 < restGamma4F (cfg54M0 true) (vec6 (521 / 200) a2 a3 a4 a5 a6) ∨
          yOfX rad2X (521 / 200) a2 a3 a4 a5 a6 > 2 ∨ eta_y (2 * hplus) a2 a6 ^ 2 < 1.34 ^ 2 := by
        intro a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h hPa
        exact run_face_4 (cfg54M0 true) rfl rfl rfl rfl (fun i => by fin_cases i <;> rfl)
          (fun x y => x ≤ 421 / 200 ∧ y ≤ 421 / 200) (fun _ _ h => ⟨h.2, h.1⟩) none (fun _ _ _ h => h)
          (521 / 200) (4927 / 2000) (by norm_num) (by norm_num) (by norm_num)
          [.deriv 2 (cfg54M0 true), .deriv 4 (cfg54M0 true)]
          [.deriv 4 (cfg54M0 true)] [.deriv 3 (cfg54M0 true), .gamma4 (cfg54M0 true)]
          m54_in_s1_box m54_in_s2_box m54_in_s3_box m54_in_s4_box
          m54_in_s1_tree m54_in_s2_tree m54_in_s3_tree m54_in_s4_tree
          m54_in_s1_ok m54_in_s2_ok m54_in_s3_ok m54_in_s4_ok
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
          (boxOK_of_decide _ (by simp [m54_in_s1_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_in_s1_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [m54_in_s1_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_in_s1_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_in_s1_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [m54_in_s2_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_in_s2_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [m54_in_s2_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_in_s2_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_in_s2_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [m54_in_s3_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_in_s3_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [m54_in_s3_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_in_s3_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_in_s3_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [m54_in_s4_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_in_s4_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [m54_in_s4_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_in_s4_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_in_s4_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h (by linarith [two_hminus_lo_rat]) ha4h ha5l ha5h ha6l ha6h hPa
          (fun c3 c5 h3l h3h h5l h5h i => by fin_cases i <;> simp [tBox, m54_in_s1_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, hPa.1, hPa.2])
          (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h hPc i => by fin_cases i <;> simp [tBox, m54_in_s2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, hPc.1, hPc.2])
          (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h hPc i => by fin_cases i <;> simp [tBox, m54_in_s3_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat, hPc.1, hPc.2])
          (fun c2 c6 h2l h2h h6l h6h hPc i => by fin_cases i <;> simp [tBox, m54_in_s4_box, vec6, qrToQ_toR] <;> constructor <;> linarith [hPc.1, hPc.2])
          (by linarith [two_h0_rat])
      by_cases hy4 : y4 ≤ 2 * h0
      · rcases pin_y1_m0_down (cfg54M0 true) rfl (521 / 200) y1 y2 y3 y4 y5 y6
          (by linarith [two_h0_rat]) (le_of_not_ge hy1) h1h h2l h2h h3l h3h
          (by linarith [nb17_two_hminus_bounds.1]) h4h h5l h5h h6l h6h
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [cfg54M0, vec6]; linarith [two_hminus_lt_two_h0]))
          (fun t htl hth => hderivM t y4 (by linarith [two_h0_rat]) hth h4l hy4)
          (hM_in y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h hin) with hF | hR | hE
        · rw [cfg54M0_eq] at hF; exact Or.inl (by linarith)
        · exact Or.inr (Or.inl hR)
        · exact Or.inr (Or.inr hE)
      · have hfaceL := run_5400_L_face (fun x y => x ≤ 421 / 200 ∧ y ≤ 421 / 200) (fun _ _ h => ⟨h.2, h.1⟩)
          none (fun _ _ _ h => h) (521 / 200) (by norm_num) (by norm_num) (by linarith [two_h0_rat])
          l54_in_s1_box l54_in_s2_box l54_in_s3_box l54_in_s1_tree l54_in_s2_tree l54_in_s3_tree
          l54_in_s1_ok l54_in_s2_ok l54_in_s3_ok
          (boxOK_of_decide _ (by simp [l54_in_s1_box, vec6, qrToQ_toR]; norm_num) (by simp [l54_in_s1_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [l54_in_s1_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [l54_in_s1_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, l54_in_s1_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [l54_in_s2_box, vec6, qrToQ_toR]; norm_num) (by simp [l54_in_s2_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [l54_in_s2_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [l54_in_s2_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, l54_in_s2_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (boxOK_of_decide _ (by simp [l54_in_s3_box, vec6, qrToQ_toR]; norm_num) (by simp [l54_in_s3_box, vec6, qrToQ_toR]; norm_num)
            (fun i => by fin_cases i <;> simp [l54_in_s3_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [l54_in_s3_box, vec6, qrToQ_toR] <;> norm_num))
          (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, l54_in_s3_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
          (fun c2 c6 h2l' h2h' h6l' h6h' hPc => hM_in c2 2 (2 * h0) 2 c6 h2l' h2h' le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt two_hminus_lt_two_h0) le_rfl le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l' h6h' hPc)
          y2 y3 y4 y5 y6 h2l h2h h3l h3h (le_of_not_ge hy4) h4h h5l h5h h6l h6h hin
          (fun c3 c5 h3l' h3h' h5l' h5h' i => by fin_cases i <;> simp [tBox, l54_in_s1_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat, hin.1, hin.2])
          (fun c2 c5 c6 h2l' h2h' h5l' h5h' h6l' h6h' hPc i => by fin_cases i <;> simp [tBox, l54_in_s2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat, hPc.1, hPc.2])
          (fun c2 c4 c6 h2l' h2h' h4l' h4h' h6l' h6h' hPc i => by fin_cases i <;> simp [tBox, l54_in_s3_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat, hPc.1, hPc.2])
        rcases pin_y1_m0_down (cfg54M0 false) rfl (521 / 200) y1 y2 y3 y4 y5 y6
          (by linarith [two_h0_rat]) (le_of_not_ge hy1) h1h h2l h2h h3l h3h
          (by linarith [nb17_two_hminus_bounds.1]) h4h h5l h5h h6l h6h
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [cfg54M0, vec6]; linarith [two_hminus_lt_two_h0, le_of_not_ge hy4]))
          (fun t htl hth => hderivL t (by linarith [two_h0_rat]) hth (le_of_not_ge hy4))
          hfaceL with hF | hR | hE
        · rw [cfg54M0_eq] at hF; exact Or.inl (by linarith)
        · exact Or.inr (Or.inl hR)
        · exact Or.inr (Or.inr hE)
  · have hM_out : ∀ a2 a3 a4 a5 a6 : ℝ, 2 ≤ a2 → a2 ≤ 2 * hminus → 2 ≤ a3 → a3 ≤ 2 * hminus →
        2 * hminus ≤ a4 → a4 ≤ 2 * h0 → 2 ≤ a5 → a5 ≤ 2 * hminus → 2 ≤ a6 → a6 ≤ 2 * hminus →
        ¬ (a2 ≤ 421 / 200 ∧ a6 ≤ 421 / 200) →
        0 < restGamma4F (cfg54M0 true) (vec6 (2 * h0) a2 a3 a4 a5 a6) ∨
        yOfX rad2X (2 * h0) a2 a3 a4 a5 a6 > 2 ∨ eta_y (2 * hplus) a2 a6 ^ 2 < 1.34 ^ 2 := by
      intro a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h ha4l ha4h ha5l ha5h ha6l ha6h hPa
      exact run_face_4 (cfg54M0 true) rfl rfl rfl rfl (fun i => by fin_cases i <;> rfl)
        (fun x y => ¬ (x ≤ 421 / 200 ∧ y ≤ 421 / 200)) (fun _ _ h h' => h ⟨h'.2, h'.1⟩)
        (some ⟨421, 199⟩) (fun _ _ h h' => h (by norm_num [qrToQ_def] at h'; exact h'))
        (2 * h0) (4927 / 2000) (by linarith [two_h0_rat]) (by linarith [two_h0_rat]) (by norm_num)
        [.deriv 2 (cfg54M0 true), .deriv 4 (cfg54M0 true)]
        [.deriv 4 (cfg54M0 true)] [.deriv 3 (cfg54M0 true), .gamma4 (cfg54M0 true)]
        m54_out_s1_box m54_out_s2_box m54_out_s3_box m54_out_s4_box
        m54_out_s1_tree m54_out_s2_tree m54_out_s3_tree m54_out_s4_tree
        m54_out_s1_ok m54_out_s2_ok m54_out_s3_ok m54_out_s4_ok
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
        (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
        (boxOK_of_decide _ (by simp [m54_out_s1_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_out_s1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m54_out_s1_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_out_s1_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_out_s1_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m54_out_s2_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_out_s2_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m54_out_s2_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_out_s2_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_out_s2_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m54_out_s3_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_out_s3_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m54_out_s3_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_out_s3_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_out_s3_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [m54_out_s4_box, vec6, qrToQ_toR]; norm_num) (by simp [m54_out_s4_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [m54_out_s4_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [m54_out_s4_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, m54_out_s4_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        a2 a3 a4 a5 a6 ha2l ha2h ha3l ha3h (by linarith [two_hminus_lo_rat]) ha4h ha5l ha5h ha6l ha6h hPa
        (fun c3 c5 h3l h3h h5l h5h i => by fin_cases i <;> simp [tBox, m54_out_s1_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun c2 c5 c6 h2l h2h h5l h5h h6l h6h _ i => by fin_cases i <;> simp [tBox, m54_out_s2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun c2 c4 c6 h2l h2h h4l h4h h6l h6h _ i => by fin_cases i <;> simp [tBox, m54_out_s3_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_lo_rat, two_hminus_hi_rat, two_h0_rat])
        (fun c2 c6 h2l h2h h6l h6h _ i => by fin_cases i <;> simp [tBox, m54_out_s4_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_h0_rat, two_hminus_hi_rat])
        le_rfl
    by_cases hy4 : y4 ≤ 2 * h0
    · rcases pin_y1_m0_down (cfg54M0 true) rfl (2 * h0) y1 y2 y3 y4 y5 y6
        le_rfl h1l h1h h2l h2h h3l h3h (by linarith [nb17_two_hminus_bounds.1]) h4h h5l h5h h6l h6h
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [cfg54M0, vec6]; linarith [two_hminus_lt_two_h0]))
        (fun t htl hth => hderivM t y4 (le_of_lt htl) hth h4l hy4)
        (hM_out y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h hin) with hF | hR | hE
      · rw [cfg54M0_eq] at hF; exact Or.inl (by linarith)
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr hE)
    · have hfaceL := run_5400_L_face (fun x y => ¬ (x ≤ 421 / 200 ∧ y ≤ 421 / 200)) (fun _ _ h h' => h ⟨h'.2, h'.1⟩)
        (some ⟨421, 199⟩) (fun _ _ h h' => h (by norm_num [qrToQ_def] at h'; exact h'))
        (2 * h0) (by linarith [two_h0_rat]) (by linarith [two_h0_rat]) le_rfl
        l54_out_s1_box l54_out_s2_box l54_out_s3_box l54_out_s1_tree l54_out_s2_tree l54_out_s3_tree
        l54_out_s1_ok l54_out_s2_ok l54_out_s3_ok
        (boxOK_of_decide _ (by simp [l54_out_s1_box, vec6, qrToQ_toR]; norm_num) (by simp [l54_out_s1_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [l54_out_s1_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [l54_out_s1_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, l54_out_s1_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [l54_out_s2_box, vec6, qrToQ_toR]; norm_num) (by simp [l54_out_s2_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [l54_out_s2_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [l54_out_s2_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, l54_out_s2_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (boxOK_of_decide _ (by simp [l54_out_s3_box, vec6, qrToQ_toR]; norm_num) (by simp [l54_out_s3_box, vec6, qrToQ_toR]; norm_num)
          (fun i => by fin_cases i <;> simp [l54_out_s3_box, vec6, qrToQ_toR] <;> norm_num) (fun i => by fin_cases i <;> simp [l54_out_s3_box, vec6, qrToQ_toR] <;> norm_num))
        (fun x hx i => by have hxi := hx i; fin_cases i <;> simp [tBox, l54_out_s3_box, cfg54M0, vec6, qrToQ_toR] at hxi ⊢ <;> linarith [two_h0_rat])
        (fun c2 c6 h2l' h2h' h6l' h6h' hPc => hM_out c2 2 (2 * h0) 2 c6 h2l' h2h' le_rfl (by linarith [nb17_two_hminus_bounds.1]) (le_of_lt two_hminus_lt_two_h0) le_rfl le_rfl (by linarith [nb17_two_hminus_bounds.1]) h6l' h6h' hPc)
        y2 y3 y4 y5 y6 h2l h2h h3l h3h (le_of_not_ge hy4) h4h h5l h5h h6l h6h hin
        (fun c3 c5 h3l' h3h' h5l' h5h' i => by fin_cases i <;> simp [tBox, l54_out_s1_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun c2 c5 c6 h2l' h2h' h5l' h5h' h6l' h6h' _ i => by fin_cases i <;> simp [tBox, l54_out_s2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
        (fun c2 c4 c6 h2l' h2h' h4l' h4h' h6l' h6h' _ i => by fin_cases i <;> simp [tBox, l54_out_s3_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat, two_h0_rat, sqrt8_le_rat])
      rcases pin_y1_m0_down (cfg54M0 false) rfl (2 * h0) y1 y2 y3 y4 y5 y6
        le_rfl h1l h1h h2l h2h h3l h3h (by linarith [nb17_two_hminus_bounds.1]) h4h h5l h5h h6l h6h
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [cfg54M0, vec6]; linarith [two_hminus_lt_two_h0, le_of_not_ge hy4]))
        (fun t htl hth => hderivL t (le_of_lt htl) hth (le_of_not_ge hy4))
        hfaceL with hF | hR | hE
      · rw [cfg54M0_eq] at hF; exact Or.inl (by linarith)
      · exact Or.inr (Or.inl hR)
      · exact Or.inr (Or.inr hE)

end Kepler.Nli.RestCompact.FhbM0
