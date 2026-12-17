/-
Kepler.Nli.Masters.RM2_RestHQB0 — Master RM2 (Pilot-1 `M2`/`M3` + `B = 0` Wing Extension).

Absorbs BOTH `Rest` HQ `B = 0` debts (completely eliminating `SH_DFERM_MSSMSS`!):
  1. Verbatim `bank_GLFVCVK4a8328676778` (`nliRestGLFVCVK4a8328676778_proved`)
  2. Verbatim `bank_QITNPEA5400790175b` (`nliRestQITNPEA5400790175b_proved`)
     - `y4 ∈ [2h⁻, 2h⁺]`: `gamma4/2 > 0.0017` via `B = 0` wing concavity + 2D `PJet 2`
     - `y4 ∈ [2h⁺, √8]`: `gamma4/2 > 0.0057 ∨ rad2X > 2` in 1 line from `RM5_GlfSupercrit.rm5_master`!
     - `gamma3f(y1, y2, y6, √2, lmfun) > 0.009 ∨ eta_y^2 > 1.34^2`: 3D `Flat56` (`RM2_5400b_G3f{L,H}`)!

Trust: Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorry`, 0 `native_decide`.
-/
module

public import Kepler.Nli.Certs.OxCompact.Masters.MasterM2
public import Kepler.Nli.Masters.BoxConcaveBounds
public import Kepler.Nli.Masters.RM5_GlfSupercrit
public import Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree
public import Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree
public import Kepler.Nli.Masters.Shards.RM2_M2D_Tree
public import Kepler.Nli.Masters.Shards.RM2_Bern
public import Kepler.Nli.Masters.Shards.RM2_5400b_G3fL
public import Kepler.Nli.Masters.Shards.RM2_5400b_G3fH
public import Kepler.Nli.Banks.Rest.NliBanks17
public import Kepler.Text.Packing.PA21.Tsk034Capstone


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace Kepler.Nli.Masters.RM2_RestHQB0


open OxI Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.FlatJet56
open Kepler.Nli.Engines.LpCompact (checkLpTreeFlat56 checkLpTreeFlat56_sound)
open Kepler.Nli.OxCompact.Masters
open Kepler.Nli.OxCompact.Masters.Shards.WingCfg
open Kepler.Nli.OxCompact.Masters.Shards.M2DCfg
open Kepler.Nli.Masters
open Kepler.Nli.Masters.Shards
open Kepler.Nli.Masters.Shards.RM2_Cfg
open Kepler.Nli.Masters.Shards.RM2_Bern

/-! ## 1. `B = 0` Wing Concavity on `H_LH` and `H_HH` (and `H_LL`, `H_HL` via Pilot 1!) -/

private theorem d2_H_LH_B0 : ∀ x, (tBox root_H_LH_B0).mem x → 0 < oxD2WingTarget cfg_H_LH_B0 x :=
  oxD2Wing_pos_of_flat56 cfg_H_LH_B0 root_H_LH_B0
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.batches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.tree
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.hbatches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.htree

private theorem d2_H_HH_B0 : ∀ x, (tBox root_H_HH_B0).mem x → 0 < oxD2WingTarget cfg_H_HH_B0 x :=
  oxD2Wing_pos_of_flat56 cfg_H_HH_B0 root_H_HH_B0
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.batches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.tree
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.hbatches
    Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.htree

private theorem evalPoly2D_poly_8328 (y1 y4 : ℝ) :
    evalPoly2D poly_8328 y1 y4 = -betaBumpForceY y1 0 0 y4 0 0 := by
  unfold evalPoly2D poly_8328 betaBumpForceY bump
  simp only [qrVal_eq_div, h0, hplus]
  norm_num; ring

private theorem evalPoly2D_poly_5400b (y1 y4 : ℝ) :
    evalPoly2D poly_5400b y1 y4 = (17 / 10000 : ℝ) := by
  unfold evalPoly2D poly_5400b
  simp only [qrVal_eq_div]
  norm_num

/-! ## 2. RM2 #1: Verbatim `nliRestGLFVCVK4a8328676778 : bank_GLFVCVK4a8328676778` -/

theorem nliRestGLFVCVK4a8328676778_proved : bank_GLFVCVK4a8328676778 := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  norm_num at hmn hp
  have hwing : ∀ {y : ℝ}, 2 ≤ y → y ≤ 2 * hminus → (qrToQ wLoQR : ℝ) ≤ y ∧ y ≤ (qrToQ wHiQR : ℝ) := by
    intro y hl hh; dsimp [wLoQR, wHiQR]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.2]
  left
  by_cases hy4 : y4 ≤ (2.52 : ℝ)
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · -- H_LL: 1-line Pilot 1 `master_H_LL` + `bern_8328_H_LL`!
      have h := master_H_LL bern_8328_H_LL
        (by dsimp [root2_H_LL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (by dsimp [root2_H_LL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (x := vec6 y1 y2 y3 y4 y5 y6)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hmn.1])
        (hwing h2l h2h) (hwing h3l h3h)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hmn.1])
        (hwing h5l h5h) (hwing h6l h6h)
      unfold oxGenFCfg oxGenF at h
      simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
      unfold betaBumpForceY; linarith
    · -- H_HL: 1-line Pilot 1 `master_H_HL` + `bern_8328_H_HL`!
      have h := master_H_HL bern_8328_H_HL
        (by dsimp [root2_H_HL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (by dsimp [root2_H_HL, vec2]; simp only [qrToQ_eq_div]; norm_num)
        (x := vec6 y1 y2 y3 y4 y5 y6)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hp])
        (hwing h2l h2h) (hwing h3l h3h)
        (by dsimp [vec6]; rw [qrToQ_eq_div, qrToQ_eq_div]; constructor <;> linarith [hmn.1])
        (hwing h5l h5h) (hwing h6l h6h)
      unfold oxGenFCfg oxGenF at h
      simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
      unfold betaBumpForceY; linarith
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · -- H_LH with `B = 0`!
      let cfg : OxDebtCfg := ⟨true, true, vec6 true true true false true true, dZero, dZero, dZero, dZero⟩
      have hrootB : checkDerivRootB cfg root_H_LH_B0 = true := by
        rw [checkDerivRootB_congr_lmMask (cfg1 := cfg) (cfg2 := cfg_H_LH_B0) rfl, ← checkDerivRootCoreB_eq]
        exact Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.hrootB
      have hd2 : ∀ x, (tBox root_H_LH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
        rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_LH_B0) rfl rfl rfl]
        exact d2_H_LH_B0 x hx
      have hmem : (tBox root_H_LH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) := by
        intro i; fin_cases i <;>
          (change (qrToQ (root_H_LH_B0.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (root_H_LH_B0.hi _) : ℝ);
           dsimp [root_H_LH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2, hp])
      have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
        have h1l' : (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hmn.1]
        have h1h' : y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h4l' : (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h4h' : y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hp]
        have hpost : ∀ (k : Fin 7) (c : Poly2DCfg), c.gHalf = true → c.lm0 = true → c.lm3 = false → c.cB = dZero →
            c.w2 = (cornerWingsQR k).1 → c.w3 = (cornerWingsQR k).2.1 → c.w5 = (cornerWingsQR k).2.2.1 → c.w6 = (cornerWingsQR k).2.2.2 →
            c.poly = poly_8328 →
            evalPoly2D c.poly y1 y4 < oxGenFCfg (cornerOxCfg c) (vec6 y1 (qrToQ c.w2 : ℝ) (qrToQ c.w3 : ℝ) y4 (qrToQ c.w5 : ℝ) (qrToQ c.w6 : ℝ)) →
            0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
          intro k c h1 h2 h3 h4 h5 h6 h7 h8 h9 hlt
          rw [h9, evalPoly2D_poly_8328, h5, h6, h7, h8] at hlt
          unfold cornerOxCfg oxGenFCfg oxGenF at hlt
          unfold oxGenFCfg oxGenF cfg cornerVec6
          have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
          simp only [h1, h4, Bool.false_eq_true, ↓reduceIte, vec6, dZero,
            Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero,
            one_mul, zero_mul, add_zero, hqr] at hlt ⊢
          unfold betaBumpForceY at hlt; linarith
        intro k; fin_cases k
        · exact hpost 0 cfg_8328_H_LH_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_LH_0 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_0 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_LH_0
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_0
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_0, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_LH_0_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_0 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 1 cfg_8328_H_LH_1 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_LH_1 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_1 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_LH_1
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_1
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_1, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_LH_1_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_1 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 2 cfg_8328_H_LH_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_LH_2 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_2 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_LH_2
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_2
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_2, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_LH_2_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_2 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 3 cfg_8328_H_LH_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_LH_3 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_3 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_LH_3
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_3
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_3, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_LH_3_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_3 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 4 cfg_8328_H_LH_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_LH_4 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_4 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_LH_4
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_4
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_4, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_LH_4_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_4 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 5 cfg_8328_H_LH_5 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_LH_5 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_5 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_LH_5
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_5
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_5, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_LH_5_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_5 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 6 cfg_8328_H_LH_6 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_LH_6 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_6 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_LH_6
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_LH_6
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_LH_6, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_LH_6_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_LH_6 y1 y4 h1l' h1h' h4l' h4h'
      have h := ox_wing_collapse_7corners_pt_d2 cfg root_H_LH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor
      unfold oxGenFCfg oxGenF cfg at h
      simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
      unfold betaBumpForceY; linarith
    · -- H_HH with `B = 0`!
      let cfg : OxDebtCfg := ⟨true, true, vec6 false true true false true true, dZero, dZero, dZero, dZero⟩
      have hrootB : checkDerivRootB cfg root_H_HH_B0 = true := by
        rw [checkDerivRootB_congr_lmMask (cfg1 := cfg) (cfg2 := cfg_H_HH_B0) rfl, ← checkDerivRootCoreB_eq]
        exact Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.hrootB
      have hd2 : ∀ x, (tBox root_H_HH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
        rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_HH_B0) rfl rfl rfl]
        exact d2_H_HH_B0 x hx
      have hmem : (tBox root_H_HH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) := by
        intro i; fin_cases i <;>
          (change (qrToQ (root_H_HH_B0.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (root_H_HH_B0.hi _) : ℝ);
           dsimp [root_H_HH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2, hp])
      have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
        have h1l' : (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h1h' : y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hp]
        have h4l' : (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h4h' : y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hp]
        have hpost : ∀ (k : Fin 7) (c : Poly2DCfg), c.gHalf = true → c.lm0 = false → c.lm3 = false → c.cB = dZero →
            c.w2 = (cornerWingsQR k).1 → c.w3 = (cornerWingsQR k).2.1 → c.w5 = (cornerWingsQR k).2.2.1 → c.w6 = (cornerWingsQR k).2.2.2 →
            c.poly = poly_8328 →
            evalPoly2D c.poly y1 y4 < oxGenFCfg (cornerOxCfg c) (vec6 y1 (qrToQ c.w2 : ℝ) (qrToQ c.w3 : ℝ) y4 (qrToQ c.w5 : ℝ) (qrToQ c.w6 : ℝ)) →
            0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
          intro k c h1 h2 h3 h4 h5 h6 h7 h8 h9 hlt
          rw [h9, evalPoly2D_poly_8328, h5, h6, h7, h8] at hlt
          unfold cornerOxCfg oxGenFCfg oxGenF at hlt
          unfold oxGenFCfg oxGenF cfg cornerVec6
          have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
          simp only [h1, h4, Bool.false_eq_true, ↓reduceIte, vec6, dZero,
            Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero,
            one_mul, zero_mul, add_zero, hqr] at hlt ⊢
          unfold betaBumpForceY at hlt; linarith
        intro k; fin_cases k
        · exact hpost 0 cfg_8328_H_HH_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_HH_0 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_0 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_HH_0
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_0
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_0, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_HH_0_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_0 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 1 cfg_8328_H_HH_1 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_HH_1 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_1 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_HH_1
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_1
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_1, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_HH_1_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_1 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 2 cfg_8328_H_HH_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_HH_2 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_2 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_HH_2
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_2
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_2, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_HH_2_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_2 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 3 cfg_8328_H_HH_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_HH_3 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_3 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_HH_3
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_3
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_3, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_HH_3_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_3 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 4 cfg_8328_H_HH_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_HH_4 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_4 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_HH_4
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_4
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_4, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_HH_4_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_4 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 5 cfg_8328_H_HH_5 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_HH_5 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_5 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_HH_5
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_5
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_5, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_HH_5_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_5 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost 6 cfg_8328_H_HH_6 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_8328_H_HH_6 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_6 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_8328_H_HH_6
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_8328_H_HH_6
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_8328_H_HH_6, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_8328_H_HH_6_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_8328_H_HH_6 y1 y4 h1l' h1h' h4l' h4h'
      have h := ox_wing_collapse_7corners_pt_d2 cfg root_H_HH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor
      unfold oxGenFCfg oxGenF cfg at h
      simp only [vec6, ↓reduceIte, one_mul, zero_mul, add_zero, dZero,
        Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero] at h
      unfold betaBumpForceY; linarith

/-! ## 3. RM2 #2: `5400b` `y4 ∈ [2h⁻, 2h⁺]` (`gamma4/2 > 0.0017`) + 3D `gamma3f > 0.009 ∨ eta_y^2 > 1.34^2` -/

private theorem rm2_5400b_crit_gamma4 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 * hminus ≤ y4) (h4h : y4 ≤ 2 * hplus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  norm_num at hmn hp
  let cC54 : QR := ⟨(-17 : Int), 9999⟩
  have hC54 : (qrToQ cC54 : ℝ) = -(17 / 10000 : ℝ) := by dsimp [cC54]; rw [qrToQ_eq_div]; norm_num
  have hfin : ∀ (lm1 lm4 : Bool),
      0 < oxGenFCfg ⟨true, false, vec6 lm1 true true lm4 true true, dZero, dZero, dZero, cC54⟩ (vec6 y1 y2 y3 y4 y5 y6) →
      (0.0017 : ℝ) < gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 := by
    intro lm1 lm4 h
    have hC54' : ((((cC54.n : ℚ) / ((cC54.d : ℚ) + 1) : ℚ) : ℝ)) = -(17 / 10000 : ℝ) := hC54
    unfold oxGenFCfg oxGenF at h
    simp only [vec6, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, dZero,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero, hC54'] at h
    linarith
  have hpost : ∀ (lm1 lm4 : Bool) (k : Fin 7) (c : Poly2DCfg),
      c.gHalf = true → c.lm0 = lm1 → c.lm3 = lm4 → c.cB = dZero →
      c.w2 = (cornerWingsQR k).1 → c.w3 = (cornerWingsQR k).2.1 → c.w5 = (cornerWingsQR k).2.2.1 → c.w6 = (cornerWingsQR k).2.2.2 →
      c.poly = poly_5400b →
      evalPoly2D c.poly y1 y4 < oxGenFCfg (cornerOxCfg c) (vec6 y1 (qrToQ c.w2 : ℝ) (qrToQ c.w3 : ℝ) y4 (qrToQ c.w5 : ℝ) (qrToQ c.w6 : ℝ)) →
      0 < oxGenFCfg ⟨true, false, vec6 lm1 true true lm4 true true, dZero, dZero, dZero, cC54⟩ (cornerVec6 k y1 y4) := by
    intro lm1 lm4 k c h1 h2 h3 h4 h5 h6 h7 h8 h9 hlt
    have hC54' : ((((cC54.n : ℚ) / ((cC54.d : ℚ) + 1) : ℚ) : ℝ)) = -(17 / 10000 : ℝ) := hC54
    have hqr : ∀ q : QR, (qrVal q : ℝ) = (qrToQ q : ℝ) := fun _ => rfl
    rw [h9, evalPoly2D_poly_5400b, h5, h6, h7, h8] at hlt
    unfold cornerOxCfg oxGenFCfg oxGenF at hlt
    unfold oxGenFCfg oxGenF cornerVec6
    simp only [h1, h4, Bool.false_eq_true, ↓reduceIte, vec6, dZero,
      Int.cast_zero, Nat.cast_zero, zero_add, zero_div, Rat.cast_zero,
      zero_mul, add_zero, hC54', hqr] at hlt ⊢
    linarith
  by_cases hy4 : y4 ≤ (2.52 : ℝ)
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · -- H_LL
      let cfg : OxDebtCfg := ⟨true, false, vec6 true true true true true true, dZero, dZero, dZero, cC54⟩
      have hrootB : checkDerivRootB cfg root_QH_L_merged_d2_lo = true := by
        rw [checkDerivRootB_congr_lmMask (cfg1 := cfg) (cfg2 := cfg_QH_L_merged_d2_lo) rfl, ← checkDerivRootCoreB_eq]
        exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_L_merged_d2_lo_Tree.hrootB
      have hd2 : ∀ x, (tBox root_QH_L_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg x := fun x hx =>
        oxD2WingTarget_pos_of_endpoints (cfgLo := cfgH_LL_d2_lo) (cfgHi := cfgH_LL_d2_hi) rfl rfl rfl rfl
          (by dsimp [cfgH_LL_d2_lo, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
          (by dsimp [cfgH_LL_d2_hi, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
          (d2_H_LL_lo x hx) (d2_H_LL_hi x hx)
      have hmem : (tBox root_QH_L_merged_d2_lo).mem (vec6 y1 y2 y3 y4 y5 y6) := by
        intro i; fin_cases i <;>
          (change (qrToQ (root_QH_L_merged_d2_lo.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (root_QH_L_merged_d2_lo.hi _) : ℝ);
           dsimp [root_QH_L_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2])
      have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
        have h1l' : (qrToQ (root2_H_LL.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_LL, vec2]; rw [qrToQ_eq_div]; linarith [hmn.1]
        have h1h' : y1 ≤ (qrToQ (root2_H_LL.hi 0) : ℝ) := by dsimp [root2_H_LL, vec2]; rw [qrToQ_eq_div]; linarith
        have h4l' : (qrToQ (root2_H_LL.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_LL, vec2]; rw [qrToQ_eq_div]; linarith [hmn.1]
        have h4h' : y4 ≤ (qrToQ (root2_H_LL.hi 1) : ℝ) := by dsimp [root2_H_LL, vec2]; rw [qrToQ_eq_div]; linarith
        intro k; fin_cases k
        · exact hpost true true 0 cfg_5400b_H_LL_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LL_0 root2_H_LL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_0 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LL_0
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_0
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_0, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_LL_0_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_0 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true true 1 cfg_5400b_H_LL_1 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LL_1 root2_H_LL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_1 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LL_1
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_1
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_1, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_LL_1_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_1 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true true 2 cfg_5400b_H_LL_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LL_2 root2_H_LL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_2 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LL_2
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_2
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_2, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_LL_2_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_2 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true true 3 cfg_5400b_H_LL_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LL_3 root2_H_LL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_3 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LL_3
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_3
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_3, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_LL_3_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_3 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true true 4 cfg_5400b_H_LL_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LL_4 root2_H_LL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_4 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LL_4
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_4
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_4, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_LL_4_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_4 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true true 5 cfg_5400b_H_LL_5 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LL_5 root2_H_LL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_5 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LL_5
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_5
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_5, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_LL_5_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_5 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true true 6 cfg_5400b_H_LL_6 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LL_6 root2_H_LL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_6 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LL_6
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LL_6
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LL_6, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_LL_6_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LL_6 y1 y4 h1l' h1h' h4l' h4h'
      exact hfin true true (ox_wing_collapse_7corners_pt_d2 cfg root_QH_L_merged_d2_lo hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)
    · -- H_HL
      let cfg : OxDebtCfg := ⟨true, false, vec6 false true true true true true, dZero, dZero, dZero, cC54⟩
      have hrootB : checkDerivRootB cfg root_QH_H_merged_d2_lo = true := by
        rw [checkDerivRootB_congr_lmMask (cfg1 := cfg) (cfg2 := cfg_QH_H_merged_d2_lo) rfl, ← checkDerivRootCoreB_eq]
        exact Kepler.Nli.OxCompact.Masters.Shards.Wing_QH_H_merged_d2_lo_Tree.hrootB
      have hd2 : ∀ x, (tBox root_QH_H_merged_d2_lo).mem x → 0 < oxD2WingTarget cfg x := fun x hx =>
        oxD2WingTarget_pos_of_endpoints (cfgLo := cfgH_HL_d2_lo) (cfgHi := cfgH_HL_d2_hi) rfl rfl rfl rfl
          (by dsimp [cfgH_HL_d2_lo, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
          (by dsimp [cfgH_HL_d2_hi, cfg, dZero]; simp only [qrVal_eq_div]; norm_num)
          (d2_H_HL_lo x hx) (d2_H_HL_hi x hx)
      have hmem : (tBox root_QH_H_merged_d2_lo).mem (vec6 y1 y2 y3 y4 y5 y6) := by
        intro i; fin_cases i <;>
          (change (qrToQ (root_QH_H_merged_d2_lo.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (root_QH_H_merged_d2_lo.hi _) : ℝ);
           dsimp [root_QH_H_merged_d2_lo, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2, hp])
      have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
        have h1l' : (qrToQ (root2_H_HL.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_HL, vec2]; rw [qrToQ_eq_div]; linarith
        have h1h' : y1 ≤ (qrToQ (root2_H_HL.hi 0) : ℝ) := by dsimp [root2_H_HL, vec2]; rw [qrToQ_eq_div]; linarith [hp]
        have h4l' : (qrToQ (root2_H_HL.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_HL, vec2]; rw [qrToQ_eq_div]; linarith [hmn.1]
        have h4h' : y4 ≤ (qrToQ (root2_H_HL.hi 1) : ℝ) := by dsimp [root2_H_HL, vec2]; rw [qrToQ_eq_div]; linarith
        intro k; fin_cases k
        · exact hpost false true 0 cfg_5400b_H_HL_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HL_0 root2_H_HL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_0 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HL_0
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_0
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_0, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_HL_0_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_0 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false true 1 cfg_5400b_H_HL_1 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HL_1 root2_H_HL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_1 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HL_1
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_1
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_1, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_HL_1_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_1 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false true 2 cfg_5400b_H_HL_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HL_2 root2_H_HL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_2 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HL_2
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_2
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_2, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_HL_2_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_2 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false true 3 cfg_5400b_H_HL_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HL_3 root2_H_HL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_3 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HL_3
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_3
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_3, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_HL_3_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_3 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false true 4 cfg_5400b_H_HL_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HL_4 root2_H_HL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_4 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HL_4
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_4
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_4, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_HL_4_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_4 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false true 5 cfg_5400b_H_HL_5 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HL_5 root2_H_HL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_5 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HL_5
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_5
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_5, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_HL_5_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_5 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false true 6 cfg_5400b_H_HL_6 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HL_6 root2_H_HL
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_6 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HL_6
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HL_6
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HL_6, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S00.ok_5400b_H_HL_6_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HL_6 y1 y4 h1l' h1h' h4l' h4h'
      exact hfin false true (ox_wing_collapse_7corners_pt_d2 cfg root_QH_H_merged_d2_lo hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)
  · by_cases hy1 : y1 ≤ (2.52 : ℝ)
    · -- H_LH
      let cfg : OxDebtCfg := ⟨true, false, vec6 true true true false true true, dZero, dZero, dZero, cC54⟩
      have hrootB : checkDerivRootB cfg root_H_LH_B0 = true := by
        rw [checkDerivRootB_congr_lmMask (cfg1 := cfg) (cfg2 := cfg_H_LH_B0) rfl, ← checkDerivRootCoreB_eq]
        exact Kepler.Nli.Masters.Shards.RM2_Wing_H_LH_B0_Tree.hrootB
      have hd2 : ∀ x, (tBox root_H_LH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
        rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_LH_B0) rfl rfl rfl]
        exact d2_H_LH_B0 x hx
      have hmem : (tBox root_H_LH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) := by
        intro i; fin_cases i <;>
          (change (qrToQ (root_H_LH_B0.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (root_H_LH_B0.hi _) : ℝ);
           dsimp [root_H_LH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2, hp])
      have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
        have h1l' : (qrToQ (root2_H_LH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hmn.1]
        have h1h' : y1 ≤ (qrToQ (root2_H_LH_neg.hi 0) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h4l' : (qrToQ (root2_H_LH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h4h' : y4 ≤ (qrToQ (root2_H_LH_neg.hi 1) : ℝ) := by dsimp [root2_H_LH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hp]
        intro k; fin_cases k
        · exact hpost true false 0 cfg_5400b_H_LH_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LH_0 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_0 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LH_0
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_0
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_0, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_LH_0_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_0 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true false 1 cfg_5400b_H_LH_1 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LH_1 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_1 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LH_1
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_1
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_1, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_LH_1_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_1 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true false 2 cfg_5400b_H_LH_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LH_2 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_2 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LH_2
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_2
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_2, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_LH_2_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_2 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true false 3 cfg_5400b_H_LH_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LH_3 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_3 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LH_3
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_3
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_3, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_LH_3_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_3 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true false 4 cfg_5400b_H_LH_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LH_4 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_4 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LH_4
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_4
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_4, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_LH_4_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_4 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true false 5 cfg_5400b_H_LH_5 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LH_5 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_5 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LH_5
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_5
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_5, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_LH_5_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_5 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost true false 6 cfg_5400b_H_LH_6 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_LH_6 root2_H_LH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_6 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_LH_6
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_LH_6
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_LH_6, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_LH_6_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_LH_6 y1 y4 h1l' h1h' h4l' h4h'
      exact hfin true false (ox_wing_collapse_7corners_pt_d2 cfg root_H_LH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)
    · -- H_HH
      let cfg : OxDebtCfg := ⟨true, false, vec6 false true true false true true, dZero, dZero, dZero, cC54⟩
      have hrootB : checkDerivRootB cfg root_H_HH_B0 = true := by
        rw [checkDerivRootB_congr_lmMask (cfg1 := cfg) (cfg2 := cfg_H_HH_B0) rfl, ← checkDerivRootCoreB_eq]
        exact Kepler.Nli.Masters.Shards.RM2_Wing_H_HH_B0_Tree.hrootB
      have hd2 : ∀ x, (tBox root_H_HH_B0).mem x → 0 < oxD2WingTarget cfg x := fun x hx => by
        rw [oxD2WingTarget_congr (cfg1 := cfg) (cfg2 := cfg_H_HH_B0) rfl rfl rfl]
        exact d2_H_HH_B0 x hx
      have hmem : (tBox root_H_HH_B0).mem (vec6 y1 y2 y3 y4 y5 y6) := by
        intro i; fin_cases i <;>
          (change (qrToQ (root_H_HH_B0.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (root_H_HH_B0.hi _) : ℝ);
           dsimp [root_H_HH_B0, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2, hp])
      have hcor : ∀ k : Fin 7, 0 < oxGenFCfg cfg (cornerVec6 k y1 y4) := by
        have h1l' : (qrToQ (root2_H_HH_neg.lo 0) : ℝ) ≤ y1 := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h1h' : y1 ≤ (qrToQ (root2_H_HH_neg.hi 0) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hp]
        have h4l' : (qrToQ (root2_H_HH_neg.lo 1) : ℝ) ≤ y4 := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith
        have h4h' : y4 ≤ (qrToQ (root2_H_HH_neg.hi 1) : ℝ) := by dsimp [root2_H_HH_neg, vec2]; rw [qrToQ_eq_div]; linarith [hp]
        intro k; fin_cases k
        · exact hpost false false 0 cfg_5400b_H_HH_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HH_0 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_0 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HH_0
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_0
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_0, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_HH_0_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_0 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false false 1 cfg_5400b_H_HH_1 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HH_1 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_1 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HH_1
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_1
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_1, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_HH_1_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_1 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false false 2 cfg_5400b_H_HH_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HH_2 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_2 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HH_2
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_2
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_2, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_HH_2_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_2 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false false 3 cfg_5400b_H_HH_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HH_3 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_3 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HH_3
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_3
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_3, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_HH_3_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_3 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false false 4 cfg_5400b_H_HH_4 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HH_4 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_4 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HH_4
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_4
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_4, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_HH_4_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_4 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false false 5 cfg_5400b_H_HH_5 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HH_5 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_5 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HH_5
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_5
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_5, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_HH_5_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_5 y1 y4 h1l' h1h' h4l' h4h'
        · exact hpost false false 6 cfg_5400b_H_HH_6 rfl rfl rfl rfl rfl rfl rfl rfl rfl <|
            oxCorner2D_gt_poly_flat56 cfg_5400b_H_HH_6 root2_H_HH_neg
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_6 Kepler.Nli.Masters.Shards.RM2_M2D_Tree.tree_5400b_H_HH_6
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.hroot_5400b_H_HH_6
              (by intro b hb; simp only [Kepler.Nli.Masters.Shards.RM2_M2D_Tree.batches_5400b_H_HH_6, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb; exact Kepler.Nli.Masters.Shards.RM2_M2D_S01.ok_5400b_H_HH_6_0)
              Kepler.Nli.Masters.Shards.RM2_M2D_Tree.htree_5400b_H_HH_6 y1 y4 h1l' h1h' h4l' h4h'
      exact hfin false false (ox_wing_collapse_7corners_pt_d2 cfg root_H_HH_B0 hrootB rfl ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hd2 hmem hcor)

private theorem g3f_sym26 (y1 y2 y6 : ℝ) :
    gamma3f y1 y6 y2 (Real.sqrt 2) lmfun = gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
  have hdih_sw : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a c b d f e := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (c*c) (b*b) (d*d) (f*f) (e*e) := by unfold deltaX4; ring
    rw [ha, hb]
  have hdih_rev : ∀ a b c d e f : ℝ, dihY a b c d e f = dihY a f e d c b := by
    intro a b c d e f; unfold dihY dihXf
    have ha : deltaX (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX (a*a) (f*f) (e*e) (d*d) (c*c) (b*b) := by unfold deltaX; ring
    have hb : deltaX4 (a*a) (b*b) (c*c) (d*d) (e*e) (f*f) = deltaX4 (a*a) (f*f) (e*e) (d*d) (c*c) (b*b) := by unfold deltaX4; ring
    rw [ha, hb]
  unfold gamma3f vol3r vol3f solY volY volXf
  have hD1 : deltaX (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y1*y1) (y6*y6) (y2*y2) =
      deltaX (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (Real.sqrt 2 * Real.sqrt 2) (y1*y1) (y2*y2) (y6*y6) := by
    unfold deltaX; ring
  rw [hD1,
      hdih_rev y1 y6 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y2,
      hdih_rev y6 (Real.sqrt 2) y1 (Real.sqrt 2) y2 (Real.sqrt 2),
      hdih_sw (Real.sqrt 2) y1 y6 y2 (Real.sqrt 2) (Real.sqrt 2),
      hdih_rev y6 y2 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y1,
      hdih_rev y2 (Real.sqrt 2) y6 (Real.sqrt 2) y1 (Real.sqrt 2),
      hdih_sw (Real.sqrt 2) y6 y2 y1 (Real.sqrt 2) (Real.sqrt 2),
      hdih_rev y2 y1 (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2) y6,
      hdih_rev y1 (Real.sqrt 2) y2 (Real.sqrt 2) y6 (Real.sqrt 2),
      hdih_sw (Real.sqrt 2) y2 y1 y6 (Real.sqrt 2) (Real.sqrt 2)]
  ring

private theorem eta_y_sym26 (y1 y2 y6 : ℝ) : eta_y y1 y6 y2 = eta_y y1 y2 y6 := by
  unfold eta_y etaY etaX
  have h1 : y1 * y1 * (y6 * y6) * (y2 * y2) = y1 * y1 * (y2 * y2) * (y6 * y6) := by ring
  have h2 : upsX (y1 * y1) (y6 * y6) (y2 * y2) = upsX (y1 * y1) (y2 * y2) (y6 * y6) := by unfold upsX; ring
  rw [h1, h2]

private theorem rm2_5400b_g3f_ord (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus)
    (hord : y2 ≤ y6) :
    (0.009 : ℝ) < gamma3f y1 y2 y6 (Real.sqrt 2) lmfun ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
  have hp : hplus = (1.3254 : ℝ) := rfl
  norm_num at hmn hp
  let x : Fin 6 → ℝ := vec6 y1 y2 2 2 2 y6
  have hdx_all : ∀ (b : CBox6),
      (∀ i : Fin 6, (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ)) →
      (∀ z, (tBox b).mem z →
        ((24635 / 10000 : ℝ) ≤ z 0 ∧ z 0 ≤ 6627 / 2500) ∧
        ((2 : ℝ) ≤ z 1 ∧ z 1 ≤ 246352 / 100000) ∧
        ((2 : ℝ) ≤ z 5 ∧ z 5 ≤ 246352 / 100000)) →
      (∀ z, (tBox b).mem z → 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 5) ∧
      (∀ z, (tBox b).mem z →
        deltaX4 2 2 2 (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) ≤ 0 ∧
        deltaX4 2 2 2 (z 1 * z 1) (z 5 * z 5) (z 0 * z 0) ≤ 0 ∧
        deltaX4 2 2 2 (z 5 * z 5) (z 0 * z 0) (z 1 * z 1) ≤ 0) ∧
      (∀ z, (tBox b).mem z →
        0 ≤ deltaX4 (z 0 * z 0) 2 (z 1 * z 1) 2 (z 5 * z 5) 2 ∧
        0 ≤ deltaX4 (z 1 * z 1) 2 (z 5 * z 5) 2 (z 0 * z 0) 2 ∧
        0 ≤ deltaX4 (z 5 * z 5) 2 (z 1 * z 1) 2 (z 0 * z 0) 2) := by
    intro b _ hb
    refine ⟨fun z hz => by obtain ⟨h0, h1, h5⟩ := hb z hz; exact ⟨by linarith, by linarith, by linarith⟩,
            fun z hz => by obtain ⟨h0, h1, h5⟩ := hb z hz; exact (g3f_dx4_signs z h0 h1 h5).1,
            fun z hz => by obtain ⟨h0, h1, h5⟩ := hb z hz; exact (g3f_dx4_signs z h0 h1 h5).2⟩
  have hups : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) :=
    upsX_pos_of_Icc_4_8 (by nlinarith [hmn.1]) (by nlinarith [hp]) (by nlinarith) (by nlinarith [hmn.2]) (by nlinarith) (by nlinarith [hmn.2])
  have heta_iff : 0 < eta126GtTarget x → eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
    intro h
    unfold eta126GtTarget at h; dsimp [x, vec6] at h
    unfold eta_y etaY etaX
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) (le_of_lt hups)), gt_iff_lt, lt_div_iff₀ hups]
    norm_num at h ⊢; linarith
  have hfinish : ∀ (lm1 : Bool),
      (if lm1 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1) →
      (0 < eta126GtTarget x ∨ 0 < gamma3fTotal lm1 (-(9 / 1000 : ℝ)) x) →
      (0.009 : ℝ) < gamma3f y1 y2 y6 (Real.sqrt 2) lmfun ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
    intro lm1 hlm1 hdisj
    rcases hdisj with he | hg
    · exact Or.inr (heta_iff he)
    · by_cases he2 : eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2
      · exact Or.inr he2
      · left
        have hle_eta : y1 * y1 * (y2 * y2) * (y6 * y6) ≤ (4489 / 2500 : ℝ) * upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
          by_contra hlt; push Not at hlt
          exact he2 (heta_iff (by unfold eta126GtTarget; dsimp [x, vec6]; linarith))
        have hd_pos : 0 < deltaX 2 2 2 (y1 * y1) (y2 * y2) (y6 * y6) := by
          have hid : deltaX 2 2 2 (y1 * y1) (y2 * y2) (y6 * y6) =
              2 * upsX (y1 * y1) (y2 * y2) (y6 * y6) - y1 * y1 * (y2 * y2) * (y6 * y6) := by
            unfold deltaX upsX; ring
          rw [hid]; linarith
        have htot := gamma3fTotal_eq_gamma3f lm1 (-(9 / 1000 : ℝ)) x
          (by dsimp [x, vec6]; linarith [hmn.1]) (by dsimp [x, vec6]; linarith) (by dsimp [x, vec6]; linarith)
          (by simpa [x, vec6] using hlm1) (by dsimp [x, vec6]; norm_num [h0]; linarith [hmn.2])
          (by dsimp [x, vec6]; norm_num [h0]; linarith [hmn.2]) (by simpa [x, vec6] using hd_pos)
        rw [htot] at hg; dsimp [x, vec6] at hg; linarith
  by_cases hy1 : y1 ≤ 63 / 25
  · have hcond := hdx_all rm2_5400b_g3f_L_box
      (fun i => by fin_cases i <;> (simp [rm2_5400b_g3f_L_box, vec6, qrToQ_eq_div]; try norm_num))
      (fun z hz =>
        ⟨by have h := hz 0; change (qrToQ (rm2_5400b_g3f_L_box.lo 0) : ℝ) ≤ z 0 ∧ z 0 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 0) : ℝ) at h; dsimp [rm2_5400b_g3f_L_box, vec6] at h; simp only [qrToQ_eq_div] at h; constructor <;> linarith,
         by have h := hz 1; change (qrToQ (rm2_5400b_g3f_L_box.lo 1) : ℝ) ≤ z 1 ∧ z 1 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 1) : ℝ) at h; dsimp [rm2_5400b_g3f_L_box, vec6] at h; simp only [qrToQ_eq_div] at h; constructor <;> linarith,
         by have h := hz 5; change (qrToQ (rm2_5400b_g3f_L_box.lo 5) : ℝ) ≤ z 5 ∧ z 5 ≤ (qrToQ (rm2_5400b_g3f_L_box.hi 5) : ℝ) at h; dsimp [rm2_5400b_g3f_L_box, vec6] at h; simp only [qrToQ_eq_div] at h; constructor <;> linarith⟩)
    have hsound := checkLpTreeFlat56_sound
      [mkEta126GtAdapter, mkGamma3fAdapter true (mkQR (-9) 1000)]
      [eta126GtTarget, gamma3fTotal true (qrToQ (mkQR (-9) 1000) : ℝ)]
      none rm2_5400b_g3f_L_box rfl
      (by
        intro idx mk F hmk hF
        match idx with
        | 0 => simp at hmk hF; subst hmk; subst hF; exact mkEta126GtAdapter_sound rm2_5400b_g3f_L_box
        | 1 => cases hmk; cases hF; exact mkGamma3fAdapter_sound true (mkQR (-9) 1000) rm2_5400b_g3f_L_box hcond.1 hcond.2.1 hcond.2.2
        | n + 2 => simp at hmk)
      rm2_5400b_g3f_L_tree [(1, 5)] rm2_5400b_g3f_L_box (fun _ h => h) rm2_5400b_g3f_L_ok
    have hxmem : (tBox rm2_5400b_g3f_L_box).mem x := by
      intro i; fin_cases i <;>
        (change (qrToQ (rm2_5400b_g3f_L_box.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (rm2_5400b_g3f_L_box.hi _) : ℝ);
         dsimp [x, rm2_5400b_g3f_L_box, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2])
    obtain ⟨F, hFmem, hFpos⟩ := hsound x hxmem (by simp [x, vec6, hord]) trivial
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
    apply hfinish true (by norm_num [h0]; linarith)
    rcases hFmem with rfl | rfl
    · exact Or.inl hFpos
    · right; rw [qrToQ_mkQR (-9) 1000 (by omega)] at hFpos; norm_num at hFpos ⊢; exact hFpos
  · have hcond := hdx_all rm2_5400b_g3f_H_box
      (fun i => by fin_cases i <;> (simp [rm2_5400b_g3f_H_box, vec6, qrToQ_eq_div]; try norm_num))
      (fun z hz =>
        ⟨by have h := hz 0; change (qrToQ (rm2_5400b_g3f_H_box.lo 0) : ℝ) ≤ z 0 ∧ z 0 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 0) : ℝ) at h; dsimp [rm2_5400b_g3f_H_box, vec6] at h; simp only [qrToQ_eq_div] at h; constructor <;> linarith,
         by have h := hz 1; change (qrToQ (rm2_5400b_g3f_H_box.lo 1) : ℝ) ≤ z 1 ∧ z 1 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 1) : ℝ) at h; dsimp [rm2_5400b_g3f_H_box, vec6] at h; simp only [qrToQ_eq_div] at h; constructor <;> linarith,
         by have h := hz 5; change (qrToQ (rm2_5400b_g3f_H_box.lo 5) : ℝ) ≤ z 5 ∧ z 5 ≤ (qrToQ (rm2_5400b_g3f_H_box.hi 5) : ℝ) at h; dsimp [rm2_5400b_g3f_H_box, vec6] at h; simp only [qrToQ_eq_div] at h; constructor <;> linarith⟩)
    have hsound := checkLpTreeFlat56_sound
      [mkEta126GtAdapter, mkGamma3fAdapter false (mkQR (-9) 1000)]
      [eta126GtTarget, gamma3fTotal false (qrToQ (mkQR (-9) 1000) : ℝ)]
      none rm2_5400b_g3f_H_box rfl
      (by
        intro idx mk F hmk hF
        match idx with
        | 0 => simp at hmk hF; subst hmk; subst hF; exact mkEta126GtAdapter_sound rm2_5400b_g3f_H_box
        | 1 => cases hmk; cases hF; exact mkGamma3fAdapter_sound false (mkQR (-9) 1000) rm2_5400b_g3f_H_box hcond.1 hcond.2.1 hcond.2.2
        | n + 2 => simp at hmk)
      rm2_5400b_g3f_H_tree [(1, 5)] rm2_5400b_g3f_H_box (fun _ h => h) rm2_5400b_g3f_H_ok
    have hxmem : (tBox rm2_5400b_g3f_H_box).mem x := by
      intro i; fin_cases i <;>
        (change (qrToQ (rm2_5400b_g3f_H_box.lo _) : ℝ) ≤ _ ∧ _ ≤ (qrToQ (rm2_5400b_g3f_H_box.hi _) : ℝ);
         dsimp [x, rm2_5400b_g3f_H_box, vec6]; simp only [qrToQ_eq_div]; constructor <;> linarith [hmn.1, hmn.2, hp])
    obtain ⟨F, hFmem, hFpos⟩ := hsound x hxmem (by simp [x, vec6, hord]) trivial
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hFmem
    apply hfinish false (by norm_num [h0]; linarith)
    rcases hFmem with rfl | rfl
    · exact Or.inl hFpos
    · right; rw [qrToQ_mkQR (-9) 1000 (by omega)] at hFpos; norm_num at hFpos ⊢; exact hFpos

private theorem rm2_5400b_g3f (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    (0.009 : ℝ) < gamma3f y1 y2 y6 (Real.sqrt 2) lmfun ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  by_cases hord : y2 ≤ y6
  · exact rm2_5400b_g3f_ord y1 y2 y6 h1l h1h h2l h2h h6l h6h hord
  · rcases rm2_5400b_g3f_ord y1 y6 y2 h1l h1h h6l h6h h2l h2h (le_of_not_ge hord) with h1 | h2
    · left; rw [← g3f_sym26]; exact h1
    · right; rw [← eta_y_sym26]; exact h2

/-- RM2 #2: Verbatim `Nli.lean` theorem `nliRestQITNPEA5400790175b : bank_QITNPEA5400790175b`! -/
theorem nliRestQITNPEA5400790175b_proved : bank_QITNPEA5400790175b := by
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  rcases rm2_5400b_g3f y1 y2 y6 h1l h1h h2l h2h h6l h6h with hg3 | heta
  · by_cases hy4 : y4 ≤ 2 * hplus
    · left
      have hg4 := rm2_5400b_crit_gamma4 y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l hy4 h5l h5h h6l h6h
      unfold betaBumpLb; linarith
    · have hmn := Kepler.NliBanks17.nb17_two_hminus_bounds
      have hmn_le : 2 * hminus ≤ 2 * h0 := by norm_num [h0] at hmn ⊢; linarith [hmn.2]
      rcases RM5_GlfSupercrit.rm5_master y1 y2 y3 y4 y5 y6 h1l h1h h2l (by linarith)
          h3l h3h (le_of_not_ge hy4) h4h h5l h5h h6l h6h with hg4 | hrad
      · left; unfold betaBumpLb; linarith
      · right; left; exact hrad
  · right; right; exact heta

end Kepler.Nli.Masters.RM2_RestHQB0
