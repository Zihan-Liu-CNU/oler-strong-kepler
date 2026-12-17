/-
Kepler.Nli.RestCompact.CloseW1A — Unconditional True-Standard-Three Closure
of W1 Group A (4 `Rest`/`Tsk` debts):

1. `nliRestQITNPEA6206775865 : bank_QITNPEA6206775865`
2. `nliRestQITNPEA5653753305 : bank_QITNPEA5653753305`
3. `nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym`
4. `nliTskIYOUOBFsym : bank_TSKAJXYIYOUOBFsym`

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/
module

public import Kepler.Nli.Certs.RestCompact.CombinatorsW0
public import Kepler.Nli.Certs.RestCompact.Shards.nliTskRIBCYXUsym
public import Kepler.Nli.Certs.RestCompact.Shards.nliTskIYOUOBFsym

@[expose] public section

namespace Kepler.Nli.RestCompact.CloseW1A

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0
open Kepler.Nli.RestCompact.CombinatorsW0

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

/-! ## 0. Concave-Corner `deltaXY > 0` for `Tsk` Boxes & General 5-Wing `V4` Cascade -/

private theorem deltaX_concave_1 (x2 x3 x4 x5 x6 a b x : ℝ)
    (hx4 : 0 ≤ x4) (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) :
    min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX x x2 x3 x4 x5 x6 := by
  have hid : (b - a) * deltaX x x2 x3 x4 x5 x6 -
      (b - x) * deltaX a x2 x3 x4 x5 x6 -
      (x - a) * deltaX b x2 x3 x4 x5 x6 =
      x4 * (b - a) * (x - a) * (b - x) := by unfold deltaX; ring
  have hnn : 0 ≤ x4 * (b - a) * (x - a) * (b - x) := by
    have h1 : 0 ≤ b - a := le_of_lt (sub_pos.mpr hab)
    have h2 : 0 ≤ x - a := sub_nonneg.mpr hax
    have h3 : 0 ≤ b - x := sub_nonneg.mpr hxb
    positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX a x2 x3 x4 x5 x6 := min_le_left _ _
  have h2 : min (deltaX a x2 x3 x4 x5 x6) (deltaX b x2 x3 x4 x5 x6) ≤ deltaX b x2 x3 x4 x5 x6 := min_le_right _ _
  nlinarith

private theorem deltaX_pos_box_4_8001_607 (x1 x2 x3 x4 x5 x6 : ℝ)
    (h1l : 4 ≤ x1) (h1h : x1 ≤ 8.001)
    (h2l : 4 ≤ x2) (h2h : x2 ≤ 6.07) (h3l : 4 ≤ x3) (h3h : x3 ≤ 6.07)
    (h4l : 4 ≤ x4) (h4h : x4 ≤ 6.07) (h5l : 4 ≤ x5) (h5h : x5 ≤ 6.07)
    (h6l : 4 ≤ x6) (h6h : x6 ≤ 6.07) : 0 < deltaX x1 x2 x3 x4 x5 x6 := by
  have hc1 : ∀ a2 a3 a4 a5 a6 : ℝ, 0 ≤ a4 →
      (deltaX 4 a2 a3 a4 a5 a6 > 0 ∧ deltaX 8.001 a2 a3 a4 a5 a6 > 0) →
      deltaX x1 a2 a3 a4 a5 a6 > 0 := fun a2 a3 a4 a5 a6 ha4 ⟨hA, hB⟩ =>
    lt_of_lt_of_le (lt_min hA hB) (deltaX_concave_1 a2 a3 a4 a5 a6 4 8.001 x1 ha4 h1l h1h (by norm_num))
  -- Permute each coordinate to position 1 via `deltaX` symmetry
  have hs2 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a2 a3 a1 a5 a6 a4 := by
    intros; unfold deltaX; ring
  have hs3 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a3 a1 a2 a6 a4 a5 := by
    intros; unfold deltaX; ring
  have hs4 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a4 a3 a5 a1 a6 a2 := by
    intros; unfold deltaX; ring
  have hs5 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a5 a1 a6 a2 a4 a3 := by
    intros; unfold deltaX; ring
  have hs6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ, deltaX a1 a2 a3 a4 a5 a6 = deltaX a6 a2 a4 a3 a5 a1 := by
    intros; unfold deltaX; ring
  have step : ∀ (a1 a2 a3 a4 a5 a6 : ℝ), (a1 = 4 ∨ a1 = 8.001) →
      (a2 = 4 ∨ a2 = 6.07) → (a3 = 4 ∨ a3 = 6.07) → (a4 = 4 ∨ a4 = 6.07) →
      (a5 = 4 ∨ a5 = 6.07) → (a6 = 4 ∨ a6 = 6.07) → deltaX a1 a2 a3 a4 a5 a6 > 0 := by
    intro a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> rcases h6 with rfl | rfl <;>
      (unfold deltaX; norm_num)
  have c6 : ∀ a1 a2 a3 a4 a5 : ℝ, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) →
      (a3 = 4 ∨ a3 = 6.07) → (a4 = 4 ∨ a4 = 6.07) → (a5 = 4 ∨ a5 = 6.07) →
      deltaX a1 a2 a3 a4 a5 x6 > 0 := fun a1 a2 a3 a4 a5 h1 h2 h3 h4 h5 => by
    rw [hs6]
    have ha3 : 0 ≤ a3 := by rcases h3 with rfl | rfl <;> norm_num
    have hA : deltaX 4 a2 a4 a3 a5 a1 > 0 := by rw [← hs6]; exact step a1 a2 a3 a4 a5 4 h1 h2 h3 h4 h5 (Or.inl rfl)
    have hB : deltaX 6.07 a2 a4 a3 a5 a1 > 0 := by rw [← hs6]; exact step a1 a2 a3 a4 a5 6.07 h1 h2 h3 h4 h5 (Or.inr rfl)
    exact lt_of_lt_of_le (lt_min hA hB) (deltaX_concave_1 _ _ _ _ _ 4 6.07 x6 ha3 h6l h6h (by norm_num))
  have c5 : ∀ a1 a2 a3 a4 : ℝ, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) →
      (a3 = 4 ∨ a3 = 6.07) → (a4 = 4 ∨ a4 = 6.07) → deltaX a1 a2 a3 a4 x5 x6 > 0 := fun a1 a2 a3 a4 h1 h2 h3 h4 => by
    rw [hs5]
    have ha2 : 0 ≤ a2 := by rcases h2 with rfl | rfl <;> norm_num
    have hA : deltaX 4 a1 x6 a2 a4 a3 > 0 := by rw [← hs5]; exact c6 a1 a2 a3 a4 4 h1 h2 h3 h4 (Or.inl rfl)
    have hB : deltaX 6.07 a1 x6 a2 a4 a3 > 0 := by rw [← hs5]; exact c6 a1 a2 a3 a4 6.07 h1 h2 h3 h4 (Or.inr rfl)
    exact lt_of_lt_of_le (lt_min hA hB) (deltaX_concave_1 _ _ _ _ _ 4 6.07 x5 ha2 h5l h5h (by norm_num))
  have c4 : ∀ a1 a2 a3 : ℝ, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) →
      (a3 = 4 ∨ a3 = 6.07) → deltaX a1 a2 a3 x4 x5 x6 > 0 := fun a1 a2 a3 h1 h2 h3 => by
    rw [hs4]
    have ha1 : 0 ≤ a1 := by rcases h1 with rfl | rfl <;> norm_num
    have hA : deltaX 4 a3 x5 a1 x6 a2 > 0 := by rw [← hs4]; exact c5 a1 a2 a3 4 h1 h2 h3 (Or.inl rfl)
    have hB : deltaX 6.07 a3 x5 a1 x6 a2 > 0 := by rw [← hs4]; exact c5 a1 a2 a3 6.07 h1 h2 h3 (Or.inr rfl)
    exact lt_of_lt_of_le (lt_min hA hB) (deltaX_concave_1 _ _ _ _ _ 4 6.07 x4 ha1 h4l h4h (by norm_num))
  have c3 : ∀ a1 a2 : ℝ, (a1 = 4 ∨ a1 = 8.001) → (a2 = 4 ∨ a2 = 6.07) →
      deltaX a1 a2 x3 x4 x5 x6 > 0 := fun a1 a2 h1 h2 => by
    rw [hs3]
    have hA : deltaX 4 a1 a2 x6 x4 x5 > 0 := by rw [← hs3]; exact c4 a1 a2 4 h1 h2 (Or.inl rfl)
    have hB : deltaX 6.07 a1 a2 x6 x4 x5 > 0 := by rw [← hs3]; exact c4 a1 a2 6.07 h1 h2 (Or.inr rfl)
    exact lt_of_lt_of_le (lt_min hA hB) (deltaX_concave_1 _ _ _ _ _ 4 6.07 x3 (by linarith) h3l h3h (by norm_num))
  have c2 : ∀ a1 : ℝ, (a1 = 4 ∨ a1 = 8.001) → deltaX a1 x2 x3 x4 x5 x6 > 0 := fun a1 h1 => by
    rw [hs2]
    have hA : deltaX 4 x3 a1 x5 x6 x4 > 0 := by rw [← hs2]; exact c3 a1 4 h1 (Or.inl rfl)
    have hB : deltaX 6.07 x3 a1 x5 x6 x4 > 0 := by rw [← hs2]; exact c3 a1 6.07 h1 (Or.inr rfl)
    exact lt_of_lt_of_le (lt_min hA hB) (deltaX_concave_1 _ _ _ _ _ 4 6.07 x2 (by linarith) h2l h2h (by norm_num))
  exact hc1 x2 x3 x4 x5 x6 (by linarith) ⟨c2 4 (Or.inl rfl), c2 8.001 (Or.inr rfl)⟩

theorem dX_box_pos_tsk {x : Fin 6 → ℝ}
    (h0l : (2 : ℝ) ≤ x 0) (h0h : x 0 ≤ 22627417 / 8000000)
    (hw : ∀ i : Fin 6, i ≠ 0 → (2 : ℝ) ≤ x i ∧ x i ≤ 15397 / 6250) :
    0 < deltaXY x := by
  unfold deltaXY
  have h0sq : 4 ≤ x 0 * x 0 ∧ x 0 * x 0 ≤ 8.001 := ⟨by nlinarith, by nlinarith⟩
  have hwsq : ∀ i : Fin 6, i ≠ 0 → 4 ≤ x i * x i ∧ x i * x i ≤ 6.07 := fun i hi => by
    have h := hw i hi; exact ⟨by nlinarith, by nlinarith⟩
  exact deltaX_pos_box_4_8001_607 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
    h0sq.1 h0sq.2 (hwsq 1 (by decide)).1 (hwsq 1 (by decide)).2 (hwsq 2 (by decide)).1 (hwsq 2 (by decide)).2
    (hwsq 3 (by decide)).1 (hwsq 3 (by decide)).2 (hwsq 4 (by decide)).1 (hwsq 4 (by decide)).2
    (hwsq 5 (by decide)).1 (hwsq 5 (by decide)).2

theorem tBox_del_of_tsk {b : CBox6}
    (h0l : (2 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ)) (h0h : (qrToQ (b.hi 0) : ℝ) ≤ 22627417 / 8000000)
    (hlo : ∀ i : Fin 6, i ≠ 0 → (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) :
    ∀ x : Fin 6 → ℝ, (tBox b).mem x → 0 < deltaXY x := fun x hx =>
  dX_box_pos_tsk (le_trans h0l (hx 0).1) (le_trans (hx 0).2 h0h)
    (fun i hi => ⟨le_trans (hlo i hi) (hx i).1, le_trans (hx i).2 (hhi i hi)⟩)

/-- General 5-wing `{1,2,3,4,5}` `V4` downward-Fermat cascade with arbitrary lower bound `lo4 ≥ 2`
on `y4` and arbitrary upper bound `hiw ≤ 2*hminus` on all 5 wings (handles `6206775865`,
`5653753305`, `RIBCYXUsym` with `hiw = y1`, and `IYOUOBFsym` with `lo4 = 2.30`)! -/
theorem v4_fermat_cascade_5_gen (cfg : RestFormulaCfg) (y1 lo4 hiw : ℝ)
    (hlo4 : 2 ≤ lo4) (hhiw2 : 2 ≤ hiw) (hlo4_hiw : lo4 ≤ hiw) (hhiw_hm : hiw ≤ 2 * hminus)
    (h1l : 2 ≤ y1) (h1h : y1 ≤ 22627417 / 8000000)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    -- 7 faces on y4 = lo4
    (hfbase : 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 2))
    (hf6 : ∀ y6, 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6) ∨ 0 < restDerivTarget 5 cfg (vec6 y1 2 2 lo4 2 y6))
    (hf56 : ∀ y5 y6, 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 y6) ∨ (∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 lo4 y5 y6)))
    (hf36 : ∀ y3 y6, 2 < y3 → y3 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 y6) ∨ (∃ k ∈ ({2, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 lo4 2 y6)))
    (hf35 : ∀ y3 y5, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 2) ∨ (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 2)))
    (hf356 : ∀ y3 y5 y6, 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 lo4 y5 y6)))
    (hf2356 : ∀ y2 y3 y5 y6, 2 < y2 → y2 ≤ hiw → 2 < y3 → y3 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6) ∨ (∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 lo4 y5 y6)))
    -- 7 faces on y4 ∈ (lo4, hiw]
    (hf4 : ∀ y4, lo4 < y4 → y4 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2))
    (hf46 : ∀ y4 y6, lo4 < y4 → y4 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨ (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6)))
    (hf456 : ∀ y4 y5 y6, lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) ∨ (∃ k ∈ ({3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)))
    (hf346 : ∀ y3 y4 y6, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) ∨ (∃ k ∈ ({2, 3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)))
    (hf345 : ∀ y3 y4 y5, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) ∨ (∃ k ∈ ({2, 3, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)))
    (hf3456 : ∀ y3 y4 y5 y6, 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw → 2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) ∨ (∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)))
    (hf23456 : ∀ y2 y3 y4 y5 y6, 2 < y2 → y2 ≤ hiw → 2 < y3 → y3 ≤ hiw → lo4 < y4 → y4 ≤ hiw →
      2 < y5 → y5 ≤ hiw → 2 < y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨ (∃ k ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6))) :
    ∀ y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ hiw → 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw →
      2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) := by
  let loA : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then lo4 else 2
  have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x : Fin 6 → ℝ, 0 < restGamma4F cfg (permAct p x) → 0 < restGamma4F cfg x := fun p hp x h => by
    rwa [restGamma4F_perm_V4 cfg p hp x] at h
  have hvec : ∀ z : Fin 6 → ℝ, z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := fun z => by
    funext i; fin_cases i <;> rfl
  have hrun : ∀ (S : Finset (Fin 6)),
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) →
      (∀ k ∈ S, ∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ x i ∧ x i ≤ (if i ∈ S then hiw else loA i)) →
        x k = loA k → 0 < restGamma4F cfg x) →
      (∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ x i ∧ x i ≤ (if i ∈ S then hiw else loA i)) →
        (∀ k ∈ S, loA k < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x)) →
      ∀ x : Fin 6 → ℝ, x 0 = y1 →
        (∀ i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), loA i ≤ x i ∧ x i ≤ (if i ∈ S then hiw else loA i)) →
        0 < restGamma4F cfg x := by
    intro S hS_sub hfaces hbulk x hx0 hbox
    let hi : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then hiw else loA i
    have hdel_z : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, loA i ≤ z i ∧ z i ≤ hi i) → 0 < deltaXY z := fun z hz => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
      exact dX_box_pos_tsk (by linarith) (by linarith) (fun i hi0 => by
        have hzi := hz i
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hi0
        all_goals
          simp only [loA, hi, Fin.reduceEq, ↓reduceIte] at hzi
          constructor
          · linarith
          · split_ifs at hzi <;> linarith [two_hminus_hi_rat])
    have hpos_z : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, loA i ≤ z i ∧ z i ≤ hi i) → ∀ i : Fin 6, 0 < z i := fun z hz i => by
      have hzi := (hz i).1
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [loA, Fin.reduceEq, ↓reduceIte] at hzi <;> linarith
    have hlm_z : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, loA i ≤ z i ∧ z i ≤ hi i) →
        ∀ i : Fin 6, if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun z hz i => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · rwa [hz0]
      · simp only [hlm_w.1, ↓reduceIte]; have hzi := (hz 1).2; simp only [loA, hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.1, ↓reduceIte]; have hzi := (hz 2).2; simp only [loA, hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.2.1, ↓reduceIte]; have hzi := (hz 3).2; simp only [loA, hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.2.2.1, ↓reduceIte]; have hzi := (hz 4).2; simp only [loA, hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
      · simp only [hlm_w.2.2.2.2, ↓reduceIte]; have hzi := (hz 5).2; simp only [loA, hi, Fin.reduceEq, ↓reduceIte] at hzi; split_ifs at hzi <;> linarith [two_hminus_lt_two_h0]
    have hres := pos_of_downward_fermat_left (S := S) (a := loA) (b := hi) (G := fun _ => False)
      (restGamma4F_continuousOn cfg
        (fun z hz i => hpos_z z (fun j => hz j (Set.mem_univ j)) i)
        (fun z hz => hdel_z z (fun j => hz j (Set.mem_univ j))))
      (fun _ _ _ _ _ h => False.elim h)
      (fun k hkS z hz hzk => by
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
        exact Or.inl (hfaces k hkS z hz0 (fun i hi' => by
          have hi0 : i ≠ 0 := by fin_cases i <;> simp at hi' ⊢
          simpa [hi, hi0] using hz i) hzk))
      (fun z hz hgt => by
        have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [loA] using (hz 0).1)
        rcases hbulk z hz0 (fun i hi' => by
          have hi0 : i ≠ 0 := by fin_cases i <;> simp at hi' ⊢
          simpa [hi, hi0] using hz i) hgt with hF | ⟨k, hkS, hD⟩
        · exact Or.inl hF
        · right; right
          have hlmk : cfg.lmMask k = true := by
            rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl
            · exact hlm_w.1
            · exact hlm_w.2.1
            · exact hlm_w.2.2.1
            · exact hlm_w.2.2.2.1
            · exact hlm_w.2.2.2.2
          refine ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z), ?_, ?_⟩
          · exact restGamma4F_hasDerivWithinAt_axis k cfg z (hpos_z z hz) (hdel_z z hz)
              (hlm_z z hz) (fun h => by rw [hlmk] at h; cases h)
          · exact div_pos hD (Real.sqrt_pos.mpr (hdel_z z hz)))
      x (fun i => by
        by_cases hi0 : i = 0
        · subst hi0; simp [loA, hi, hx0]
        · have hi_mem : i ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)) := by
            rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hi0
            all_goals decide
          simpa [hi, hi0] using hbox i hi_mem)
    exact hres.resolve_right False.elim
  -- y4 = lo4 layer (4-wing cascade)
  have c5 : ∀ y6, 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 2 y6) := by
    intro y6 h6l h6h
    refine hrun {5} (by intro k hk; simp at hk; simp [hk])
      (fun k hk z hz0 hbz hzk => by
        simp at hk; subst hk
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        simp [loA] at hzk
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h3.2 h3.1, le_antisymm h4.2 h4.1, hzk]; exact hfbase)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hgt5 := hgt 5 (by simp); simp [loA] at hgt5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h3.2 h3.1, le_antisymm h4.2 h4.1]
        rcases hf6 (z 5) hgt5 h5.2 with hF | hD
        · exact Or.inl hF
        · exact Or.inr ⟨5, by simp, hD⟩)
      (vec6 y1 2 2 lo4 2 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h6l, h6h])
  have c4 : ∀ y5, 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 2) := fun y5 h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c5 y5 h5l h5h)
  have c2 : ∀ y3, 2 ≤ y3 → y3 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 2) := fun y3 h3l h3h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c5 y3 h3l h3h)
  have c1 : ∀ y2, 2 ≤ y2 → y2 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 y2 2 lo4 2 2) := fun y2 h2l h2h =>
    hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact c5 y2 h2l h2h)
  have c45 : ∀ y5 y6, 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 lo4 y5 y6) := by
    intro y5 y6 h5l h5h h6l h6h
    refine hrun {4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h3.2 h3.1]
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c5 (z 5) h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c4 (z 4) h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg4 := hgt 4 (by simp); simp [loA] at hg4; have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h3.2 h3.1]
        exact hf56 (z 4) (z 5) hg4 h4.2 hg5 h5.2)
      (vec6 y1 2 2 lo4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h5l, h5h, h6l, h6h])
  have c25 : ∀ y3 y6, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 2 y6) := by
    intro y3 y6 h3l h3h h6l h6h
    refine hrun {2, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h3.2 h3.1, le_antisymm h4.2 h4.1]
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c5 (z 5) h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c2 (z 2) h2.1 h2.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg2 := hgt 2 (by simp); simp [loA] at hg2; have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h3.2 h3.1, le_antisymm h4.2 h4.1]
        exact hf36 (z 2) (z 5) hg2 h2.2 hg5 h5.2)
      (vec6 y1 2 y3 lo4 2 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h3l, h3h, h6l, h6h])
  have c24 : ∀ y3 y5, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 2) := by
    intro y3 y5 h3l h3h h5l h5h
    refine hrun {2, 4} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h3.2 h3.1, le_antisymm h5.2 h5.1]
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c4 (z 4) h4.1 h4.2
        · simp [loA] at hzk; rw [hzk]; exact c2 (z 2) h2.1 h2.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg2 := hgt 2 (by simp); simp [loA] at hg2; have hg4 := hgt 4 (by simp); simp [loA] at hg4
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h3.2 h3.1, le_antisymm h5.2 h5.1]
        exact hf35 (z 2) (z 4) hg2 h2.2 hg4 h4.2)
      (vec6 y1 2 y3 lo4 y5 2) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h3l, h3h, h5l, h5h])
  have c245 : ∀ y3 y5 y6, 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 lo4 y5 y6) := by
    intro y3 y5 y6 h3l h3h h5l h5h h6l h6h
    refine hrun {2, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h3.2 h3.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c45 (z 4) (z 5) h4.1 h4.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c25 (z 2) (z 5) h2.1 h2.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c24 (z 2) (z 4) h2.1 h2.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg2 := hgt 2 (by simp); simp [loA] at hg2; have hg4 := hgt 4 (by simp); simp [loA] at hg4
        have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h3.2 h3.1]
        exact hf356 (z 2) (z 4) (z 5) hg2 h2.2 hg4 h4.2 hg5 h5.2)
      (vec6 y1 2 y3 lo4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h3l, h3h, h5l, h5h, h6l, h6h])
  have hy4eq : ∀ y2 y3 y5 y6, 2 ≤ y2 → y2 ≤ hiw → 2 ≤ y3 → y3 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 y2 y3 lo4 y5 y6) := by
    intro y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h
    refine hrun {1, 2, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h3.2 h3.1]
        simp at hk; rcases hk with rfl | rfl | rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c245 (z 2) (z 4) (z 5) h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c245 (z 1) (z 5) (z 4) h1.1 h1.2 h5.1 h5.2 h4.1 h4.2)
        · simp [loA] at hzk; rw [hzk]; exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c245 (z 5) (z 1) (z 2) h5.1 h5.2 h1.1 h1.2 h2.1 h2.2)
        · simp [loA] at hzk; rw [hzk]; exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact c245 (z 4) (z 2) (z 1) h4.1 h4.2 h2.1 h2.2 h1.1 h1.2))
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg1 := hgt 1 (by simp); simp [loA] at hg1; have hg2 := hgt 2 (by simp); simp [loA] at hg2
        have hg4 := hgt 4 (by simp); simp [loA] at hg4; have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h3.2 h3.1]
        exact hf2356 (z 1) (z 2) (z 4) (z 5) hg1 h1.2 hg2 h2.2 hg4 h4.2 hg5 h5.2)
      (vec6 y1 y2 y3 lo4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h2l, h2h, h3l, h3h, h5l, h5h, h6l, h6h])
  -- y4-free layer (7 canonical faces)
  have c3 : ∀ y4, lo4 ≤ y4 → y4 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) := by
    intro y4 h4l h4h
    refine hrun {3} (by intro k hk; simp at hk; simp [hk])
      (fun k hk z hz0 hbz hzk => by
        simp at hk; subst hk
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h4 := hbz 4 (by decide); simp [loA] at h4; have h5 := hbz 5 (by decide); simp [loA] at h5
        simp [loA] at hzk
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, hzk, le_antisymm h4.2 h4.1, le_antisymm h5.2 h5.1]; exact hfbase)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg3 := hgt 3 (by simp); simp [loA] at hg3
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1, le_antisymm h5.2 h5.1]
        rcases hf4 (z 3) hg3 h3.2 with hF | hD
        · exact Or.inl hF
        · exact Or.inr ⟨3, by simp, hD⟩)
      (vec6 y1 2 2 y4 2 2) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h4l, h4h])
  have c35 : ∀ y4 y6, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) := by
    intro y4 y6 h4l h4h h6l h6h
    refine hrun {3, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
        simp at hk; rcases hk with rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c5 (z 5) h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c3 (z 3) h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg3 := hgt 3 (by simp); simp [loA] at hg3; have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
        exact hf46 (z 3) (z 5) hg3 h3.2 hg5 h5.2)
      (vec6 y1 2 2 y4 2 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h4l, h4h, h6l, h6h])
  have c34 : ∀ y4 y5, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 2) := fun y4 y5 h4l h4h h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c35 y4 y5 h4l h4h h5l h5h)
  have c23 : ∀ y3 y4, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 2) := fun y3 y4 h3l h3h h4l h4h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c35 y4 y3 h4l h4h h3l h3h)
  have c345 : ∀ y4 y5 y6, lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) := by
    intro y4 y5 y6 h4l h4h h5l h5h h6l h6h
    refine hrun {3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c45 (z 4) (z 5) h4.1 h4.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg3 := hgt 3 (by simp); simp [loA] at hg3; have hg4 := hgt 4 (by simp); simp [loA] at hg4
        have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        exact hf456 (z 3) (z 4) (z 5) hg3 h3.2 hg4 h4.2 hg5 h5.2)
      (vec6 y1 2 2 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h4l, h4h, h5l, h5h, h6l, h6h])
  have c235 : ∀ y3 y4 y6, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) := by
    intro y3 y4 y6 h3l h3h h4l h4h h6l h6h
    refine hrun {2, 3, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c25 (z 2) (z 5) h2.1 h2.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg2 := hgt 2 (by simp); simp [loA] at hg2; have hg3 := hgt 3 (by simp); simp [loA] at hg3
        have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        exact hf346 (z 2) (z 3) (z 5) hg2 h2.2 hg3 h3.2 hg5 h5.2)
      (vec6 y1 2 y3 y4 2 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h3l, h3h, h4l, h4h, h6l, h6h])
  have c234 : ∀ y3 y4 y5, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) := by
    intro y3 y4 y5 h3l h3h h4l h4h h5l h5h
    refine hrun {2, 3, 4} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        simp at hk; rcases hk with rfl | rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2
        · simp [loA] at hzk; rw [hzk]; exact c24 (z 2) (z 4) h2.1 h2.2 h4.1 h4.2
        · simp [loA] at hzk; rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg2 := hgt 2 (by simp); simp [loA] at hg2; have hg3 := hgt 3 (by simp); simp [loA] at hg3
        have hg4 := hgt 4 (by simp); simp [loA] at hg4
        rw [hvec z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        exact hf345 (z 2) (z 3) (z 4) hg2 h2.2 hg3 h3.2 hg4 h4.2)
      (vec6 y1 2 y3 y4 y5 2) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h3l, h3h, h4l, h4h, h5l, h5h])
  have c2345 : ∀ y3 y4 y5 y6, 2 ≤ y3 → y3 ≤ hiw → lo4 ≤ y4 → y4 ≤ hiw → 2 ≤ y5 → y5 ≤ hiw → 2 ≤ y6 → y6 ≤ hiw →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) := by
    intro y3 y4 y5 y6 h3l h3h h4l h4h h5l h5h h6l h6h
    refine hrun {2, 3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
      (fun k hk z hz0 hbz hzk => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1]
        simp at hk; rcases hk with rfl | rfl | rfl | rfl
        · simp [loA] at hzk; rw [hzk]; exact c345 (z 3) (z 4) (z 5) h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c245 (z 2) (z 4) (z 5) h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c235 (z 2) (z 3) (z 5) h2.1 h2.2 h3.1 h3.2 h5.1 h5.2
        · simp [loA] at hzk; rw [hzk]; exact c234 (z 2) (z 3) (z 4) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
        have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
        have h5 := hbz 5 (by decide); simp [loA] at h5
        have hg2 := hgt 2 (by simp); simp [loA] at hg2; have hg3 := hgt 3 (by simp); simp [loA] at hg3
        have hg4 := hgt 4 (by simp); simp [loA] at hg4; have hg5 := hgt 5 (by simp); simp [loA] at hg5
        rw [hvec z, hz0, le_antisymm h1.2 h1.1]
        exact hf3456 (z 2) (z 3) (z 4) (z 5) hg2 h2.2 hg3 h3.2 hg4 h4.2 hg5 h5.2)
      (vec6 y1 2 y3 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h])
  intro y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  refine hrun {1, 2, 3, 4, 5} (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun k hk z hz0 hbz hzk => by
      have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
      have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
      have h5 := hbz 5 (by decide); simp [loA] at h5
      rw [hvec z, hz0]
      simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl
      · simp [loA] at hzk; rw [hzk]; exact c2345 (z 2) (z 3) (z 4) (z 5) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
      · simp [loA] at hzk; rw [hzk]; exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact c2345 (z 1) (z 3) (z 5) (z 4) h1.1 h1.2 h3.1 h3.2 h5.1 h5.2 h4.1 h4.2)
      · simp [loA] at hzk; rw [hzk]; exact hy4eq (z 1) (z 2) (z 4) (z 5) h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
      · simp [loA] at hzk; rw [hzk]; exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact c2345 (z 5) (z 3) (z 1) (z 2) h5.1 h5.2 h3.1 h3.2 h1.1 h1.2 h2.1 h2.2)
      · simp [loA] at hzk; rw [hzk]; exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact c2345 (z 4) (z 3) (z 2) (z 1) h4.1 h4.2 h3.1 h3.2 h2.1 h2.2 h1.1 h1.2))
    (fun z hz0 hbz hgt => by
      have h1 := hbz 1 (by decide); simp [loA] at h1; have h2 := hbz 2 (by decide); simp [loA] at h2
      have h3 := hbz 3 (by decide); simp [loA] at h3; have h4 := hbz 4 (by decide); simp [loA] at h4
      have h5 := hbz 5 (by decide); simp [loA] at h5
      have hg1 := hgt 1 (by simp); simp [loA] at hg1; have hg2 := hgt 2 (by simp); simp [loA] at hg2
      have hg3 := hgt 3 (by simp); simp [loA] at hg3; have hg4 := hgt 4 (by simp); simp [loA] at hg4
      have hg5 := hgt 5 (by simp); simp [loA] at hg5
      rw [hvec z, hz0]
      exact hf23456 (z 1) (z 2) (z 3) (z 4) (z 5) hg1 h1.2 hg2 h2.2 hg3 h3.2 hg4 h4.2 hg5 h5.2)
    (vec6 y1 y2 y3 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp at hi <;> simp [loA, vec6, h2l, h2h, h3l, h3h, h4l, h4h, h5l, h5h, h6l, h6h])

/-- Compact `V4` face evaluator helper for any Tsk/Rest box (`cgs = []`, `ords = []`, `noMC`). -/
private theorem eval_v4_noMC_tsk (cfg : RestFormulaCfg) (S : Finset (Fin 6))
    (specs : List RestDagSpec) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAny (specs.map RestDagSpec.mkFn) [] [] .v4 box tree)
    (hnoMC : restTreeNoMonoConcave tree = true)
    (hS : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (box.hi i) : ℝ) ≤ 2)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
    (h0l : (2 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ)) (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 22627417 / 8000000)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, i ≠ 0 → (qrToQ (box.hi i) : ℝ) ≤ 15397 / 6250)
    (hlm_box : ∀ s ∈ specs, match s with
      | .gamma4 cfg' => ∀ x : Fin 6 → ℝ, (tBox box).mem x → ∀ i : Fin 6,
          if cfg'.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i
      | _ => True)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) (hgt : ∀ k ∈ S, 2 < x k) :
    0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) := by
  have r := fermat_v4_norad2_face_eval_noMC cfg S [] specs box tree hok hnoMC hS hpin hlm_v4 hs
    (by intro _ _ _ ⟨_, h, _⟩; cases h) hlo (tBox_del_of_tsk h0l h0h (fun i _ => hlo i) hhi) hlm_box x hx hgt
  rcases r with ⟨_, hF⟩ | hD | ⟨_, ho, _⟩
  · exact Or.inl hF
  · exact Or.inr hD
  · cases ho

/-- Compact `V4` pure `gamma4` evaluator on a Tsk/Rest box (`cgs = []`, `ords = []`). -/
private theorem eval_g4_v4_tsk (cfg : RestFormulaCfg) (sym : SymGroupKind) (box : CBox6) (tree : RestTree)
    (hok : checkRestTreeAny [mkRestGamma4Nodes cfg] [] [] sym box tree)
    (h0l : (2 : ℝ) ≤ (qrToQ (box.lo 0) : ℝ)) (h0h : (qrToQ (box.hi 0) : ℝ) ≤ 22627417 / 8000000)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (box.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, i ≠ 0 → (qrToQ (box.hi i) : ℝ) ≤ 15397 / 6250)
    (hlm : ∀ x : Fin 6 → ℝ, (tBox box).mem x → ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (x : Fin 6 → ℝ) (hx : (tBox box).mem x) : 0 < restGamma4F cfg x := by
  have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ z : Fin 6 → ℝ, RestTreeGoal [restGamma4F cfg] [] [] (permAct p z) → RestTreeGoal [restGamma4F cfg] [] [] z := by
    intro p hp z hz
    rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF
      exact Or.inl ⟨restGamma4F cfg, List.mem_singleton.mpr rfl, by rwa [restGamma4F_perm_V4 cfg p hp z] at hFp⟩
    · cases hcg
    · cases ho
  have hsym : SymInvariant sym (RestTreeGoal [restGamma4F cfg] [] []) := by
    cases sym with
    | id => trivial
    | v4 => exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
    | z2_12_45 => exact hp cOxIdx1 (Or.inl rfl)
    | z2_14_25 => exact hp cOxIdx2 (Or.inr (Or.inl rfl))
    | z2_15_24 => exact hp cOxIdx3 (Or.inr (Or.inr rfl))
  have h := gamma4_tree_sound_any cfg [] [] sym box tree hok (fun h => absurd rfl h)
    (tBox_pos_of_ge2 hlo) (tBox_del_of_tsk h0l h0h (fun i _ => hlo i) hhi) hlm hsym x hx (fun h => absurd rfl h)
  rcases h with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hF; subst hF; exact hFp
  · cases hcg
  · cases ho

/-! ## 3. `nliTskRIBCYXUsym` -/

private noncomputable def cfgTsk (b0 : Bool) : RestFormulaCfg :=
  ⟨⟨1, 0⟩, vec6 b0 true true true true true, ⟨0, 0⟩, ⟨0, 0⟩, false⟩

private theorem cfgTsk_eq (b0 : Bool) (y1 y2 y3 y4 y5 y6 : ℝ) :
    restGamma4F (cfgTsk b0) (vec6 y1 y2 y3 y4 y5 y6) =
      gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  unfold restGamma4F cfgTsk; simp only [vec6, qrToQ_toR, Bool.false_eq_true, ↓reduceIte]; norm_num

private def ribOrds : List (Fin 6 × Fin 6) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨5, by decide⟩)]

private theorem ribOrds_v4_inv (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (x : Fin 6 → ℝ) (h : ∃ q ∈ ribOrds, permAct p x q.1 < permAct p x q.2) :
    ∃ q ∈ ribOrds, x q.1 < x q.2 := by
  obtain ⟨q, hq, hlt⟩ := h
  simp only [ribOrds, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases hp with rfl | rfl | rfl <;>
    simp only [permAct, cOxIdx1, cOxIdx2, cOxIdx3, vec6] at hlt
  all_goals first
    | exact ⟨(0, 1), by simp [ribOrds], hlt⟩
    | exact ⟨(0, 2), by simp [ribOrds], hlt⟩
    | exact ⟨(0, 3), by simp [ribOrds], hlt⟩
    | exact ⟨(0, 4), by simp [ribOrds], hlt⟩
    | exact ⟨(0, 5), by simp [ribOrds], hlt⟩

theorem nliTskRIBCYXUsym : bank_TSKAJXYRIBCYXUsym := by
  open Kepler.Nli.RestCompact.Shards.nliTskRIBCYXUsym in
  unfold bank_TSKAJXYRIBCYXUsym
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  by_cases ho1 : y1 < y2; · exact Or.inr (Or.inl ho1)
  by_cases ho2 : y1 < y3; · exact Or.inr (Or.inr (Or.inl ho2))
  by_cases ho3 : y1 < y4; · exact Or.inr (Or.inr (Or.inr (Or.inl ho3)))
  by_cases ho4 : y1 < y5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho4))))
  by_cases ho5 : y1 < y6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ho5)))))
  have hle1 : y2 ≤ y1 := le_of_not_gt ho1
  have hle2 : y3 ≤ y1 := le_of_not_gt ho2
  have hle3 : y4 ≤ y1 := le_of_not_gt ho3
  have hle4 : y5 ≤ y1 := le_of_not_gt ho4
  have hle5 : y6 ≤ y1 := le_of_not_gt ho5
  let cfg := cfgTsk true
  have hev_rib : ∀ (S : Finset (Fin 6)) (specs : List RestDagSpec) (b : CBox6) (t : RestTree),
      checkRestTreeAny (specs.map RestDagSpec.mkFn) [] ribOrds .v4 b t →
      restTreeNoMonoConcave t = true →
      (∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) →
      (∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (b.hi i) : ℝ) ≤ 2) →
      (∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg) →
      (∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) →
      (∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) →
      ∀ x : Fin 6 → ℝ, (tBox b).mem x → (∀ k ∈ S, 2 < x k) → (∀ i : Fin 6, x i ≤ x 0) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) := by
    intro S specs b t hok hnoMC hS hpin hs hlo' hhi' x hx hgt hdom0
    have r := fermat_v4_norad2_face_eval_noMC cfg S ribOrds specs b t hok hnoMC hS hpin ⟨rfl, rfl, rfl, rfl⟩ hs
      ribOrds_v4_inv hlo'
      (tBox_del_of_tsk (hlo' 0) (le_trans (hhi' 0) (by norm_num)) (fun i _ => hlo' i) (fun i _ => hhi' i))
      (fun s hsm => by
        rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
        · trivial
        · intro z hz i
          have hi : cfg.lmMask i = true := by fin_cases i <;> rfl
          rw [hi, if_pos rfl]; have hzi := (hz i).2; simp only [tBox, tQR_toQ_eq_qrToQ] at hzi
          exact le_trans hzi (le_trans (hhi' i) (by linarith [two_h0_eq])))
      x hx hgt
    rcases r with ⟨_, hF⟩ | hD | ⟨q, hq, hlt⟩
    · exact Or.inl hF
    · exact Or.inr hD
    · simp only [ribOrds, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact absurd hlt (not_lt.mpr (hdom0 _))
  have hbase : 0 < restGamma4F cfg (vec6 y1 2 2 2 2 2) := by
    have hsym : SymInvariant .v4 (RestTreeGoal [restGamma4F cfg] [] []) := by
      have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
          ∀ z : Fin 6 → ℝ, RestTreeGoal [restGamma4F cfg] [] [] (permAct p z) →
            RestTreeGoal [restGamma4F cfg] [] [] z := fun p hp z hz => by
        rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
        · simp only [List.mem_singleton] at hF; subst hF
          exact Or.inl ⟨restGamma4F cfg, List.mem_singleton.mpr rfl, by rwa [restGamma4F_perm_V4 cfg p hp z] at hFp⟩
        · cases hcg
        · cases ho
      exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
    have h := gamma4_tree_sound_any cfg [] [] .v4 rib_p23456_fbase_box rib_p23456_fbase_tree rib_p23456_fbase_ok_any
      (fun h => absurd rfl h)
      (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [rib_p23456_fbase_box, vec6, qrToQ_toR] <;> norm_num))
      (tBox_del_of_tsk (by simp [rib_p23456_fbase_box, vec6, qrToQ_toR]; try norm_num) (by simp [rib_p23456_fbase_box, vec6, qrToQ_toR]; try norm_num)
        (fun i _ => by fin_cases i <;> simp [rib_p23456_fbase_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [rib_p23456_fbase_box, vec6, qrToQ_toR]; try norm_num)))
      (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, rib_p23456_fbase_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
      hsym (vec6 y1 2 2 2 2 2)
      (fun i => by fin_cases i <;> simp [tBox, rib_p23456_fbase_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
      (fun h => absurd rfl h)
    rcases h with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hF; subst hF; exact hFp
    · cases hcg
    · cases ho
  have hcas := v4_fermat_cascade_5_gen cfg y1 2 y1 le_rfl (by linarith) (by linarith) h1h
    (by linarith) (le_trans h1h (by linarith [two_hminus_hi_rat]))
    (by simp [cfg, cfgTsk, vec6]; linarith [two_hminus_lt_two_h0]) ⟨rfl, rfl, rfl, rfl, rfl⟩ hbase
    (fun b6 hb6l hb6h => by
      rcases hev_rib {5} [.deriv 5 cfg, .gamma4 cfg] rib_p2345_f6_box rib_p2345_f6_tree rib_p2345_f6_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; simp [hk]) (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p2345_f6_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
        (fun i => by fin_cases i <;> simp [rib_p2345_f6_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p2345_f6_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 2 2 2 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p2345_f6_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; subst hk; exact hb6l) (fun i => by fin_cases i <;> simp [vec6] <;> linarith) with hF | ⟨k, hk, hD⟩
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr hD)
    (fun b5 b6 hb5l hb5h hb6l hb6h =>
      hev_rib {4, 5} [.deriv 4 cfg, .gamma4 cfg] rib_p234_f56_box rib_p234_f56_tree rib_p234_f56_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p234_f56_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
        (fun i => by fin_cases i <;> simp [rib_p234_f56_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p234_f56_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 2 2 b5 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p234_f56_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b3 b6 hb3l hb3h hb6l hb6h =>
      hev_rib {2, 5} [.deriv 2 cfg, .deriv 5 cfg, .gamma4 cfg] rib_p245_f36_box rib_p245_f36_tree rib_p245_f36_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p245_f36_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
        (fun i => by fin_cases i <;> simp [rib_p245_f36_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p245_f36_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 b3 2 2 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p245_f36_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b3 b5 hb3l hb3h hb5l hb5h =>
      hev_rib {2, 4} [.deriv 2 cfg, .deriv 4 cfg, .gamma4 cfg] rib_p246_f35_box rib_p246_f35_tree rib_p246_f35_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p246_f35_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
        (fun i => by fin_cases i <;> simp [rib_p246_f35_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p246_f35_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 b3 2 b5 2) (fun i => by fin_cases i <;> simp [tBox, rib_p246_f35_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b3 b5 b6 hb3l hb3h hb5l hb5h hb6l hb6h =>
      hev_rib {2, 4, 5} [.deriv 2 cfg, .deriv 5 cfg, .deriv 4 cfg] rib_p24_f356_box rib_p24_f356_tree rib_p24_f356_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p24_f356_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
        (fun i => by fin_cases i <;> simp [rib_p24_f356_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p24_f356_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 b3 2 b5 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p24_f356_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h =>
      hev_rib {1, 2, 4, 5} [.deriv 1 cfg, .deriv 2 cfg, .deriv 4 cfg] rib_p4_f2356_box rib_p4_f2356_tree rib_p4_f2356_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
        (fun i => by fin_cases i <;> simp [rib_p4_f2356_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p4_f2356_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 b2 b3 2 b5 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p4_f2356_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b4 hb4l hb4h => by
      rcases hev_rib {3} [.deriv 3 cfg, .gamma4 cfg] rib_p2356_f4_box rib_p2356_f4_tree rib_p2356_f4_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; simp [hk]) (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p2356_f4_box, vec6, qrToQ_toR])
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inr rfl)
        (fun i => by fin_cases i <;> simp [rib_p2356_f4_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p2356_f4_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 2 b4 2 2) (fun i => by fin_cases i <;> simp [tBox, rib_p2356_f4_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; subst hk; exact hb4l) (fun i => by fin_cases i <;> simp [vec6] <;> linarith) with hF | ⟨k, hk, hD⟩
      · exact Or.inl hF
      · simp at hk; subst hk; exact Or.inr hD)
    (fun b4 b6 hb4l hb4h hb6l hb6h =>
      hev_rib {3, 5} [.deriv 3 cfg, .deriv 5 cfg, .gamma4 cfg] rib_p235_f46_box rib_p235_f46_tree rib_p235_f46_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p235_f46_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inr rfl)
        (fun i => by fin_cases i <;> simp [rib_p235_f46_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p235_f46_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 2 b4 2 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p235_f46_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b4 b5 b6 hb4l hb4h hb5l hb5h hb6l hb6h =>
      hev_rib {3, 4, 5} [.deriv 3 cfg, .deriv 4 cfg, .gamma4 cfg] rib_p23_f456_box rib_p23_f456_tree rib_p23_f456_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p23_f456_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inr rfl)
        (fun i => by fin_cases i <;> simp [rib_p23_f456_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p23_f456_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 2 b4 b5 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p23_f456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b3 b4 b6 hb3l hb3h hb4l hb4h hb6l hb6h =>
      hev_rib {2, 3, 5} [.deriv 2 cfg, .deriv 3 cfg] rib_p25_f346_box rib_p25_f346_tree rib_p25_f346_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p25_f346_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
        (fun i => by fin_cases i <;> simp [rib_p25_f346_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p25_f346_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 b3 b4 2 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p25_f346_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b3 b4 b5 hb3l hb3h hb4l hb4h hb5l hb5h =>
      hev_rib {2, 3, 4} [.deriv 2 cfg, .deriv 3 cfg] rib_p26_f345_box rib_p26_f345_tree rib_p26_f345_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p26_f345_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
        (fun i => by fin_cases i <;> simp [rib_p26_f345_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p26_f345_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 b3 b4 b5 2) (fun i => by fin_cases i <;> simp [tBox, rib_p26_f345_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b3 b4 b5 b6 hb3l hb3h hb4l hb4h hb5l hb5h hb6l hb6h =>
      hev_rib {2, 3, 4, 5} [.deriv 2 cfg, .deriv 5 cfg, .deriv 3 cfg, .deriv 4 cfg] rib_p2_f3456_box rib_p2_f3456_tree rib_p2_f3456_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [rib_p2_f3456_box, vec6, qrToQ_toR] at hni ⊢)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
        (fun i => by fin_cases i <;> simp [rib_p2_f3456_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_p2_f3456_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 2 b3 b4 b5 b6) (fun i => by fin_cases i <;> simp [tBox, rib_p2_f3456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    (fun b2 b3 b4 b5 b6 hb2l hb2h hb3l hb3h hb4l hb4h hb5l hb5h hb6l hb6h =>
      hev_rib {1, 2, 3, 4, 5} [.deriv 1 cfg, .deriv 3 cfg, .deriv 2 cfg, .deriv 4 cfg, .deriv 5 cfg] rib_pnone_f23456_box rib_pnone_f23456_tree rib_pnone_f23456_ok_any (by decide +kernel)
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)
        (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
        (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩)
        (fun i => by fin_cases i <;> simp [rib_pnone_f23456_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i => by fin_cases i <;> simp [rib_pnone_f23456_box, vec6, qrToQ_toR] <;> norm_num)
        (vec6 y1 b2 b3 b4 b5 b6) (fun i => by fin_cases i <;> simp [tBox, rib_pnone_f23456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hminus_hi_rat])
        (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> assumption) (fun i => by fin_cases i <;> simp [vec6] <;> linarith))
    y2 y3 y4 y5 y6 h2l hle1 h3l hle2 h4l hle3 h5l hle4 h6l hle5
  rw [cfgTsk_eq] at hcas; exact Or.inl hcas

/-! ## 4. `nliTskIYOUOBFsym` -/

theorem nliTskIYOUOBFsym : bank_TSKAJXYIYOUOBFsym := by
  open Kepler.Nli.RestCompact.Shards.nliTskIYOUOBFsym in
  unfold bank_TSKAJXYIYOUOBFsym
  intro y1 y2 y3 y4 y5 y6 h1l h1h h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  let cfg := cfgTsk false
  have h1hi_rat : y1 ≤ 22627417 / 8000000 := le_trans h1h sqrt8_le_rat
  have hlm_iyo : ∀ b1 b2 b3 b4 b5 b6 : ℝ, 2 * hplus ≤ b1 → b2 ≤ 2 * hminus → b3 ≤ 2 * hminus →
      b4 ≤ 2 * hminus → b5 ≤ 2 * hminus → b6 ≤ 2 * hminus →
      ∀ i : Fin 6, if cfg.lmMask i then vec6 b1 b2 b3 b4 b5 b6 i ≤ 2 * h0 else 2 * h0 ≤ vec6 b1 b2 b3 b4 b5 b6 i := by
    intro b1 b2 b3 b4 b5 b6 hb1 hb2 hb3 hb4 hb5 hb6 i
    fin_cases i <;> simp [cfg, cfgTsk, vec6] <;> linarith [two_h0_lt_two_hplus, two_hminus_lt_two_h0]
  have hev_hi := fun (S : Finset (Fin 6)) (specs : List RestDagSpec) (b : CBox6) (t : RestTree)
      (hok : checkRestTreeAny (specs.map RestDagSpec.mkFn) [] [] .v4 b t)
      (hnoMC : restTreeNoMonoConcave t = true)
      (hS : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
      (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (b.hi i) : ℝ) ≤ 2)
      (hs : ∀ s ∈ specs, (∃ k ∈ S, s = .deriv k cfg) ∨ s = .gamma4 cfg)
      (h0l' : (6627 / 2500 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ)) (h0h' : (qrToQ (b.hi 0) : ℝ) ≤ 22627417 / 8000000)
      (hlo' : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
      (hhi' : ∀ i : Fin 6, i ≠ 0 → (qrToQ (b.hi i) : ℝ) ≤ 15397 / 6250) =>
    eval_v4_noMC_tsk cfg S specs b t hok hnoMC hS hpin ⟨rfl, rfl, rfl, rfl⟩ hs
      (le_trans (by norm_num) h0l') h0h' hlo' hhi'
      (fun s hsm => by
        rcases hs s hsm with ⟨_, _, rfl⟩ | rfl
        · trivial
        · intro z hz i; by_cases hi0 : i = 0
          · subst hi0; simp only [cfg, cfgTsk, vec6, Bool.false_eq_true, ↓reduceIte]
            have hz0 := (hz 0).1; simp only [tBox, tQR_toQ_eq_qrToQ] at hz0; linarith [h0l', two_h0_eq]
          · have hi_m : cfg.lmMask i = true := by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl; exact absurd rfl hi0; all_goals rfl
            rw [hi_m, if_pos rfl]; have hzi := (hz i).2; simp only [tBox, tQR_toQ_eq_qrToQ] at hzi
            exact le_trans hzi (le_trans (hhi' i hi0) (by linarith [two_h0_eq])))
  by_cases h4hi : 2.3 ≤ y4
  · -- Branch A: y4 ∈ [2.30, 2*hminus] via 5-wing V4 cascade with lo4 = 2.30!
    have hcas := v4_fermat_cascade_5_gen cfg y1 2.3 (2 * hminus) (by norm_num) (by linarith [nb17_two_hminus_bounds.1])
      (by linarith [nb17_two_hminus_bounds.1]) le_rfl (by linarith [two_hplus_eq]) h1hi_rat
      (by simp [cfg, cfgTsk, vec6]; linarith [two_h0_lt_two_hplus]) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (eval_g4_v4_tsk cfg .v4 iyo_y4hi_p23456_fbase_box iyo_y4hi_p23456_fbase_tree iyo_y4hi_p23456_fbase_ok_any
        (by simp [iyo_y4hi_p23456_fbase_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p23456_fbase_box, vec6, qrToQ_toR]; try norm_num)
        (fun i => by fin_cases i <;> simp [iyo_y4hi_p23456_fbase_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p23456_fbase_box, vec6, qrToQ_toR]; try norm_num))
        (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4hi_p23456_fbase_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
        _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p23456_fbase_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, sqrt8_le_rat]))
      (fun b6 hb6l hb6h => by
        rcases hev_hi {5} [.deriv 5 cfg] iyo_y4hi_p2345_f6_box iyo_y4hi_p2345_f6_tree iyo_y4hi_p2345_f6_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; simp [hk]) (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p2345_f6_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨5, by decide, rfl⟩)
          (by simp [iyo_y4hi_p2345_f6_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p2345_f6_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p2345_f6_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p2345_f6_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 2 2.3 2 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p2345_f6_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; subst hk; exact hb6l) with hF | ⟨k, hk, hD⟩
        · exact Or.inl hF
        · simp at hk; subst hk; exact Or.inr hD)
      (fun b5 b6 hb5l hb5h hb6l hb6h =>
        hev_hi {4, 5} [.deriv 4 cfg] iyo_y4hi_p234_f56_box iyo_y4hi_p234_f56_tree iyo_y4hi_p234_f56_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p234_f56_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
          (by simp [iyo_y4hi_p234_f56_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p234_f56_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p234_f56_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p234_f56_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 2 2.3 b5 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p234_f56_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b6 hb3l hb3h hb6l hb6h =>
        hev_hi {2, 5} [.deriv 2 cfg] iyo_y4hi_p245_f36_box iyo_y4hi_p245_f36_tree iyo_y4hi_p245_f36_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p245_f36_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [iyo_y4hi_p245_f36_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p245_f36_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p245_f36_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p245_f36_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 b3 2.3 2 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p245_f36_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b5 hb3l hb3h hb5l hb5h =>
        hev_hi {2, 4} [.deriv 2 cfg] iyo_y4hi_p246_f35_box iyo_y4hi_p246_f35_tree iyo_y4hi_p246_f35_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p246_f35_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [iyo_y4hi_p246_f35_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p246_f35_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p246_f35_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p246_f35_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 b3 2.3 b5 2) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p246_f35_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption))
      (fun b3 b5 b6 hb3l hb3h hb5l hb5h hb6l hb6h =>
        hev_hi {2, 4, 5} [.deriv 2 cfg, .deriv 5 cfg, .deriv 4 cfg] iyo_y4hi_p24_f356_box iyo_y4hi_p24_f356_tree iyo_y4hi_p24_f356_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p24_f356_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩)
          (by simp [iyo_y4hi_p24_f356_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p24_f356_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p24_f356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p24_f356_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 b3 2.3 b5 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p24_f356_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> assumption))
      (fun b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h =>
        hev_hi {1, 2, 4, 5} [.deriv 1 cfg, .deriv 2 cfg] iyo_y4hi_p4_f2356_box iyo_y4hi_p4_f2356_tree iyo_y4hi_p4_f2356_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [iyo_y4hi_p4_f2356_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p4_f2356_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p4_f2356_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p4_f2356_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 b2 b3 2.3 b5 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p4_f2356_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> assumption))
      (fun b4 hb4l hb4h => Or.inl (eval_g4_v4_tsk cfg .v4 iyo_y4hi_p2356_f4_box iyo_y4hi_p2356_f4_tree iyo_y4hi_p2356_f4_ok_any
        (by simp [iyo_y4hi_p2356_f4_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p2356_f4_box, vec6, qrToQ_toR]; try norm_num)
        (fun i => by fin_cases i <;> simp [iyo_y4hi_p2356_f4_box, vec6, qrToQ_toR] <;> norm_num)
        (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p2356_f4_box, vec6, qrToQ_toR]; try norm_num))
        (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4hi_p2356_f4_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
        (vec6 y1 2 2 b4 2 2) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p2356_f4_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])))
      (fun b4 b6 hb4l hb4h hb6l hb6h =>
        hev_hi {3, 5} [.deriv 5 cfg, .deriv 3 cfg] iyo_y4hi_p235_f46_box iyo_y4hi_p235_f46_tree iyo_y4hi_p235_f46_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p235_f46_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
          (by simp [iyo_y4hi_p235_f46_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p235_f46_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p235_f46_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p235_f46_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 2 b4 2 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p235_f46_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> simp only [vec6] <;> linarith))
      (fun b4 b5 b6 hb4l hb4h hb5l hb5h hb6l hb6h =>
        hev_hi {3, 4, 5} [.deriv 4 cfg] iyo_y4hi_p23_f456_box iyo_y4hi_p23_f456_tree iyo_y4hi_p23_f456_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p23_f456_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨4, by decide, rfl⟩)
          (by simp [iyo_y4hi_p23_f456_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p23_f456_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p23_f456_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p23_f456_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 2 b4 b5 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p23_f456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp only [vec6] <;> linarith))
      (fun b3 b4 b6 hb3l hb3h hb4l hb4h hb6l hb6h =>
        hev_hi {2, 3, 5} [.deriv 2 cfg] iyo_y4hi_p25_f346_box iyo_y4hi_p25_f346_tree iyo_y4hi_p25_f346_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p25_f346_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [iyo_y4hi_p25_f346_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p25_f346_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p25_f346_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p25_f346_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 b3 b4 2 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p25_f346_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp only [vec6] <;> linarith))
      (fun b3 b4 b5 hb3l hb3h hb4l hb4h hb5l hb5h =>
        hev_hi {2, 3, 4} [.deriv 2 cfg] iyo_y4hi_p26_f345_box iyo_y4hi_p26_f345_tree iyo_y4hi_p26_f345_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p26_f345_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; subst hs; exact Or.inl ⟨2, by decide, rfl⟩)
          (by simp [iyo_y4hi_p26_f345_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p26_f345_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p26_f345_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p26_f345_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 b3 b4 b5 2) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p26_f345_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl <;> simp only [vec6] <;> linarith))
      (fun b3 b4 b5 b6 hb3l hb3h hb4l hb4h hb5l hb5h hb6l hb6h =>
        hev_hi {2, 3, 4, 5} [.deriv 2 cfg, .deriv 4 cfg, .deriv 5 cfg, .deriv 3 cfg] iyo_y4hi_p2_f3456_box iyo_y4hi_p2_f3456_tree iyo_y4hi_p2_f3456_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp [iyo_y4hi_p2_f3456_box, vec6, qrToQ_toR] at hni ⊢)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
          (by simp [iyo_y4hi_p2_f3456_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_p2_f3456_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_p2_f3456_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_p2_f3456_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 2 b3 b4 b5 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_p2_f3456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp only [vec6] <;> linarith))
      (fun b2 b3 b4 b5 b6 hb2l hb2h hb3l hb3h hb4l hb4h hb5l hb5h hb6l hb6h =>
        hev_hi {1, 2, 3, 4, 5} [.deriv 1 cfg, .deriv 2 cfg, .deriv 5 cfg, .deriv 4 cfg, .deriv 3 cfg] iyo_y4hi_pnone_f23456_box iyo_y4hi_pnone_f23456_tree iyo_y4hi_pnone_f23456_ok_any (by decide +kernel)
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)
          (by intro i hi hni; rcases hi with rfl | rfl | rfl | rfl <;> simp at hni)
          (by intro s hs; simp at hs; rcases hs with rfl | rfl | rfl | rfl | rfl; exact Or.inl ⟨1, by decide, rfl⟩; exact Or.inl ⟨2, by decide, rfl⟩; exact Or.inl ⟨5, by decide, rfl⟩; exact Or.inl ⟨4, by decide, rfl⟩; exact Or.inl ⟨3, by decide, rfl⟩)
          (by simp [iyo_y4hi_pnone_f23456_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4hi_pnone_f23456_box, vec6, qrToQ_toR]; try norm_num)
          (fun i => by fin_cases i <;> simp [iyo_y4hi_pnone_f23456_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4hi_pnone_f23456_box, vec6, qrToQ_toR]; try norm_num))
          (vec6 y1 b2 b3 b4 b5 b6) (fun i => by fin_cases i <;> simp [tBox, iyo_y4hi_pnone_f23456_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
          (by intro k hk; simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;> linarith))
      y2 y3 y4 y5 y6 (by linarith) h2h h3l h3h h4hi h4h h5l h5h h6l h6h
    rw [cfgTsk_eq] at hcas; exact Or.inl (le_of_lt hcas)
  · -- Branch B: y4 ∈ [2, 2.30]: pin y4 down to 2 via iyo_y4slab_d4, then close y4 = 2 via d2 + WING7!
    have h4le : y4 ≤ 2.3 := le_of_not_ge h4hi
    have hd2_y4eq2 : ∀ b2 b3 b5 b6 : ℝ, 2 ≤ b2 → b2 ≤ 2.24 →
        2 ≤ b3 → b3 ≤ 2 * hminus → 2 ≤ b5 → b5 ≤ 2 * hminus → 2 ≤ b6 → b6 ≤ 2 * hminus →
        0 < restDerivTarget 1 cfg (vec6 y1 b2 b3 2 b5 b6) := fun b2 b3 b5 b6 hb2l hb2h hb3l hb3h hb5l hb5h hb6l hb6h => by
      have h := restDeriv_tree_sound_any 1 cfg [] [] .id iyo_y4eq2_d2_box iyo_y4eq2_d2_tree iyo_y4eq2_d2_ok_any
        (fun h => absurd rfl h)
        (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [iyo_y4eq2_d2_box, vec6, qrToQ_toR] <;> norm_num))
        (tBox_del_of_tsk (by simp [iyo_y4eq2_d2_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_d2_box, vec6, qrToQ_toR]; try norm_num)
          (fun i _ => by fin_cases i <;> simp [iyo_y4eq2_d2_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_d2_box, vec6, qrToQ_toR]; try norm_num)))
        trivial (vec6 y1 b2 b3 2 b5 b6)
        (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_d2_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        (fun h => absurd rfl h)
      rcases h with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact hFp
      · cases hcg
      · cases ho
    have hpin_wing : ∀ (k : Fin 6), (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5) →
        ∀ (x : Fin 6 → ℝ) (lo : ℝ), x 0 = y1 → x 3 = 2 →
          (∀ i : Fin 6, i ≠ 0 → i ≠ 3 → 2 ≤ x i ∧ x i ≤ 2 * hminus) →
          2 ≤ lo → lo ≤ x k → x k ≤ 2.24 →
          0 < restGamma4F cfg (Function.update x k lo) → 0 < restGamma4F cfg x := by
      intro k hk x lo hx0 hx3 hw hlo2 hlox hxk hface
      have hd_k : ∀ z : Fin 6 → ℝ, z 0 = y1 → z 3 = 2 →
          (∀ i : Fin 6, i ≠ 0 → i ≠ 3 → 2 ≤ z i ∧ z i ≤ 2 * hminus) → z k ≤ 2.24 →
          0 < restDerivTarget k cfg z := fun z hz0 hz3 hzw hzk => by
        have hvec_z : z = vec6 y1 (z 1) (z 2) 2 (z 4) (z 5) := by funext i; fin_cases i <;> simp [vec6, hz0, hz3]
        rcases hk with rfl | rfl | rfl | rfl
        · rw [hvec_z]; exact hd2_y4eq2 (z 1) (z 2) (z 4) (z 5) (hzw 1 (by decide) (by decide)).1 hzk
            (hzw 2 (by decide) (by decide)).1 (hzw 2 (by decide) (by decide)).2
            (hzw 4 (by decide) (by decide)).1 (hzw 4 (by decide) (by decide)).2
            (hzw 5 (by decide) (by decide)).1 (hzw 5 (by decide) (by decide)).2
        · have h := hd2_y4eq2 (z 2) (z 1) (z 5) (z 4) (hzw 2 (by decide) (by decide)).1 hzk
            (hzw 1 (by decide) (by decide)).1 (hzw 1 (by decide) (by decide)).2
            (hzw 5 (by decide) (by decide)).1 (hzw 5 (by decide) (by decide)).2
            (hzw 4 (by decide) (by decide)).1 (hzw 4 (by decide) (by decide)).2
          have heq : permAct cOxIdx1 z = vec6 y1 (z 2) (z 1) 2 (z 5) (z 4) := by funext i; fin_cases i <;> simp [permAct, cOxIdx1, vec6, hz0, hz3]
          rw [← heq, restDerivTarget_perm_V4_all 1 cfg cOxIdx1 (Or.inl rfl) (fun i => by fin_cases i <;> rfl)] at h; exact h
        · have h := hd2_y4eq2 (z 4) (z 5) (z 1) (z 2) (hzw 4 (by decide) (by decide)).1 hzk
            (hzw 5 (by decide) (by decide)).1 (hzw 5 (by decide) (by decide)).2
            (hzw 1 (by decide) (by decide)).1 (hzw 1 (by decide) (by decide)).2
            (hzw 2 (by decide) (by decide)).1 (hzw 2 (by decide) (by decide)).2
          have heq : permAct cOxIdx2 z = vec6 y1 (z 4) (z 5) 2 (z 1) (z 2) := by funext i; fin_cases i <;> simp [permAct, cOxIdx2, vec6, hz0, hz3]
          rw [← heq, restDerivTarget_perm_V4_all 1 cfg cOxIdx2 (Or.inr (Or.inl rfl)) (fun i => by fin_cases i <;> rfl)] at h; exact h
        · have h := hd2_y4eq2 (z 5) (z 4) (z 2) (z 1) (hzw 5 (by decide) (by decide)).1 hzk
            (hzw 4 (by decide) (by decide)).1 (hzw 4 (by decide) (by decide)).2
            (hzw 2 (by decide) (by decide)).1 (hzw 2 (by decide) (by decide)).2
            (hzw 1 (by decide) (by decide)).1 (hzw 1 (by decide) (by decide)).2
          have heq : permAct cOxIdx3 z = vec6 y1 (z 5) (z 4) 2 (z 2) (z 1) := by funext i; fin_cases i <;> simp [permAct, cOxIdx3, vec6, hz0, hz3]
          rw [← heq, restDerivTarget_perm_V4_all 1 cfg cOxIdx3 (Or.inr (Or.inr rfl)) (fun i => by fin_cases i <;> rfl)] at h; exact h
      let a := Function.update x k lo
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
      have hk3 : k ≠ 3 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
      have hupd : ∀ z : Fin 6 → ℝ, (∀ i : Fin 6, a i ≤ z i ∧ z i ≤ x i) → z = Function.update x k (z k) := fun z hz => by
        funext i; by_cases hik : i = k
        · subst hik; simp
        · simp only [Function.update_of_ne hik]; have hzi := hz i; simp [a, Function.update_of_ne hik] at hzi; exact le_antisymm hzi.2 hzi.1
      have hres := pin_axis_down_left k cfg (c_const := 0) (a := a) (b := x) (G := fun _ => False)
        (fun z hz i => by
          by_cases hik : i = k
          · subst i; have := (hz k).1; simp [a] at this; linarith
          · have hzi := (hz i).1; simp [a, Function.update_of_ne hik] at hzi
            by_cases hi0 : i = 0; · subst hi0; linarith [two_hplus_eq]
            by_cases hi3 : i = 3; · subst hi3; linarith
            linarith [(hw i hi0 hi3).1])
        (fun z hz => by
          have hz0 : z 0 = y1 := by rw [hupd z hz, Function.update_of_ne hk0.symm, hx0]
          have hz3 : z 3 = 2 := by rw [hupd z hz, Function.update_of_ne hk3.symm, hx3]
          exact dX_box_pos_tsk (by linarith [two_hplus_eq]) (by linarith) (fun i hi0 => by
            by_cases hik : i = k
            · subst i; have := hz k; simp [a] at this; exact ⟨by linarith, by linarith [(hw k hk0 hk3).2, two_hminus_hi_rat]⟩
            · rw [hupd z hz, Function.update_of_ne hik]
              by_cases hi3 : i = 3; · subst hi3; rw [hx3]; exact ⟨le_rfl, by norm_num⟩
              exact ⟨(hw i hi0 hi3).1, le_trans (hw i hi0 hi3).2 two_hminus_hi_rat⟩))
        (fun z hz i => by
          have hz0 : z 0 = y1 := by rw [hupd z hz, Function.update_of_ne hk0.symm, hx0]
          have hz3 : z 3 = 2 := by rw [hupd z hz, Function.update_of_ne hk3.symm, hx3]
          by_cases hi0 : i = 0; · subst hi0; simp [cfg, cfgTsk, vec6, hz0]; linarith [two_h0_lt_two_hplus]
          have hzi := (hz i).2
          have hlm_i : cfg.lmMask i = true := by fin_cases i <;> first | exact absurd rfl hi0 | rfl
          simp only [hlm_i, ↓reduceIte]
          by_cases hi3 : i = 3; · subst hi3; rw [hz3]; linarith [two_h0_eq]
          linarith [(hw i hi0 hi3).2, two_hminus_lt_two_h0])
        (fun _ _ _ h => by rcases hk with rfl | rfl | rfl | rfl <;> cases h)
        (fun _ _ _ _ _ h => False.elim h)
        (fun z hz hzk => Or.inl (by rw [hupd z hz, hzk, add_zero]; simpa [a] using hface))
        (fun z hz _ => Or.inr (Or.inr (hd_k z (by rw [hupd z hz, Function.update_of_ne hk0.symm, hx0])
          (by rw [hupd z hz, Function.update_of_ne hk3.symm, hx3])
          (fun i hi0 hi3 => by
            by_cases hik : i = k
            · subst i; have := hz k; simp [a] at this; exact ⟨by linarith, le_trans this.2 (hw k hk0 hk3).2⟩
            · rw [hupd z hz, Function.update_of_ne hik]; exact hw i hi0 hi3)
          (le_trans (hz k).2 hxk))))
        x (fun i => by
          by_cases hik : i = k
          · subst i; simp only [a, Function.update_self]; exact ⟨hlox, le_rfl⟩
          · simp only [a, Function.update_of_ne hik]; exact ⟨le_rfl, le_rfl⟩)
      simpa only [add_zero] using hres.resolve_right False.elim
    -- Close y4 = 2 for all (y2, y3, y5, y6) with y2 ≥ 2.001
    have hy4eq2 : 0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 y6) := by
      have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
          ∀ z : Fin 6 → ℝ, 0 < restGamma4F cfg (permAct p z) → 0 < restGamma4F cfg z := fun p hp z h => by
        rwa [restGamma4F_perm_V4 cfg p hp z] at h
      -- Helper for any point whose wings are each in {= 2} ∪ [2.24, 2*hminus], with at least one ≥ 2.24
      have hwing_nz : ∀ a2 a3 a5 a6 : ℝ,
          (a2 = 2 ∨ (2.24 ≤ a2 ∧ a2 ≤ 2 * hminus)) → (a3 = 2 ∨ (2.24 ≤ a3 ∧ a3 ≤ 2 * hminus)) →
          (a5 = 2 ∨ (2.24 ≤ a5 ∧ a5 ≤ 2 * hminus)) → (a6 = 2 ∨ (2.24 ≤ a6 ∧ a6 ≤ 2 * hminus)) →
          ¬(a2 = 2 ∧ a3 = 2 ∧ a5 = 2 ∧ a6 = 2) → 0 < restGamma4F cfg (vec6 y1 a2 a3 2 a5 a6) := by
        intro a2 a3 a5 a6 h2 h3 h5 h6 hne
        have hf0001 : ∀ c6, 2.24 ≤ c6 → c6 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 2 2 2 2 c6) := fun c6 hl hh =>
          eval_g4_v4_tsk cfg .id iyo_y4eq2_f0001_box iyo_y4eq2_f0001_tree iyo_y4eq2_f0001_ok_any
            (by simp [iyo_y4eq2_f0001_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_f0001_box, vec6, qrToQ_toR]; try norm_num)
            (fun i => by fin_cases i <;> simp [iyo_y4eq2_f0001_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_f0001_box, vec6, qrToQ_toR]; try norm_num))
            (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4eq2_f0001_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
            _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_f0001_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        have hf0011 : ∀ c5 c6, 2.24 ≤ c5 → c5 ≤ 2 * hminus → 2.24 ≤ c6 → c6 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 2 2 2 c5 c6) := fun c5 c6 h5l h5h h6l h6h =>
          eval_g4_v4_tsk cfg .z2_12_45 iyo_y4eq2_f0011_box iyo_y4eq2_f0011_tree iyo_y4eq2_f0011_ok_any
            (by simp [iyo_y4eq2_f0011_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_f0011_box, vec6, qrToQ_toR]; try norm_num)
            (fun i => by fin_cases i <;> simp [iyo_y4eq2_f0011_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_f0011_box, vec6, qrToQ_toR]; try norm_num))
            (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4eq2_f0011_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
            _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_f0011_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        have hf0101 : ∀ c3 c6, 2.24 ≤ c3 → c3 ≤ 2 * hminus → 2.24 ≤ c6 → c6 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 2 c3 2 2 c6) := fun c3 c6 h3l h3h h6l h6h =>
          eval_g4_v4_tsk cfg .z2_14_25 iyo_y4eq2_f0101_box iyo_y4eq2_f0101_tree iyo_y4eq2_f0101_ok_any
            (by simp [iyo_y4eq2_f0101_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_f0101_box, vec6, qrToQ_toR]; try norm_num)
            (fun i => by fin_cases i <;> simp [iyo_y4eq2_f0101_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_f0101_box, vec6, qrToQ_toR]; try norm_num))
            (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4eq2_f0101_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
            _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_f0101_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        have hf0110 : ∀ c3 c5, 2.24 ≤ c3 → c3 ≤ 2 * hminus → 2.24 ≤ c5 → c5 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 2 c3 2 c5 2) := fun c3 c5 h3l h3h h5l h5h =>
          eval_g4_v4_tsk cfg .z2_15_24 iyo_y4eq2_f0110_box iyo_y4eq2_f0110_tree iyo_y4eq2_f0110_ok_any
            (by simp [iyo_y4eq2_f0110_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_f0110_box, vec6, qrToQ_toR]; try norm_num)
            (fun i => by fin_cases i <;> simp [iyo_y4eq2_f0110_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_f0110_box, vec6, qrToQ_toR]; try norm_num))
            (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4eq2_f0110_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
            _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_f0110_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        have hf0111 : ∀ c3 c5 c6, 2.24 ≤ c3 → c3 ≤ 2 * hminus → 2.24 ≤ c5 → c5 ≤ 2 * hminus → 2.24 ≤ c6 → c6 ≤ 2 * hminus →
            0 < restGamma4F cfg (vec6 y1 2 c3 2 c5 c6) := fun c3 c5 c6 h3l h3h h5l h5h h6l h6h =>
          eval_g4_v4_tsk cfg .id iyo_y4eq2_f0111_box iyo_y4eq2_f0111_tree iyo_y4eq2_f0111_ok_any
            (by simp [iyo_y4eq2_f0111_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_f0111_box, vec6, qrToQ_toR]; try norm_num)
            (fun i => by fin_cases i <;> simp [iyo_y4eq2_f0111_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_f0111_box, vec6, qrToQ_toR]; try norm_num))
            (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4eq2_f0111_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
            _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_f0111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        have hf1111 : ∀ c2 c3 c5 c6, 2.24 ≤ c2 → c2 ≤ 2 * hminus → 2.24 ≤ c3 → c3 ≤ 2 * hminus →
            2.24 ≤ c5 → c5 ≤ 2 * hminus → 2.24 ≤ c6 → c6 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 c2 c3 2 c5 c6) :=
          fun c2 c3 c5 c6 h2l h2h h3l h3h h5l h5h h6l h6h =>
          eval_g4_v4_tsk cfg .v4 iyo_y4eq2_f1111_box iyo_y4eq2_f1111_tree iyo_y4eq2_f1111_ok_any
            (by simp [iyo_y4eq2_f1111_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_f1111_box, vec6, qrToQ_toR]; try norm_num)
            (fun i => by fin_cases i <;> simp [iyo_y4eq2_f1111_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_f1111_box, vec6, qrToQ_toR]; try norm_num))
            (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4eq2_f1111_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
            _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_f1111_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat])
        rcases h2 with rfl | ⟨h2l', h2h'⟩ <;> rcases h3 with rfl | ⟨h3l', h3h'⟩ <;>
          rcases h5 with rfl | ⟨h5l', h5h'⟩ <;> rcases h6 with rfl | ⟨h6l', h6h'⟩
        · exact absurd ⟨rfl, rfl, rfl, rfl⟩ hne
        · exact hf0001 a6 h6l' h6h'
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0001 a5 h5l' h5h')
        · exact hf0011 a5 a6 h5l' h5h' h6l' h6h'
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf0001 a3 h3l' h3h')
        · exact hf0101 a3 a6 h3l' h3h' h6l' h6h'
        · exact hf0110 a3 a5 h3l' h3h' h5l' h5h'
        · exact hf0111 a3 a5 a6 h3l' h3h' h5l' h5h' h6l' h6h'
        · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact hf0001 a2 h2l' h2h')
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0110 a2 a6 h2l' h2h' h6l' h6h')
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0101 a2 a5 h2l' h2h' h5l' h5h')
        · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf0111 a2 a6 a5 h2l' h2h' h6l' h6h' h5l' h5h')
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf0011 a2 a3 h2l' h2h' h3l' h3h')
        · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf0111 a6 a2 a3 h6l' h6h' h2l' h2h' h3l' h3h')
        · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by rw [permAct_cOxIdx3_vec6]; exact hf0111 a5 a3 a2 h5l' h5h' h3l' h3h' h2l' h2h')
        · exact hf1111 a2 a3 a5 a6 h2l' h2h' h3l' h3h' h5l' h5h' h6l' h6h'
      -- Now pin every wing that is ≤ 2.24 down to 2 (or 2.001 for y2 when all 4 wings ≤ 2.24)
      by_cases hall : y2 ≤ 2.24 ∧ y3 ≤ 2.24 ∧ y5 ≤ 2.24 ∧ y6 ≤ 2.24
      · have h0000 : 0 < restGamma4F cfg (vec6 y1 2.001 2 2 2 2) :=
          eval_g4_v4_tsk cfg .id iyo_y4eq2_f0000_box iyo_y4eq2_f0000_tree iyo_y4eq2_f0000_ok_any
            (by simp [iyo_y4eq2_f0000_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4eq2_f0000_box, vec6, qrToQ_toR]; try norm_num)
            (fun i => by fin_cases i <;> simp [iyo_y4eq2_f0000_box, vec6, qrToQ_toR] <;> norm_num)
            (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4eq2_f0000_box, vec6, qrToQ_toR]; try norm_num))
            (fun z hz i => by have hzi := hz i; fin_cases i <;> simp [tBox, iyo_y4eq2_f0000_box, cfg, cfgTsk, vec6, qrToQ_toR] at hzi ⊢ <;> linarith [two_h0_rat])
            _ (fun i => by fin_cases i <;> simp [tBox, iyo_y4eq2_f0000_box, vec6, qrToQ_toR] <;> constructor <;> linarith [two_hplus_rat, sqrt8_le_rat])
        have hp1 : 0 < restGamma4F cfg (vec6 y1 y2 2 2 2 2) :=
          hpin_wing 1 (Or.inl rfl) (vec6 y1 y2 2 2 2 2) 2.001 rfl rfl
            (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, by linarith [nb17_two_hminus_bounds.1]⟩))
            (by norm_num) h2l hall.1 (by convert h0000 using 2; funext i; fin_cases i <;> rfl)
        have hp2 : 0 < restGamma4F cfg (vec6 y1 y2 y3 2 2 2) :=
          hpin_wing 2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 2 2) 2 rfl rfl
            (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, by linarith [nb17_two_hminus_bounds.1]⟩))
            le_rfl h3l hall.2.1 (by convert hp1 using 2; funext i; fin_cases i <;> rfl)
        have hp4 : 0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 2) :=
          hpin_wing 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 y2 y3 2 y5 2) 2 rfl rfl
            (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, by linarith [nb17_two_hminus_bounds.1]⟩))
            le_rfl h5l hall.2.2.1 (by convert hp2 using 2; funext i; fin_cases i <;> rfl)
        exact hpin_wing 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 y2 y3 2 y5 y6) 2 rfl rfl
          (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, by linarith [nb17_two_hminus_bounds.1]⟩))
          le_rfl h6l hall.2.2.2 (by convert hp4 using 2; funext i; fin_cases i <;> rfl)
      · -- At least one wing > 2.24: pin each wing that is ≤ 2.24 down to 2, then apply hwing_nz!
        let a2 := if y2 ≤ 2.24 then (2 : ℝ) else y2
        let a3 := if y3 ≤ 2.24 then (2 : ℝ) else y3
        let a5 := if y5 ≤ 2.24 then (2 : ℝ) else y5
        let a6 := if y6 ≤ 2.24 then (2 : ℝ) else y6
        have hnz : ¬(a2 = 2 ∧ a3 = 2 ∧ a5 = 2 ∧ a6 = 2) := by
          intro ⟨e2, e3, e5, e6⟩
          apply hall
          refine ⟨?_, ?_, ?_, ?_⟩
          · by_contra hc; simp only [a2, hc, ↓reduceIte] at e2; linarith
          · by_contra hc; simp only [a3, hc, ↓reduceIte] at e3; linarith
          · by_contra hc; simp only [a5, hc, ↓reduceIte] at e5; linarith
          · by_contra hc; simp only [a6, hc, ↓reduceIte] at e6; linarith
        have ha_ok : ∀ (v : ℝ) (hvl : 2 ≤ v) (hvh : v ≤ 2 * hminus),
            (if v ≤ 2.24 then (2 : ℝ) else v) = 2 ∨ (2.24 ≤ (if v ≤ 2.24 then (2 : ℝ) else v) ∧ (if v ≤ 2.24 then (2 : ℝ) else v) ≤ 2 * hminus) := by
          intro v _ hvh; by_cases h : v ≤ 2.24
          · left; simp [h]
          · right; simp only [h, ↓reduceIte]; exact ⟨le_of_not_ge h, hvh⟩
        have ha_rng : ∀ (v : ℝ) (hvl : 2 ≤ v) (hvh : v ≤ 2 * hminus),
            2 ≤ (if v ≤ 2.24 then (2 : ℝ) else v) ∧ (if v ≤ 2.24 then (2 : ℝ) else v) ≤ 2 * hminus := by
          intro v hvl hvh; split_ifs; exact ⟨le_rfl, by linarith [nb17_two_hminus_bounds.1]⟩; exact ⟨hvl, hvh⟩
        have h0 := hwing_nz a2 a3 a5 a6 (ha_ok y2 (by linarith) h2h) (ha_ok y3 h3l h3h) (ha_ok y5 h5l h5h) (ha_ok y6 h6l h6h) hnz
        have hs1 : 0 < restGamma4F cfg (vec6 y1 y2 a3 2 a5 a6) := by
          by_cases h : y2 ≤ 2.24
          · exact hpin_wing 1 (Or.inl rfl) (vec6 y1 y2 a3 2 a5 a6) 2 rfl rfl
              (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, h2h⟩) | (simp only [vec6]; exact ha_rng _ (by assumption) (by assumption)))
              le_rfl (by simp only [vec6]; linarith) h (by convert h0 using 2; funext i; fin_cases i <;> simp [a2, h, vec6])
          · simpa only [a2, h, ↓reduceIte] using h0
        have hs2 : 0 < restGamma4F cfg (vec6 y1 y2 y3 2 a5 a6) := by
          by_cases h : y3 ≤ 2.24
          · exact hpin_wing 2 (Or.inr (Or.inl rfl)) (vec6 y1 y2 y3 2 a5 a6) 2 rfl rfl
              (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, by assumption⟩) | (simp only [vec6]; exact ha_rng _ (by assumption) (by assumption)))
              le_rfl h3l h (by convert hs1 using 2; funext i; fin_cases i <;> simp [a3, h, vec6])
          · simpa only [a3, h, ↓reduceIte] using hs1
        have hs4 : 0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 a6) := by
          by_cases h : y5 ≤ 2.24
          · exact hpin_wing 4 (Or.inr (Or.inr (Or.inl rfl))) (vec6 y1 y2 y3 2 y5 a6) 2 rfl rfl
              (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, by assumption⟩) | (simp only [vec6]; exact ha_rng _ (by assumption) (by assumption)))
              le_rfl h5l h (by convert hs2 using 2; funext i; fin_cases i <;> simp [a5, h, vec6])
          · simpa only [a5, h, ↓reduceIte] using hs2
        by_cases h : y6 ≤ 2.24
        · exact hpin_wing 5 (Or.inr (Or.inr (Or.inr rfl))) (vec6 y1 y2 y3 2 y5 y6) 2 rfl rfl
            (fun i hi0 hi3 => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi0 | exact absurd rfl hi3 | (simp only [vec6]; exact ⟨by linarith, by assumption⟩))
            le_rfl h6l h (by convert hs4 using 2; funext i; fin_cases i <;> simp [a6, h, vec6])
        · simpa only [a6, h, ↓reduceIte] using hs4
    -- Pin y4 ∈ [2, 2.30] down to 2 via iyo_y4slab_d4!
    have hsym_d3 : SymInvariant .v4 (RestTreeGoal [restDerivTarget 3 cfg] [] []) := by
      have hp : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
          ∀ z : Fin 6 → ℝ, RestTreeGoal [restDerivTarget 3 cfg] [] [] (permAct p z) →
            RestTreeGoal [restDerivTarget 3 cfg] [] [] z := fun p hp z hz => by
        rcases hz with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
        · simp only [List.mem_singleton] at hF; subst hF
          exact Or.inl ⟨restDerivTarget 3 cfg, List.mem_singleton.mpr rfl,
            by rwa [restDerivTarget_perm_V4_all 3 cfg p hp (fun i => by rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl) z,
              show p 3 = 3 from by rcases hp with rfl | rfl | rfl <;> rfl] at hFp⟩
        · cases hcg
        · cases ho
      exact ⟨hp cOxIdx1 (Or.inl rfl), hp cOxIdx2 (Or.inr (Or.inl rfl)), hp cOxIdx3 (Or.inr (Or.inr rfl))⟩
    have hd3 : ∀ z : Fin 6 → ℝ, (tBox iyo_y4slab_d4_box).mem z → 0 < restDerivTarget 3 cfg z := fun z hz => by
      have h := restDeriv_tree_sound_any 3 cfg [] [] .v4 iyo_y4slab_d4_box iyo_y4slab_d4_tree iyo_y4slab_d4_ok_any
        (fun h => absurd rfl h)
        (tBox_pos_of_ge2 (fun i => by fin_cases i <;> simp [iyo_y4slab_d4_box, vec6, qrToQ_toR] <;> norm_num))
        (tBox_del_of_tsk (by simp [iyo_y4slab_d4_box, vec6, qrToQ_toR]; try norm_num) (by simp [iyo_y4slab_d4_box, vec6, qrToQ_toR]; try norm_num)
          (fun i _ => by fin_cases i <;> simp [iyo_y4slab_d4_box, vec6, qrToQ_toR] <;> norm_num)
          (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | (simp [iyo_y4slab_d4_box, vec6, qrToQ_toR]; try norm_num)))
        hsym_d3 z hz (fun h => absurd rfl h)
      rcases h with ⟨F, hF, hFp⟩ | ⟨_, hcg, _⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hF; subst hF; exact hFp
      · cases hcg
      · cases ho
    have hpin4 := pin_axis_down_left 3 cfg (c_const := 0) (G := fun _ => False)
      (a := vec6 y1 y2 y3 2 y5 y6) (b := vec6 y1 y2 y3 2.3 y5 y6)
      (fun z hz i => by have hzi := (hz i).1; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] at hzi <;> linarith [two_hplus_eq])
      (fun z hz => dX_box_pos_tsk (by have := (hz 0).1; simp [vec6] at this; linarith [two_hplus_eq])
        (by have := (hz 0).2; simp [vec6] at this; linarith)
        (fun i hi => by have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hi | (simp only [vec6] at hzi; exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩)))
      (fun z hz i => by
        have hzi := hz i
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [cfg, cfgTsk, vec6, Bool.false_eq_true, ↓reduceIte] at hzi ⊢; linarith [two_h0_lt_two_hplus]
        all_goals
          simp only [cfg, cfgTsk, vec6, ↓reduceIte] at hzi ⊢; linarith [two_hminus_lt_two_h0, two_h0_eq])
      (fun _ _ _ h => by cases h) (fun _ _ _ _ _ h => False.elim h)
      (fun z hz hz3 => Or.inl (by
        have hzeq : z = vec6 y1 y2 y3 2 y5 y6 := by
          funext i; fin_cases i
          · exact le_antisymm (hz 0).2 (hz 0).1
          · exact le_antisymm (hz 1).2 (hz 1).1
          · exact le_antisymm (hz 2).2 (hz 2).1
          · exact hz3
          · exact le_antisymm (hz 4).2 (hz 4).1
          · exact le_antisymm (hz 5).2 (hz 5).1
        rw [hzeq, add_zero]; exact hy4eq2))
      (fun z hz _ => Or.inr (Or.inr (hd3 z (fun i => by
        have hzi := hz i; rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [tBox, iyo_y4slab_d4_box, vec6, qrToQ_toR] at hzi ⊢ <;>
          constructor <;> linarith [two_hplus_rat, two_hminus_hi_rat, sqrt8_le_rat]))))
      (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6, h4l, h4le])
    have hpos := hpin4.resolve_right False.elim
    rw [add_zero, cfgTsk_eq] at hpos; exact Or.inl (le_of_lt hpos)

end Kepler.Nli.RestCompact.CloseW1A
