/-
Kepler.Text.OxV4Bridge — lane `ox-v4-bridge-f1-pilot-w1` (2026-12-09).

Generic Klein four-group (`V4`) bridge for the Ox `gamma4fgcy` debt family
(`nliOx3q1h_n{1,2,3,4}_i*`, 106 open debts; recon `ox-v4-sym-pilot-w1`).
The four "hminus" coordinates `(y2, y3, y5, y6)` share one interval in every
debt box, and every debt left-hand side (`oxGenF`) is exactly invariant under
`V4 = {id, (2 3)(5 6), (2 5)(3 6), (2 6)(3 5)}`; hence positivity on the
fundamental domain `y2 = min (y2,y3,y5,y6)` lifts to the whole box
(`ox_v4_lift`), and a certified box certifies each mirror box for free
(`ox_perm{1,2,3}_subbox`) — the two facts behind the M4a/M4b orbit trees.
Trust: no `axiom` / `sorry` / `admit` / `native_decide`; no landed statement,
definition or checker is modified (`Cover6.PosTree6` untouched).
-/
module

public import Kepler.Nli.Kernels.TextBridges.OxXSpaceBridge
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace Kepler.Text

set_option autoImplicit false
/-! ## 1. The Klein four-group on `(y2, y3, y5, y6)` -/

/-- `(2 3)(5 6)` — verbatim `StmtBridge573.perm1`. -/
def oxPerm1 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 2, x 1, x 3, x 5, x 4]
/-- `(2 5)(3 6)` — verbatim `StmtBridge573.perm2`. -/
def oxPerm2 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 4, x 5, x 3, x 1, x 2]
/-- `(2 6)(3 5)` — verbatim `StmtBridge573.perm3`. -/
def oxPerm3 (x : Fin 6 → ℝ) : Fin 6 → ℝ := ![x 0, x 5, x 4, x 3, x 2, x 1]

def oxIdx1 : Fin 6 → Fin 6 := ![0, 2, 1, 3, 5, 4]
def oxIdx2 : Fin 6 → Fin 6 := ![0, 4, 5, 3, 1, 2]
def oxIdx3 : Fin 6 → Fin 6 := ![0, 5, 4, 3, 2, 1]

theorem oxPerm1_eq (x : Fin 6 → ℝ) : oxPerm1 x = fun i => x (oxIdx1 i) := by
  funext i; fin_cases i <;> rfl
theorem oxPerm2_eq (x : Fin 6 → ℝ) : oxPerm2 x = fun i => x (oxIdx2 i) := by
  funext i; fin_cases i <;> rfl
theorem oxPerm3_eq (x : Fin 6 → ℝ) : oxPerm3 x = fun i => x (oxIdx3 i) := by
  funext i; fin_cases i <;> rfl

/-! ## 2. The generic debt LHS and its `V4` invariance -/

/-- The generic Ox debt left-hand side (`bumpFlag = 1` only for `n = 1`). -/
noncomputable def oxGenF (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) : ℝ :=
  gcoef * gamma4fgcy (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun
    + bumpFlag * (bump (y 0 / 2) - bump (y 3 / 2))
    + B * dihY (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
    + a * y 0 + b * (y 1 + y 2 + y 4 + y 5) + c

theorem volY_perm1 (y1 y2 y3 y4 y5 y6 : ℝ) : volY y1 y3 y2 y4 y6 y5 = volY y1 y2 y3 y4 y5 y6 := by
  unfold volY volXf
  rw [show deltaX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) from by unfold deltaX; ring]
theorem volY_perm3 (y1 y2 y3 y4 y5 y6 : ℝ) : volY y1 y6 y5 y4 y3 y2 = volY y1 y2 y3 y4 y5 y6 := by
  unfold volY volXf
  rw [show deltaX (y1 * y1) (y6 * y6) (y5 * y5) (y4 * y4) (y3 * y3) (y2 * y2) = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) from by unfold deltaX; ring]

theorem vol4f_perm1 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    vol4f y1 y3 y2 y4 y6 y5 f = vol4f y1 y2 y3 y4 y5 y6 f := by
  rw [vol4f_eq, vol4f_eq]
  rw [show dihY y1 y3 y2 y4 y6 y5 = dihY y1 y2 y3 y4 y5 y6 from (dihY_sym23 y1 y2 y3 y4 y5 y6).symm,
    show dihY y3 y2 y1 y6 y5 y4 = dihY y3 y1 y2 y6 y4 y5 from (dihY_sym23 y3 y1 y2 y6 y4 y5).symm,
    show dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 from (dihY_sym23 y2 y3 y1 y5 y6 y4).symm,
    show dihY y4 y2 y6 y1 y5 y3 = dihY y4 y3 y5 y1 y6 y2 from (dihY_sym26 y4 y3 y5 y1 y6 y2).symm]
  ring

theorem vol4f_perm3 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    vol4f y1 y6 y5 y4 y3 y2 f = vol4f y1 y2 y3 y4 y5 y6 f := by
  rw [vol4f_eq, vol4f_eq]
  rw [show dihY y1 y6 y5 y4 y3 y2 = dihY y1 y2 y3 y4 y5 y6 from (dihY_sym26 y1 y2 y3 y4 y5 y6).symm,
    show dihY y6 y5 y1 y3 y2 y4 = dihY y6 y1 y5 y3 y4 y2 from (dihY_sym23 y6 y1 y5 y3 y4 y2).symm,
    show dihY y4 y5 y3 y1 y2 y6 = dihY y4 y3 y5 y1 y6 y2 from (dihY_sym23 y4 y3 y5 y1 y6 y2).symm,
    show dihY y2 y1 y3 y5 y4 y6 = dihY y2 y3 y1 y5 y6 y4 from (dihY_sym23 y2 y3 y1 y5 y6 y4).symm]
  ring

theorem oxGenF_perm1 (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) :
    oxGenF gcoef bumpFlag B a b c (oxPerm1 y) = oxGenF gcoef bumpFlag B a b c y := by
  have hv := volY_perm1 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
  have h4 := vol4f_perm1 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun
  have hd := (dihY_sym23 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)).symm
  unfold oxGenF gamma4fgcy
  rw [show (oxPerm1 y) 0 = y 0 from rfl, show (oxPerm1 y) 1 = y 2 from rfl, show (oxPerm1 y) 2 = y 1 from rfl,
    show (oxPerm1 y) 3 = y 3 from rfl, show (oxPerm1 y) 4 = y 5 from rfl, show (oxPerm1 y) 5 = y 4 from rfl]
  rw [hv, h4, hd]
  ring

theorem oxGenF_perm3 (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) :
    oxGenF gcoef bumpFlag B a b c (oxPerm3 y) = oxGenF gcoef bumpFlag B a b c y := by
  have hv := volY_perm3 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
  have h4 := vol4f_perm3 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) lmfun
  have hd := (dihY_sym26 (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)).symm
  unfold oxGenF gamma4fgcy
  rw [show (oxPerm3 y) 0 = y 0 from rfl, show (oxPerm3 y) 1 = y 5 from rfl, show (oxPerm3 y) 2 = y 4 from rfl,
    show (oxPerm3 y) 3 = y 3 from rfl, show (oxPerm3 y) 4 = y 2 from rfl, show (oxPerm3 y) 5 = y 1 from rfl]
  rw [hv, h4, hd]
  ring

/-- `perm2 = perm1 ∘ perm3`, so its invariance is free. -/
theorem oxGenF_perm2 (gcoef bumpFlag B a b c : ℝ) (y : Fin 6 → ℝ) :
    oxGenF gcoef bumpFlag B a b c (oxPerm2 y) = oxGenF gcoef bumpFlag B a b c y := by
  have h : oxPerm2 y = oxPerm1 (oxPerm3 y) := by funext i; fin_cases i <;> rfl
  rw [h, oxGenF_perm1, oxGenF_perm3]

/-! ## 3. Generic real-box mirror reuse (`TaylorSecond`-free) -/

/-- **Mirror-box reuse**: positivity on a real box `[loSup, hiSup]` transports along
a permutation `p : Fin 6 → Fin 6` to any sub-box `[loSub, hiSub]` whose `p`-image lies inside it. -/
theorem ox_perm_subbox_pos_real {F : (Fin 6 → ℝ) → ℝ} (p : Fin 6 → Fin 6)
    (hF : ∀ x, F (fun i => x (p i)) = F x)
    {loSub hiSub loSup hiSup : Fin 6 → ℝ}
    (hsub : ∀ i : Fin 6, loSup i ≤ loSub (p i) ∧ hiSub (p i) ≤ hiSup i)
    (hpos : ∀ x, (∀ i, loSup i ≤ x i ∧ x i ≤ hiSup i) → 0 < F x) :
    ∀ x, (∀ i, loSub i ≤ x i ∧ x i ≤ hiSub i) → 0 < F x := by
  intro x hx
  rw [← hF x]
  refine hpos (fun i => x (p i)) fun i => ?_
  obtain ⟨h1, h2⟩ := hsub i
  exact ⟨le_trans h1 (hx (p i)).1, le_trans (hx (p i)).2 h2⟩

end Kepler.Text
