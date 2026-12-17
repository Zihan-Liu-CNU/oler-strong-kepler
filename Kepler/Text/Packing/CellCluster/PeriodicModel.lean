module

public import Kepler.Text.Fan.Polytope
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Periodic Cell-Cluster Model (`TARJJUW`, `OXLZLEZ1`, `OXLZLEZ2`)

Defines the periodic cell-cluster model `CcV11` and `weakly_saturated`, proves the
periodicity toolkit (`periodic_nk`, `periodic_mod`, `MOD_INJ1_ALT`, `periodic_sum`),
and establishes the main estimate `GRHIDFA_concl` (Flyspeck `OXLZLEZ2`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text

open Kepler.Geom Set Classical
open scoped BigOperators

/-! ## Section 1: Public Definitions (`TARJJUW` / `OXLZLEZ1`) -/

/-- HOL `weakly_saturated` (`TARJJUW.hl:21-25`). -/
def weakly_saturated (V : Set V3) (r r' : ℝ) : Prop :=
  ∀ v : V3, 2 ≤ dist (0 : V3) v → dist (0 : V3) v ≤ r' →
    ∃ u : V3, u ∈ V ∧ u ≠ 0 ∧ dist u v < r

/-- HOL `cc_eps` (`OXLZLEZ1.hl:23`). -/
def cc_eps : ℝ := 0.0057

/-- Flyspeck constant `a_spine5` (`sphere.hl:632`). -/
def a_spine5 : ℝ := 0.0560305

/-- Flyspeck constant `b_spine5` (`sphere.hl:634`). -/
def b_spine5 : ℝ := -0.0445813

/-- HOL type `cc_v11` (`OXLZLEZ1.hl:25-27`). -/
structure CcV11 where
  ccReals : List (ℕ → ℝ)
  ccBools : List (ℕ → Prop)
  ccCard : ℕ

def pair_of_cc_v11 (cc : CcV11) : List (ℕ → ℝ) × (List (ℕ → Prop) × ℕ) :=
  (cc.ccReals, cc.ccBools, cc.ccCard)

def cc_real_v11 (cc : CcV11) : List (ℕ → ℝ) := (pair_of_cc_v11 cc).1
def cc_bool_v11 (cc : CcV11) : List (ℕ → Prop) := (pair_of_cc_v11 cc).2.1
def cc_card_v11 (cc : CcV11) : ℕ := (pair_of_cc_v11 cc).2.2

def cc_azim_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 0 (fun _ => 0) i
def cc_gg_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 1 (fun _ => 0) i
def cc_gg3a_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 2 (fun _ => 0) i
def cc_gg3b_v11 (cc : CcV11) (i : ℕ) : ℝ := (cc_real_v11 cc).getD 3 (fun _ => 0) i

def cc_subcrit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 0 (fun _ => False) i
def cc_crit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 1 (fun _ => False) i
def cc_supercrit_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 2 (fun _ => False) i
def cc_small_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 3 (fun _ => False) i
def cc_small_eta_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 4 (fun _ => False) i
def cc_4cell_v11 (cc : CcV11) (i : ℕ) : Prop := (cc_bool_v11 cc).getD 5 (fun _ => False) i

def cc_hassmall_v11 (cc : CcV11) (i : ℕ) : Prop :=
  cc_small_v11 cc i ∧ cc_small_v11 cc (i + 1)

def cc_qu_v11 (cc : CcV11) (i : ℕ) : Prop :=
  cc_hassmall_v11 cc i ∧ cc_4cell_v11 cc i ∧ cc_subcrit_v11 cc i

def cc_qx_v11 (cc : CcV11) (i : ℕ) : Prop := cc_4cell_v11 cc i ∧ ¬cc_qu_v11 cc i
def cc_qy_v11 (cc : CcV11) (i : ℕ) : Prop := ¬cc_4cell_v11 cc i

/-- HOL `periodic` (`OXLZLEZ1.hl:59`). -/
def periodic {α : Type*} (f : ℕ → α) (n : ℕ) : Prop := ∀ i, f (i + n) = f i

def cc_bool_model_v11 (cc : CcV11) : Prop :=
  cc_card_v11 cc ≠ 0 ∧
  periodic (cc_subcrit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_crit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_supercrit_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_small_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_small_eta_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_4cell_v11 cc) (cc_card_v11 cc) ∧
  (∀ i, ¬(cc_crit_v11 cc i ∧ cc_supercrit_v11 cc i)) ∧
  (∀ i, ¬(cc_crit_v11 cc i ∧ cc_subcrit_v11 cc i)) ∧
  (∀ i, ¬(cc_supercrit_v11 cc i ∧ cc_subcrit_v11 cc i)) ∧
  (∀ i, cc_4cell_v11 cc i → cc_crit_v11 cc i ∨ cc_subcrit_v11 cc i ∨ cc_supercrit_v11 cc i) ∧
  (∀ i, cc_small_eta_v11 cc i → cc_small_v11 cc i)

def cc_bool_prep_v11 (cc : CcV11) : Prop := ∀ i, cc_qy_v11 cc i → ¬cc_qy_v11 cc (i + 1)

def cc_real_model_v11 (cc : CcV11) : Prop :=
  periodic (cc_azim_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg3a_v11 cc) (cc_card_v11 cc) ∧
  periodic (cc_gg3b_v11 cc) (cc_card_v11 cc) ∧
  (∀ i, (0.606 : ℝ) ≤ cc_azim_v11 cc i) ∧
  (∀ i, cc_4cell_v11 cc i → cc_azim_v11 cc i < 2.8) ∧
  (∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_azim_v11 cc i = 2 * Real.pi) ∧
  ((cc_card_v11 cc = 4 ∧ ∃ i, cc_4cell_v11 cc i ∧ cc_crit_v11 cc i ∧
      cc_qu_v11 cc (i + 1) ∧ cc_qu_v11 cc (i + 2) ∧ cc_qu_v11 cc (i + 3)) →
    (0 : ℝ) ≤ ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → -cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ ¬cc_small_eta_v11 cc i → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ ¬cc_small_eta_v11 cc (i + 1) → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i ∧ cc_qy_v11 cc (i + 1) →
    (0 : ℝ) ≤ cc_gg_v11 cc i + cc_gg3a_v11 cc (i + 1)) ∧
  (∀ i, cc_qu_v11 cc (i + 1) ∧ cc_qy_v11 cc i →
    (0 : ℝ) ≤ cc_gg3b_v11 cc i + cc_gg_v11 cc (i + 1)) ∧
  (∀ i, cc_4cell_v11 cc i → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (-0.0659 : ℝ) + 0.042 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (-0.0142852 : ℝ) + 0.00609451 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qu_v11 cc i → (0.161517 : ℝ) - 0.119482 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i → (0 : ℝ) ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ 2.3 < cc_azim_v11 cc i → cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i ∧ cc_qy_v11 cc (i + 1) →
    cc_eps ≤ cc_gg_v11 cc i + cc_gg3a_v11 cc (i + 1)) ∧
  (∀ i, cc_qx_v11 cc (i + 1) ∧ cc_hassmall_v11 cc (i + 1) ∧ cc_qy_v11 cc i →
    cc_eps ≤ cc_gg3b_v11 cc i + cc_gg_v11 cc (i + 1)) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_small_v11 cc i ∧ ¬cc_small_v11 cc (i + 1) →
    cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_small_v11 cc (i + 1) ∧ ¬cc_small_v11 cc i →
    cc_eps ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i →
    (0.213849 : ℝ) - 0.119482 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qx_v11 cc i ∧ cc_hassmall_v11 cc i ∧ cc_supercrit_v11 cc i →
    (0.00457511 : ℝ) + 0.00609451 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → cc_gg3a_v11 cc i + cc_gg3b_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0 : ℝ) ≤ cc_gg3a_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0 : ℝ) ≤ cc_gg3b_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i → (0.008 : ℝ) * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ ¬cc_small_eta_v11 cc (i + 1) ∧
    cc_azim_v11 cc i < 1.074 → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ ¬cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) ∧
    cc_azim_v11 cc i < 1.074 → a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) →
    a_spine5 + b_spine5 * cc_azim_v11 cc i ≤ cc_gg_v11 cc i) ∧
  (∀ i, cc_qy_v11 cc i ∧ cc_small_eta_v11 cc i ∧ cc_small_eta_v11 cc (i + 1) ∧
    (1.946 : ℝ) ≤ cc_azim_v11 cc i ∧ cc_azim_v11 cc i ≤ 2.089 →
    (3 : ℝ) * cc_eps ≤ cc_gg_v11 cc i)

/-! ## Section 2: Periodicity Toolkit -/

theorem periodic_nk {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (_hn : 0 < n)
    (i k : ℕ) : f (i + k * n) = f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact (h (i + k * n)).trans ih

theorem periodic_mod {α : Type*} {f : ℕ → α} {n : ℕ} (h : periodic f n) (hn : n ≠ 0)
    (m : ℕ) : f m = f (m % n) := by
  have h2 : m % n + m / n * n = m := by rw [Nat.mul_comm]; exact Nat.mod_add_div m n
  calc f m = f (m % n + m / n * n) := by rw [h2]
    _ = f (m % n) := periodic_nk h (Nat.pos_of_ne_zero hn) (m % n) (m / n)

theorem MOD_INJ1_ALT {k n : ℕ} (hn : n ≠ 0) (hk : k < n) (hk0 : k ≠ 0) (x : ℕ) :
    x % n ≠ (x + k) % n := by
  intro h
  have hxm : x % n < n := Nat.mod_lt x (Nat.pos_of_ne_zero hn)
  rw [Nat.add_mod, Nat.mod_eq_of_lt hk] at h
  rcases Nat.lt_or_ge (x % n + k) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hsplit : x % n + k = (x % n + k - n) + n := by omega
    rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x % n + k - n < n)] at h
    exact hk0 (by omega)

theorem periodic_sum {f : ℕ → ℝ} {n : ℕ} (h : periodic f n) (hn : n ≠ 0) (i : ℕ) :
    ∑ x ∈ Finset.Icc i (n - 1 + i), f x = ∑ x ∈ Finset.range n, f x := by
  induction i with
  | zero => rw [Nat.add_zero, ← Nat.range_eq_Icc_zero_sub_one n hn]
  | succ i ih =>
    have heq : n - 1 + (i + 1) = n + i := by omega
    rw [heq]
    have hIcc : Finset.Icc i (n + i) = insert i (Finset.Icc (i + 1) (n + i)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit : ∑ x ∈ Finset.Icc i (n + i), f x =
        f i + ∑ x ∈ Finset.Icc (i + 1) (n + i), f x := by
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hA : ∑ x ∈ Finset.Icc i (n + i), f x =
        ∑ x ∈ Finset.Icc i (n - 1 + i), f x + f (n + i) := by
      have heq2 : n - 1 + i + 1 = n + i := by omega
      rw [← heq2]; exact Finset.sum_Icc_succ_top (show i ≤ n - 1 + i + 1 by omega) f
    have hper : f (n + i) = f i := by rw [Nat.add_comm]; exact h i
    linarith

/-! ## Section 3: Direct Proof of `GRHIDFA_concl` (HOL `OXLZLEZ2`) -/

private lemma periodic_sum_shift {f : ℕ → ℝ} {n : ℕ} (h : periodic f n) (hn : n ≠ 0) (k : ℕ) :
    ∑ i ∈ Finset.range n, f (k + i) = ∑ i ∈ Finset.range n, f i := by
  have h1 := periodic_sum h hn k
  rw [← h1]
  refine Finset.sum_bij (fun i _ => k + i)
    (fun i hi => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
    (fun _ _ _ _ heq => by omega)
    (fun y hy => ⟨y - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hy; omega),
      by have := Finset.mem_Icc.mp hy; omega⟩)
    (fun _ _ => rfl)

private lemma sum_range_3 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 3, f i = f 0 + f 1 + f 2 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_4 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 4, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_5 (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Finset.sum_range_succ]

private lemma pi_two_bounds : (6.283184 : ℝ) < 2 * Real.pi ∧ 2 * Real.pi < 6.283186 :=
  ⟨by linarith [Real.pi_gt_d6], by linarith [Real.pi_lt_d6]⟩

/-- HOL `GRHIDFA_concl` (`OXLZLEZ1.hl:173-174`): a periodic cell-cluster model
cannot have negative total `cc_gg_v11`. -/
theorem GRHIDFA_concl (cc : CcV11) (hb : cc_bool_model_v11 cc) (hp : cc_bool_prep_v11 cc)
    (hr : cc_real_model_v11 cc)
    (hsum_icc : ∑ i ∈ Finset.Icc 0 (cc_card_v11 cc - 1), cc_gg_v11 cc i < (0 : ℝ)) :
    False := by
  classical
  -- Unpack model fields once.
  obtain ⟨hn0, hp_sub, hp_cr, hp_sup, hp_sm, hp_sme, hp_c4,
    h_cr_sup, h_cr_sub, h_sup_sub, h_c4_tri, h_sme_sm⟩ := hb
  obtain ⟨hp_az, hp_gg, hp_g3a, hp_g3b,
    h_az_lo, h_az_hi, h_az_sum_icc, h_dcase,
    h_qu_lo, h_qu_nsme0, h_qu_nsme1, h_qu_qy, h_qy_qu,
    h_c4_sp, h_qu_042, h_qu_006, h_qu_119,
    h_qx_nn, h_qx_23, h_qx_qy, h_qy_qx, h_qx_sm0, h_qx_sm1,
    h_qx_119, h_qx_sup,
    h_qy_3ab, h_qy_3a_nn, h_qy_3b_nn, h_qy_008,
    h_qy_sp1, h_qy_sp2, h_qy_sp3, h_qy_3eps⟩ := hr
  set n := cc_card_v11 cc
  set az := cc_azim_v11 cc
  set gg := cc_gg_v11 cc
  set g3a := cc_gg3a_v11 cc
  set g3b := cc_gg3b_v11 cc
  set c4 := cc_4cell_v11 cc
  set qu := cc_qu_v11 cc
  set qx := cc_qx_v11 cc
  set qy := cc_qy_v11 cc
  set sm := cc_small_v11 cc
  set sme := cc_small_eta_v11 cc
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hIcc_eq : Finset.Icc 0 (n - 1) = Finset.range n := (Nat.range_eq_Icc_zero_sub_one n hn0).symm
  have hsum : ∑ i ∈ Finset.range n, gg i < 0 := by rwa [← hIcc_eq]
  have haz_sum : ∑ i ∈ Finset.range n, az i = 2 * Real.pi := by rwa [← hIcc_eq]
  have hpi := pi_two_bounds
  -- Periodicity of derived predicates.
  have hp_qy : periodic qy n := fun i => congrArg Not (hp_c4 i)
  have hp_qu : periodic qu n := fun i => by
    change ((sm (i + n) ∧ sm (i + n + 1)) ∧ c4 (i + n) ∧ cc_subcrit_v11 cc (i + n)) =
      ((sm i ∧ sm (i + 1)) ∧ c4 i ∧ cc_subcrit_v11 cc i)
    rw [Nat.add_right_comm, hp_sm i, hp_sm (i + 1), hp_c4 i, hp_sub i]
  have hp_qx : periodic qx n := fun i => by
    change (c4 (i + n) ∧ ¬qu (i + n)) = (c4 i ∧ ¬qu i)
    rw [hp_c4 i, hp_qu i]
  -- Basic lower bounds on `gg i`.
  have hqy_nn : ∀ i, qy i → 0 ≤ gg i := fun i h => by linarith [h_qy_008 i h, h_az_lo i]
  have hgg_ge : ∀ i, -cc_eps ≤ gg i := fun i => by
    by_cases h4 : c4 i
    · by_cases hq : qu i
      · exact h_qu_lo i hq
      · linarith [h_qx_nn i ⟨h4, hq⟩, show (0 : ℝ) < cc_eps by norm_num [cc_eps]]
    · linarith [hqy_nn i h4, show (0 : ℝ) < cc_eps by norm_num [cc_eps]]
  -- Shifted-sum helpers for `gg` and `az`.
  have hsum_shift : ∀ k, ∑ i ∈ Finset.range n, gg (k + i) < 0 := fun k => by
    rw [periodic_sum_shift hp_gg hn0 k]; exact hsum
  have haz_shift : ∀ k, ∑ i ∈ Finset.range n, az (k + i) = 2 * Real.pi := fun k => by
    rw [periodic_sum_shift hp_az hn0 k]; exact haz_sum
  -- Step 1: Charge redistribution proves an isolated `qu i0` with `c4 (i0 + 1)` and `c4 (i0 + n - 1)`.
  have hex_iso : ∃ i0, qu i0 ∧ gg i0 < 0 ∧ c4 (i0 + 1) ∧ c4 (i0 + n - 1) := by
    let chg : ℕ → ℝ := fun i =>
      if qy i then gg i - g3a i - g3b i
      else gg i + (if qy (i + 1) then g3a (i + 1) else 0) +
        (if qy (i + n - 1) then g3b (i + n - 1) else 0)
    have hchg_sum : ∑ i ∈ Finset.range n, chg i = ∑ i ∈ Finset.range n, gg i := by
      let fA : ℕ → ℝ := fun i => if qy i then g3a i else 0
      let fB : ℕ → ℝ := fun i => if qy i then g3b i else 0
      have hp_fA : periodic fA n := fun i => by simp only [fA, hp_qy i, hp_g3a i]
      have hp_fB : periodic fB n := fun i => by simp only [fB, hp_qy i, hp_g3b i]
      have hterm : ∀ i, chg i = gg i + fA (i + 1) - fA i + fB (i + n - 1) - fB i := by
        intro i
        by_cases hy : qy i
        · have hy1 : ¬qy (i + 1) := hp i hy
          have hyp : ¬qy (i + n - 1) := fun h => hp (i + n - 1) h (by
            change qy (i + n - 1 + 1)
            have : i + n - 1 + 1 = i + n := by omega
            rw [this, hp_qy i]; exact hy)
          simp only [chg, fA, fB, if_pos hy, if_neg hy1, if_neg hyp]; ring
        · simp only [chg, fA, fB, if_neg hy]; ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hA_eq : ∑ i ∈ Finset.range n, fA (i + 1) = ∑ i ∈ Finset.range n, fA i := by
        simpa only [add_comm _ 1] using periodic_sum_shift hp_fA hn0 1
      have hB_eq : ∑ i ∈ Finset.range n, fB (i + n - 1) = ∑ i ∈ Finset.range n, fB i := by
        have h1 : ∀ i, fB (i + n - 1) = fB ((n - 1) + i) := fun i => by congr 1; omega
        simp only [h1]; exact periodic_sum_shift hp_fB hn0 (n - 1)
      linarith
    have hex_neg : ∃ i0 ∈ Finset.range n, chg i0 < 0 := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_nonneg hall]
    obtain ⟨i0, _, hneg⟩ := hex_neg
    by_cases hy : qy i0
    · simp only [chg, if_pos hy] at hneg; linarith [h_qy_3ab i0 hy]
    · simp only [chg, if_neg hy] at hneg
      have h4 : c4 i0 := by unfold qy cc_qy_v11 at hy; push Not at hy; exact hy
      have hqu : qu i0 := by
        by_contra hnq
        have h1 : 0 ≤ (if qy (i0 + 1) then g3a (i0 + 1) else 0) := by
          split <;> [exact h_qy_3a_nn _ ‹_›; exact le_rfl]
        have h2 : 0 ≤ (if qy (i0 + n - 1) then g3b (i0 + n - 1) else 0) := by
          split <;> [exact h_qy_3b_nn _ ‹_›; exact le_rfl]
        linarith [h_qx_nn i0 ⟨h4, hnq⟩]
      have hc4_next : c4 (i0 + 1) := by
        by_contra hy1
        have h2 : 0 ≤ (if qy (i0 + n - 1) then g3b (i0 + n - 1) else 0) := by
          split <;> [exact h_qy_3b_nn _ ‹_›; exact le_rfl]
        simp only [if_pos (show qy (i0 + 1) from hy1)] at hneg
        linarith [h_qu_qy i0 ⟨hqu, hy1⟩]
      have hc4_prev : c4 (i0 + n - 1) := by
        by_contra hyp
        have h1 : 0 ≤ (if qy (i0 + 1) then g3a (i0 + 1) else 0) := by
          split <;> [exact h_qy_3a_nn _ ‹_›; exact le_rfl]
        simp only [if_pos (show qy (i0 + n - 1) from hyp)] at hneg
        have hqu' : qu (i0 + n - 1 + 1) := by
          rw [show i0 + n - 1 + 1 = i0 + n by omega, hp_qu i0]; exact hqu
        have hgg_eq : gg (i0 + n - 1 + 1) = gg i0 := by
          rw [show i0 + n - 1 + 1 = i0 + n by omega, hp_gg i0]
        linarith [h_qy_qu (i0 + n - 1) ⟨hqu', hyp⟩]
      simp only [if_neg (show ¬qy (i0 + 1) from not_not.mpr hc4_next),
        if_neg (show ¬qy (i0 + n - 1) from not_not.mpr hc4_prev), add_zero] at hneg
      exact ⟨i0, hqu, hneg, hc4_next, hc4_prev⟩
  obtain ⟨i0, hqu0, hgg0_neg, hc4_next0, hc4_prev0⟩ := hex_iso
  -- Step 2: `3 ≤ n` (from `az < 2.8` on `c4` and `∑ az = 2π`).
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn12 : n = 1 ∨ n = 2 := by omega
    rcases hn12 with hn1 | hn2
    · have h1 := haz_shift i0
      rw [hn1, Finset.sum_range_one, add_zero] at h1
      linarith [h_az_hi i0 hqu0.2.1, hpi.1]
    · have h1 := haz_shift i0
      rw [hn2, Finset.sum_range_succ, Finset.sum_range_one, add_zero] at h1
      linarith [h_az_hi i0 hqu0.2.1, h_az_hi (i0 + 1) hc4_next0, hpi.1]
  -- Step 3: `3 ≤ #{c4} ≤ 4` and `#{qy} ≤ 1`, hence `n ∈ {3, 4, 5}`!
  let S4 := (Finset.range n).filter c4
  let Sy := (Finset.range n).filter qy
  have hS4_Sy_card : S4.card + Sy.card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := c4)
    simpa only [S4, Sy, qy, cc_qy_v11, Finset.card_range] using this
  have hS4_ge3 : 3 ≤ S4.card := by
    have hm0 : i0 % n ∈ S4 := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_c4 hn0]; exact hqu0.2.1⟩
    have hm1 : (i0 + 1) % n ∈ S4 := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_c4 hn0]; exact hc4_next0⟩
    have hm2 : (i0 + n - 1) % n ∈ S4 := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_c4 hn0]; exact hc4_prev0⟩
    have hne01 : i0 % n ≠ (i0 + 1) % n := MOD_INJ1_ALT hn0 (by omega) (by omega) i0
    have hne02 : i0 % n ≠ (i0 + n - 1) % n := by
      rw [show i0 + n - 1 = i0 + (n - 1) by omega]; exact MOD_INJ1_ALT hn0 (by omega) (by omega) i0
    have hne12 : (i0 + 1) % n ≠ (i0 + n - 1) % n := by
      have h := MOD_INJ1_ALT hn0 (show n - 2 < n by omega) (by omega) (i0 + 1)
      rwa [show i0 + 1 + (n - 2) = i0 + n - 1 by omega] at h
    have hsub : ({i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} : Finset ℕ) ⊆ S4 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    calc 3 = ({i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} : Finset ℕ).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne12]
          · simp [hne01, hne02]
      _ ≤ S4.card := Finset.card_le_card hsub
  -- Linear spine bound: `0 > S4.card * a_spine5 + b_spine5 * (2π) + (0.008 - b_spine5) * ∑_{Sy} az`!
  have hspine_ineq : (S4.card : ℝ) * a_spine5 + b_spine5 * (2 * Real.pi) +
      (0.008 - b_spine5) * (∑ i ∈ Sy, az i) < 0 := by
    have hsplit_gg : ∑ i ∈ Finset.range n, gg i = (∑ i ∈ S4, gg i) + (∑ i ∈ Sy, gg i) := by
      simpa only [S4, Sy, qy, cc_qy_v11] using
        (Finset.sum_filter_add_sum_filter_not (Finset.range n) c4 gg).symm
    have hsplit_az : ∑ i ∈ Finset.range n, az i = (∑ i ∈ S4, az i) + (∑ i ∈ Sy, az i) := by
      simpa only [S4, Sy, qy, cc_qy_v11] using
        (Finset.sum_filter_add_sum_filter_not (Finset.range n) c4 az).symm
    have h4_le : (S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, az i) ≤ ∑ i ∈ S4, gg i := by
      calc (S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, az i)
          = ∑ i ∈ S4, (a_spine5 + b_spine5 * az i) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ ≤ ∑ i ∈ S4, gg i := Finset.sum_le_sum fun i hi => h_c4_sp i (Finset.mem_filter.mp hi).2
    have hy_le : (0.008 : ℝ) * (∑ i ∈ Sy, az i) ≤ ∑ i ∈ Sy, gg i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => h_qy_008 i (Finset.mem_filter.mp hi).2
    have hlin : (S4.card : ℝ) * a_spine5 + b_spine5 * (2 * Real.pi) +
        (0.008 - b_spine5) * (∑ i ∈ Sy, az i) =
        ((S4.card : ℝ) * a_spine5 + b_spine5 * (∑ i ∈ S4, az i)) +
        0.008 * (∑ i ∈ Sy, az i) := by
      rw [← haz_sum, hsplit_az]; ring
    linarith [hsum, hsplit_gg, h4_le, hy_le]
  have hSy_az_ge : (Sy.card : ℝ) * 0.606 ≤ ∑ i ∈ Sy, az i := by
    calc (Sy.card : ℝ) * 0.606 = ∑ _i ∈ Sy, (0.606 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Sy, az i := Finset.sum_le_sum fun i _ => h_az_lo i
  have hS4_le4 : S4.card ≤ 4 := by
    by_contra hge5
    have h5 : (5 : ℝ) ≤ (S4.card : ℝ) := by exact_mod_cast (show 5 ≤ S4.card by omega)
    have hSy_nn : 0 ≤ ∑ i ∈ Sy, az i := Finset.sum_nonneg fun i _ => by linarith [h_az_lo i]
    norm_num [a_spine5, b_spine5] at hspine_ineq
    nlinarith [hpi.2]
  have hSy_le1 : Sy.card ≤ 1 := by
    by_contra hge2
    have h2 : (2 : ℝ) ≤ (Sy.card : ℝ) := by exact_mod_cast (show 2 ≤ Sy.card by omega)
    rcases (show S4.card = 3 ∨ S4.card = 4 by omega) with h3 | h4
    · -- If `S4.card = 3` and `Sy.card ≥ 2`, then `{i0, i0+1, i0+n-1} mod n` exhausts `S4`,
      -- so `i0 + 2` and `i0 + 3` are adjacent `qy`s, contradicting `hp`!
      have hn5 : 5 ≤ n := by omega
      have hS4_eq : S4 = {i0 % n, (i0 + 1) % n, (i0 + n - 1) % n} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
              by rw [← periodic_mod hp_c4 hn0]; exact hqu0.2.1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
              by rw [← periodic_mod hp_c4 hn0]; exact hc4_next0⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
              by rw [← periodic_mod hp_c4 hn0]; exact hc4_prev0⟩
        · have hne01 : i0 % n ≠ (i0 + 1) % n := MOD_INJ1_ALT hn0 (by omega) (by omega) i0
          have hne02 : i0 % n ≠ (i0 + n - 1) % n := by
            rw [show i0 + n - 1 = i0 + (n - 1) by omega]; exact MOD_INJ1_ALT hn0 (by omega) (by omega) i0
          have hne12 : (i0 + 1) % n ≠ (i0 + n - 1) % n := by
            have h := MOD_INJ1_ALT hn0 (show n - 2 < n by omega) (by omega) (i0 + 1)
            rwa [show i0 + 1 + (n - 2) = i0 + n - 1 by omega] at h
          rw [h3, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne12]
          · simp [hne01, hne02]
      have hqy_of : ∀ k, 2 ≤ k → k ≤ n - 2 → qy (i0 + k) := fun k hk1 hk2 hc => by
        have hmem : (i0 + k) % n ∈ S4 := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_c4 hn0]; exact hc⟩
        rw [hS4_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · exact MOD_INJ1_ALT hn0 (by omega : k < n) (by omega) i0 h.symm
        · have h' := MOD_INJ1_ALT hn0 (show k - 1 < n by omega) (by omega) (i0 + 1)
          rw [show i0 + 1 + (k - 1) = i0 + k by omega] at h'; exact h' h.symm
        · have h' := MOD_INJ1_ALT hn0 (show n - 1 - k < n by omega) (by omega) (i0 + k)
          rw [show i0 + k + (n - 1 - k) = i0 + n - 1 by omega] at h'; exact h' h
      exact hp (i0 + 2) (hqy_of 2 (by omega) (by omega)) (hqy_of 3 (by omega) (by omega))
    · have h4r : (S4.card : ℝ) = 4 := by exact_mod_cast h4
      rw [h4r] at hspine_ineq
      norm_num [a_spine5, b_spine5] at hspine_ineq
      nlinarith [hpi.2, hSy_az_ge]
  -- Helper: at a `qy k` flanked by `c4`, if `sm (k + 2)` and `¬sme (k + 1)` then `g3b k + gg (k + 1) ≥ cc_eps`.
  have hright_eps : ∀ k, qy k → c4 (k + 1) → sm (k + 2) → ¬sme (k + 1) →
      cc_eps ≤ g3b k + gg (k + 1) := by
    intro k hy hc4 hsm2 hnsme1
    by_cases hqu1 : qu (k + 1)
    · linarith [h_qu_nsme0 (k + 1) ⟨hqu1, hnsme1⟩, h_qy_3b_nn k hy]
    · have hqx1 : qx (k + 1) := ⟨hc4, hqu1⟩
      by_cases hsm1 : sm (k + 1)
      · exact h_qy_qx k ⟨hqx1, ⟨hsm1, hsm2⟩, hy⟩
      · linarith [h_qx_sm1 (k + 1) ⟨hqx1, hsm2, hsm1⟩, h_qy_3b_nn k hy]
  -- Symmetric helper on the left of `qy (k + m)`: if `sm (k + m - 1)` and `¬sme (k + m)` then `gg (k + m - 1) + g3a (k + m) ≥ cc_eps`.
  have hleft_eps : ∀ j, c4 j → qy (j + 1) → sm j → ¬sme (j + 1) →
      cc_eps ≤ gg j + g3a (j + 1) := by
    intro j hc4 hy hsm0 hnsme1
    by_cases hqu0' : qu j
    · linarith [h_qu_nsme1 j ⟨hqu0', hnsme1⟩, h_qy_3a_nn (j + 1) hy]
    · have hqx0' : qx j := ⟨hc4, hqu0'⟩
      by_cases hsm1 : sm (j + 1)
      · exact h_qx_qy j ⟨hqx0', ⟨hsm0, hsm1⟩, hy⟩
      · linarith [h_qx_sm0 j ⟨hqx0', hsm0, hsm1⟩, h_qy_3a_nn (j + 1) hy]
  -- Now dispatch the 4 finite cases `(S4.card, Sy.card) ∈ {(4,1), (3,1), (4,0), (3,0)}`!
  rcases (show (S4.card = 4 ∧ Sy.card = 1) ∨ (S4.card = 3 ∧ Sy.card = 1) ∨
      (S4.card = 4 ∧ Sy.card = 0) ∨ (S4.card = 3 ∧ Sy.card = 0) by omega) with
    ⟨h4, h1⟩ | ⟨h3, h1⟩ | ⟨h4, h0⟩ | ⟨h3, h0⟩
  · -- Case A: `n = 5`, `S4.card = 4`, `Sy.card = 1`. Shift so `qy k` is at index `k`.
    have hn5 : n = 5 := by omega
    obtain ⟨k, hkSy⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
    have hqy_k : qy k := (Finset.mem_filter.mp hkSy).2
    have hSy_eq : Sy = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hkSy, fun x hx => by
      by_contra hne
      have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hkSy⟩)
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; omega⟩
    have hc4_off : ∀ d, 1 ≤ d → d ≤ 4 → c4 (k + d) := fun d hd1 hd4 => by
      by_contra hqy'
      have hmem : (k + d) % n ∈ Sy := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_qy hn0]; exact hqy'⟩
      rw [hSy_eq, Finset.mem_singleton] at hmem
      have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hkSy).1
      have hmod : k % n = (k + d) % n := by rw [Nat.mod_eq_of_lt hklt]; exact hmem.symm
      exact MOD_INJ1_ALT hn0 (by omega : d < n) (by omega) k hmod
    have h5gg := hsum_shift k; rw [hn5, sum_range_5] at h5gg
    have h5az := haz_shift k; rw [hn5, sum_range_5] at h5az
    -- First: `az k < 1.074` (otherwise spine bound contradicts `h5gg < 0`).
    have haz_lt : az k < 1.074 := by
      by_contra hge; push Not at hge
      have h4r : (S4.card : ℝ) = 4 := by exact_mod_cast h4
      have hSy_az : ∑ i ∈ Sy, az i = az k := by rw [hSy_eq, Finset.sum_singleton]
      rw [h4r, hSy_az] at hspine_ineq
      norm_num [a_spine5, b_spine5] at hspine_ineq
      nlinarith [hpi.2]
    -- Second: `¬sme k ∧ ¬sme (k + 1)` (otherwise `a_spine5 + b_spine5 * az k ≤ gg k`, killing `n = 5`!).
    have hno_sp : ¬(a_spine5 + b_spine5 * az k ≤ gg k) := fun hsp0 => by
      have h1' := h_c4_sp (k + 1) (hc4_off 1 (by omega) (by omega))
      have h2' := h_c4_sp (k + 2) (hc4_off 2 (by omega) (by omega))
      have h3' := h_c4_sp (k + 3) (hc4_off 3 (by omega) (by omega))
      have h4' := h_c4_sp (k + 4) (hc4_off 4 (by omega) (by omega))
      simp only [add_zero] at h5gg h5az
      norm_num [a_spine5, b_spine5] at hsp0 h1' h2' h3' h4'
      linarith [hpi.2]
    have hnsme0 : ¬sme k := fun h0' => hno_sp (by
      by_cases h1' : sme (k + 1)
      · exact h_qy_sp3 k ⟨hqy_k, h0', h1'⟩
      · exact h_qy_sp1 k ⟨hqy_k, h0', h1', haz_lt⟩)
    have hnsme1 : ¬sme (k + 1) := fun h1' => hno_sp (h_qy_sp2 k ⟨hqy_k, hnsme0, h1', haz_lt⟩)
    have hqy_k5 : qy (k + 4 + 1) := by rw [show k + 4 + 1 = k + n by omega, hp_qy k]; exact hqy_k
    have hnsme5 : ¬sme (k + 4 + 1) := by rw [show k + 4 + 1 = k + n by omega, hp_sme k]; exact hnsme0
    have hg3a5 : g3a (k + 4 + 1) = g3a k := by rw [show k + 4 + 1 = k + n by omega, hp_g3a k]
    have h3ab := h_qy_3ab k hqy_k
    have h3a_nn := h_qy_3a_nn k hqy_k
    have h3b_nn := h_qy_3b_nn k hqy_k
    have hgg1_nn : 0 ≤ g3b k + gg (k + 1) := by
      by_cases hq : qu (k + 1)
      · exact h_qy_qu k ⟨hq, hqy_k⟩
      · linarith [h_qx_nn (k + 1) ⟨hc4_off 1 (by omega) (by omega), hq⟩]
    have hgg4_nn : 0 ≤ gg (k + 4) + g3a k := by
      by_cases hq : qu (k + 4)
      · rw [← hg3a5]; exact h_qu_qy (k + 4) ⟨hq, hqy_k5⟩
      · linarith [h_qx_nn (k + 4) ⟨hc4_off 4 (by omega) (by omega), hq⟩]
    simp only [add_zero] at h5gg
    by_cases hq2 : qu (k + 2) <;> by_cases hq3 : qu (k + 3)
    · have hR := hright_eps k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
      have hL := hleft_eps (k + 4) (hc4_off 4 (by omega) (by omega)) hqy_k5 hq3.1.2 hnsme5
      rw [hg3a5] at hL
      linarith [h_qu_lo (k + 2) hq2, h_qu_lo (k + 3) hq3]
    · have hR := hright_eps k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
      linarith [h_qu_lo (k + 2) hq2, h_qx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq3⟩]
    · have hL := hleft_eps (k + 4) (hc4_off 4 (by omega) (by omega)) hqy_k5 hq3.1.2 hnsme5
      rw [hg3a5] at hL
      linarith [h_qx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hq2⟩, h_qu_lo (k + 3) hq3]
    · linarith [h_qx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hq2⟩,
        h_qx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq3⟩]
  · -- Case B: `n = 4`, `S4.card = 3`, `Sy.card = 1`. Shift so `qy k` is at index `k`.
    have hn4 : n = 4 := by omega
    obtain ⟨k, hkSy⟩ := Finset.card_pos.mp (by omega : 0 < Sy.card)
    have hqy_k : qy k := (Finset.mem_filter.mp hkSy).2
    have hSy_eq : Sy = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hkSy, fun x hx => by
      by_contra hne
      have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hkSy⟩)
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; omega⟩
    have hc4_off : ∀ d, 1 ≤ d → d ≤ 3 → c4 (k + d) := fun d hd1 hd3 => by
      by_contra hqy'
      have hmem : (k + d) % n ∈ Sy := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_qy hn0]; exact hqy'⟩
      rw [hSy_eq, Finset.mem_singleton] at hmem
      have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hkSy).1
      have hmod : k % n = (k + d) % n := by rw [Nat.mod_eq_of_lt hklt]; exact hmem.symm
      exact MOD_INJ1_ALT hn0 (by omega : d < n) (by omega) k hmod
    have h4gg := hsum_shift k; rw [hn4, sum_range_4] at h4gg
    have h4az := haz_shift k; rw [hn4, sum_range_4] at h4az
    simp only [add_zero] at h4gg h4az
    have hqy_k4 : qy (k + 3 + 1) := by rw [show k + 3 + 1 = k + n by omega, hp_qy k]; exact hqy_k
    have hg3a4 : g3a (k + 3 + 1) = g3a k := by rw [show k + 3 + 1 = k + n by omega, hp_g3a k]
    have h3ab := h_qy_3ab k hqy_k
    have h3a_nn := h_qy_3a_nn k hqy_k
    have h3b_nn := h_qy_3b_nn k hqy_k
    have hgg1_nn : 0 ≤ g3b k + gg (k + 1) := by
      by_cases hq : qu (k + 1)
      · exact h_qy_qu k ⟨hq, hqy_k⟩
      · linarith [h_qx_nn (k + 1) ⟨hc4_off 1 (by omega) (by omega), hq⟩]
    have hgg3_nn : 0 ≤ gg (k + 3) + g3a k := by
      by_cases hq : qu (k + 3)
      · rw [← hg3a4]; exact h_qu_qy (k + 3) ⟨hq, hqy_k4⟩
      · linarith [h_qx_nn (k + 3) ⟨hc4_off 3 (by omega) (by omega), hq⟩]
    -- `qu (k + 2)` must hold (otherwise `gg (k + 2) ≥ 0`, contradicting `h4gg < 0`).
    have hq2 : qu (k + 2) := by
      by_contra hnq
      linarith [h_qx_nn (k + 2) ⟨hc4_off 2 (by omega) (by omega), hnq⟩]
    -- Both `sme k` and `sme (k + 1)` must hold (otherwise `hright_eps`/`hleft_eps` gives `+cc_eps`).
    have hsme1 : sme (k + 1) := by
      by_contra hnsme1
      have hR := hright_eps k hqy_k (hc4_off 1 (by omega) (by omega)) hq2.1.1 hnsme1
      linarith [h_qu_lo (k + 2) hq2]
    have hsme0 : sme k := by
      by_contra hnsme0
      have hnsme4 : ¬sme (k + 3 + 1) := by rw [show k + 3 + 1 = k + n by omega, hp_sme k]; exact hnsme0
      have hL := hleft_eps (k + 3) (hc4_off 3 (by omega) (by omega)) hqy_k4 hq2.1.2 hnsme4
      rw [hg3a4] at hL; linarith [h_qu_lo (k + 2) hq2]
    -- Both `qu (k + 1)` and `qu (k + 3)` must hold (otherwise `qx` + `hassmall` + `qy` gives `+cc_eps`).
    have hq1 : qu (k + 1) := by
      by_contra hnq1
      have hR := h_qy_qx k ⟨⟨hc4_off 1 (by omega) (by omega), hnq1⟩, ⟨h_sme_sm _ hsme1, hq2.1.1⟩, hqy_k⟩
      linarith [h_qu_lo (k + 2) hq2]
    have hq3 : qu (k + 3) := by
      by_contra hnq3
      have hsm4 : sm (k + 3 + 1) := by rw [show k + 3 + 1 = k + n by omega, hp_sm k]; exact h_sme_sm _ hsme0
      have hL := h_qx_qy (k + 3) ⟨⟨hc4_off 3 (by omega) (by omega), hnq3⟩, ⟨hq2.1.2, hsm4⟩, hqy_k4⟩
      rw [hg3a4] at hL; linarith [h_qu_lo (k + 2) hq2]
    -- Now `qy k`, `qu (k+1), qu (k+2), qu (k+3)`, `sme k ∧ sme (k+1)`: split `az k` at `1.946` and `2.089`!
    by_cases hlt1 : az k < 1.946
    · linarith [h_qy_008 k hqy_k, h_qu_042 (k + 1) hq1, h_qu_042 (k + 2) hq2, h_qu_042 (k + 3) hq3, hpi.1]
    · by_cases hgt2 : 2.089 < az k
      · linarith [h_qy_008 k hqy_k, h_qu_119 (k + 1) hq1, h_qu_119 (k + 2) hq2, h_qu_119 (k + 3) hq3, hpi.2]
      · push Not at hlt1 hgt2
        linarith [h_qy_3eps k ⟨hqy_k, hsme0, hsme1, hlt1, hgt2⟩,
          h_qu_lo (k + 1) hq1, h_qu_lo (k + 2) hq2, h_qu_lo (k + 3) hq3]
  · -- Case C: `n = 4`, `∀ i, c4 i`.
    have hn4 : n = 4 := by omega
    have hall_c4 : ∀ i, c4 i := fun i => by
      by_contra hy
      have hmem : i % n ∈ Sy := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_qy hn0]; exact hy⟩
      have := Finset.card_pos.mpr ⟨i % n, hmem⟩; omega
    -- First show `∀ i, sm i` (if `¬sm j`, then `j` and `j + 3` are `qx`, killing `hsum < 0`).
    have hall_sm : ∀ i, sm i := by
      intro j; by_contra hnsm
      have h4gg := hsum_shift j; rw [hn4, sum_range_4] at h4gg; simp only [add_zero] at h4gg
      have hnsm4 : ¬sm (j + 4) := by rw [← hn4, hp_sm j]; exact hnsm
      have hqx0 : qx j := ⟨hall_c4 j, fun h => hnsm h.1.1⟩
      have hqx3 : qx (j + 3) := ⟨hall_c4 (j + 3), fun h => hnsm4 h.1.2⟩
      by_cases hq1 : qu (j + 1) <;> by_cases hq2 : qu (j + 2)
      · linarith [h_qx_sm1 j ⟨hqx0, hq1.1.1, hnsm⟩, h_qx_sm0 (j + 3) ⟨hqx3, hq2.1.2, hnsm4⟩,
          h_qu_lo (j + 1) hq1, h_qu_lo (j + 2) hq2]
      · linarith [h_qx_sm1 j ⟨hqx0, hq1.1.1, hnsm⟩, h_qx_nn (j + 3) hqx3,
          h_qu_lo (j + 1) hq1, h_qx_nn (j + 2) ⟨hall_c4 (j + 2), hq2⟩]
      · linarith [h_qx_nn j hqx0, h_qx_sm0 (j + 3) ⟨hqx3, hq2.1.2, hnsm4⟩,
          h_qx_nn (j + 1) ⟨hall_c4 (j + 1), hq1⟩, h_qu_lo (j + 2) hq2]
      · linarith [h_qx_nn j hqx0, h_qx_nn (j + 3) hqx3,
          h_qx_nn (j + 1) ⟨hall_c4 (j + 1), hq1⟩, h_qx_nn (j + 2) ⟨hall_c4 (j + 2), hq2⟩]
    -- Count `qx` in `Finset.range 4`.
    let Sx := (Finset.range n).filter qx
    have h4gg0 := hsum; rw [hn4, sum_range_4] at h4gg0
    have h4az0 := haz_sum; rw [hn4, sum_range_4] at h4az0
    by_cases hx0 : Sx.card = 0
    · -- All 4 are `qu`!
      have hqu_all : ∀ i < 4, qu i := fun i hi => by
        by_contra hnq
        have hmem : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hall_c4 i, hnq⟩⟩
        have := Finset.card_pos.mpr ⟨i, hmem⟩; omega
      linarith [h_qu_042 0 (hqu_all 0 (by omega)), h_qu_042 1 (hqu_all 1 (by omega)),
        h_qu_042 2 (hqu_all 2 (by omega)), h_qu_042 3 (hqu_all 3 (by omega)), hpi.1]
    · by_cases hx1 : Sx.card = 1
      · -- Exactly 1 `qx`, say at `k`; the other 3 are `qu`!
        obtain ⟨k, hkSx⟩ := Finset.card_pos.mp (by omega : 0 < Sx.card)
        have hqx_k : qx k := (Finset.mem_filter.mp hkSx).2
        have hSx_eq : Sx = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hkSx, fun x hx => by
          by_contra hne
          have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hkSx⟩)
          rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hle; omega⟩
        have hqu_off : ∀ d, 1 ≤ d → d ≤ 3 → qu (k + d) := fun d hd1 hd3 => by
          by_contra hnq
          have hmem : (k + d) % n ∈ Sx := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos),
             by rw [← periodic_mod hp_qx hn0]; exact ⟨hall_c4 (k + d), hnq⟩⟩
          rw [hSx_eq, Finset.mem_singleton] at hmem
          have hklt : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hkSx).1
          have hmod : k % n = (k + d) % n := by rw [Nat.mod_eq_of_lt hklt]; exact hmem.symm
          exact MOD_INJ1_ALT hn0 (by omega : d < n) (by omega) k hmod
        rcases h_c4_tri k (hall_c4 k) with hcr | hsub | hsup
        · have hd := h_dcase ⟨hn4, k, hall_c4 k, hcr, hqu_off 1 (by omega) (by omega),
            hqu_off 2 (by omega) (by omega), hqu_off 3 (by omega) (by omega)⟩
          linarith [hsum_icc]
        · exact hqx_k.2 ⟨⟨hall_sm k, hall_sm (k + 1)⟩, hall_c4 k, hsub⟩
        · have h4gg := hsum_shift k; rw [hn4, sum_range_4] at h4gg; simp only [add_zero] at h4gg
          have h4az := haz_shift k; rw [hn4, sum_range_4] at h4az; simp only [add_zero] at h4az
          linarith [h_qx_sup k ⟨hqx_k, ⟨hall_sm k, hall_sm (k + 1)⟩, hsup⟩,
            h_qu_006 (k + 1) (hqu_off 1 (by omega) (by omega)),
            h_qu_006 (k + 2) (hqu_off 2 (by omega) (by omega)),
            h_qu_006 (k + 3) (hqu_off 3 (by omega) (by omega)), hpi.1]
      · -- `Sx.card ≥ 2`: every `qx` has `0.213849 - 0.119482 * az`, every `qu` has `0.161517 - 0.119482 * az`!
        have hge2 : (2 : ℝ) ≤ (Sx.card : ℝ) := by exact_mod_cast (show 2 ≤ Sx.card by omega)
        have hbound : ∑ i ∈ Finset.range n, ((if qx i then (0.213849 : ℝ) else 0.161517) -
            0.119482 * az i) ≤ ∑ i ∈ Finset.range n, gg i := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hxi : qx i
          · rw [if_pos hxi]; exact h_qx_119 i ⟨hxi, ⟨hall_sm i, hall_sm (i + 1)⟩⟩
          · rw [if_neg hxi]; exact h_qu_119 i (by unfold qx cc_qx_v11 at hxi; push Not at hxi; exact hxi (hall_c4 i))
        have hconst : ∑ i ∈ Finset.range n, (if qx i then (0.213849 : ℝ) else 0.161517) =
            (0.161517 : ℝ) * (n : ℝ) + (0.213849 - 0.161517) * (Sx.card : ℝ) := by
          have h1 : ∀ i, (if qx i then (0.213849 : ℝ) else 0.161517) =
              0.161517 + (if qx i then (0.213849 - 0.161517 : ℝ) else 0) := fun i => by
            split <;> ring
          simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_filter, Sx]; ring
        have hn4r : (n : ℝ) = 4 := by exact_mod_cast hn4
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hconst, haz_sum, hn4r] at hbound
        linarith [hpi.2, hge2]
  · -- Case D: `n = 3`, `∀ i, c4 i`.
    have hn3' : n = 3 := by omega
    have hall_c4 : ∀ i, c4 i := fun i => by
      by_contra hy
      have hmem : i % n ∈ Sy := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), by rw [← periodic_mod hp_qy hn0]; exact hy⟩
      have := Finset.card_pos.mpr ⟨i % n, hmem⟩; omega
    -- First show `∀ i, sm i`.
    have hall_sm : ∀ i, sm i := by
      intro j; by_contra hnsm
      have h3gg := hsum_shift j; rw [hn3', sum_range_3] at h3gg; simp only [add_zero] at h3gg
      have hnsm3 : ¬sm (j + 3) := by rw [← hn3', hp_sm j]; exact hnsm
      have hqx0 : qx j := ⟨hall_c4 j, fun h => hnsm h.1.1⟩
      have hqx2 : qx (j + 2) := ⟨hall_c4 (j + 2), fun h => hnsm3 h.1.2⟩
      by_cases hq1 : qu (j + 1)
      · linarith [h_qx_sm1 j ⟨hqx0, hq1.1.1, hnsm⟩, h_qu_lo (j + 1) hq1, h_qx_nn (j + 2) hqx2]
      · linarith [h_qx_nn j hqx0, h_qx_nn (j + 1) ⟨hall_c4 (j + 1), hq1⟩, h_qx_nn (j + 2) hqx2]
    -- Dispatch on `(qu 0, qu 1, qu 2)` (8 boolean combos, 3 symmetric patterns)!
    have h3gg := hsum; rw [hn3', sum_range_3] at h3gg
    have h3az := haz_sum; rw [hn3', sum_range_3] at h3az
    have h_2qx_1qu : ∀ a b c, qx a → qx b → qu c →
        az a + az b + az c = 2 * Real.pi → gg a + gg b + gg c < 0 → False := by
      intro a b c hqa hqb hqc haz3 hgg3
      by_cases ha : 2.3 < az a
      · linarith [h_qx_23 a ⟨hqa, ha⟩, h_qx_nn b hqb, h_qu_lo c hqc]
      · by_cases hb' : 2.3 < az b
        · linarith [h_qx_nn a hqa, h_qx_23 b ⟨hqb, hb'⟩, h_qu_lo c hqc]
        · push Not at ha hb'
          linarith [h_qx_nn a hqa, h_qx_nn b hqb, h_qu_042 c hqc, hpi.1]
    have h_1qx_2qu : ∀ a b c, qx a → qu b → qu c →
        az a + az b + az c = 2 * Real.pi → gg a + gg b + gg c < 0 → False := by
      intro a b c hqa hqb hqc haz3 hgg3
      linarith [h_qx_nn a hqa, h_az_hi a hqa.1, h_qu_042 b hqb, h_qu_042 c hqc, hpi.1]
    by_cases hq0 : qu 0 <;> by_cases hq1 : qu 1 <;> by_cases hq2 : qu 2
    · linarith [h_qu_042 0 hq0, h_qu_042 1 hq1, h_qu_042 2 hq2, hpi.1]
    · exact h_1qx_2qu 2 0 1 ⟨hall_c4 2, hq2⟩ hq0 hq1 (by linarith) (by linarith)
    · exact h_1qx_2qu 1 0 2 ⟨hall_c4 1, hq1⟩ hq0 hq2 (by linarith) (by linarith)
    · exact h_2qx_1qu 1 2 0 ⟨hall_c4 1, hq1⟩ ⟨hall_c4 2, hq2⟩ hq0 (by linarith) (by linarith)
    · exact h_1qx_2qu 0 1 2 ⟨hall_c4 0, hq0⟩ hq1 hq2 (by linarith) (by linarith)
    · exact h_2qx_1qu 0 2 1 ⟨hall_c4 0, hq0⟩ ⟨hall_c4 2, hq2⟩ hq1 (by linarith) (by linarith)
    · exact h_2qx_1qu 0 1 2 ⟨hall_c4 0, hq0⟩ ⟨hall_c4 1, hq1⟩ hq2 (by linarith) (by linarith)
    · linarith [h_qx_nn 0 ⟨hall_c4 0, hq0⟩, h_qx_nn 1 ⟨hall_c4 1, hq1⟩, h_qx_nn 2 ⟨hall_c4 2, hq2⟩]

end Kepler.Text
