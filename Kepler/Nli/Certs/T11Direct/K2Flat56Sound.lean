/-
Kepler.Nli.T11Direct.K2Flat56Sound — Self-Contained Zero-`Taylor*` Soundness Bridge for `LpCompact.FlatCore`.

Proves `k2EvalRootFlat56_sound` and `k2SlackOk56_pos` directly for the unified `2^-56`
`Kepler.Nli.Engines.LpCompact.FlatCore` evaluator (`pEvalRootFlat56`, `pSlackOk56`) with
ZERO direct or transitive imports of `Kepler.Text.TaylorSecond.*` or `Kepler.Text.TaylorCert.*`!

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.T11Direct.K2Flat56Arith
public import Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound

@[expose] public section

namespace Kepler.Nli.T11Direct.K2Flat56Sound

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.LpCompact
open Filter
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 800000

/-! ## 2. Box Geometry & `ActiveEncl` -/

noncomputable def boxMidR (b : CBox6) : Fin 6 → ℝ :=
  fun i => (qrToQ (qrMid (b.lo i) (b.hi i)) : ℝ)

private theorem boxValid_le {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
  exact qrToQ_le_R (List.all_eq_true.mp hv i (List.mem_finRange i))

private theorem boxMidR_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    boxMem6 b (boxMidR b) := by
  intro i
  have hle := boxValid_le hv i
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    unfold boxMidR; rw [qrMid_toQ]; push_cast; ring
  change (qrToQ (b.lo i) : ℝ) ≤ boxMidR b i ∧ boxMidR b i ≤ (qrToQ (b.hi i) : ℝ)
  rw [hmid]; exact ⟨by linarith, by linarith⟩

private theorem boxMem6_convex (b : CBox6) (x : Fin 6 → ℝ) (hx : boxMem6 b x)
    (hv : boxValidB b.lo b.hi = true) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    boxMem6 b (fun i => boxMidR b i + t * (x i - boxMidR b i)) := by
  intro i
  have hcm := boxMidR_mem hv i
  have hxm := hx i
  have ht0 := ht.1; have ht1 := ht.2
  exact ⟨by nlinarith, by nlinarith⟩

private theorem flatBox_getW_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getW i = fPackQRUp56 (qrRad (b.lo i) (b.hi i)) := by
  fin_cases i <;> rfl

private theorem flatBox_getA_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getA i = decide (0 < (mkFlatBox56 b).getW i) := by
  fin_cases i <;> rfl

private theorem flatBox_delta_bound {b : CBox6} (_hv : boxValidB b.lo b.hi = true)
    {x : Fin 6 → ℝ} (hx : boxMem6 b x) (i : Fin 6) :
    |x i - boxMidR b i| ≤ ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) := by
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    unfold boxMidR; rw [qrMid_toQ]; push_cast; ring
  have hrad : (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) =
      ((qrToQ (b.hi i) : ℝ) - (qrToQ (b.lo i) : ℝ)) / 2 := by
    rw [qrRad_toQ]; push_cast; ring
  have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
  have habs : |x i - boxMidR b i| ≤ (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) := by
    rw [hmid, hrad, abs_le]; exact ⟨by linarith, by linarith⟩
  rw [flatBox_getW_eq]
  exact le_trans habs (fPackQRUp56_ge _)

private theorem flatBox_inactive_delta_zero {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {x : Fin 6 → ℝ} (hx : boxMem6 b x) {i : Fin 6} (hi : (mkFlatBox56 b).getA i = false) :
    x i - boxMidR b i = 0 := by
  rw [flatBox_getA_eq, decide_eq_false_iff_not, not_lt] at hi
  have hbd := flatBox_delta_bound hv hx i
  have h0 : ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) (le_of_lt f56_pS_pos_R)
  exact abs_eq_zero.mp (le_antisymm (le_trans hbd h0) (abs_nonneg _))

/-- Active-coordinate-skipping second-order Taylor enclosure for `FlatJet6`. -/
structure ActiveEncl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (X : FlatJet6) : Prop where
  diff2 : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 f x
  v_mem : fqiMem X.v (f (boxMidR b))
  g_mem : ∀ i : Fin 6, (mkFlatBox56 b).getA i = true →
    fqiMem (X.getG i) (partial1 i f (boxMidR b))
  e_mem : ∀ i j : Fin 6, (mkFlatBox56 b).getA i = true → (mkFlatBox56 b).getA j = true →
    ∀ ξ, boxMem6 b ξ → fqiMem (X.getE i j) (partial2 j i f ξ)
  const_ok : X.isConst = true → ∃ k : ℝ, ∀ x, f x = k

private theorem flatJet_getE_comm (X : FlatJet6) (i j : Fin 6) : X.getE j i = X.getE i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem activeEncl_const_partial1 {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6}
    (h : ActiveEncl b f X) (hc : X.isConst = true) (i : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i f x = 0 := by
  obtain ⟨k, hk⟩ := h.const_ok hc
  have hfeq : f = fun _ => k := funext hk
  rw [hfeq]; unfold partial1; simp

private theorem activeEncl_const_partial2 {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6}
    (h : ActiveEncl b f X) (hc : X.isConst = true) (j i : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i f x = 0 := by
  obtain ⟨k, hk⟩ := h.const_ok hc
  have hfeq : f = fun _ => k := funext hk
  rw [hfeq]; unfold partial2 partial1; simp

/-! ## 3. Box-Inflation Bounds (`fPBCoord56_mem`, `fPB56_mem`, `fVB56_mem`) -/

private theorem fRowSum56_eq (box : FlatBox56) (X : FlatJet6) (i : Fin 6) :
    (match i.val with
     | 0 => fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50
     | 1 => fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51
     | 2 => fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52
     | 3 => fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53
     | 4 => fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54
     | _ => fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55) =
    ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0 := by
  fin_cases i <;> simp [Fin.sum_univ_six, fRowSum56, FlatBox56.getA, FlatBox56.getW, FlatJet6.getE]

private theorem fPBCoord56_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : ActiveEncl b f X)
    {i : Fin 6} (hi : (mkFlatBox56 b).getA i = true) {x : Fin 6 → ℝ} (hx : boxMem6 b x) :
    fqiMem (fPBCoord56 (mkFlatBox56 b) X i) (partial1 i f x) := by
  set box := mkFlatBox56 b
  set c := boxMidR b
  set δ : Fin 6 → ℝ := fun k => x k - c k
  set γ : ℝ → (Fin 6 → ℝ) := fun t k => c k + t * δ k
  set G : ℝ → ℝ := fun t => partial1 i f (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, boxMem6 b (γ t) :=
    fun t ht => boxMem6_convex b x hx hv t ht
  have hγ_deriv : ∀ t, HasDerivAt γ δ t := by
    intro t
    have hγγ : γ = fun s => c + s • δ := by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]
    rw [hγγ]
    exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt G (∑ k : Fin 6, δ k * partial2 k i f (γ t)) t := by
    intro t ht
    have hd : DifferentiableAt ℝ (fun y => partial1 i f y) (γ t) :=
      differentiableAt_partial1 (h.diff2 (γ t) (hγ_mem t ht)) i
    have h1 := hd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hexp : fderiv ℝ (fun y => partial1 i f y) (γ t) δ = ∑ k : Fin 6, δ k * partial2 k i f (γ t) :=
      clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ t)) δ
    rw [hexp] at h1
    exact h1
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG_diff : DifferentiableOn ℝ G (Set.Ioo (0 : ℝ) 1) :=
    fun t ht => (hG_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope G (by norm_num : (0 : ℝ) < 1) hG_cont hG_diff
  have hτ_mem : boxMem6 b (γ τ) := hγ_mem τ (Set.Ioo_subset_Icc_self hτ)
  have hG0 : G 0 = partial1 i f c := by simp [G, γ]
  have hG1 : G 1 = partial1 i f x := by
    have : γ 1 = x := by funext k; simp [γ, δ]
    simp [G, this]
  have hdiff_eq : partial1 i f x - partial1 i f c = ∑ k : Fin 6, δ k * partial2 k i f (γ τ) := by
    rw [← hG1, ← hG0, ← (hG_deriv τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring
  set s : Int := ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0
  have habs : |partial1 i f x - partial1 i f c| ≤ (s : ℝ) / (pS56 : ℝ) := by
    rw [hdiff_eq]
    calc |∑ k : Fin 6, δ k * partial2 k i f (γ τ)|
        ≤ ∑ k : Fin 6, |δ k * partial2 k i f (γ τ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 6, ((if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0 : Int) : ℝ) / (pS56 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          cases hk : box.getA k
          · have hz := flatBox_inactive_delta_zero hv hx hk
            simp only [δ, c, hz, abs_zero, zero_mul, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div, le_refl]
          · simp only [↓reduceIte]
            have hw_pos : 0 < box.getW k := by
              rw [flatBox_getA_eq, decide_eq_true_eq] at hk; exact hk
            have he_bd := fqiMem_iabs (h.e_mem i k hi hk (γ τ) hτ_mem)
            have hIabs_nn : 0 ≤ fIabs (X.getE i k) := by
              have : (0 : ℝ) ≤ (fIabs (X.getE i k) : ℝ) / (pS56 : ℝ) := le_trans (abs_nonneg _) he_bd
              have := mul_nonneg this (le_of_lt f56_pS_pos_R)
              rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this
              exact_mod_cast this
            rw [abs_mul]
            exact le_trans (mul_le_mul (flatBox_delta_bound hv hx k) he_bd (abs_nonneg _)
              (div_nonneg (by exact_mod_cast le_of_lt hw_pos) (le_of_lt f56_pS_pos_R)))
              (fMulUp_ge (le_of_lt hw_pos) hIabs_nn)
      _ = (s : ℝ) / (pS56 : ℝ) := by rw [← Finset.sum_div, ← Int.cast_sum]
  have hgc := h.g_mem i hi
  obtain ⟨hl, hr⟩ := abs_le.mp habs
  have hpb : fPBCoord56 box X i = ⟨(X.getG i).lo - s, (X.getG i).hi + s⟩ := by
    have hrow := fRowSum56_eq box X i
    unfold fPBCoord56
    dsimp only
    fin_cases i <;> simp_all [s]
  change fqiMem (fPBCoord56 box X i) (partial1 i f x)
  rw [hpb]
  unfold fqiMem
  dsimp only
  push_cast; rw [sub_div, add_div]
  exact ⟨by linarith [hgc.1], by linarith [hgc.2]⟩

private theorem fPB56_mem_coord {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : ActiveEncl b f X)
    {x : Fin 6 → ℝ} (hx : boxMem6 b x) :
    let P := fPB56 (mkFlatBox56 b) X
    ((mkFlatBox56 b).a0 = true → fqiMem P.p0 (partial1 0 f x)) ∧
    ((mkFlatBox56 b).a1 = true → fqiMem P.p1 (partial1 1 f x)) ∧
    ((mkFlatBox56 b).a2 = true → fqiMem P.p2 (partial1 2 f x)) ∧
    ((mkFlatBox56 b).a3 = true → fqiMem P.p3 (partial1 3 f x)) ∧
    ((mkFlatBox56 b).a4 = true → fqiMem P.p4 (partial1 4 f x)) ∧
    ((mkFlatBox56 b).a5 = true → fqiMem P.p5 (partial1 5 f x)) := by
  dsimp only
  unfold fPB56
  cases hc : X.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_, fun h5 => ?_⟩
    · simpa [fPBCoord56, FlatJet6.getG, h0] using fPBCoord56_mem hv h (i := 0) h0 hx
    · simpa [fPBCoord56, FlatJet6.getG, h1] using fPBCoord56_mem hv h (i := 1) h1 hx
    · simpa [fPBCoord56, FlatJet6.getG, h2] using fPBCoord56_mem hv h (i := 2) h2 hx
    · simpa [fPBCoord56, FlatJet6.getG, h3] using fPBCoord56_mem hv h (i := 3) h3 hx
    · simpa [fPBCoord56, FlatJet6.getG, h4] using fPBCoord56_mem hv h (i := 4) h4 hx
    · simpa [fPBCoord56, FlatJet6.getG, h5] using fPBCoord56_mem hv h (i := 5) h5 hx
  · simp only [↓reduceIte]
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      rw [activeEncl_const_partial1 h hc] <;> exact fqiMem_zero

private theorem fVB56_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : ActiveEncl b f X)
    {x : Fin 6 → ℝ} (hx : boxMem6 b x) :
    fqiMem (fVB56 (mkFlatBox56 b) X) (f x) := by
  set box := mkFlatBox56 b
  unfold fVB56
  cases hc : X.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ξ, hξ, hTay⟩ := taylorN_exact_point (D := {x | boxMem6 b x}) (boxMidR_mem hv)
      (fun y hy t ht => boxMem6_convex b y hy hv t ht) h.diff2 hx
    set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
    have hsum2_eq : fSum256 box X = ∑ i : Fin 6, if box.getA i then fMulUp (box.getW i) (fIabs (X.getG i)) else 0 := by
      unfold fSum256; simp [hc, Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW, FlatJet6.getG]
      convert rfl <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    have herr_eq : fErr56 box X = ∑ i : Fin 6, if box.getA i then
        fMulUp (box.getW i) (∑ j : Fin 6, if box.getA j then fMulUp (box.getW j) (fIabs (X.getE i j)) else 0) else 0 := by
      unfold fErr56; simp only [hc, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW]
      have r0 : fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 0 k)) else 0 := fRowSum56_eq box X 0
      have r1 : fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 1 k)) else 0 := fRowSum56_eq box X 1
      have r2 : fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 2 k)) else 0 := fRowSum56_eq box X 2
      have r3 : fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 3 k)) else 0 := fRowSum56_eq box X 3
      have r4 : fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 4 k)) else 0 := fRowSum56_eq box X 4
      have r5 : fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 5 k)) else 0 := fRowSum56_eq box X 5
      rw [r0, r1, r2, r3, r4, r5]
      simp only [Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW]
    have hlin_bd : |∑ i : Fin 6, δ i * partial1 i f (boxMidR b)| ≤ (fSum256 box X : ℝ) / (pS56 : ℝ) := by
      rw [hsum2_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · simp [δ, flatBox_inactive_delta_zero hv hx hi]
      · simp only [↓reduceIte]
        have hw_pos : 0 < box.getW i := by rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
        have hg_bd := fqiMem_iabs (h.g_mem i hi)
        have hgi_nn : 0 ≤ fIabs (X.getG i) := by
          have := mul_nonneg (le_trans (abs_nonneg _) hg_bd) (le_of_lt f56_pS_pos_R)
          rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
        rw [abs_mul]
        exact le_trans (mul_le_mul (flatBox_delta_bound hv hx i) hg_bd (abs_nonneg _)
          (div_nonneg (by exact_mod_cast le_of_lt hw_pos) (le_of_lt f56_pS_pos_R)))
          (fMulUp_ge (le_of_lt hw_pos) hgi_nn)
    have hquad_bd : |∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ| ≤ (fErr56 box X : ℝ) / (pS56 : ℝ) := by
      rw [herr_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · have hz := flatBox_inactive_delta_zero hv hx hi
        simp [δ, hz]
      · simp only [↓reduceIte]
        have hwi_pos : 0 < box.getW i := by rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
        have hpull : ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ =
            δ i * ∑ j : Fin 6, δ j * partial2 j i f ξ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull, abs_mul]
        set rowI : Int := ∑ j : Fin 6, if box.getA j then fMulUp (box.getW j) (fIabs (X.getE i j)) else 0
        have hrow_bd : |∑ j : Fin 6, δ j * partial2 j i f ξ| ≤ (rowI : ℝ) / (pS56 : ℝ) := by
          dsimp only [rowI]; rw [Int.cast_sum, Finset.sum_div]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          cases hj : box.getA j
          · simp [δ, flatBox_inactive_delta_zero hv hx hj]
          · simp only [↓reduceIte]
            have hwj_pos : 0 < box.getW j := by rw [flatBox_getA_eq, decide_eq_true_eq] at hj; exact hj
            have he_bd := fqiMem_iabs (h.e_mem i j hi hj ξ hξ)
            have hei_nn : 0 ≤ fIabs (X.getE i j) := by
              have := mul_nonneg (le_trans (abs_nonneg _) he_bd) (le_of_lt f56_pS_pos_R)
              rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
            rw [abs_mul]
            exact le_trans (mul_le_mul (flatBox_delta_bound hv hx j) he_bd (abs_nonneg _)
              (div_nonneg (by exact_mod_cast le_of_lt hwj_pos) (le_of_lt f56_pS_pos_R)))
              (fMulUp_ge (le_of_lt hwj_pos) hei_nn)
        have hrow_nn : 0 ≤ rowI := by
          have := mul_nonneg (le_trans (abs_nonneg _) hrow_bd) (le_of_lt f56_pS_pos_R)
          rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
        exact le_trans (mul_le_mul (flatBox_delta_bound hv hx i) hrow_bd (abs_nonneg _)
          (div_nonneg (by exact_mod_cast le_of_lt hwi_pos) (le_of_lt f56_pS_pos_R)))
          (fMulUp_ge (le_of_lt hwi_pos) hrow_nn)
    have hhalf := f56_div_le_fCeilDiv (fErr56 box X) 2 (by decide)
    push_cast at hhalf
    have hhalf_div := div_le_div_of_nonneg_right hhalf (le_of_lt f56_pS_pos_R)
    have hinfl : fInfl56 box X = fSum256 box X + fCeilDiv (fErr56 box X) 2 := by
      unfold fInfl56; simp [hc]
    obtain ⟨hl1, hr1⟩ := abs_le.mp hlin_bd
    obtain ⟨hl2, hr2⟩ := abs_le.mp hquad_bd
    have hvc := h.v_mem
    unfold fqiMem; rw [hinfl]; push_cast; rw [sub_div, add_div, add_div, add_div]
    change f x = f (boxMidR b) + (∑ i, δ i * partial1 i f (boxMidR b)) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * partial2 j i f ξ at hTay
    have hrw2 : ((fErr56 box X : ℝ) / 2) / (pS56 : ℝ) = (1 / 2 : ℝ) * ((fErr56 box X : ℝ) / (pS56 : ℝ)) := by ring
    exact ⟨by linarith [hvc.1], by linarith [hvc.2]⟩
  · simp only [↓reduceIte]
    obtain ⟨k, hk⟩ := h.const_ok hc
    have hvc := h.v_mem
    rw [hk (boxMidR b)] at hvc; rw [hk x]; exact hvc

/-! ## 4. Flat Jet Step Soundness (`pRuleFlat56_sound` → `pEvalRootFlat56_sound`) -/

private theorem activeEncl_mkConst {b : CBox6} (k : ℝ) (V : FQI) (hV : fqiMem V k) :
    ActiveEncl b (fun _ => k) (mkConstFlat6 V) where
  diff2 := fun _ _ => contDiffAt_const
  v_mem := hV
  g_mem := fun i _ => by
    have : partial1 i (fun _ : Fin 6 → ℝ => k) (boxMidR b) = 0 := by unfold partial1; simp
    rw [this]; fin_cases i <;> exact fqiMem_zero
  e_mem := fun i j _ _ ξ _ => by
    have : partial2 j i (fun _ : Fin 6 → ℝ => k) ξ = 0 := by unfold partial2 partial1; simp
    rw [this]; fin_cases i <;> fin_cases j <;> exact fqiMem_zero
  const_ok := fun _ => ⟨k, fun _ => rfl⟩

private theorem activeEncl_add {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : ActiveEncl b fa A) (hB : ActiveEncl b fb B) :
    ActiveEncl b (fun x => fa x + fb x) (fAddJet56 (mkFlatBox56 b) A B) := by
  have hdiff : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 (fun y => fa y + fb y) x :=
    fun x hx => (hA.diff2 x hx).add (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fAddJet56
  by_cases hAB : (A.isConst && B.isConst) = true
  · rw [if_pos hAB]
    rw [Bool.and_eq_true] at hAB
    obtain ⟨ka, hka⟩ := hA.const_ok hAB.1; obtain ⟨kb, hkb⟩ := hB.const_ok hAB.2
    have hvm := fqiMem_add hA.v_mem hB.v_mem
    rw [hka, hkb] at hvm
    have heq : (fun x => fa x + fb x) = fun _ => ka + kb := funext fun x => by rw [hka x, hkb x]
    rw [heq]; exact activeEncl_mkConst (ka + kb) (fAdd A.v B.v) hvm
  · rw [if_neg hAB]
    by_cases hBc : B.isConst = true
    · rw [if_pos hBc]
      have hAc : A.isConst = false := by cases hc : A.isConst; rfl; simp [hc, hBc] at hAB
      refine ⟨hdiff, fqiMem_add hA.v_mem hB.v_mem, ?_, ?_, fun hc => by simp [hAc] at hc⟩
      · intro i hi
        rw [partial1_add ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
            activeEncl_const_partial1 hB hBc i, add_zero]
        have hg : ({ A with v := fAdd A.v B.v } : FlatJet6).getG i = A.getG i := by fin_cases i <;> rfl
        rw [hg]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ
        rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
            activeEncl_const_partial2 hB hBc j i, add_zero]
        have he : ({ A with v := fAdd A.v B.v } : FlatJet6).getE i j = A.getE i j := by
          fin_cases i <;> fin_cases j <;> rfl
        rw [he]; exact hA.e_mem i j hi hj ξ hξ
    · rw [if_neg hBc]
      by_cases hAc : A.isConst = true
      · rw [if_pos hAc]
        have hBcf : B.isConst = false := Bool.eq_false_iff.mpr hBc
        refine ⟨hdiff, fqiMem_add hA.v_mem hB.v_mem, ?_, ?_, fun hc => by simp [hBcf] at hc⟩
        · intro i hi
          rw [partial1_add ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
              activeEncl_const_partial1 hA hAc i, zero_add]
          have hg : ({ B with v := fAdd A.v B.v } : FlatJet6).getG i = B.getG i := by fin_cases i <;> rfl
          rw [hg]; exact hB.g_mem i hi
        · intro i j hi hj ξ hξ
          rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
              activeEncl_const_partial2 hA hAc j i, zero_add]
          have he : ({ B with v := fAdd A.v B.v } : FlatJet6).getE i j = B.getE i j := by
            fin_cases i <;> fin_cases j <;> rfl
          rw [he]; exact hB.e_mem i j hi hj ξ hξ
      · rw [if_neg hAc]
        refine ⟨hdiff, fqiMem_add hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
        · intro i hi
          rw [partial1_add ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i]
          have h1 := fqiMem_add (hA.g_mem i hi) (hB.g_mem i hi)
          fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
        · intro i j hi hj ξ hξ
          rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
          have h1 := fqiMem_add (hA.e_mem i j hi hj ξ hξ) (hB.e_mem i j hi hj ξ hξ)
          fin_cases i <;> fin_cases j <;> simp_all [FlatBox56.getA, FlatJet6.getE]

private theorem activeEncl_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : ActiveEncl b fa A) (hB : ActiveEncl b fb B) :
    ActiveEncl b (fun x => fa x - fb x) (fSubJet56 (mkFlatBox56 b) A B) := by
  have hdiff : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 (fun y => fa y - fb y) x :=
    fun x hx => (hA.diff2 x hx).sub (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fSubJet56
  by_cases hAB : (A.isConst && B.isConst) = true
  · rw [if_pos hAB]
    rw [Bool.and_eq_true] at hAB
    obtain ⟨ka, hka⟩ := hA.const_ok hAB.1; obtain ⟨kb, hkb⟩ := hB.const_ok hAB.2
    have hvm := fqiMem_sub hA.v_mem hB.v_mem
    rw [hka, hkb] at hvm
    have heq : (fun x => fa x - fb x) = fun _ => ka - kb := funext fun x => by rw [hka x, hkb x]
    rw [heq]; exact activeEncl_mkConst (ka - kb) (fSub A.v B.v) hvm
  · rw [if_neg hAB]
    by_cases hBc : B.isConst = true
    · rw [if_pos hBc]
      have hAc : A.isConst = false := by cases hc : A.isConst; rfl; simp [hc, hBc] at hAB
      refine ⟨hdiff, fqiMem_sub hA.v_mem hB.v_mem, ?_, ?_, fun hc => by simp [hAc] at hc⟩
      · intro i hi
        rw [partial1_sub ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
            activeEncl_const_partial1 hB hBc i, sub_zero]
        have hg : ({ A with v := fSub A.v B.v } : FlatJet6).getG i = A.getG i := by fin_cases i <;> rfl
        rw [hg]; exact hA.g_mem i hi
      · intro i j hi hj ξ hξ
        rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
            activeEncl_const_partial2 hB hBc j i, sub_zero]
        have he : ({ A with v := fSub A.v B.v } : FlatJet6).getE i j = A.getE i j := by
          fin_cases i <;> fin_cases j <;> rfl
        rw [he]; exact hA.e_mem i j hi hj ξ hξ
    · rw [if_neg hBc]
      refine ⟨hdiff, fqiMem_sub hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
      · intro i hi
        rw [partial1_sub ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i]
        have h1 := fqiMem_sub (hA.g_mem i hi) (hB.g_mem i hi)
        fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
      · intro i j hi hj ξ hξ
        rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
        have h1 := fqiMem_sub (hA.e_mem i j hi hj ξ hξ) (hB.e_mem i j hi hj ξ hξ)
        fin_cases i <;> fin_cases j <;> simp_all [FlatBox56.getA, FlatJet6.getE]

private theorem activeEncl_mulK {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : ActiveEncl b fa A) (hB : ActiveEncl b fb B) (hBc : B.isConst = true) :
    ActiveEncl b (fun x => fa x * fb x) (fMulJetK56 (mkFlatBox56 b) A B.v) := by
  have hdiff : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 (fun y => fa y * fb y) x :=
    fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  obtain ⟨kb, hkb⟩ := hB.const_ok hBc
  have hBv : fqiMem B.v kb := by simpa [hkb] using hB.v_mem
  unfold fMulJetK56
  refine ⟨hdiff, fqiMem_mul hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
  · intro i hi
    rw [partial1_mul ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i,
        activeEncl_const_partial1 hB hBc i, mul_zero, zero_add, hkb]
    have h1 := fqiMem_mul hBv (hA.g_mem i hi)
    fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
  · intro i j hi hj ξ hξ
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i,
        activeEncl_const_partial1 hB hBc i, activeEncl_const_partial1 hB hBc j,
        activeEncl_const_partial2 hB hBc j i, hkb]
    simp only [mul_zero, zero_mul, add_zero, zero_add]
    have h1 := fqiMem_mul hBv (hA.e_mem i j hi hj ξ hξ)
    fin_cases i <;> fin_cases j <;> simp_all [FlatBox56.getA, FlatJet6.getE]

private def flatVecGetP (P : FlatVec6) : Fin 6 → FQI
  | ⟨0, _⟩ => P.p0 | ⟨1, _⟩ => P.p1 | ⟨2, _⟩ => P.p2
  | ⟨3, _⟩ => P.p3 | ⟨4, _⟩ => P.p4 | ⟨5, _⟩ => P.p5

private theorem fPB56_getP_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : ActiveEncl b f X)
    {x : Fin 6 → ℝ} (hx : boxMem6 b x) (i : Fin 6) (hi : (mkFlatBox56 b).getA i = true) :
    fqiMem (flatVecGetP (fPB56 (mkFlatBox56 b) X) i) (partial1 i f x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := fPB56_mem_coord hv h hx
  fin_cases i
  · exact h0 hi
  · exact h1 hi
  · exact h2 hi
  · exact h3 hi
  · exact h4 hi
  · exact h5 hi

private theorem flatJet_getE_mk (box : FlatBox56) (v : FQI)
    (g0 g1 g2 g3 g4 g5 : FQI) (F : Fin 6 → Fin 6 → FQI) (ic : Bool) (i j : Fin 6)
    (hi : box.getA i = true) (hj : box.getA j = true) :
    ({ v := v, g0 := g0, g1 := g1, g2 := g2, g3 := g3, g4 := g4, g5 := g5
       e00 := if box.a0 then F 0 0 else fqiZero
       e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
       e11 := if box.a1 then F 1 1 else fqiZero
       e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
       e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
       e22 := if box.a2 then F 2 2 else fqiZero
       e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
       e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
       e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
       e33 := if box.a3 then F 3 3 else fqiZero
       e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
       e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
       e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
       e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
       e44 := if box.a4 then F 4 4 else fqiZero
       e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
       e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
       e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
       e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
       e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
       e55 := if box.a5 then F 5 5 else fqiZero
       isConst := ic } : FlatJet6).getE i j =
    if j.val ≤ i.val then F i j else F j i := by
  fin_cases i <;> fin_cases j <;> simp [FlatBox56.getA, FlatJet6.getE] at hi hj ⊢ <;> simp [hi, hj]

private theorem activeEncl_sqr {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa : (Fin 6 → ℝ) → ℝ} {A : FlatJet6} (hA : ActiveEncl b fa A) :
    ActiveEncl b (fun x => fa x * fa x) (fSqrJet56 (mkFlatBox56 b) A) := by
  have hdiff : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 (fun y => fa y * fa y) x :=
    fun x hx => (hA.diff2 x hx).mul (hA.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fSqrJet56
  refine ⟨hdiff, fqiMem_mul hA.v_mem hA.v_mem, ?_, ?_, fun hc => by cases hc⟩
  · intro i hi
    rw [partial1_mul ((hA.diff2 _ hcm).of_le (by norm_num)) ((hA.diff2 _ hcm).of_le (by norm_num)) i]
    have h1 := fqiMem_dbl (fqiMem_mul hA.v_mem (hA.g_mem i hi))
    fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
  · intro i j hi hj ξ hξ
    have hVB := fVB56_mem hv hA hξ
    rw [partial2_mul (hA.diff2 ξ hξ) (hA.diff2 ξ hξ) j i]
    set box := mkFlatBox56 b
    set VA := fVB56 box A
    set PA := fPB56 box A
    let F : Fin 6 → Fin 6 → FQI := fun p q =>
      fDbl (fAdd (fMul VA (A.getE p q)) (fMul (flatVecGetP PA p) (flatVecGetP PA q)))
    have hgetE : (
      { v := fMul A.v A.v
        g0 := if box.a0 then fDbl (fMul A.v A.g0) else fqiZero
        g1 := if box.a1 then fDbl (fMul A.v A.g1) else fqiZero
        g2 := if box.a2 then fDbl (fMul A.v A.g2) else fqiZero
        g3 := if box.a3 then fDbl (fMul A.v A.g3) else fqiZero
        g4 := if box.a4 then fDbl (fMul A.v A.g4) else fqiZero
        g5 := if box.a5 then fDbl (fMul A.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j = if j.val ≤ i.val then F i j else F j i :=
      flatJet_getE_mk box _ _ _ _ _ _ _ F false i j hi hj
    change fqiMem ((
      { v := fMul A.v A.v
        g0 := if box.a0 then fDbl (fMul A.v A.g0) else fqiZero
        g1 := if box.a1 then fDbl (fMul A.v A.g1) else fqiZero
        g2 := if box.a2 then fDbl (fMul A.v A.g2) else fqiZero
        g3 := if box.a3 then fDbl (fMul A.v A.g3) else fqiZero
        g4 := if box.a4 then fDbl (fMul A.v A.g4) else fqiZero
        g5 := if box.a5 then fDbl (fMul A.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j)
      ((fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ) +
       (fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ))
    rw [hgetE]
    split
    · exact fqiMem_dbl (fqiMem_add (fqiMem_mul hVB (hA.e_mem i j hi hj ξ hξ))
        (fqiMem_mul (fPB56_getP_mem hv hA hξ i hi) (fPB56_getP_mem hv hA hξ j hj)))
    · have hsym : (fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ) +
          (fa ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fa ξ) =
          (fa ξ * partial2 i j fa ξ + partial1 j fa ξ * partial1 i fa ξ) +
          (fa ξ * partial2 i j fa ξ + partial1 j fa ξ * partial1 i fa ξ) := by
        rw [partial2_comm (hA.diff2 ξ hξ) j i]; ring
      rw [hsym]
      exact fqiMem_dbl (fqiMem_add (fqiMem_mul hVB (hA.e_mem j i hj hi ξ hξ))
        (fqiMem_mul (fPB56_getP_mem hv hA hξ j hj) (fPB56_getP_mem hv hA hξ i hi)))

private theorem activeEncl_mulS {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {fa fb : (Fin 6 → ℝ) → ℝ} {A B : FlatJet6}
    (hA : ActiveEncl b fa A) (hB : ActiveEncl b fb B) :
    ActiveEncl b (fun x => fa x * fb x) (fMulJetS56 (mkFlatBox56 b) A B) := by
  have hdiff : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 (fun y => fa y * fb y) x :=
    fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fMulJetS56
  refine ⟨hdiff, fqiMem_mul hA.v_mem hB.v_mem, ?_, ?_, fun hc => by cases hc⟩
  · intro i hi
    rw [partial1_mul ((hA.diff2 _ hcm).of_le (by norm_num)) ((hB.diff2 _ hcm).of_le (by norm_num)) i]
    have h1 := fqiMem_add (fqiMem_mul hA.v_mem (hB.g_mem i hi)) (fqiMem_mul hB.v_mem (hA.g_mem i hi))
    fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
  · intro i j hi hj ξ hξ
    have hVA := fVB56_mem hv hA hξ
    have hVB := fVB56_mem hv hB hξ
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    set box := mkFlatBox56 b
    set VA := fVB56 box A
    set VB := fVB56 box B
    set PA := fPB56 box A
    set PB := fPB56 box B
    let F : Fin 6 → Fin 6 → FQI := fun p q =>
      fAdd (fAdd (fMul VA (B.getE p q)) (fMul (flatVecGetP PB p) (flatVecGetP PA q)))
           (fAdd (fMul VB (A.getE p q)) (fMul (flatVecGetP PA p) (flatVecGetP PB q)))
    have hgetE : (
      { v := fMul A.v B.v
        g0 := if box.a0 then fAdd (fMul A.v B.g0) (fMul B.v A.g0) else fqiZero
        g1 := if box.a1 then fAdd (fMul A.v B.g1) (fMul B.v A.g1) else fqiZero
        g2 := if box.a2 then fAdd (fMul A.v B.g2) (fMul B.v A.g2) else fqiZero
        g3 := if box.a3 then fAdd (fMul A.v B.g3) (fMul B.v A.g3) else fqiZero
        g4 := if box.a4 then fAdd (fMul A.v B.g4) (fMul B.v A.g4) else fqiZero
        g5 := if box.a5 then fAdd (fMul A.v B.g5) (fMul B.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j = if j.val ≤ i.val then F i j else F j i :=
      flatJet_getE_mk box _ _ _ _ _ _ _ F false i j hi hj
    change fqiMem ((
      { v := fMul A.v B.v
        g0 := if box.a0 then fAdd (fMul A.v B.g0) (fMul B.v A.g0) else fqiZero
        g1 := if box.a1 then fAdd (fMul A.v B.g1) (fMul B.v A.g1) else fqiZero
        g2 := if box.a2 then fAdd (fMul A.v B.g2) (fMul B.v A.g2) else fqiZero
        g3 := if box.a3 then fAdd (fMul A.v B.g3) (fMul B.v A.g3) else fqiZero
        g4 := if box.a4 then fAdd (fMul A.v B.g4) (fMul B.v A.g4) else fqiZero
        g5 := if box.a5 then fAdd (fMul A.v B.g5) (fMul B.v A.g5) else fqiZero
        e00 := if box.a0 then F 0 0 else fqiZero
        e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
        e11 := if box.a1 then F 1 1 else fqiZero
        e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
        e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
        e22 := if box.a2 then F 2 2 else fqiZero
        e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
        e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
        e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
        e33 := if box.a3 then F 3 3 else fqiZero
        e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
        e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
        e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
        e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
        e44 := if box.a4 then F 4 4 else fqiZero
        e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
        e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
        e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
        e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
        e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
        e55 := if box.a5 then F 5 5 else fqiZero
        isConst := false } : FlatJet6).getE i j)
      ((fa ξ * partial2 j i fb ξ + partial1 i fb ξ * partial1 j fa ξ) +
       (fb ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fb ξ))
    rw [hgetE]
    split
    · exact fqiMem_add
        (fqiMem_add (fqiMem_mul hVA (hB.e_mem i j hi hj ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hB hξ i hi) (fPB56_getP_mem hv hA hξ j hj)))
        (fqiMem_add (fqiMem_mul hVB (hA.e_mem i j hi hj ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hA hξ i hi) (fPB56_getP_mem hv hB hξ j hj)))
    · have hsym : (fa ξ * partial2 j i fb ξ + partial1 i fb ξ * partial1 j fa ξ) +
          (fb ξ * partial2 j i fa ξ + partial1 i fa ξ * partial1 j fb ξ) =
          (fa ξ * partial2 i j fb ξ + partial1 j fb ξ * partial1 i fa ξ) +
          (fb ξ * partial2 i j fa ξ + partial1 j fa ξ * partial1 i fb ξ) := by
        rw [partial2_comm (hA.diff2 ξ hξ) j i, partial2_comm (hB.diff2 ξ hξ) j i]; ring
      rw [hsym]
      exact fqiMem_add
        (fqiMem_add (fqiMem_mul hVA (hB.e_mem j i hj hi ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hB hξ j hj) (fPB56_getP_mem hv hA hξ i hi)))
        (fqiMem_add (fqiMem_mul hVB (hA.e_mem j i hj hi ξ hξ))
          (fqiMem_mul (fPB56_getP_mem hv hA hξ j hj) (fPB56_getP_mem hv hB hξ i hi)))

private theorem activeEncl_unary {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (u : ℝ → ℝ) {fa : (Fin 6 → ℝ) → ℝ} {A : FlatJet6}
    (hA : ActiveEncl b fa A) (uV uFv uFb uSb : FQI)
    (hu_diff : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 u (fa x))
    (huV : fqiMem uV (u (fa (boxMidR b))))
    (huFv : fqiMem uFv (deriv u (fa (boxMidR b))))
    (huFb : ∀ x, boxMem6 b x → fqiMem uFb (deriv u (fa x)))
    (huSb : ∀ x, boxMem6 b x → fqiMem uSb (deriv (deriv u) (fa x))) :
    ActiveEncl b (fun x => u (fa x)) (fUnaryJet56 (mkFlatBox56 b) A uV uFv uFb uSb) := by
  have hdiff : ∀ x, boxMem6 b x → ContDiffAt ℝ 2 (fun y => u (fa y)) x :=
    fun x hx => (hu_diff x hx).comp x (hA.diff2 x hx)
  have hcm := boxMidR_mem hv
  unfold fUnaryJet56
  cases hc : A.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hdiff, huV, ?_, ?_, fun h => by cases h⟩
    · intro i hi
      change fqiMem _ (partial1 i (u ∘ fa) (boxMidR b))
      rw [partial1_comp ((hu_diff _ hcm).of_le (by norm_num)) ((hA.diff2 _ hcm).of_le (by norm_num)) i]
      have h1 := fqiMem_mul huFv (hA.g_mem i hi)
      fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG]
    · intro i j hi hj ξ hξ
      change fqiMem _ (partial2 j i (u ∘ fa) ξ)
      rw [partial2_comp (hu_diff ξ hξ) (hA.diff2 ξ hξ) j i]
      set box := mkFlatBox56 b
      set PA := fPB56 box A
      let F : Fin 6 → Fin 6 → FQI := fun p q =>
        fAdd (fMul (fMul uSb (flatVecGetP PA q)) (flatVecGetP PA p)) (fMul uFb (A.getE p q))
      have hgetE : (
        { v := uV
          g0 := if box.a0 then fMul uFv A.g0 else fqiZero
          g1 := if box.a1 then fMul uFv A.g1 else fqiZero
          g2 := if box.a2 then fMul uFv A.g2 else fqiZero
          g3 := if box.a3 then fMul uFv A.g3 else fqiZero
          g4 := if box.a4 then fMul uFv A.g4 else fqiZero
          g5 := if box.a5 then fMul uFv A.g5 else fqiZero
          e00 := if box.a0 then F 0 0 else fqiZero
          e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
          e11 := if box.a1 then F 1 1 else fqiZero
          e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
          e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
          e22 := if box.a2 then F 2 2 else fqiZero
          e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
          e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
          e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
          e33 := if box.a3 then F 3 3 else fqiZero
          e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
          e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
          e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
          e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
          e44 := if box.a4 then F 4 4 else fqiZero
          e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
          e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
          e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
          e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
          e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
          e55 := if box.a5 then F 5 5 else fqiZero
          isConst := false } : FlatJet6).getE i j = if j.val ≤ i.val then F i j else F j i :=
        flatJet_getE_mk box _ _ _ _ _ _ _ F false i j hi hj
      change fqiMem ((
        { v := uV
          g0 := if box.a0 then fMul uFv A.g0 else fqiZero
          g1 := if box.a1 then fMul uFv A.g1 else fqiZero
          g2 := if box.a2 then fMul uFv A.g2 else fqiZero
          g3 := if box.a3 then fMul uFv A.g3 else fqiZero
          g4 := if box.a4 then fMul uFv A.g4 else fqiZero
          g5 := if box.a5 then fMul uFv A.g5 else fqiZero
          e00 := if box.a0 then F 0 0 else fqiZero
          e10 := if box.a1 && box.a0 then F 1 0 else fqiZero
          e11 := if box.a1 then F 1 1 else fqiZero
          e20 := if box.a2 && box.a0 then F 2 0 else fqiZero
          e21 := if box.a2 && box.a1 then F 2 1 else fqiZero
          e22 := if box.a2 then F 2 2 else fqiZero
          e30 := if box.a3 && box.a0 then F 3 0 else fqiZero
          e31 := if box.a3 && box.a1 then F 3 1 else fqiZero
          e32 := if box.a3 && box.a2 then F 3 2 else fqiZero
          e33 := if box.a3 then F 3 3 else fqiZero
          e40 := if box.a4 && box.a0 then F 4 0 else fqiZero
          e41 := if box.a4 && box.a1 then F 4 1 else fqiZero
          e42 := if box.a4 && box.a2 then F 4 2 else fqiZero
          e43 := if box.a4 && box.a3 then F 4 3 else fqiZero
          e44 := if box.a4 then F 4 4 else fqiZero
          e50 := if box.a5 && box.a0 then F 5 0 else fqiZero
          e51 := if box.a5 && box.a1 then F 5 1 else fqiZero
          e52 := if box.a5 && box.a2 then F 5 2 else fqiZero
          e53 := if box.a5 && box.a3 then F 5 3 else fqiZero
          e54 := if box.a5 && box.a4 then F 5 4 else fqiZero
          e55 := if box.a5 then F 5 5 else fqiZero
          isConst := false } : FlatJet6).getE i j)
        ((deriv (deriv u) (fa ξ) * partial1 j fa ξ) * partial1 i fa ξ +
         deriv u (fa ξ) * partial2 j i fa ξ)
      rw [hgetE]
      split
      · exact fqiMem_add
          (fqiMem_mul (fqiMem_mul (huSb ξ hξ) (fPB56_getP_mem hv hA hξ j hj)) (fPB56_getP_mem hv hA hξ i hi))
          (fqiMem_mul (huFb ξ hξ) (hA.e_mem i j hi hj ξ hξ))
      · have hsym : (deriv (deriv u) (fa ξ) * partial1 j fa ξ) * partial1 i fa ξ +
            deriv u (fa ξ) * partial2 j i fa ξ =
            (deriv (deriv u) (fa ξ) * partial1 i fa ξ) * partial1 j fa ξ +
            deriv u (fa ξ) * partial2 i j fa ξ := by
          rw [partial2_comm (hA.diff2 ξ hξ) j i]; ring
        rw [hsym]
        exact fqiMem_add
          (fqiMem_mul (fqiMem_mul (huSb ξ hξ) (fPB56_getP_mem hv hA hξ i hi)) (fPB56_getP_mem hv hA hξ j hj))
          (fqiMem_mul (huFb ξ hξ) (hA.e_mem j i hj hi ξ hξ))
  · simp only [↓reduceIte]
    obtain ⟨ka, hka⟩ := hA.const_ok hc
    have heq : (fun x => u (fa x)) = fun _ => u ka := funext fun x => by rw [hka x]
    rw [heq]; rw [hka] at huV
    exact activeEncl_mkConst (u ka) uV huV

private theorem deriv_inv_eq {t : ℝ} (ht : t ≠ 0) :
    deriv (fun s : ℝ => s⁻¹) t = -(t⁻¹ * t⁻¹) := by
  rw [(hasDerivAt_inv ht).deriv]; field_simp [ht]

private theorem deriv2_inv_eq {t : ℝ} (ht : t ≠ 0) :
    deriv (deriv (fun s : ℝ => s⁻¹)) t = (t⁻¹ * t⁻¹ * t⁻¹) + (t⁻¹ * t⁻¹ * t⁻¹) := by
  have hev : deriv (fun s : ℝ => s⁻¹) =ᶠ[𝓝 t] fun s : ℝ => -(s ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact (hasDerivAt_inv hs).deriv
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (-(-(2 * t) / (t ^ 2) ^ 2)) t :=
    (h1.inv (pow_ne_zero 2 ht)).neg
  rw [h2.deriv]; field_simp [ht]; ring

private theorem deriv_sqrt_eq {t : ℝ} (ht : 0 < t) :
    deriv Real.sqrt t = (2 * Real.sqrt t)⁻¹ := by
  simpa [one_div] using (Real.hasDerivAt_sqrt (ne_of_gt ht)).deriv

private theorem deriv2_sqrt_eq {t : ℝ} (ht : 0 < t) :
    deriv (deriv Real.sqrt) t = -((2 * Real.sqrt t)⁻¹ * (2 * t)⁻¹) := by
  have hev : deriv Real.sqrt =ᶠ[𝓝 t] fun s : ℝ => (2 * Real.sqrt s)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact deriv_sqrt_eq hs
  rw [hev.deriv_eq]
  have hsq : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have h1 : HasDerivAt (fun s : ℝ => 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt t))) t :=
    (Real.hasDerivAt_sqrt (ne_of_gt ht)).const_mul 2
  have h2 : HasDerivAt (fun s : ℝ => (2 * Real.sqrt s)⁻¹) (-(2 * (1 / (2 * Real.sqrt t))) / (2 * Real.sqrt t) ^ 2) t :=
    h1.inv (mul_ne_zero two_ne_zero hsq)
  rw [h2.deriv]
  have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht)
  have hsq3 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (le_of_lt ht)
  field_simp [ne_of_gt ht, hsq]
  nlinarith

private theorem deriv2_arctan_eq (t : ℝ) :
    deriv (deriv Real.arctan) t = (-2 * t) / (1 + t ^ 2) ^ 2 := by
  have hev : deriv Real.arctan =ᶠ[𝓝 t] fun s : ℝ => (1 + s ^ 2)⁻¹ :=
    Filter.Eventually.of_forall fun s => by simp [one_div, (Real.hasDerivAt_arctan s).deriv]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ) + s ^ 2) (0 + 2 * t ^ (2 - 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)
  have h2 : HasDerivAt (fun s : ℝ => ((1 : ℝ) + s ^ 2)⁻¹) (-(0 + 2 * t ^ (2 - 1)) / (1 + t ^ 2) ^ 2) t :=
    h1.inv (by positivity : (1 + t ^ 2) ≠ 0)
  rw [h2.deriv]; ring

private theorem pRuleFlat56_sound {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    (pre : List FlatJet6) (prevF : List ((Fin 6 → ℝ) → ℝ))
    (hlen : pre.length = prevF.length)
    (hpre : ∀ (i : Nat) (A : FlatJet6) (fa : (Fin 6 → ℝ) → ℝ),
      idxGetFlat pre pre.length i = some A → idxGetF prevF i = some fa → ActiveEncl b fa A)
    (nd : OxI.NNode 6) {R : FlatJet6} {fr : (Fin 6 → ℝ) → ℝ}
    (hR : pRuleFlat56 (mkFlatBox56 b) pre.length pre nd = some R)
    (hF : evalFlatFunI prevF nd = some fr) :
    ActiveEncl b fr R := by
  have hget : ∀ i A, idxGetFlat pre pre.length i = some A →
      ∃ fa, idxGetF prevF i = some fa ∧ ActiveEncl b fa A := by
    intro i A hA
    have hi : i < pre.length := by
      unfold idxGetFlat at hA; split at hA; assumption; cases hA
    have hiF : i < prevF.length := by omega
    have hsome : ∃ fa, idxGetF prevF i = some fa := by
      unfold idxGetF
      have hlt : prevF.length - 1 - i < prevF.length := by omega
      have hnth : ∀ {α : Type} (l : List α) (k : Nat), k < l.length → ∃ v, nthOptF l k = some v := by
        intro α l
        induction l with
        | nil => intro k hk; simp at hk
        | cons x xs ih =>
          intro k hk
          cases k with
          | zero => exact ⟨x, rfl⟩
          | succ k => exact ih k (by simp at hk; omega)
      exact hnth prevF (prevF.length - 1 - i) hlt
    obtain ⟨fa, hfa⟩ := hsome
    exact ⟨fa, hfa, hpre i A fa hA hfa⟩
  rcases nd with ⟨op, a, bIdx, p0, p1, p2, p3, n0, n1, lit⟩
  unfold pRuleFlat56 at hR
  unfold evalFlatFunI at hF
  match op with
  | 0 =>
      simp only [Option.some.injEq] at hR hF; subst hR; subst hF
      exact activeEncl_mkConst (qrToQ p0 : ℝ) (fPackQR56 p0) (fqiMem_packQR56 p0)
  | 1 =>
      have hcoord : ∀ (k : Fin 6) (R : FlatJet6),
          mkCoordFlat6 (mkFlatBox56 b) k.val = some R →
          ActiveEncl b (fun x : Fin 6 → ℝ => x k) R := by
        intro k R0 hR0
        have hp1 : ∀ (i : Fin 6) (y : Fin 6 → ℝ), partial1 i (fun x : Fin 6 → ℝ => x k) y =
            if i = k then (1 : ℝ) else 0 := by
          intro i y; unfold partial1 coord
          rw [(hasFDerivAt_apply k y).fderiv]; simp [Pi.single_apply, eq_comm]
        have hp2 : ∀ (i j : Fin 6) (ξ : Fin 6 → ℝ), partial2 j i (fun x : Fin 6 → ℝ => x k) ξ = 0 := by
          intro i j ξ
          have hev : (fun y : Fin 6 → ℝ => partial1 i (fun x : Fin 6 → ℝ => x k) y) =
              fun _ => if i = k then (1 : ℝ) else 0 := funext (hp1 i)
          unfold partial2; rw [hev]; simp
        fin_cases k <;>
          (simp only [mkCoordFlat6, Option.some.injEq] at hR0; subst hR0
           refine ⟨fun x _ => contDiffAt_apply ℝ (fun _ : Fin 6 => ℝ) _ x, fqiMem_packQR56 _, ?_, ?_, fun h => by cases h⟩
           · intro i hi; rw [hp1]; fin_cases i <;> simp_all [FlatBox56.getA, FlatJet6.getG, fqiMem_one, fqiMem_zero]
           · intro i j _ _ ξ _; rw [hp2]; fin_cases i <;> fin_cases j <;> exact fqiMem_zero)
      by_cases ha : a < 6
      · simp only [ha, ↓reduceDIte, Option.some.injEq] at hF; subst hF
        exact hcoord ⟨a, ha⟩ R hR
      · unfold mkCoordFlat6 at hR
        match a, ha with
        | 0, ha | 1, ha | 2, ha | 3, ha | 4, ha | 5, ha => omega
        | _ + 6, _ => cases hR
  | 2 =>
      cases hA : idxGetFlat pre pre.length a with
      | none => simp [hA] at hR
      | some A =>
        cases hB : idxGetFlat pre pre.length bIdx with
        | none => simp [hA, hB] at hR
        | some B =>
          simp only [hA, hB, Option.some.injEq] at hR; subst hR
          obtain ⟨fa, hfa, hAE⟩ := hget a A hA
          obtain ⟨fb, hfb, hBE⟩ := hget bIdx B hB
          simp only [hfa, hfb, Option.some.injEq] at hF; subst hF
          exact activeEncl_add hv hAE hBE
  | 3 =>
      cases hA : idxGetFlat pre pre.length a with
      | none => simp [hA] at hR
      | some A =>
        cases hB : idxGetFlat pre pre.length bIdx with
        | none => simp [hA, hB] at hR
        | some B =>
          simp only [hA, hB, Option.some.injEq] at hR; subst hR
          obtain ⟨fa, hfa, hAE⟩ := hget a A hA
          obtain ⟨fb, hfb, hBE⟩ := hget bIdx B hB
          simp only [hfa, hfb, Option.some.injEq] at hF; subst hF
          exact activeEncl_sub hv hAE hBE
  | 4 =>
      by_cases hab : a == bIdx
      · rw [if_pos hab] at hR
        have heqIdx : a = bIdx := by simpa using hab
        subst heqIdx
        cases hA : idxGetFlat pre pre.length a with
        | none => simp [hA] at hR
        | some A =>
          simp only [hA, Option.some.injEq] at hR; subst hR
          obtain ⟨fa, hfa, hAE⟩ := hget a A hA
          simp only [hfa, Option.some.injEq] at hF; subst hF
          by_cases hAc : A.isConst = true
          · rw [if_pos hAc]
            obtain ⟨ka, hka⟩ := hAE.const_ok hAc
            have hvm := fqiMem_mul hAE.v_mem hAE.v_mem
            rw [hka] at hvm
            have hfeq : (fun x => fa x * fa x) = fun _ => ka * ka := funext fun x => by rw [hka x]
            rw [hfeq]; exact activeEncl_mkConst (ka * ka) (fMul A.v A.v) hvm
          · rw [if_neg hAc]; exact activeEncl_sqr hv hAE
      · rw [if_neg hab] at hR
        cases hA : idxGetFlat pre pre.length a with
        | none => simp [hA] at hR
        | some A =>
          cases hB : idxGetFlat pre pre.length bIdx with
          | none => simp [hA, hB] at hR
          | some B =>
            simp only [hA, hB, Option.some.injEq] at hR; subst hR
            obtain ⟨fa, hfa, hAE⟩ := hget a A hA
            obtain ⟨fb, hfb, hBE⟩ := hget bIdx B hB
            simp only [hfa, hfb, Option.some.injEq] at hF; subst hF
            by_cases hAB : (A.isConst && B.isConst) = true
            · rw [if_pos hAB]; rw [Bool.and_eq_true] at hAB
              obtain ⟨ka, hka⟩ := hAE.const_ok hAB.1; obtain ⟨kb, hkb⟩ := hBE.const_ok hAB.2
              have hvm := fqiMem_mul hAE.v_mem hBE.v_mem; rw [hka, hkb] at hvm
              have hfeq : (fun x => fa x * fb x) = fun _ => ka * kb := funext fun x => by rw [hka x, hkb x]
              rw [hfeq]; exact activeEncl_mkConst (ka * kb) (fMul A.v B.v) hvm
            · rw [if_neg hAB]
              by_cases hBc : B.isConst = true
              · rw [if_pos hBc]; exact activeEncl_mulK hv hAE hBE hBc
              · rw [if_neg hBc]
                by_cases hAc : A.isConst = true
                · rw [if_pos hAc]
                  have hcomm : (fun x => fa x * fb x) = fun x => fb x * fa x := funext fun x => mul_comm _ _
                  rw [hcomm]; exact activeEncl_mulK hv hBE hAE hAc
                · rw [if_neg hAc]; exact activeEncl_mulS hv hAE hBE
  | 5 =>
      cases hA : idxGetFlat pre pre.length a with
      | none => simp [hA] at hR
      | some A =>
        simp only [hA] at hR
        obtain ⟨fa, hfa, hAE⟩ := hget a A hA
        simp only [hfa, Option.some.injEq] at hF; subst hF
        unfold fInvJet56 at hR
        by_cases hAc : A.isConst = true
        · rw [if_pos hAc] at hR
          split at hR
          · rename_i hok; injection hR with hReq; subst hReq
            obtain ⟨ka, hka⟩ := hAE.const_ok hAc
            have hv0 := hAE.v_mem; rw [hka] at hv0
            obtain ⟨_, hinv⟩ := fqiMem_inv hok hv0
            have hfeq : (fun x => (fa x)⁻¹) = fun _ => ka⁻¹ := funext fun x => by rw [hka x]
            rw [hfeq]; exact activeEncl_mkConst ka⁻¹ (fInv A.v) hinv
          · cases hR
        · rw [if_neg hAc] at hR
          dsimp only at hR
          split at hR
          · rename_i hok; injection hR with hReq; subst hReq
            rw [Bool.and_eq_true] at hok
            obtain ⟨h0c, hinvV⟩ := fqiMem_inv hok.1 hAE.v_mem
            refine activeEncl_unary hv (fun t : ℝ => t⁻¹) hAE _ _ _ _ ?_ hinvV ?_ ?_ ?_
            · intro x hx
              exact contDiffAt_inv ℝ (fqiMem_inv hok.2 (fVB56_mem hv hAE hx)).1
            · rw [deriv_inv_eq h0c]; exact fqiMem_neg (fqiMem_mul hinvV hinvV)
            · intro x hx
              obtain ⟨h0x, hinvB⟩ := fqiMem_inv hok.2 (fVB56_mem hv hAE hx)
              rw [deriv_inv_eq h0x]; exact fqiMem_neg (fqiMem_mul hinvB hinvB)
            · intro x hx
              obtain ⟨h0x, hinvB⟩ := fqiMem_inv hok.2 (fVB56_mem hv hAE hx)
              rw [deriv2_inv_eq h0x]
              exact fqiMem_dbl (fqiMem_mul (fqiMem_mul hinvB hinvB) hinvB)
          · cases hR
  | 6 =>
      cases hA : idxGetFlat pre pre.length a with
      | none => simp [hA] at hR
      | some A =>
        simp only [hA] at hR
        obtain ⟨fa, hfa, hAE⟩ := hget a A hA
        simp only [hfa, Option.some.injEq] at hF; subst hF
        unfold fSqrtJet56 at hR
        dsimp only at hR
        cases hbr1 : fSqrtBracket56 A.v p0 p1 with
        | none => simp [hbr1] at hR
        | some uV =>
          cases hbr2 : fSqrtBracket56 (fVB56 (mkFlatBox56 b) A) p2 p3 with
          | none => simp [hbr1, hbr2] at hR
          | some uB =>
            simp only [hbr1, hbr2] at hR
            split at hR
            · rename_i hpos; injection hR with hReq; subst hReq
              rw [Bool.and_eq_true, Bool.and_eq_true] at hpos
              obtain ⟨hcPos, huVm⟩ := fSqrtBracket56_sound hbr1 hAE.v_mem
              have hInvV1 : fInvOK (fDbl uV) = true := by unfold fInvOK; simp [hpos.1.1]
              have hInvV2 : fInvOK (fDbl uB) = true := by unfold fInvOK; simp [hpos.1.2]
              have hInvVB : fInvOK (fDbl (fVB56 (mkFlatBox56 b) A)) = true := by unfold fInvOK; simp [hpos.2]
              refine activeEncl_unary hv Real.sqrt hAE _ _ _ _ ?_ huVm ?_ ?_ ?_
              · intro x hx
                obtain ⟨hxPos, _⟩ := fSqrtBracket56_sound hbr2 (fVB56_mem hv hAE hx)
                exact Real.contDiffAt_sqrt (ne_of_gt hxPos)
              · rw [deriv_sqrt_eq hcPos]
                exact (fqiMem_inv hInvV1 (by simpa [two_mul] using fqiMem_dbl huVm)).2
              · intro x hx
                obtain ⟨hxPos, huBm⟩ := fSqrtBracket56_sound hbr2 (fVB56_mem hv hAE hx)
                rw [deriv_sqrt_eq hxPos]
                exact (fqiMem_inv hInvV2 (by simpa [two_mul] using fqiMem_dbl huBm)).2
              · intro x hx
                have hVBm := fVB56_mem hv hAE hx
                obtain ⟨hxPos, huBm⟩ := fSqrtBracket56_sound hbr2 hVBm
                rw [deriv2_sqrt_eq hxPos]
                have h1 : fqiMem (fInv (fDbl uB)) (2 * Real.sqrt (fa x))⁻¹ := by
                  have h1' := (fqiMem_inv hInvV2 (fqiMem_dbl huBm)).2
                  rwa [← two_mul] at h1'
                have h2 : fqiMem (fInv (fDbl (fVB56 (mkFlatBox56 b) A))) (2 * fa x)⁻¹ := by
                  have h2' := (fqiMem_inv hInvVB (fqiMem_dbl hVBm)).2
                  rwa [← two_mul] at h2'
                exact fqiMem_neg (fqiMem_mul h1 h2)
            · cases hR
  | 7 =>
      unfold lpLit7Flat56 at hR
      match a with
      | 0 => simp at hR hF; subst hR; subst hF; exact activeEncl_mkConst _ fPi2 fPi2_mem
      | 1 => simp at hR hF; subst hR; subst hF; exact activeEncl_mkConst _ fPi4 fPi4_mem
      | 2 => simp at hR hF; subst hR; subst hF; exact activeEncl_mkConst _ fPi fPi_mem
      | 3 => simp at hR hF; subst hR; subst hF; exact activeEncl_mkConst _ fSol0 fSol0_mem
      | 4 => simp at hR hF; subst hR; subst hF; exact activeEncl_mkConst _ fConst1 fConst1_mem
      | 5 => simp at hR hF; subst hR; subst hF; exact activeEncl_mkConst _ fRhoSlope fRhoSlope_mem
      | 6 => simp at hR hF; subst hR; subst hF; exact activeEncl_mkConst _ fSqrt8 fSqrt8_mem
      | _ + 7 => cases hR
  | 11 =>
      cases hA : idxGetFlat pre pre.length a with
      | none => simp [hA] at hR
      | some A =>
        simp only [hA] at hR
        obtain ⟨fa, hfa, hAE⟩ := hget a A hA
        simp only [hfa, Option.some.injEq] at hF; subst hF
        unfold fAtanJet56 at hR
        split at hR
        · injection hR with hReq; subst hReq
          refine activeEncl_unary hv Real.arctan hAE _ _ _ _
            (fun _ _ => Real.contDiff_arctan.contDiffAt)
            (fAtanValuePX_sound hAE.v_mem) ?_ ?_ ?_
          · rw [(Real.hasDerivAt_arctan _).deriv, one_div]; exact fAtanFirst_sound hAE.v_mem
          · intro x hx
            rw [(Real.hasDerivAt_arctan _).deriv, one_div]
            exact fAtanFirst_sound (fVB56_mem hv hAE hx)
          · intro x hx
            rw [deriv2_arctan_eq]; exact fCapTight_sound (fVB56_mem hv hAE hx)
        · cases hR
  | 8 | 9 | 10 | _ + 12 => cases hR

private theorem idxGetFlat_cons {x : FlatJet6} {pre : List FlatJet6} {i : Nat} :
    idxGetFlat (x :: pre) (pre.length + 1) i =
      if i = pre.length then some x else idxGetFlat pre pre.length i := by
  unfold idxGetFlat
  by_cases heq : i = pre.length
  · subst heq; simp [listGetFlat]
  · by_cases hlt : i < pre.length
    · have hlt1 : i < pre.length + 1 := by omega
      have hsub : pre.length - i = (pre.length - 1 - i) + 1 := by omega
      simp only [heq, hlt, hlt1, ↓reduceIte, Nat.add_sub_cancel, hsub, listGetFlat]
    · have hnot : ¬ i < pre.length + 1 := by omega
      simp [heq, hlt, hnot]

private theorem idxGetF_cons {α : Type} {x : α} {pre : List α} {i : Nat}
    (hi : i ≤ pre.length) :
    idxGetF (x :: pre) i =
      if i = pre.length then some x else idxGetF pre i := by
  unfold idxGetF
  simp only [List.length_cons, Nat.add_sub_cancel]
  by_cases heq : i = pre.length
  · subst heq; simp [nthOptF]
  · have hsub : pre.length - i = (pre.length - 1 - i) + 1 := by omega
    rw [if_neg heq, hsub]; rfl

private theorem pFuseNodesFlat56_sound {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    ∀ (nodes : List (OxI.NNode 6)) (pre : List FlatJet6) (prevF : List ((Fin 6 → ℝ) → ℝ))
      (out : List FlatJet6) (outF : List ((Fin 6 → ℝ) → ℝ)),
      pre.length = prevF.length →
      (∀ (i : Nat) (A : FlatJet6) (fa : (Fin 6 → ℝ) → ℝ),
        idxGetFlat pre pre.length i = some A → idxGetF prevF i = some fa → ActiveEncl b fa A) →
      pFuseNodesFlat56 (mkFlatBox56 b) nodes pre.length pre = some out →
      FoldF evalFlatFunI nodes prevF = some outF →
      out.length = outF.length ∧
      (∀ (A : FlatJet6) (fa : (Fin 6 → ℝ) → ℝ) (restA : List FlatJet6) (restF : List ((Fin 6 → ℝ) → ℝ)),
        out = A :: restA → outF = fa :: restF → ActiveEncl b fa A)
  | [], pre, prevF, out, outF, hlen, hpre, hout, houtF => by
      simp only [pFuseNodesFlat56, Option.some.injEq] at hout; subst hout
      simp only [FoldF, Option.some.injEq] at houtF; subst houtF
      refine ⟨hlen, fun A fa restA restF hA hF => ?_⟩
      subst hA; subst hF
      have hiA : idxGetFlat (A :: restA) (A :: restA).length restA.length = some A := by
        simp [idxGetFlat, listGetFlat]
      have hiF : idxGetF (fa :: restF) restA.length = some fa := by
        simp only [List.length_cons] at hlen
        have hlr : restA.length = restF.length := by omega
        rw [hlr]; simp [idxGetF, nthOptF]
      exact hpre restA.length A fa hiA hiF
  | nd :: rest, pre, prevF, out, outF, hlen, hpre, hout, houtF => by
      simp only [pFuseNodesFlat56] at hout
      split at hout
      · cases hR : pRuleFlat56 (mkFlatBox56 b) pre.length pre nd with
        | none => simp [hR] at hout
        | some R =>
          simp only [hR] at hout
          simp only [FoldF] at houtF
          cases hfr : evalFlatFunI prevF nd with
          | none => simp [hfr] at houtF
          | some fr =>
            simp only [hfr] at houtF
            have hRE : ActiveEncl b fr R := pRuleFlat56_sound hv pre prevF hlen hpre nd hR hfr
            have hpre' : ∀ (i : Nat) (A : FlatJet6) (fa : (Fin 6 → ℝ) → ℝ),
                idxGetFlat (R :: pre) (R :: pre).length i = some A →
                idxGetF (fr :: prevF) i = some fa → ActiveEncl b fa A := by
              intro i A fa hAi hfi
              simp only [List.length_cons] at hAi
              have hi_le : i ≤ prevF.length := by
                unfold idxGetFlat at hAi
                split at hAi
                · omega
                · cases hAi
              rw [idxGetFlat_cons] at hAi; rw [idxGetF_cons hi_le, ← hlen] at hfi
              by_cases heq : i = pre.length
              · simp only [if_pos heq, Option.some.injEq] at hAi hfi
                subst hAi; subst hfi; exact hRE
              · simp only [if_neg heq] at hAi hfi; exact hpre i A fa hAi hfi
            exact pFuseNodesFlat56_sound hv rest (R :: pre) (fr :: prevF) out outF
              (by simp [hlen]) hpre' (by simpa [List.length_cons] using hout) houtF
      · cases hout

private noncomputable def k2EvalLit7V2 (nd : OxI.NNode 6) : Option ((Fin 6 → ℝ) → ℝ) :=
  match nd.a with
  | 0 => some (fun _ => Real.pi / 2)
  | 1 => some (fun _ => Real.pi / 4)
  | 2 => some (fun _ => Real.pi)
  | 3 => some (fun _ => sol0)
  | 4 => some (fun _ => const1)
  | 5 => some (fun _ => (25 / 13 : ℝ) * const1)
  | 6 => some (fun _ => Real.sqrt 8)
  | _ => none

private theorem nthOptF_eq_nthOptG {α : Type} :
    ∀ (l : List α) (k : Nat), nthOptF l k = OxI.nthOptG l k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => nthOptF_eq_nthOptG xs k

private theorem idxGetF_eq_idxGetG {α : Type} (l : List α) (i : Nat) :
    idxGetF l i = OxI.idxGetG l i :=
  nthOptF_eq_nthOptG l (l.length - 1 - i)

private theorem foldF_evalFlatFunI_eq_foldV2 :
    ∀ (nodes : List (OxI.NNode 6)) (acc : List ((Fin 6 → ℝ) → ℝ)),
      FoldF evalFlatFunI nodes acc = V2Sound.foldV2 k2EvalLit7V2 nodes acc
  | [], _ => rfl
  | nd :: rest, acc => by
      have hstep : evalFlatFunI acc nd = V2Sound.evalV2Fun k2EvalLit7V2 acc nd := by
        rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
        match op with
        | 0 | 1 | 7 | 8 | 9 | 10 | _ + 12 => rfl
        | 2 | 3 | 4 =>
          simp only [evalFlatFunI, V2Sound.evalV2Fun, idxGetF_eq_idxGetG]
          cases OxI.idxGetG acc a <;> cases OxI.idxGetG acc nb <;> rfl
        | 5 | 6 | 11 =>
          simp only [evalFlatFunI, V2Sound.evalV2Fun, idxGetF_eq_idxGetG]
          cases OxI.idxGetG acc a <;> rfl
      simp only [FoldF, V2Sound.foldV2, hstep]
      cases V2Sound.evalV2Fun k2EvalLit7V2 acc nd with
      | none => rfl
      | some f => exact foldF_evalFlatFunI_eq_foldV2 rest (f :: acc)

private theorem k2_pS56_eq_pSNat56_R : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

private theorem k2_fqiMem_of_siMem {I : SI} {v : ℝ} (h : V2Sound.siMem I v) : fqiMem (siToFQI I) v := by
  have h1 := V2Sound.siMem_iff_fqi.mp h
  unfold fqiMem; rw [k2_pS56_eq_pSNat56_R]; exact h1

private theorem k2_siMem_pos_of_fqiMem {lo hi : Nat} {v : ℝ} (h : fqiMem ⟨lo, hi⟩ v) :
    V2Sound.siMem (.pos lo hi) v := by
  unfold fqiMem at h; rw [k2_pS56_eq_pSNat56_R] at h
  simpa [V2Sound.siMem] using h

private theorem k2_lpLit7S56_sound {box : SBox56} {b : CBox6}
    (nd : OxI.NNode 6) (R : SJet56) (fr : (Fin 6 → ℝ) → ℝ)
    (hR : lpLit7S56 nd = some R) (hF : k2EvalLit7V2 nd = some fr) :
    V2Sound.SActiveEncl box b fr R := by
  rcases nd with ⟨op, a, nb, p0, p1, p2, p3⟩
  unfold lpLit7S56 at hR; unfold k2EvalLit7V2 at hF; dsimp only at hR hF
  match a with
  | 0 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fPi2_mem)
  | 1 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fPi4_mem)
  | 2 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fPi_mem)
  | 3 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fSol0_mem)
  | 4 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fConst1_mem)
  | 5 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fRhoSlope_mem)
  | 6 => injection hR with hR; subst hR; injection hF with hF; subst hF; exact V2Sound.sActiveEncl_const _ (k2_siMem_pos_of_fqiMem fSqrt8_mem)
  | _ + 7 => cases hR

private theorem k2_sActiveEncl_to_activeEncl {b : CBox6} {ff : (Fin 6 → ℝ) → ℝ} {X : SJet56}
    (h : V2Sound.SActiveEncl (flatBox56ToSBox (mkFlatBox56 b)) b ff X) :
    ActiveEncl b ff (sJetToFlatJet6 X) where
  diff2 := fun x hx => h.diff2 x hx
  v_mem := by rw [V2Sound.sJetToFlatJet6_v]; exact k2_fqiMem_of_siMem h.v_mem
  g_mem := fun i hi => by
    have hi' : (flatBox56ToSBox (mkFlatBox56 b)).a.get i = true := by fin_cases i <;> exact hi
    rw [V2Sound.sJetToFlatJet6_getG]; exact k2_fqiMem_of_siMem (h.g_mem i hi')
  e_mem := fun i j hi hj ξ hξ => by
    have hi' : (flatBox56ToSBox (mkFlatBox56 b)).a.get i = true := by fin_cases i <;> exact hi
    have hj' : (flatBox56ToSBox (mkFlatBox56 b)).a.get j = true := by fin_cases j <;> exact hj
    rw [V2Sound.sJetToFlatJet6_getE]; exact k2_fqiMem_of_siMem (h.e_mem i j hi' hj' ξ hξ)
  const_ok := fun hc => by rw [V2Sound.sJetToFlatJet6_isConst] at hc; cases hc

/-- **Master `Flat56` Root Evaluator Soundness**: if `pEvalRootFlat56` returns `some root`
on a valid box, then `ActiveEncl b ff root` holds for the exact real function `ff`! -/
theorem k2EvalRootFlat56_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : FlatJet6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hfoldF : FoldF evalFlatFunI nodes [] = some (ff :: fs))
    (heval : pEvalRootFlat56 (mkFlatBox56 b) nodes = some root) :
    ActiveEncl b ff root := by
  unfold pEvalRootFlat56 at heval
  cases hs : sEvalRoot56 false lpLit7S56 (flatBox56ToSBox (mkFlatBox56 b)) nodes with
  | none => rw [hs] at heval; cases heval
  | some sroot =>
    rw [hs] at heval; injection heval with hr; subst hr
    rw [foldF_evalFlatFunI_eq_foldV2] at hfoldF
    exact k2_sActiveEncl_to_activeEncl
      (V2Sound.sEvalRoot56_sound (V2Sound.flatBox56ToSBox_ok hv) k2_lpLit7S56_sound hfoldF hs)

/-! ## 5. Soundness of Leaf Evaluators (`K2T`, `QuadCert`, `DualChol`) at `2^56` -/

/-- Soundness of Evaluator 1: `pSlackOk56` (3-line corollary of `fVB56_mem`). -/
theorem k2SlackOk56_pos {b : CBox6} {root : FlatJet6} {ff : (Fin 6 → ℝ) → ℝ}
    (hv : boxValidB b.lo b.hi = true) (h : ActiveEncl b ff root)
    (hok : pSlackOk56 (mkFlatBox56 b) root = true) :
    ∀ x, boxMem6 b x → 0 < ff x := by
  intro x hx
  unfold pSlackOk56 at hok
  simp only [decide_eq_true_eq] at hok
  have hvb := (fVB56_mem hv h hx).1
  unfold fVB56 at hvb
  cases hc : root.isConst
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hvb
    have hpos : (0 : ℝ) < ((root.v.lo - fInfl56 (mkFlatBox56 b) root : Int) : ℝ) / (pS56 : ℝ) :=
      div_pos (by exact_mod_cast Int.sub_pos.mpr hok) f56_pS_pos_R
    linarith
  · simp only [hc, ↓reduceIte] at hvb
    have hinf0 : fInfl56 (mkFlatBox56 b) root = 0 := by unfold fInfl56; simp [hc]
    rw [hinf0] at hok
    have hpos : (0 : ℝ) < (root.v.lo : ℝ) / (pS56 : ℝ) :=
      div_pos (by exact_mod_cast hok) f56_pS_pos_R
    linarith


end Kepler.Nli.T11Direct.K2Flat56Sound
