module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.MatanSeries

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open OxI (pS)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 boxValidB boxSplitLeft boxSplitRight tBox qrToQ qrVal qrVal_le qrVal_lt FoldI
  evalOxFunI evalOxFun6I evalOxFunI_eq_evalOxFun6I evalNodeFunI pqiMem oxLit7R)
open Kepler.Nli.Engines.OxCompact.PJet96 (pintR InBox JetEncl96 StackEncl Lit7Sound
  pqiMem_add pqiMem_pMulS pPB_mem pVB_mem pAtanLoPoly_le_arctan arctan_le_pAtanHiPoly
  jetEncl_comp_unary pRuleSymK2_sound lit7Sound_oxLit7P)
open Kepler.Nli.Engines.LpCompact (pFloorDiv pCeilDiv pCheckDualChol wpOfBox
  boxMidR boxRadR boxRadR_nonneg boxRadR_le_wp boxPinFace memSymPair
  pSlackOk_pos pCheckDualChol_pos pCheckMonoDir_sound)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 4000000

/-! ## 4. Series Loop Invariants & `pMatanPt_sound` / `pMatanInterval_sound` -/

private theorem ms_pFloor_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ OxI.pFloor (a * b) := by
  have h : OxI.pFloor (a * b) = (a * b).ediv (pS : Int) := rfl
  rw [h]; exact Int.ediv_nonneg (mul_nonneg ha hb) (le_of_lt ms_pS_pos_I)

private theorem ms_pFloor_mul_le {a b : Int} {x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : (a : ℝ) / (pS : ℝ) ≤ x) (hby : (b : ℝ) / (pS : ℝ) ≤ y) :
    ((OxI.pFloor (a * b) : Int) : ℝ) / (pS : ℝ) ≤ x * y := by
  have hpS := ms_pS_pos_R
  have hf := ms_pFloor_le (a * b)
  have h1 : ((OxI.pFloor (a * b) : Int) : ℝ) / (pS : ℝ) ≤ ((a : ℝ) / (pS : ℝ)) * ((b : ℝ) / (pS : ℝ)) := by
    have := div_le_div_of_nonneg_right hf hpS.le
    refine le_trans this (le_of_eq ?_)
    push_cast; field_simp [ne_of_gt hpS]
  have haR : (0 : ℝ) ≤ (a : ℝ) / (pS : ℝ) := div_nonneg (by exact_mod_cast ha) hpS.le
  have hbR : (0 : ℝ) ≤ (b : ℝ) / (pS : ℝ) := div_nonneg (by exact_mod_cast hb) hpS.le
  exact le_trans h1 (mul_le_mul hax hby hbR (le_trans haR hax))

private theorem ms_le_pCeil_mul {a b : Int} {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ (a : ℝ) / (pS : ℝ)) (hyb : y ≤ (b : ℝ) / (pS : ℝ)) :
    x * y ≤ ((OxI.pCeil (a * b) : Int) : ℝ) / (pS : ℝ) := by
  have hpS := ms_pS_pos_R
  have hc := ms_div_le_pCeil (a * b)
  have h1 : ((a : ℝ) / (pS : ℝ)) * ((b : ℝ) / (pS : ℝ)) ≤ ((OxI.pCeil (a * b) : Int) : ℝ) / (pS : ℝ) := by
    have := div_le_div_of_nonneg_right hc hpS.le
    refine le_trans (le_of_eq ?_) this
    push_cast; field_simp [ne_of_gt hpS]
  exact le_trans (mul_le_mul hxa hyb hy (le_trans hx hxa)) h1

private theorem ms_pFloorDiv_term_le {p m d : Int} {val : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (hval : (p : ℝ) / (pS : ℝ) ≤ val) :
    ((pFloorDiv (p * m) d : Int) : ℝ) / (pS : ℝ) ≤ (m : ℝ) * val / (d : ℝ) := by
  have hpS := ms_pS_pos_R
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := div_le_div_of_nonneg_right (ms_pFloorDiv_le (p * m) d hd) hpS.le
  have h2 : ((p * m : Int) : ℝ) / (d : ℝ) / (pS : ℝ) = (m : ℝ) * ((p : ℝ) / (pS : ℝ)) / (d : ℝ) := by
    push_cast; ring
  rw [h2] at h1
  exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval hmR) hdR.le)

private theorem ms_term_le_pCeilDiv {p m d : Int} {val : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (hval : val ≤ (p : ℝ) / (pS : ℝ)) :
    (m : ℝ) * val / (d : ℝ) ≤ ((pCeilDiv (p * m) d : Int) : ℝ) / (pS : ℝ) := by
  have hpS := ms_pS_pos_R
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (p * m) d hd) hpS.le
  have h2 : ((p * m : Int) : ℝ) / (d : ℝ) / (pS : ℝ) = (m : ℝ) * ((p : ℝ) / (pS : ℝ)) / (d : ℝ) := by
    push_cast; ring
  rw [h2] at h1
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hval hmR) hdR.le) h1

private theorem matanPosSeriesAux_inv (x : Int) (hx : 0 ≤ x) :
    ∀ (rem k : Nat) (plo phi flo fhi fplo fphi fpplo fpphi : Int),
      let xr : ℝ := (x : ℝ) / (pS : ℝ)
      0 ≤ plo → (plo : ℝ) / (pS : ℝ) ≤ xr ^ k → xr ^ k ≤ (phi : ℝ) / (pS : ℝ) →
      let res := matanPosSeriesAux x rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * xr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j + 1) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, (-1 : ℝ) ^ (k + j) * ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * xr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / (pS : ℝ) ≤ (flo : ℝ) / (pS : ℝ) + s0 ∧ (fhi : ℝ) / (pS : ℝ) + s0 ≤ (res.1.2 : ℝ) / (pS : ℝ)) ∧
      ((res.2.1.1 : ℝ) / (pS : ℝ) ≤ (fplo : ℝ) / (pS : ℝ) + s1 ∧ (fphi : ℝ) / (pS : ℝ) + s1 ≤ (res.2.1.2 : ℝ) / (pS : ℝ)) ∧
      ((res.2.2.1.1 : ℝ) / (pS : ℝ) ≤ (fpplo : ℝ) / (pS : ℝ) + s2 ∧ (fpphi : ℝ) / (pS : ℝ) + s2 ≤ (res.2.2.1.2 : ℝ) / (pS : ℝ)) ∧
      xr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / (pS : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi xr _ _ hphi
    simp [matanPosSeriesAux, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi xr hplo_nn hplo hphi
    have hpS := ms_pS_pos_R
    have hxr_nn : 0 ≤ xr := div_nonneg (by exact_mod_cast hx) hpS.le
    have hplo' : (OxI.pFloor (plo * x) : ℝ) / (pS : ℝ) ≤ xr ^ (k + 1) := by
      rw [pow_succ]; exact ms_pFloor_mul_le hplo_nn hx hplo (le_refl xr)
    have hphi' : xr ^ (k + 1) ≤ (OxI.pCeil (phi * x) : ℝ) / (pS : ℝ) := by
      rw [pow_succ]; exact ms_le_pCeil_mul (pow_nonneg hxr_nn k) hxr_nn hphi (le_refl xr)
    have hplo'_nn : 0 ≤ OxI.pFloor (plo * x) := ms_pFloor_mul_nonneg hplo_nn hx
    -- Unfold 1 step of matanPosSeriesAux
    set d0 : Int := Int.ofNat (2 * k + 1)
    set d1 : Int := Int.ofNat (2 * k + 3)
    set d2 : Int := Int.ofNat (2 * k + 5)
    set m1 : Int := Int.ofNat (k + 1)
    set m2 : Int := Int.ofNat ((k + 2) * (k + 1))
    have hd0p : 0 < d0 := Int.natCast_pos.mpr (by omega)
    have hd1p : 0 < d1 := Int.natCast_pos.mpr (by omega)
    have hd2p : 0 < d2 := Int.natCast_pos.mpr (by omega)
    have hm1p : 0 ≤ m1 := Int.natCast_nonneg _
    have hm2p : 0 ≤ m2 := Int.natCast_nonneg _
    have ht0l : ((pFloorDiv plo d0 : Int) : ℝ) / (pS : ℝ) ≤ xr ^ k / (2 * (k : ℕ) + 1 : ℝ) := by
      have := ms_pFloorDiv_term_le (p := plo) (m := 1) (d := d0) (by decide) hd0p hplo
      simpa [d0] using this
    have ht0h : xr ^ k / (2 * (k : ℕ) + 1 : ℝ) ≤ ((pCeilDiv phi d0 : Int) : ℝ) / (pS : ℝ) := by
      have := ms_term_le_pCeilDiv (p := phi) (m := 1) (d := d0) (by decide) hd0p hphi
      simpa [d0] using this
    have ht1l : ((pFloorDiv (plo * m1) d1 : Int) : ℝ) / (pS : ℝ) ≤ ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 3 : ℝ) := by
      have := ms_pFloorDiv_term_le (p := plo) (m := m1) (d := d1) hm1p hd1p hplo
      simpa [m1, d1] using this
    have ht1h : ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 3 : ℝ) ≤ ((pCeilDiv (phi * m1) d1 : Int) : ℝ) / (pS : ℝ) := by
      have := ms_term_le_pCeilDiv (p := phi) (m := m1) (d := d1) hm1p hd1p hphi
      simpa [m1, d1] using this
    have ht2l : ((pFloorDiv (plo * m2) d2 : Int) : ℝ) / (pS : ℝ) ≤ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 5 : ℝ) := by
      have := ms_pFloorDiv_term_le (p := plo) (m := m2) (d := d2) hm2p hd2p hplo
      simpa [m2, d2, mul_assoc] using this
    have ht2h : ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * xr ^ k / (2 * (k : ℕ) + 5 : ℝ) ≤ ((pCeilDiv (phi * m2) d2 : Int) : ℝ) / (pS : ℝ) := by
      have := ms_term_le_pCeilDiv (p := phi) (m := m2) (d := d2) hm2p hd2p hphi
      simpa [m2, d2, mul_assoc] using this
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) := by
      intro f; rw [Finset.sum_range_succ']; simp [add_comm, add_left_comm, add_assoc]
    by_cases hev : k % 2 == 0
    · have hm1 : (-1 : ℝ) ^ k = 1 := by
        have hk : k % 2 = 0 := by simpa using hev
        obtain ⟨q, hq⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
        rw [hq, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ, hm1]; ring
      have hih := ih (k + 1) (OxI.pFloor (plo * x)) (OxI.pCeil (phi * x))
        (flo + pFloorDiv plo d0) (fhi + pCeilDiv phi d0)
        (fplo - pCeilDiv (phi * m1) d1) (fphi - pFloorDiv (plo * m1) d1)
        (fpplo + pFloorDiv (plo * m2) d2) (fpphi + pCeilDiv (phi * m2) d2)
        hplo'_nn hplo' hphi'
      dsimp only [matanPosSeriesAux]
      simp only [hev, ↓reduceIte]
      have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) + (b : ℝ) / (pS : ℝ) := by
        intro a b; push_cast; ring
      have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) - (b : ℝ) / (pS : ℝ) := by
        intro a b; push_cast; ring
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1, one_mul]
        have := hih.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1, one_mul]
        have := hih.1.2; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s]
        have hneg1 : (-1 : ℝ) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3) = -(((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3)) := by ring
        have := hih.2.1.1; rw [hsub_div] at this; rw [hneg1]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s]
        have hneg1 : (-1 : ℝ) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3) = -(((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 3)) := by ring
        have := hih.2.1.2; rw [hsub_div] at this; rw [hneg1]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1, one_mul]
        have := hih.2.2.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1, one_mul]
        have := hih.2.2.1.2; rw [hadd_div] at this; linarith
      · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2
    · have hm1 : (-1 : ℝ) ^ k = -1 := by
        have hk : k % 2 = 1 := by simp only [beq_iff_eq] at hev; omega
        obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
        rw [hq, pow_succ, pow_mul]; norm_num
      have hm1s : (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ, hm1]; ring
      have hih := ih (k + 1) (OxI.pFloor (plo * x)) (OxI.pCeil (phi * x))
        (flo - pCeilDiv phi d0) (fhi - pFloorDiv plo d0)
        (fplo + pFloorDiv (plo * m1) d1) (fphi + pCeilDiv (phi * m1) d1)
        (fpplo - pCeilDiv (phi * m2) d2) (fpphi - pFloorDiv (plo * m2) d2)
        hplo'_nn hplo' hphi'
      dsimp only [matanPosSeriesAux]
      simp only [hev, Bool.false_eq_true, ↓reduceIte]
      have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) + (b : ℝ) / (pS : ℝ) := by
        intro a b; push_cast; ring
      have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) - (b : ℝ) / (pS : ℝ) := by
        intro a b; push_cast; ring
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1]
        have hneg0 : (-1 : ℝ) * xr ^ k / (2 * (k : ℝ) + 1) = -(xr ^ k / (2 * (k : ℝ) + 1)) := by ring
        have := hih.1.1; rw [hsub_div] at this; rw [hneg0]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * xr ^ n / (2 * n + 1 : ℝ)), hm1]
        have hneg0 : (-1 : ℝ) * xr ^ k / (2 * (k : ℝ) + 1) = -(xr ^ k / (2 * (k : ℝ) + 1)) := by ring
        have := hih.1.2; rw [hsub_div] at this; rw [hneg0]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s, one_mul]
        have := hih.2.1.1; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 3 : ℝ)), hm1s, one_mul]
        have := hih.2.1.2; rw [hadd_div] at this; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1]
        have hneg2 : (-1 : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5) =
            -(((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5)) := by ring
        have := hih.2.2.1.1; rw [hsub_div] at this; rw [hneg2]; linarith
      · rw [hsplit (fun n => (-1 : ℝ) ^ n * ((n : ℝ) + 2) * ((n : ℝ) + 1) * xr ^ n / (2 * n + 5 : ℝ)), hm1]
        have hneg2 : (-1 : ℝ) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5) =
            -(((k : ℝ) + 2) * ((k : ℝ) + 1) * xr ^ k / (2 * (k : ℝ) + 5)) := by ring
        have := hih.2.2.1.2; rw [hsub_div] at this; rw [hneg2]; linarith
      · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2

private theorem matanNegSeriesAux_inv (rI : Int) (hr : 0 ≤ rI) :
    ∀ (rem k : Nat) (plo phi flo fhi fplo fphi fpplo fpphi : Int),
      let rr : ℝ := (rI : ℝ) / (pS : ℝ)
      0 ≤ plo → (plo : ℝ) / (pS : ℝ) ≤ rr ^ k → rr ^ k ≤ (phi : ℝ) / (pS : ℝ) →
      let res := matanNegSeriesAux rI rem k plo phi flo fhi fplo fphi fpplo fpphi
      let s0 := ∑ j ∈ Finset.range rem, rr ^ (k + j) / (2 * (k + j : ℕ) + 1 : ℝ)
      let s1 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 3 : ℝ)
      let s2 := ∑ j ∈ Finset.range rem, ((k + j : ℕ) + 2 : ℝ) * ((k + j : ℕ) + 1 : ℝ) * rr ^ (k + j) / (2 * (k + j : ℕ) + 5 : ℝ)
      ((res.1.1 : ℝ) / (pS : ℝ) ≤ (flo : ℝ) / (pS : ℝ) + s0 ∧ (fhi : ℝ) / (pS : ℝ) + s0 ≤ (res.1.2 : ℝ) / (pS : ℝ)) ∧
      ((res.2.1.1 : ℝ) / (pS : ℝ) ≤ (fplo : ℝ) / (pS : ℝ) - s1 ∧ (fphi : ℝ) / (pS : ℝ) - s1 ≤ (res.2.1.2 : ℝ) / (pS : ℝ)) ∧
      ((res.2.2.1.1 : ℝ) / (pS : ℝ) ≤ (fpplo : ℝ) / (pS : ℝ) + s2 ∧ (fpphi : ℝ) / (pS : ℝ) + s2 ≤ (res.2.2.1.2 : ℝ) / (pS : ℝ)) ∧
      rr ^ (k + rem) ≤ (res.2.2.2 : ℝ) / (pS : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi rr _ _ hphi
    simp [matanNegSeriesAux, hphi]
  | succ r ih =>
    intro k plo phi flo fhi fplo fphi fpplo fpphi rr hplo_nn hplo hphi
    have hpS := ms_pS_pos_R
    have hrr_nn : 0 ≤ rr := div_nonneg (by exact_mod_cast hr) hpS.le
    have hplo' : (OxI.pFloor (plo * rI) : ℝ) / (pS : ℝ) ≤ rr ^ (k + 1) := by
      rw [pow_succ]; exact ms_pFloor_mul_le hplo_nn hr hplo (le_refl rr)
    have hphi' : rr ^ (k + 1) ≤ (OxI.pCeil (phi * rI) : ℝ) / (pS : ℝ) := by
      rw [pow_succ]; exact ms_le_pCeil_mul (pow_nonneg hrr_nn k) hrr_nn hphi (le_refl rr)
    have hplo'_nn : 0 ≤ OxI.pFloor (plo * rI) := ms_pFloor_mul_nonneg hplo_nn hr
    set d0 : Int := Int.ofNat (2 * k + 1)
    set d1 : Int := Int.ofNat (2 * k + 3)
    set d2 : Int := Int.ofNat (2 * k + 5)
    set m1 : Int := Int.ofNat (k + 1)
    set m2 : Int := Int.ofNat ((k + 2) * (k + 1))
    have hd0p : 0 < d0 := Int.natCast_pos.mpr (by omega)
    have hd1p : 0 < d1 := Int.natCast_pos.mpr (by omega)
    have hd2p : 0 < d2 := Int.natCast_pos.mpr (by omega)
    have hm1p : 0 ≤ m1 := Int.natCast_nonneg _
    have hm2p : 0 ≤ m2 := Int.natCast_nonneg _
    have ht0l : ((pFloorDiv plo d0 : Int) : ℝ) / (pS : ℝ) ≤ rr ^ k / (2 * (k : ℕ) + 1 : ℝ) := by
      simpa [d0] using ms_pFloorDiv_term_le (p := plo) (m := 1) (d := d0) (by decide) hd0p hplo
    have ht0h : rr ^ k / (2 * (k : ℕ) + 1 : ℝ) ≤ ((pCeilDiv phi d0 : Int) : ℝ) / (pS : ℝ) := by
      simpa [d0] using ms_term_le_pCeilDiv (p := phi) (m := 1) (d := d0) (by decide) hd0p hphi
    have ht1l : ((pFloorDiv (plo * m1) d1 : Int) : ℝ) / (pS : ℝ) ≤ ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 3 : ℝ) := by
      simpa [m1, d1] using ms_pFloorDiv_term_le (p := plo) (m := m1) (d := d1) hm1p hd1p hplo
    have ht1h : ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 3 : ℝ) ≤ ((pCeilDiv (phi * m1) d1 : Int) : ℝ) / (pS : ℝ) := by
      simpa [m1, d1] using ms_term_le_pCeilDiv (p := phi) (m := m1) (d := d1) hm1p hd1p hphi
    have ht2l : ((pFloorDiv (plo * m2) d2 : Int) : ℝ) / (pS : ℝ) ≤ ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 5 : ℝ) := by
      simpa [m2, d2, mul_assoc] using ms_pFloorDiv_term_le (p := plo) (m := m2) (d := d2) hm2p hd2p hplo
    have ht2h : ((k : ℕ) + 2 : ℝ) * ((k : ℕ) + 1 : ℝ) * rr ^ k / (2 * (k : ℕ) + 5 : ℝ) ≤ ((pCeilDiv (phi * m2) d2 : Int) : ℝ) / (pS : ℝ) := by
      simpa [m2, d2, mul_assoc] using ms_term_le_pCeilDiv (p := phi) (m := m2) (d := d2) hm2p hd2p hphi
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (r + 1), f (k + j) = f k + ∑ j ∈ Finset.range r, f (k + 1 + j) := by
      intro f; rw [Finset.sum_range_succ']; simp [add_comm, add_left_comm, add_assoc]
    have hih := ih (k + 1) (OxI.pFloor (plo * rI)) (OxI.pCeil (phi * rI))
      (flo + pFloorDiv plo d0) (fhi + pCeilDiv phi d0)
      (fplo - pCeilDiv (phi * m1) d1) (fphi - pFloorDiv (plo * m1) d1)
      (fpplo + pFloorDiv (plo * m2) d2) (fpphi + pCeilDiv (phi * m2) d2)
      hplo'_nn hplo' hphi'
    dsimp only [matanNegSeriesAux]
    have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) + (b : ℝ) / (pS : ℝ) := by
      intro a b; push_cast; ring
    have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) - (b : ℝ) / (pS : ℝ) := by
      intro a b; push_cast; ring
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hsplit (fun n => rr ^ n / (2 * n + 1 : ℝ))]; have := hih.1.1; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => rr ^ n / (2 * n + 1 : ℝ))]; have := hih.1.2; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * rr ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.1; rw [hsub_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 1) * rr ^ n / (2 * n + 3 : ℝ))]; have := hih.2.1.2; rw [hsub_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * rr ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.1; rw [hadd_div] at this; linarith
    · rw [hsplit (fun n => ((n : ℝ) + 2) * ((n : ℝ) + 1) * rr ^ n / (2 * n + 5 : ℝ))]; have := hih.2.2.1.2; rw [hadd_div] at this; linarith
    · rw [show k + (r + 1) = k + 1 + r by omega]; exact hih.2.2.2

theorem pMatanPt_sound {x : Int} {F Fp Fpp : OxI.PQI}
    (h : pMatanPt x = some (F, Fp, Fpp)) :
    let xr : ℝ := (x : ℝ) / (pS : ℝ)
    (-3 / 4 : ℝ) < xr ∧
    pqiMem F (matan xr) ∧
    pqiMem Fp (matanD xr) ∧
    pqiMem Fpp (matanDD xr) := by
  have hpS := ms_pS_pos_R
  unfold pMatanPt at h
  by_cases hlow : x ≤ -mThreeQuarter
  · simp [hlow] at h
  · push Not at hlow
    have hxr_gt : (-3 / 4 : ℝ) < (x : ℝ) / (pS : ℝ) := by
      have hm34 : (mThreeQuarter : ℝ) = (3 / 4 : ℝ) * (pS : ℝ) := by norm_num [mThreeQuarter, mQuarter, OxI.pS, pS]
      have hxR : -(mThreeQuarter : ℝ) < (x : ℝ) := by exact_mod_cast hlow
      rw [lt_div_iff₀ hpS]; linarith
    simp only [decide_eq_false (not_le.mpr hlow), Bool.false_eq_true, ↓reduceIte] at h
    by_cases hz : x == 0
    · simp only [hz, ↓reduceIte, Option.some.injEq] at h
      rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      have hx0 : x = 0 := by simpa using hz
      subst hx0
      have hzr : ((0 : Int) : ℝ) / (pS : ℝ) = 0 := by simp
      refine ⟨hxr_gt, ?_, ?_, ?_⟩
      · rw [hzr, lkB_matan_zero, ms_pqi_mem_iff]; push_cast [ms_oxI_pS]; rw [div_self (ne_of_gt hpS)]; exact ⟨le_refl _, le_refl _⟩
      · rw [hzr, matanD_zero, ms_pqi_mem_iff]
        have hl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (-(pS : Int)) 3 (by decide)) hpS.le
        have hh := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (-(pS : Int)) 3 (by decide)) hpS.le
        have heq : ((-(pS : Int) : Int) : ℝ) / ((3 : Int) : ℝ) / (pS : ℝ) = -(1 / 3) := by
          push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS]
        rw [heq] at hl hh; exact ⟨hl, hh⟩
      · rw [hzr, matanDD_zero, ms_pqi_mem_iff]
        have hl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (2 * (pS : Int)) 5 (by decide)) hpS.le
        have hh := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (2 * (pS : Int)) 5 (by decide)) hpS.le
        have heq : ((2 * (pS : Int) : Int) : ℝ) / ((5 : Int) : ℝ) / (pS : ℝ) = 2 / 5 := by
          push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS]
        rw [heq] at hl hh; exact ⟨hl, hh⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hposQ : (0 < x) ∧ (x ≤ mQuarter)
      · have hcond : (decide (0 < x) && decide (x ≤ mQuarter)) = true := by simp [hposQ.1, hposQ.2]
        simp only [hcond, ↓reduceIte, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        have hxr_pos : (0 : ℝ) < (x : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hposQ.1) hpS
        have hinv := matanPosSeriesAux_inv x hposQ.1.le 41 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
          (by omega) (by simp [ms_oxI_pS, div_self (ne_of_gt hpS)]) (by simp [ms_oxI_pS, div_self (ne_of_gt hpS)])
        have hser := matan_pos_series_bounds (N := 40) (by decide) hxr_pos
        set res := matanPosSeriesAux x 41 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
        have hphi : ((x : ℝ) / (pS : ℝ)) ^ 41 ≤ (res.2.2.2 : ℝ) / (pS : ℝ) := by simpa [res] using hinv.2.2.2
        have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) - (b : ℝ) / (pS : ℝ) := by
          intro a b; push_cast; ring
        have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) + (b : ℝ) / (pS : ℝ) := by
          intro a b; push_cast; ring
        have hres_eq : matanPosSeriesAux x (40 + 1) 0 (↑OxI.pS) (↑OxI.pS) 0 0 0 0 0 0 = res := rfl
        have hS0_eq : (∑ k ∈ Finset.range (40 + 1), (-1 : ℝ) ^ k * ((x : ℝ) / (pS : ℝ)) ^ k / (2 * (k : ℝ) + 1)) =
            (∑ j ∈ Finset.range 41, (-1 : ℝ) ^ (0 + j) * ((x : ℝ) / (pS : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 1)) := by
          simp
        have hS1_eq : (∑ k ∈ Finset.range (40 + 1), (-1 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) * ((x : ℝ) / (pS : ℝ)) ^ k / (2 * (k : ℝ) + 3)) =
            (∑ j ∈ Finset.range 41, (-1 : ℝ) ^ (0 + j + 1) * (((0 + j : ℕ) : ℝ) + 1) * ((x : ℝ) / (pS : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 3)) := by
          simp
        have hS2_eq : (∑ k ∈ Finset.range (40 + 1), (-1 : ℝ) ^ k * ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((x : ℝ) / (pS : ℝ)) ^ k / (2 * (k : ℝ) + 5)) =
            (∑ j ∈ Finset.range 41, (-1 : ℝ) ^ (0 + j) * (((0 + j : ℕ) : ℝ) + 2) * (((0 + j : ℕ) : ℝ) + 1) * ((x : ℝ) / (pS : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 5)) := by
          simp
        refine ⟨hxr_gt, ?_, ?_, ?_⟩
        · rw [ms_pqi_mem_iff, show (2 * Int.ofNat (40 + 1) + 1 : Int) = 83 from rfl, hsub_div]
          have ht0 : ((x : ℝ) / (pS : ℝ)) ^ 41 / (83 : ℝ) ≤ (pCeilDiv res.2.2.2 83 : ℝ) / (pS : ℝ) := by
            simpa using ms_term_le_pCeilDiv (p := res.2.2.2) (m := 1) (d := 83) (by decide) (by decide) hphi
          have h0l := hinv.1.1; have h0h := hinv.1.2
          simp only [Int.cast_zero, zero_div, zero_add] at h0l h0h
          have hs0l := hser.1.1; have hs0h := hser.1.2
          rw [hS0_eq] at hs0l hs0h; norm_num at hs0l hs0h
          exact ⟨by linarith, by linarith⟩
        · rw [ms_pqi_mem_iff, show (Int.ofNat (40 + 1) + 1 : Int) = 42 from rfl,
              show (2 * Int.ofNat (40 + 1) + 3 : Int) = 85 from rfl, hadd_div]
          have ht1 : (42 : ℝ) * ((x : ℝ) / (pS : ℝ)) ^ 41 / (85 : ℝ) ≤ (pCeilDiv (res.2.2.2 * 42) 85 : ℝ) / (pS : ℝ) := by
            simpa using ms_term_le_pCeilDiv (p := res.2.2.2) (m := 42) (d := 85) (by decide) (by decide) hphi
          have h1l := hinv.2.1.1; have h1h := hinv.2.1.2
          simp only [Int.cast_zero, zero_div, zero_add] at h1l h1h
          have hs1l := hser.2.1.1; have hs1h := hser.2.1.2
          rw [hS1_eq] at hs1l hs1h; norm_num at hs1l hs1h
          exact ⟨by linarith, by linarith⟩
        · rw [ms_pqi_mem_iff, show (Int.ofNat (40 + 1) + 2 : Int) = 43 from rfl,
              show (Int.ofNat (40 + 1) + 1 : Int) = 42 from rfl,
              show (2 * Int.ofNat (40 + 1) + 5 : Int) = 87 from rfl, hsub_div]
          have ht2 : (43 : ℝ) * (42 : ℝ) * ((x : ℝ) / (pS : ℝ)) ^ 41 / (87 : ℝ) ≤ (pCeilDiv (res.2.2.2 * 43 * 42) 87 : ℝ) / (pS : ℝ) := by
            have h1 := ms_term_le_pCeilDiv (p := res.2.2.2) (m := 43 * 42) (d := 87) (by decide) (by decide) hphi
            rw [← Int.mul_assoc] at h1
            have h2 : ((43 * 42 : Int) : ℝ) = (43 : ℝ) * (42 : ℝ) := by norm_num
            rw [h2] at h1; exact h1
          have h2l := hinv.2.2.1.1; have h2h := hinv.2.2.1.2
          simp only [Int.cast_zero, zero_div, zero_add] at h2l h2h
          have hs2l := hser.2.2.1; have hs2h := hser.2.2.2
          rw [hS2_eq] at hs2l hs2h; norm_num at hs2l hs2h
          exact ⟨by linarith, by linarith⟩
      · have hcond : (decide (0 < x) && decide (x ≤ mQuarter)) = false := by
          by_cases h1 : 0 < x
          · have h2 : ¬ (x ≤ mQuarter) := fun hle => hposQ ⟨h1, hle⟩
            simp [h1, h2]
          · simp [h1]
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hneg : x < 0
        · simp only [decide_eq_true hneg, ↓reduceIte, Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          set rI := -x
          set omr := (pS : Int) - rI
          set N : Nat := if decide (rI ≤ mQuarter) then 40 else if decide (rI ≤ mHalf) then 80 else 190
          have hrI_pos : 0 < rI := by omega
          have homr_pos : 0 < omr := by
            have : mThreeQuarter < (pS : Int) := by decide
            omega
          have hrr_pos : (0 : ℝ) < (rI : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hrI_pos) hpS
          have hrr_lt1 : (rI : ℝ) / (pS : ℝ) < 1 := by
            have homrR : (0 : ℝ) < (omr : ℝ) := by exact_mod_cast homr_pos
            have : (rI : ℝ) < (pS : ℝ) := by
              have : (omr : ℝ) = (pS : ℝ) - (rI : ℝ) := by push_cast [omr, ms_oxI_pS]; ring
              linarith
            rwa [div_lt_one hpS]
          have hx_eq : (x : ℝ) / (pS : ℝ) = -((rI : ℝ) / (pS : ℝ)) := by
            simp [rI, neg_div]
          have hinv := matanNegSeriesAux_inv rI hrI_pos.le (N + 1) 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
            (by omega) (by simp [ms_oxI_pS, div_self (ne_of_gt hpS)]) (by simp [ms_oxI_pS, div_self (ne_of_gt hpS)])
          have hser := matan_neg_series_bounds N hrr_pos hrr_lt1
          set res := matanNegSeriesAux rI (N + 1) 0 (pS : Int) (pS : Int) 0 0 0 0 0 0
          have hphi : ((rI : ℝ) / (pS : ℝ)) ^ (N + 1) ≤ (res.2.2.2 : ℝ) / (pS : ℝ) := by simpa [res] using hinv.2.2.2
          have homr_eq : (omr : ℝ) / (pS : ℝ) = 1 - (rI : ℝ) / (pS : ℝ) := by
            push_cast [omr, ms_oxI_pS]; field_simp [ne_of_gt hpS]
          have h1mr_pos : 0 < 1 - (rI : ℝ) / (pS : ℝ) := by linarith
          have hdiv_omr : ∀ (a : Int) (v : ℝ), v ≤ (a : ℝ) / (pS : ℝ) →
              v / (1 - (rI : ℝ) / (pS : ℝ)) ≤ (pCeilDiv (a * (pS : Int)) omr : ℝ) / (pS : ℝ) := by
            intro a v hva
            have hc := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (a * (pS : Int)) omr homr_pos) hpS.le
            have h1 : v / (1 - (rI : ℝ) / (pS : ℝ)) ≤ ((a : ℝ) / (pS : ℝ)) / ((omr : ℝ) / (pS : ℝ)) := by
              rw [homr_eq]; exact div_le_div_of_nonneg_right hva h1mr_pos.le
            have h2 : ((a : ℝ) / (pS : ℝ)) / ((omr : ℝ) / (pS : ℝ)) = ((a * (pS : Int) : Int) : ℝ) / (omr : ℝ) / (pS : ℝ) := by
              push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (omr : ℝ) by exact_mod_cast homr_pos)]
            rw [h2] at h1; exact le_trans h1 hc
          set tail1 := pCeilDiv (res.2.2.2 * (pS : Int)) omr
          set tail2 := pCeilDiv (tail1 * (pS : Int)) omr
          set tail3 := pCeilDiv (tail2 * (pS : Int)) omr
          have ht1_bd : ((rI : ℝ) / (pS : ℝ)) ^ (N + 1) / (1 - (rI : ℝ) / (pS : ℝ)) ≤ (tail1 : ℝ) / (pS : ℝ) :=
            hdiv_omr res.2.2.2 _ hphi
          have ht2_bd : ((rI : ℝ) / (pS : ℝ)) ^ (N + 1) / (1 - (rI : ℝ) / (pS : ℝ)) ^ 2 ≤ (tail2 : ℝ) / (pS : ℝ) := by
            rw [sq, ← div_div]; exact hdiv_omr tail1 _ ht1_bd
          have ht3_bd : ((rI : ℝ) / (pS : ℝ)) ^ (N + 1) / (1 - (rI : ℝ) / (pS : ℝ)) ^ 3 ≤ (tail3 : ℝ) / (pS : ℝ) := by
            rw [show (1 - (rI : ℝ) / (pS : ℝ)) ^ 3 = (1 - (rI : ℝ) / (pS : ℝ)) ^ 2 * (1 - (rI : ℝ) / (pS : ℝ)) by ring, ← div_div]
            exact hdiv_omr tail2 _ ht2_bd
          have hadd_div : ∀ a b : Int, ((a + b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) + (b : ℝ) / (pS : ℝ) := by
            intro a b; push_cast; ring
          have hsub_div : ∀ a b : Int, ((a - b : Int) : ℝ) / (pS : ℝ) = (a : ℝ) / (pS : ℝ) - (b : ℝ) / (pS : ℝ) := by
            intro a b; push_cast; ring
          have hNnn : (0 : Int) ≤ Int.ofNat (N + 1) := Int.natCast_nonneg _
          have hS0_eq : (∑ k ∈ Finset.range (N + 1), ((rI : ℝ) / (pS : ℝ)) ^ k / (2 * (k : ℝ) + 1)) =
              (∑ j ∈ Finset.range (N + 1), ((rI : ℝ) / (pS : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 1)) := by simp
          have hS1_eq : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) * ((rI : ℝ) / (pS : ℝ)) ^ k / (2 * (k : ℝ) + 3)) =
              (∑ j ∈ Finset.range (N + 1), (((0 + j : ℕ) : ℝ) + 1) * ((rI : ℝ) / (pS : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 3)) := by simp
          have hS2_eq : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 2) * ((k : ℝ) + 1) * ((rI : ℝ) / (pS : ℝ)) ^ k / (2 * (k : ℝ) + 5)) =
              (∑ j ∈ Finset.range (N + 1), (((0 + j : ℕ) : ℝ) + 2) * (((0 + j : ℕ) : ℝ) + 1) * ((rI : ℝ) / (pS : ℝ)) ^ (0 + j) / (2 * ((0 + j : ℕ) : ℝ) + 5)) := by simp
          refine ⟨hxr_gt, ?_, ?_, ?_⟩
          · rw [hx_eq, ms_pqi_mem_iff]
            change ((res.1.1 : Int) : ℝ) / (pS : ℝ) ≤ matan _ ∧
              matan _ ≤ ((res.1.2 + pCeilDiv tail1 (2 * Int.ofNat (N + 1) + 1) : Int) : ℝ) / (pS : ℝ)
            have h0l := hinv.1.1; have h0h := hinv.1.2
            simp only [Int.cast_zero, zero_div, zero_add] at h0l h0h
            have htb : ((rI : ℝ) / (pS : ℝ)) ^ (N + 1) / ((1 - (rI : ℝ) / (pS : ℝ)) * (2 * (N + 1 : ℕ) + 1 : ℝ)) ≤
                (pCeilDiv tail1 (2 * Int.ofNat (N + 1) + 1) : ℝ) / (pS : ℝ) := by
              rw [← div_div]
              have := ms_term_le_pCeilDiv (p := tail1) (m := 1) (d := 2 * Int.ofNat (N + 1) + 1) (by decide) (by omega) ht1_bd
              simpa [Nat.cast_add] using this
            have hs0l := hser.1.1; have hs0h := hser.1.2
            rw [hS0_eq] at hs0l hs0h
            rw [hadd_div]
            exact ⟨by linarith, by linarith⟩
          · rw [hx_eq, ms_pqi_mem_iff]
            change ((res.2.1.1 - pCeilDiv (tail2 * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 3) : Int) : ℝ) / (pS : ℝ) ≤ matanD _ ∧
              matanD _ ≤ ((res.2.1.2 : Int) : ℝ) / (pS : ℝ)
            have h1l := hinv.2.1.1; have h1h := hinv.2.1.2
            simp only [Int.cast_zero, zero_div, zero_sub] at h1l h1h
            have htb : ((N + 1 : ℕ) + 1 : ℝ) * ((rI : ℝ) / (pS : ℝ)) ^ (N + 1) /
                ((1 - (rI : ℝ) / (pS : ℝ)) ^ 2 * (2 * (N + 1 : ℕ) + 3 : ℝ)) ≤
                (pCeilDiv (tail2 * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 3) : ℝ) / (pS : ℝ) := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
              have := ms_term_le_pCeilDiv (p := tail2) (m := Int.ofNat (N + 1) + 1) (d := 2 * Int.ofNat (N + 1) + 3) (by omega) (by omega) ht2_bd
              simpa [Nat.cast_add] using this
            have hs1l := hser.2.1.1; have hs1h := hser.2.1.2
            rw [hS1_eq] at hs1l hs1h
            rw [hsub_div]
            exact ⟨by linarith, by linarith⟩
          · rw [hx_eq, ms_pqi_mem_iff]
            change ((res.2.2.1.1 : Int) : ℝ) / (pS : ℝ) ≤ matanDD _ ∧
              matanDD _ ≤ ((res.2.2.1.2 + pCeilDiv (tail3 * (Int.ofNat (N + 1) + 2) * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 5) : Int) : ℝ) / (pS : ℝ)
            have h2l := hinv.2.2.1.1; have h2h := hinv.2.2.1.2
            simp only [Int.cast_zero, zero_div, zero_add] at h2l h2h
            have htb : ((N + 1 : ℕ) + 2 : ℝ) * ((N + 1 : ℕ) + 1 : ℝ) * ((rI : ℝ) / (pS : ℝ)) ^ (N + 1) /
                ((1 - (rI : ℝ) / (pS : ℝ)) ^ 3 * (2 * (N + 1 : ℕ) + 5 : ℝ)) ≤
                (pCeilDiv (tail3 * (Int.ofNat (N + 1) + 2) * (Int.ofNat (N + 1) + 1)) (2 * Int.ofNat (N + 1) + 5) : ℝ) / (pS : ℝ) := by
              rw [mul_div_assoc, ← div_div, ← mul_div_assoc]
              have hm2_nn : (0 : Int) ≤ (Int.ofNat (N + 1) + 2) * (Int.ofNat (N + 1) + 1) :=
                mul_nonneg (by omega) (by omega)
              have := ms_term_le_pCeilDiv (p := tail3) (m := (Int.ofNat (N + 1) + 2) * (Int.ofNat (N + 1) + 1))
                (d := 2 * Int.ofNat (N + 1) + 5) hm2_nn (by omega) ht3_bd
              rw [← Int.mul_assoc] at this
              simpa [mul_assoc, Nat.cast_add] using this
            have hs2l := hser.2.2.1; have hs2h := hser.2.2.2
            rw [hS2_eq] at hs2l hs2h
            rw [hadd_div]
            exact ⟨by linarith, by linarith⟩
        · -- Case B: x > 1/4
          simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte] at h
          have hx_pos : 0 < x := by
            have hne : x ≠ 0 := by simpa using hz
            omega
          cases hsq : pSqrtPInt x with
          | none => simp [hsq] at h
          | some sp =>
            rcases sp with ⟨slo, shi⟩; simp only [hsq] at h
            cases hh4 : halfAngle4 slo shi with
            | none => simp [hh4] at h
            | some up =>
              rcases up with ⟨ulo, uhi⟩; simp only [hh4] at h
              split at h
              · rename_i huhi
                injection h with hpair
                rcases Prod.mk.inj hpair with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
                set xr : ℝ := (x : ℝ) / (pS : ℝ)
                have hxr_pos : 0 < xr := div_pos (by exact_mod_cast hx_pos) hpS
                obtain ⟨_, hslo_pos, hslo_le, hle_shi⟩ := pSqrtPInt_sound hsq
                have hs_pos : 0 < Real.sqrt xr := Real.sqrt_pos.mpr hxr_pos
                have hshi_pos : 0 < shi := by
                  have h1 : (0 : ℝ) < (shi : ℝ) / (pS : ℝ) := lt_of_lt_of_le hs_pos hle_shi
                  have h2 : (0 : ℝ) < (shi : ℝ) := (div_pos_iff_of_pos_right hpS).mp h1
                  exact_mod_cast h2
                obtain ⟨hulo_pos, hat_lo, hat_hi⟩ := halfAngle4_sound hh4 hslo_le hle_shi hs_pos
                -- Link pAtanLoPoly / pAtanHiPoly to Real.arctan
                have huloR_nn : (0 : ℝ) ≤ (ulo : ℝ) / (pS : ℝ) :=
                  div_nonneg (by exact_mod_cast hulo_pos.le) hpS.le
                have huhiR_nn : (0 : ℝ) ≤ (uhi : ℝ) / (pS : ℝ) := by
                  have hle : (ulo : ℝ) / (pS : ℝ) ≤ (uhi : ℝ) / (pS : ℝ) := by
                    have : Real.arctan ((ulo : ℝ) / (pS : ℝ)) ≤ Real.arctan ((uhi : ℝ) / (pS : ℝ)) := by linarith
                    exact (Real.arctan_strictMono.le_iff_le).mp this
                  exact le_trans huloR_nn hle
                have hatlo_le : ((OxI.pAtanLoPoly ⟨ulo⟩).n : ℝ) / (pS : ℝ) ≤ Real.arctan ((ulo : ℝ) / (pS : ℝ)) :=
                  pAtanLoPoly_le_arctan (s := ⟨ulo⟩) huloR_nn
                have hathi_ge : Real.arctan ((uhi : ℝ) / (pS : ℝ)) ≤ ((OxI.pAtanHiPoly ⟨uhi⟩).n : ℝ) / (pS : ℝ) :=
                  arctan_le_pAtanHiPoly (s := ⟨uhi⟩) huhiR_nn
                set atlo := (OxI.pAtanLoPoly ⟨ulo⟩).n * 16
                set athi := (OxI.pAtanHiPoly ⟨uhi⟩).n * 16
                have hatlo_R : (atlo : ℝ) / (pS : ℝ) ≤ Real.arctan (Real.sqrt xr) := by
                  have : (atlo : ℝ) / (pS : ℝ) = 16 * (((OxI.pAtanLoPoly ⟨ulo⟩).n : ℝ) / (pS : ℝ)) := by
                    simp [atlo]; ring
                  linarith
                have hathi_R : Real.arctan (Real.sqrt xr) ≤ (athi : ℝ) / (pS : ℝ) := by
                  have : (athi : ℝ) / (pS : ℝ) = 16 * (((OxI.pAtanHiPoly ⟨uhi⟩).n : ℝ) / (pS : ℝ)) := by
                    simp [athi]; ring
                  linarith
                -- f(xr) = arctan(sqrt xr) / sqrt xr
                have hmat_eq : matan xr = Real.arctan (Real.sqrt xr) / Real.sqrt xr := by
                  unfold matan; rw [if_neg (ne_of_gt hxr_pos), if_pos hxr_pos]
                set flo := pFloorDiv (atlo * (pS : Int)) shi
                set fhi := pCeilDiv (athi * (pS : Int)) slo
                have hflo_le : (flo : ℝ) / (pS : ℝ) ≤ matan xr := by
                  have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (atlo * (pS : Int)) shi hshi_pos) hpS.le
                  have h1 : ((atlo * (pS : Int) : Int) : ℝ) / (shi : ℝ) / (pS : ℝ) = ((atlo : ℝ) / (pS : ℝ)) / ((shi : ℝ) / (pS : ℝ)) := by
                    push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (shi : ℝ) by exact_mod_cast hshi_pos)]
                  rw [h1] at hfl
                  rw [hmat_eq]
                  have h2 : ((atlo : ℝ) / (pS : ℝ)) / ((shi : ℝ) / (pS : ℝ)) ≤ Real.arctan (Real.sqrt xr) / Real.sqrt xr := by
                    have hshiR : (0 : ℝ) < (shi : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hshi_pos) hpS
                    rw [div_le_div_iff₀ hshiR hs_pos]
                    have hat_pos : 0 < Real.arctan (Real.sqrt xr) := Real.arctan_pos.mpr hs_pos
                    by_cases hal : 0 ≤ (atlo : ℝ) / (pS : ℝ)
                    · nlinarith
                    · nlinarith
                  exact le_trans hfl h2
                have hfhi_ge : matan xr ≤ (fhi : ℝ) / (pS : ℝ) := by
                  have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (athi * (pS : Int)) slo hslo_pos) hpS.le
                  have h1 : ((athi * (pS : Int) : Int) : ℝ) / (slo : ℝ) / (pS : ℝ) = ((athi : ℝ) / (pS : ℝ)) / ((slo : ℝ) / (pS : ℝ)) := by
                    push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (slo : ℝ) by exact_mod_cast hslo_pos)]
                  rw [h1] at hcl
                  rw [hmat_eq]
                  have hsloR : (0 : ℝ) < (slo : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hslo_pos) hpS
                  have hat_pos : 0 < Real.arctan (Real.sqrt xr) := Real.arctan_pos.mpr hs_pos
                  have h2 : Real.arctan (Real.sqrt xr) / Real.sqrt xr ≤ ((athi : ℝ) / (pS : ℝ)) / ((slo : ℝ) / (pS : ℝ)) := by
                    rw [div_le_div_iff₀ hs_pos hsloR]; nlinarith
                  exact le_trans h2 hcl
                -- f'(xr) = (1/(1+xr) - matan xr) / (2*xr)
                set opx := (pS : Int) + x
                have hopx_pos : 0 < opx := by omega
                have hopx_eq : (opx : ℝ) / (pS : ℝ) = 1 + xr := by
                  dsimp only [opx, xr]; push_cast; rw [add_div, div_self (ne_of_gt hpS)]
                set invLo := pFloorDiv ((pS : Int) * (pS : Int)) opx
                set invHi := pCeilDiv ((pS : Int) * (pS : Int)) opx
                have hinvLo : (invLo : ℝ) / (pS : ℝ) ≤ 1 / (1 + xr) := by
                  have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le ((pS : Int) * (pS : Int)) opx hopx_pos) hpS.le
                  refine le_trans hfl (le_of_eq ?_)
                  rw [← hopx_eq]; push_cast [ms_oxI_pS]
                  field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx : ℝ) by exact_mod_cast hopx_pos)]
                have hinvHi : 1 / (1 + xr) ≤ (invHi : ℝ) / (pS : ℝ) := by
                  have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv ((pS : Int) * (pS : Int)) opx hopx_pos) hpS.le
                  refine le_trans (le_of_eq ?_) hcl
                  rw [← hopx_eq]; push_cast [ms_oxI_pS]
                  field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx : ℝ) by exact_mod_cast hopx_pos)]
                set twoX := 2 * x
                have htwoX_pos : 0 < twoX := by omega
                have htwoX_eq : (twoX : ℝ) / (pS : ℝ) = 2 * xr := by simp [twoX, xr]; ring
                have hfp_lo : (pFloorDiv ((invLo - fhi) * (pS : Int)) twoX : ℝ) / (pS : ℝ) ≤ matanD xr := by
                  rw [matanD_of_ne (ne_of_gt hxr_pos)]
                  have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le ((invLo - fhi) * (pS : Int)) twoX htwoX_pos) hpS.le
                  have h1 : (((invLo - fhi) * (pS : Int) : Int) : ℝ) / (twoX : ℝ) / (pS : ℝ) =
                      ((invLo : ℝ) / (pS : ℝ) - (fhi : ℝ) / (pS : ℝ)) / (2 * xr) := by
                    rw [← htwoX_eq]; push_cast [ms_oxI_pS]
                    field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (twoX : ℝ) by exact_mod_cast htwoX_pos)]
                  rw [h1] at hfl
                  have h2 : ((invLo : ℝ) / (pS : ℝ) - (fhi : ℝ) / (pS : ℝ)) / (2 * xr) ≤ (1 / (2 * xr)) * (1 / (1 + xr) - matan xr) := by
                    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
                  exact le_trans hfl h2
                have hfp_hi : matanD xr ≤ (pCeilDiv ((invHi - flo) * (pS : Int)) twoX : ℝ) / (pS : ℝ) := by
                  rw [matanD_of_ne (ne_of_gt hxr_pos)]
                  have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv ((invHi - flo) * (pS : Int)) twoX htwoX_pos) hpS.le
                  have h1 : (((invHi - flo) * (pS : Int) : Int) : ℝ) / (twoX : ℝ) / (pS : ℝ) =
                      ((invHi : ℝ) / (pS : ℝ) - (flo : ℝ) / (pS : ℝ)) / (2 * xr) := by
                    rw [← htwoX_eq]; push_cast [ms_oxI_pS]
                    field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (twoX : ℝ) by exact_mod_cast htwoX_pos)]
                  rw [h1] at hcl
                  have h2 : (1 / (2 * xr)) * (1 / (1 + xr) - matan xr) ≤ ((invHi : ℝ) / (pS : ℝ) - (flo : ℝ) / (pS : ℝ)) / (2 * xr) := by
                    rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
                  exact le_trans h2 hcl
                -- f''(xr) = (3 * matan xr - (3 + 5*xr)/(1+xr)^2) / (4*xr^2)
                set opx2Lo := OxI.pFloor (opx * opx)
                set opx2Hi := OxI.pCeil (opx * opx)
                have hopx2_lo : (opx2Lo : ℝ) / (pS : ℝ) ≤ (1 + xr) ^ 2 := by
                  rw [sq]; exact ms_pFloor_mul_le hopx_pos.le hopx_pos.le (le_of_eq hopx_eq) (le_of_eq hopx_eq)
                have hopx2_hi : (1 + xr) ^ 2 ≤ (opx2Hi : ℝ) / (pS : ℝ) := by
                  rw [sq]; exact ms_le_pCeil_mul (by positivity) (by positivity) (le_of_eq hopx_eq.symm) (le_of_eq hopx_eq.symm)
                have hopx2Lo_pos : 0 < opx2Lo := by
                  have h1 : (pS : Int) ≤ opx := by omega
                  have h2 : (pS : Int) * (pS : Int) ≤ opx * opx := mul_le_mul h1 h1 (le_of_lt ms_pS_pos_I) (le_of_lt hopx_pos)
                  have h3 : OxI.pFloor (opx * opx) = (opx * opx).ediv (pS : Int) := rfl
                  rw [show opx2Lo = OxI.pFloor (opx * opx) from rfl, h3]
                  have : (pS : Int) ≤ (opx * opx).ediv (pS : Int) := by
                    have hq := Int.ediv_le_ediv ms_pS_pos_I h2
                    rwa [Int.mul_ediv_cancel _ (ne_of_gt ms_pS_pos_I)] at hq
                  exact lt_of_lt_of_le ms_pS_pos_I this
                have hopx2Hi_pos : 0 < opx2Hi := by
                  have h1 : (0 : ℝ) < (opx2Hi : ℝ) / (pS : ℝ) := lt_of_lt_of_le (by positivity) hopx2_hi
                  have h2 : (0 : ℝ) < (opx2Hi : ℝ) := (div_pos_iff_of_pos_right hpS).mp h1
                  exact_mod_cast h2
                set num35 := 3 * (pS : Int) + 5 * x
                have hnum35_eq : (num35 : ℝ) / (pS : ℝ) = 3 + 5 * xr := by
                  dsimp only [num35, xr]; push_cast; field_simp [ne_of_gt hpS]
                set qLo := pFloorDiv (num35 * (pS : Int)) opx2Hi
                set qHi := pCeilDiv (num35 * (pS : Int)) opx2Lo
                have hqLo : (qLo : ℝ) / (pS : ℝ) ≤ (3 + 5 * xr) / (1 + xr) ^ 2 := by
                  have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (num35 * (pS : Int)) opx2Hi hopx2Hi_pos) hpS.le
                  have h1 : ((num35 * (pS : Int) : Int) : ℝ) / (opx2Hi : ℝ) / (pS : ℝ) =
                      (3 + 5 * xr) / ((opx2Hi : ℝ) / (pS : ℝ)) := by
                    rw [← hnum35_eq]; push_cast [ms_oxI_pS]
                    field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx2Hi : ℝ) by exact_mod_cast hopx2Hi_pos)]
                  rw [h1] at hfl
                  exact le_trans hfl (div_le_div_of_nonneg_left (by positivity) (by positivity) hopx2_hi)
                have hqHi : (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (qHi : ℝ) / (pS : ℝ) := by
                  have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (num35 * (pS : Int)) opx2Lo hopx2Lo_pos) hpS.le
                  have h1 : ((num35 * (pS : Int) : Int) : ℝ) / (opx2Lo : ℝ) / (pS : ℝ) =
                      (3 + 5 * xr) / ((opx2Lo : ℝ) / (pS : ℝ)) := by
                    rw [← hnum35_eq]; push_cast [ms_oxI_pS]
                    field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (opx2Lo : ℝ) by exact_mod_cast hopx2Lo_pos)]
                  rw [h1] at hcl
                  exact le_trans (div_le_div_of_nonneg_left (by positivity) (div_pos (by exact_mod_cast hopx2Lo_pos) hpS) hopx2_lo) hcl
                set nlo := 3 * flo - qHi
                set nhi := 3 * fhi - qLo
                set fx2Lo := OxI.pFloor (twoX * twoX)
                set fx2Hi := OxI.pCeil (twoX * twoX)
                have hfx2_lo : (fx2Lo : ℝ) / (pS : ℝ) ≤ 4 * xr ^ 2 := by
                  have h := ms_pFloor_mul_le htwoX_pos.le htwoX_pos.le (le_of_eq htwoX_eq) (le_of_eq htwoX_eq)
                  linarith
                have hfx2_hi : 4 * xr ^ 2 ≤ (fx2Hi : ℝ) / (pS : ℝ) := by
                  have h := ms_le_pCeil_mul (by positivity) (by positivity) (le_of_eq htwoX_eq.symm) (le_of_eq htwoX_eq.symm)
                  linarith
                have hfx2Lo_pos : 0 < fx2Lo := by
                  -- x > mQuarter = pS/4 => twoX = 2*x > pS/2 => twoX^2 > pS^2/4 => floor(twoX^2 / pS) >= pS/4 > 0
                  have hxgt : mQuarter < x := by
                    by_contra hle; push_neg at hle; exact hposQ ⟨hx_pos, hle⟩
                  have h2x : mHalf < twoX := by unfold mHalf mQuarter at *; omega
                  have hsq_ge : mHalf * mHalf ≤ twoX * twoX := mul_le_mul h2x.le h2x.le (by decide) (by omega)
                  have hq := Int.ediv_le_ediv ms_pS_pos_I hsq_ge
                  have hm_pos : (0 : Int) < (mHalf * mHalf).ediv (pS : Int) := by decide
                  change 0 < (twoX * twoX).ediv (pS : Int); exact lt_of_lt_of_le hm_pos hq
                have hfx2Hi_pos : 0 < fx2Hi := by
                  have h1 : (0 : ℝ) < (fx2Hi : ℝ) / (pS : ℝ) := lt_of_lt_of_le (by positivity) hfx2_hi
                  have h2 : (0 : ℝ) < (fx2Hi : ℝ) := (div_pos_iff_of_pos_right hpS).mp h1
                  exact_mod_cast h2
                have hmatDD_eq : matanDD xr = (3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2) / (4 * xr ^ 2) := by
                  rw [matanDD_of_ne (ne_of_gt hxr_pos)]
                  have h1x : 1 + xr ≠ 0 := by positivity
                  have hxr0 : xr ≠ 0 := ne_of_gt hxr_pos
                  field_simp [h1x, hxr0]; ring
                have hnlo_le : (nlo : ℝ) / (pS : ℝ) ≤ 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 := by
                  have : (nlo : ℝ) / (pS : ℝ) = 3 * ((flo : ℝ) / (pS : ℝ)) - (qHi : ℝ) / (pS : ℝ) := by
                    simp [nlo]; ring
                  linarith
                have hnhi_ge : 3 * matan xr - (3 + 5 * xr) / (1 + xr) ^ 2 ≤ (nhi : ℝ) / (pS : ℝ) := by
                  have : (nhi : ℝ) / (pS : ℝ) = 3 * ((fhi : ℝ) / (pS : ℝ)) - (qLo : ℝ) / (pS : ℝ) := by
                    simp [nhi]; ring
                  linarith
                refine ⟨hxr_gt, ?_, ?_, ?_⟩
                · rw [ms_pqi_mem_iff]; exact ⟨hflo_le, hfhi_ge⟩
                · rw [ms_pqi_mem_iff]; exact ⟨hfp_lo, hfp_hi⟩
                · rw [ms_pqi_mem_iff, hmatDD_eq]
                  constructor
                  · change ((if decide (0 ≤ nlo) = true then pFloorDiv (nlo * (pS : Int)) fx2Hi else pFloorDiv (nlo * (pS : Int)) fx2Lo : Int) : ℝ) / (pS : ℝ) ≤ _
                    by_cases hn : 0 ≤ nlo
                    · simp only [decide_eq_true hn, ↓reduceIte]
                      have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (nlo * (pS : Int)) fx2Hi hfx2Hi_pos) hpS.le
                      have h1 : ((nlo * (pS : Int) : Int) : ℝ) / (fx2Hi : ℝ) / (pS : ℝ) =
                          ((nlo : ℝ) / (pS : ℝ)) / ((fx2Hi : ℝ) / (pS : ℝ)) := by
                        push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Hi : ℝ) by exact_mod_cast hfx2Hi_pos)]
                      rw [h1] at hfl
                      exact le_trans hfl (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le) (by positivity) hfx2_hi)
                        (div_le_div_of_nonneg_right hnlo_le (by positivity)))
                    · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
                      push Not at hn
                      have hfl := div_le_div_of_nonneg_right (ms_pFloorDiv_le (nlo * (pS : Int)) fx2Lo hfx2Lo_pos) hpS.le
                      have h1 : ((nlo * (pS : Int) : Int) : ℝ) / (fx2Lo : ℝ) / (pS : ℝ) =
                          ((nlo : ℝ) / (pS : ℝ)) / ((fx2Lo : ℝ) / (pS : ℝ)) := by
                        push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Lo : ℝ) by exact_mod_cast hfx2Lo_pos)]
                      rw [h1] at hfl
                      have hstep : ((nlo : ℝ) / (pS : ℝ)) / ((fx2Lo : ℝ) / (pS : ℝ)) ≤ ((nlo : ℝ) / (pS : ℝ)) / (4 * xr ^ 2) := by
                        have hfxR : (0 : ℝ) < (fx2Lo : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hfx2Lo_pos) hpS
                        rw [div_le_div_iff₀ hfxR (by positivity)]
                        have hnR : (nlo : ℝ) / (pS : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS
                        nlinarith
                      exact le_trans hfl (le_trans hstep (div_le_div_of_nonneg_right hnlo_le (by positivity)))
                  · change _ ≤ ((if decide (0 ≤ nhi) = true then pCeilDiv (nhi * (pS : Int)) fx2Lo else pCeilDiv (nhi * (pS : Int)) fx2Hi : Int) : ℝ) / (pS : ℝ)
                    by_cases hn : 0 ≤ nhi
                    · simp only [decide_eq_true hn, ↓reduceIte]
                      have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (nhi * (pS : Int)) fx2Lo hfx2Lo_pos) hpS.le
                      have h1 : ((nhi * (pS : Int) : Int) : ℝ) / (fx2Lo : ℝ) / (pS : ℝ) =
                          ((nhi : ℝ) / (pS : ℝ)) / ((fx2Lo : ℝ) / (pS : ℝ)) := by
                        push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Lo : ℝ) by exact_mod_cast hfx2Lo_pos)]
                      rw [h1] at hcl
                      exact le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity))
                        (le_trans (div_le_div_of_nonneg_left (div_nonneg (by exact_mod_cast hn) hpS.le)
                          (div_pos (by exact_mod_cast hfx2Lo_pos) hpS) hfx2_lo) hcl)
                    · simp only [decide_eq_false hn, Bool.false_eq_true, ↓reduceIte]
                      push Not at hn
                      have hcl := div_le_div_of_nonneg_right (ms_div_le_pCeilDiv (nhi * (pS : Int)) fx2Hi hfx2Hi_pos) hpS.le
                      have h1 : ((nhi * (pS : Int) : Int) : ℝ) / (fx2Hi : ℝ) / (pS : ℝ) =
                          ((nhi : ℝ) / (pS : ℝ)) / ((fx2Hi : ℝ) / (pS : ℝ)) := by
                        push_cast [ms_oxI_pS]; field_simp [ne_of_gt hpS, ne_of_gt (show (0 : ℝ) < (fx2Hi : ℝ) by exact_mod_cast hfx2Hi_pos)]
                      rw [h1] at hcl
                      have hstep : ((nhi : ℝ) / (pS : ℝ)) / (4 * xr ^ 2) ≤ ((nhi : ℝ) / (pS : ℝ)) / ((fx2Hi : ℝ) / (pS : ℝ)) := by
                        have hfxR : (0 : ℝ) < (fx2Hi : ℝ) / (pS : ℝ) := div_pos (by exact_mod_cast hfx2Hi_pos) hpS
                        rw [div_le_div_iff₀ (by positivity) hfxR]
                        have hnR : (nhi : ℝ) / (pS : ℝ) < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) hpS
                        nlinarith
                      exact le_trans (div_le_div_of_nonneg_right hnhi_ge (by positivity)) (le_trans hstep hcl)
              · cases h

theorem pMatanInterval_sound {V F Fp Fpp : OxI.PQI}
    (h : pMatanInterval V = some (F, Fp, Fpp)) :
    (-3 / 4 : ℝ) < (V.lo.n : ℝ) / (pS : ℝ) ∧
    (∀ t : ℝ, pqiMem V t →
      pqiMem F (matan t) ∧
      pqiMem Fp (matanD t) ∧
      pqiMem Fpp (matanDD t)) := by
  unfold pMatanInterval at h
  by_cases hord : V.hi.n < V.lo.n
  · simp [hord] at h
  · push_neg at hord
    simp only [decide_eq_false (not_lt.mpr hord), Bool.false_eq_true, ↓reduceIte] at h
    cases ha : pMatanPt V.lo.n with
    | none => rw [ha] at h; cases h
    | some pa =>
      rcases pa with ⟨fa, fpa, fppa⟩; rw [ha] at h
      cases hb : pMatanPt V.hi.n with
      | none => rw [hb] at h; cases h
      | some pb =>
        rcases pb with ⟨fb, fpb, fppb⟩; rw [hb] at h
        injection h with hp
        rcases Prod.mk.inj hp with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        obtain ⟨ha_gt, hfa, hfpa, hfppa⟩ := pMatanPt_sound ha
        obtain ⟨hb_gt, hfb, hfpb, hfppb⟩ := pMatanPt_sound hb
        refine ⟨ha_gt, fun t ht => ?_⟩
        obtain ⟨hlo_t, ht_hi⟩ := ms_pqi_bounds ht
        have hm1_a : (-1 : ℝ) < (V.lo.n : ℝ) / (pS : ℝ) := by linarith
        have hm1_t : (-1 : ℝ) < t := by linarith
        have hm1_b : (-1 : ℝ) < (V.hi.n : ℝ) / (pS : ℝ) := by linarith
        refine ⟨?_, ?_, ?_⟩
        · -- matan is antitone on (-1, inf)
          have hma1 : matan ((V.hi.n : ℝ) / (pS : ℝ)) ≤ matan t :=
            nb12w_matan_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr hm1_t) (Set.mem_Ioi.mpr hm1_b) ht_hi
          have hma2 : matan t ≤ matan ((V.lo.n : ℝ) / (pS : ℝ)) :=
            nb12w_matan_strictAntiOn.antitoneOn (Set.mem_Ioi.mpr hm1_a) (Set.mem_Ioi.mpr hm1_t) hlo_t
          obtain ⟨hfb1, _⟩ := ms_pqi_bounds hfb
          obtain ⟨_, hfa2⟩ := ms_pqi_bounds hfa
          exact ms_pqi_mem_iff.mpr ⟨le_trans hfb1 hma1, le_trans hma2 hfa2⟩
        · -- matanD is monotone on (-1, inf)
          have hm1 := lkB_matanD_monotoneOn hm1_a hm1_t hlo_t
          have hm2 := lkB_matanD_monotoneOn hm1_t hm1_b ht_hi
          obtain ⟨hfpa1, _⟩ := ms_pqi_bounds hfpa
          obtain ⟨_, hfpb2⟩ := ms_pqi_bounds hfpb
          exact ms_pqi_mem_iff.mpr ⟨le_trans hfpa1 hm1, le_trans hm2 hfpb2⟩
        · -- matanDD is antitone on (-1, inf)
          have hm1 := lkB_matanDD_antitoneOn hm1_t hm1_b ht_hi
          have hm2 := lkB_matanDD_antitoneOn hm1_a hm1_t hlo_t
          obtain ⟨hfppb1, _⟩ := ms_pqi_bounds hfppb
          obtain ⟨_, hfppa2⟩ := ms_pqi_bounds hfppa
          exact ms_pqi_mem_iff.mpr ⟨le_trans hfppb1 hm1, le_trans hm2 hfppa2⟩

/-! ## 5. `pMatanJet` Soundness via `JetEncl96` -/

private theorem pMatanJet_sound {n : Nat} {c wR : Fin n → ℝ} {wp : Fin n → OxI.PInt}
    (hw0 : ∀ i, 0 ≤ wR i) (hwp : ∀ i, wR i ≤ pintR (wp i))
    {A R : OxI.PJet n} {fa : (Fin n → ℝ) → ℝ}
    (hA : JetEncl96 c wR fa A)
    (hR : pMatanJet wp A = some R) :
    Nonempty (JetEncl96 c wR (fun x => matan (fa x)) R) := by
  unfold pMatanJet at hR
  dsimp only at hR
  cases h1 : pMatanInterval A.v with
  | none => rw [h1] at hR; cases hR
  | some p1 =>
    rcases p1 with ⟨Fv, Fpv, Fppv⟩; simp only [h1] at hR
    cases h2 : pMatanInterval (OxI.pVB wp A) with
    | none => simp only [h2] at hR; cases hR
    | some p2 =>
      rcases p2 with ⟨Fb, Fpb, Fppb⟩; simp only [h2] at hR
      injection hR with hReq; subst hReq
      obtain ⟨_, hmem1⟩ := pMatanInterval_sound h1
      obtain ⟨hgt2, hmem2⟩ := pMatanInterval_sound h2
      obtain ⟨hFv, hFpv, _⟩ := hmem1 (fa c) hA.hval
      refine ⟨jetEncl_comp_unary hA matan matanD matanDD ?_ ?_ hFv ?_ ?_⟩
      · intro x hx
        have hlo := (pVB_mem hw0 hwp hA hx).1
        exact matan_hasDerivAt (by linarith)
      · intro x hx
        have hlo := (pVB_mem hw0 hwp hA hx).1
        exact matanD_hasDerivAt (by linarith)
      · intro i
        exact pqiMem_pMulS hFpv (hA.hgc i)
      · intro x hx i j
        have hVB := pVB_mem hw0 hwp hA hx
        obtain ⟨_, hFpb, hFppb⟩ := hmem2 (fa x) hVB
        have hPAi := pPB_mem hw0 hwp hA hx i
        have hPAj := pPB_mem hw0 hwp hA hx j
        have hAe := hA.hh x hx i j
        unfold OxI.PJet.eL at hAe ⊢
        split_ifs at hAe ⊢ with hji
        · dsimp only
          exact pqiMem_add (pqiMem_pMulS (pqiMem_pMulS hFppb hPAj) hPAi) (pqiMem_pMulS hFpb hAe)
        · dsimp only
          have hstep := pqiMem_add (pqiMem_pMulS (pqiMem_pMulS hFppb hPAi) hPAj) (pqiMem_pMulS hFpb hAe)
          convert hstep using 1; ring

/-! ## 6. Semantic Step & `pEvalRootMatan_sound` / `checkMatanTree_sound` -/

/-- Real-function evaluator for W6 DAGs (`0..7, 11, 12`), adding `lit7 6 = √2` and `op 12 = matan`. -/
noncomputable def evalWtFunI (pre : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6) :
    Option ((Fin 6 → ℝ) → ℝ) :=
  if nd.op = 12 then
    match OxI.idxGetG pre nd.a with
    | some fa => some (fun x => matan (fa x))
    | none => none
  else if nd.op = 7 && nd.a == 6 then
    some (fun _ => Real.sqrt 2)
  else
    evalOxFunI pre nd

private noncomputable def wtLit7R (a : Nat) : Option ℝ :=
  if a == 6 then some (Real.sqrt 2) else oxLit7R a

private theorem lit7Sound_wtLit7P : Lit7Sound wtLit7P wtLit7R := by
  intro nd h7 R hR
  unfold wtLit7P at hR
  unfold wtLit7R
  by_cases h6 : (nd.a == 6) = true
  · simp only [h6, ↓reduceIte, Option.some.injEq] at hR ⊢
    subst hR
    refine ⟨Real.sqrt 2, rfl, pSqrt2_mem, ?_, ?_⟩
    · intro i; exact ⟨by simp [Kepler.Nli.Engines.OxCompact.pCst6, OxI.pZero], by simp [Kepler.Nli.Engines.OxCompact.pCst6, OxI.pZero]⟩
    · intro i j; unfold OxI.PJet.eL; split_ifs <;>
        exact ⟨by simp [Kepler.Nli.Engines.OxCompact.pCst6, OxI.pZero], by simp [Kepler.Nli.Engines.OxCompact.pCst6, OxI.pZero]⟩
  · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hR ⊢
    exact lit7Sound_oxLit7P nd h7 R hR

private theorem evalWtFunI_eq_evalNodeFunI (pre : List ((Fin 6 → ℝ) → ℝ)) (nd : OxI.NNode 6)
    (h12 : nd.op ≠ 12) :
    evalWtFunI pre nd = evalNodeFunI wtLit7R pre nd := by
  unfold evalWtFunI
  simp only [h12, ↓reduceIte]
  by_cases h7 : nd.op = 7
  · by_cases h6 : (nd.a == 6) = true
    · simp only [h7, h6, decide_true, Bool.and_self, ↓reduceIte]
      unfold evalNodeFunI wtLit7R; simp [h7, h6]
    · simp only [h7, h6, decide_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [evalOxFunI_eq_evalOxFun6I]
      unfold evalOxFun6I evalNodeFunI wtLit7R; simp [h7, h6]
  · simp only [h7, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [evalOxFunI_eq_evalOxFun6I]
    rcases nd with ⟨op, a, b, p0, p1, p2, p3, n0, n1, lit⟩
    dsimp only at h7
    match op with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 11 => rfl
    | 7 => exact absurd rfl h7
    | 8 | 9 | 10 | _ + 12 => rfl

private theorem ms_idxGetG_cons_lt {α : Type} (a : α) (l : List α) {k : Nat} (hk : k < l.length) :
    OxI.idxGetG (a :: l) k = OxI.idxGetG l k := by
  unfold OxI.idxGetG
  have heq : (a :: l).length - 1 - k = (l.length - 1 - k) + 1 := by
    simp only [List.length_cons]; omega
  rw [heq]; rfl

private theorem ms_idxGetG_cons_top {α : Type} (a : α) (l : List α) :
    OxI.idxGetG (a :: l) l.length = some a := by
  unfold OxI.idxGetG
  have heq : (a :: l).length - 1 - l.length = 0 := by simp
  rw [heq]; rfl

private theorem ms_stackEncl_cons {n : Nat} {c wR : Fin n → ℝ}
    {fs : List ((Fin n → ℝ) → ℝ)} {ps : List (OxI.PJet n)}
    (hS : StackEncl c wR fs ps) {f : (Fin n → ℝ) → ℝ} {P : OxI.PJet n}
    (hE : Nonempty (JetEncl96 c wR f P)) :
    StackEncl c wR (f :: fs) (P :: ps) := by
  refine ⟨by simp [hS.1], fun k f' P' hf' hP' => ?_⟩
  by_cases hlt : k < fs.length
  · have hltP : k < ps.length := by rw [← hS.1]; exact hlt
    rw [ms_idxGetG_cons_lt f fs hlt] at hf'
    rw [ms_idxGetG_cons_lt P ps hltP] at hP'
    exact hS.2 k f' P' hf' hP'
  · by_cases heq : k = fs.length
    · subst heq
      rw [ms_idxGetG_cons_top] at hf'
      rw [hS.1, ms_idxGetG_cons_top] at hP'
      cases hf'; cases hP'; exact hE
    · have hgt : fs.length < k := by omega
      have hgtP : ps.length < k := by rw [← hS.1]; exact hgt
      have h0f : (f :: fs).length - 1 - k = 0 := by simp; omega
      have h0P : (P :: ps).length - 1 - k = 0 := by simp; omega
      unfold OxI.idxGetG at hf' hP'
      rw [h0f] at hf'; rw [h0P] at hP'
      simp [OxI.nthOptG] at hf' hP'
      cases hf'; cases hP'; exact hE

private theorem pFuseNodesMatan_sound {b : CBox6} {allNodes : List (OxI.NNode 6)}
    (hv : boxValidB b.lo b.hi = true) :
    ∀ (nodes : List (OxI.NNode 6)) (preP : List (OxI.PJet 6)) (preF : List ((Fin 6 → ℝ) → ℝ))
      (outP : List (OxI.PJet 6)) (outF : List ((Fin 6 → ℝ) → ℝ)),
      (∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12) →
      StackEncl (boxMidR b) (boxRadR b) preF preP →
      pFuseNodesMatan wtLit7P (wpOfBox b) (mkMatanCert b allNodes) nodes preP = some outP →
      FoldI evalWtFunI nodes preF = some outF →
      StackEncl (boxMidR b) (boxRadR b) outF outP := by
  intro nodes
  induction nodes with
  | nil =>
    intro preP preF outP outF _ hS hp hf
    simp only [pFuseNodesMatan, FoldI, Option.some.injEq] at hp hf
    subst hp; subst hf; exact hS
  | cons nd rest ih =>
    intro preP preF outP outF hvoc hS hp hf
    simp only [pFuseNodesMatan] at hp
    split at hp
    · rename_i hkids
      cases hrule : pRuleMatan wtLit7P (wpOfBox b) (mkMatanCert b allNodes) preP nd with
      | none => rw [hrule] at hp; cases hp
      | some Rp =>
        rw [hrule] at hp
        simp only [FoldI] at hf
        cases hfn : evalWtFunI preF nd with
        | none => rw [hfn] at hf; cases hf
        | some fn =>
          rw [hfn] at hf
          have hstep : Nonempty (JetEncl96 (boxMidR b) (boxRadR b) fn Rp) := by
            by_cases h12 : nd.op = 12
            · unfold pRuleMatan at hrule; simp only [h12, ↓reduceIte] at hrule
              unfold evalWtFunI at hfn; simp only [h12, ↓reduceIte] at hfn
              cases hA : OxI.idxGetG preP nd.a with
              | none => rw [hA] at hrule; cases hrule
              | some A =>
                rw [hA] at hrule
                cases hfA : OxI.idxGetG preF nd.a with
                | none => rw [hfA] at hfn; cases hfn
                | some fa =>
                  rw [hfA] at hfn; injection hfn with hfn_eq; subst hfn_eq
                  obtain ⟨hEA⟩ := hS.2 nd.a fa A hfA hA
                  exact pMatanJet_sound (boxRadR_nonneg hv) (boxRadR_le_wp b) hEA hrule
            · have hruleSym : Kepler.Nli.Engines.OxCompact.SymK2.pRuleSymK2 wtLit7P (wpOfBox b) (mkMatanCert b allNodes) preP nd = some Rp := by
                unfold pRuleMatan at hrule; simp only [h12, ↓reduceIte] at hrule; exact hrule
              have htag : Kepler.Nli.Engines.OxCompact.PJet96.isOxTag nd.op := by
                have hnd := hvoc nd (by simp)
                unfold Kepler.Nli.Engines.OxCompact.PJet96.isOxTag
                rcases hnd with hle5 | h7 | h12'
                · rcases (show nd.op = 0 ∨ nd.op = 1 ∨ nd.op = 2 ∨ nd.op = 3 ∨ nd.op = 4 ∨ nd.op = 5 by omega) with
                    h | h | h | h | h | h
                  · exact Or.inl h
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr (Or.inl h))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
                · exact absurd h12' h12
              have hc : ∀ i : Fin 6, boxMidR b i = (qrVal ((mkMatanCert b allNodes).cq i) : ℝ) :=
                fun _ => rfl
              obtain ⟨f', hf', hE'⟩ := pRuleSymK2_sound (boxRadR_nonneg hv) (boxRadR_le_wp b)
                lit7Sound_wtLit7P hc hS htag hkids hruleSym
              rw [evalWtFunI_eq_evalNodeFunI preF nd h12, hf', Option.some.injEq] at hfn
              subst hfn; exact hE'
          exact ih (Rp :: preP) (fn :: preF) outP outF
            (fun x hx => hvoc x (List.mem_cons_of_mem nd hx))
            (ms_stackEncl_cons hS hstep) hp hf
    · cases hp

theorem pEvalRootMatan_sound {b : CBox6} {nodes : List (OxI.NNode 6)} {root : OxI.PJet 6}
    {ff : (Fin 6 → ℝ) → ℝ} {fs : List ((Fin 6 → ℝ) → ℝ)}
    (hv : boxValidB b.lo b.hi = true)
    (hvocab : ∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12)
    (hfoldF : FoldI evalWtFunI nodes [] = some (ff :: fs))
    (heval : pEvalRootMatan (wpOfBox b) (mkMatanCert b nodes) = some root) :
    Nonempty (JetEncl96 (boxMidR b) (boxRadR b) ff root) := by
  unfold pEvalRootMatan at heval
  cases hwalk : pFuseNodesMatan wtLit7P (wpOfBox b) (mkMatanCert b nodes) (mkMatanCert b nodes).nodes [] with
  | none => rw [hwalk] at heval; cases heval
  | some outP =>
    rw [hwalk] at heval
    cases outP with
    | nil => cases heval
    | cons r0 restP =>
      injection heval with hr; subst hr
      have hS0 : StackEncl (boxMidR b) (boxRadR b) [] [] :=
        ⟨rfl, fun _ _ _ hf => by simp [OxI.idxGetG, OxI.nthOptG] at hf⟩
      have hS := pFuseNodesMatan_sound (b := b) (allNodes := nodes) hv nodes [] [] (r0 :: restP) (ff :: fs)
        hvocab hS0 hwalk hfoldF
      have hlen : (ff :: fs).length = (r0 :: restP).length := hS.1
      have htopP : OxI.idxGetG (r0 :: restP) restP.length = some r0 :=
        ms_idxGetG_cons_top r0 restP
      have htopF : OxI.idxGetG (ff :: fs) restP.length = some ff := by
        unfold OxI.idxGetG
        have heq : (ff :: fs).length - 1 - restP.length = 0 := by
          simp only [List.length_cons] at hlen ⊢; omega
        rw [heq]; rfl
      exact hS.2 restP.length ff r0 htopF htopP

/-! ## 7. `checkMatanTree_sound` Master Cover-Tree Soundness -/

private theorem ms_boxPinFace_mem {b : CBox6} {x : Fin 6 → ℝ} (hx : (tBox b).mem x)
    (d : Fin 6) (toHi : Bool) :
    (tBox (boxPinFace b d toHi)).mem
      (Function.update x d (if toHi then (qrToQ (b.hi d) : ℝ) else (qrToQ (b.lo d) : ℝ))) := by
  intro i
  by_cases hi : i = d
  · subst hi; cases toHi <;> (simp only [tBox, boxPinFace, Function.update_self, ↓reduceIte, Bool.false_eq_true]; exact ⟨le_rfl, le_rfl⟩)
  · simp only [tBox, boxPinFace, if_neg hi, Function.update_of_ne hi]; exact hx i

private theorem ms_boxPinFace_sub {b : CBox6} (hv : boxValidB b.lo b.hi = true) (d : Fin 6) (toHi : Bool) :
    ∀ x, (tBox (boxPinFace b d toHi)).mem x → (tBox b).mem x := by
  intro x hx i
  have hle : (qrToQ (b.lo d) : ℝ) ≤ (qrToQ (b.hi d) : ℝ) := by
    exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv d (List.mem_finRange d))
  have hxd := hx i
  dsimp only [tBox, boxPinFace] at hxd; dsimp only [tBox]
  by_cases hi : i = d
  · subst hi
    cases toHi
    · simp only [↓reduceIte, Bool.false_eq_true] at hxd
      exact ⟨hxd.1, le_trans hxd.2 hle⟩
    · simp only [↓reduceIte] at hxd
      exact ⟨le_trans hle hxd.1, hxd.2⟩
  · simp only [if_neg hi] at hxd; exact hxd

private theorem ms_symPairs_update_lo {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : v ≤ x d) :
    ∀ p ∈ symPairs.filter (fun p => p.2 != d), Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  rw [List.mem_filter] at hp
  have hp2 : p.2 ≠ d := by simpa using hp.2
  have horig := hsym p hp.1
  by_cases hp1 : p.1 = d
  · rw [Function.update_of_ne hp2, hp1, Function.update_self]; rw [hp1] at horig; linarith
  · rw [Function.update_of_ne hp1, Function.update_of_ne hp2]; exact horig

private theorem ms_symPairs_update_hi {symPairs : List (Fin 6 × Fin 6)} {x : Fin 6 → ℝ}
    (hsym : ∀ p ∈ symPairs, x p.1 ≤ x p.2) (d : Fin 6) {v : ℝ} (hv : x d ≤ v) :
    ∀ p ∈ symPairs.filter (fun p => p.1 != d), Function.update x d v p.1 ≤ Function.update x d v p.2 := by
  intro p hp
  rw [List.mem_filter] at hp
  have hp1 : p.1 ≠ d := by simpa using hp.2
  have horig := hsym p hp.1
  by_cases hp2 : p.2 = d
  · rw [Function.update_of_ne hp1, hp2, Function.update_self]; rw [hp2] at horig; linarith
  · rw [Function.update_of_ne hp1, Function.update_of_ne hp2]; exact horig

theorem checkMatanTree_sound (nodes : List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ) (root : CBox6)
    (hvocab : ∀ nd ∈ nodes, nd.op ≤ 5 ∨ nd.op = 7 ∨ nd.op = 12)
    (heval : ∃ ff fs, FoldI evalWtFunI nodes [] = some (ff :: fs) ∧ (∀ x, (tBox root).mem x → ff x = F x)) :
    ∀ (t : MatanTree) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      checkMatanTree nodes symPairs cur t = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → 0 < F x := by
  obtain ⟨ff, fs, hfold, hff⟩ := heval
  intro t
  induction t with
  | k2t =>
    intro symPairs cur hsub hchk x hx _
    unfold checkMatanTree at hchk
    split at hchk
    · rename_i hv
      cases hr : pEvalRootMatan (wpOfBox cur) (mkMatanCert cur nodes) with
      | none => simp [hr] at hchk
      | some r =>
        simp only [hr] at hchk
        obtain ⟨hE⟩ := pEvalRootMatan_sound hv hvocab hfold hr
        have hpos := pSlackOk_pos hv hE hchk x hx
        rwa [← hff x (hsub x hx)]
    · cases hchk
  | dualChol lam =>
    intro symPairs cur hsub hchk x hx _
    unfold checkMatanTree at hchk
    split at hchk
    · rename_i hv
      cases hr : pEvalRootMatan (wpOfBox cur) (mkMatanCert cur nodes) with
      | none => simp [hr] at hchk
      | some r =>
        simp only [hr] at hchk
        obtain ⟨hE⟩ := pEvalRootMatan_sound hv hvocab hfold hr
        have hpos := pCheckDualChol_pos hv hE lam hchk x hx
        rwa [← hff x (hsub x hx)]
    · cases hchk
  | bisect dim cut l r ihl ihr =>
    intro symPairs cur hsub hchk x hx hsym
    unfold checkMatanTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hlo, hhi⟩, hl⟩, hr⟩ := hchk
    have hsubL : ∀ y, (tBox (boxSplitLeft cur dim cut)).mem y → (tBox root).mem y := fun y hy => by
      refine hsub y (fun i => ?_)
      have hyi := hy i
      dsimp only [tBox, boxSplitLeft] at hyi; dsimp only [tBox]
      by_cases hid : i = dim
      · subst hid; simp only [↓reduceIte] at hyi
        have hcut : (qrToQ cut : ℝ) ≤ (qrToQ (cur.hi i) : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hhi
        exact ⟨hyi.1, le_trans hyi.2 hcut⟩
      · simp only [if_neg hid] at hyi; exact hyi
    have hsubR : ∀ y, (tBox (boxSplitRight cur dim cut)).mem y → (tBox root).mem y := fun y hy => by
      refine hsub y (fun i => ?_)
      have hyi := hy i
      dsimp only [tBox, boxSplitRight] at hyi; dsimp only [tBox]
      by_cases hid : i = dim
      · subst hid; simp only [↓reduceIte] at hyi
        have hcut : (qrToQ (cur.lo i) : ℝ) ≤ (qrToQ cut : ℝ) := by exact_mod_cast (qrVal_le _ _).mp hlo
        exact ⟨le_trans hcut hyi.1, hyi.2⟩
      · simp only [if_neg hid] at hyi; exact hyi
    rcases le_total (x dim) (qrToQ cut : ℝ) with hle | hge
    · refine ihl symPairs (boxSplitLeft cur dim cut) hsubL hl x (fun i => ?_) hsym
      dsimp only [tBox, boxSplitLeft]
      by_cases hid : i = dim
      · subst hid; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
      · simp only [if_neg hid]; exact hx i
    · refine ihr symPairs (boxSplitRight cur dim cut) hsubR hr x (fun i => ?_) hsym
      dsimp only [tBox, boxSplitRight]
      by_cases hid : i = dim
      · subst hid; simp only [↓reduceIte]; exact ⟨hge, (hx i).2⟩
      · simp only [if_neg hid]; exact hx i
  | monoPin dim toHi child ih =>
    intro symPairs cur hsub hchk x hx hsym
    unfold checkMatanTree at hchk
    split at hchk
    · rename_i hmstep
      unfold checkMatanMonoStep at hmstep
      split at hmstep
      · rename_i hv
        cases hr : pEvalRootMatan (wpOfBox cur) (mkMatanCert cur nodes) with
        | none => simp [hr] at hmstep
        | some r =>
          simp only [hr] at hmstep
          obtain ⟨hE⟩ := pEvalRootMatan_sound hv hvocab hfold hr
          have hle := pCheckMonoDir_sound hv hE dim toHi hmstep x hx
          set x' := Function.update x dim (if toHi then (qrToQ (cur.hi dim) : ℝ) else (qrToQ (cur.lo dim) : ℝ))
          have hx' := ms_boxPinFace_mem hx dim toHi
          have hsub' : ∀ y, (tBox (boxPinFace cur dim toHi)).mem y → (tBox root).mem y :=
            fun y hy => hsub y (ms_boxPinFace_sub hv dim toHi y hy)
          set nsp := symPairs.filter (fun p => if toHi then p.1 != dim else p.2 != dim)
          have hsym' : ∀ p ∈ nsp, x' p.1 ≤ x' p.2 := by
            cases toHi
            · simp only [nsp, Bool.false_eq_true, ↓reduceIte] at x' ⊢; exact ms_symPairs_update_lo hsym dim (hx dim).1
            · simp only [nsp, ↓reduceIte] at x' ⊢; exact ms_symPairs_update_hi hsym dim (hx dim).2
          have hpos' := ih nsp (boxPinFace cur dim toHi) hsub' hchk x' hx' hsym'
          have h1 := hff x' (hsub' x' hx')
          have h2 := hff x (hsub x hx)
          linarith
      · cases hmstep
    · cases hchk
  | symPrune a b =>
    intro symPairs cur _ hchk x hx hsym
    unfold checkMatanTree at hchk
    rw [Bool.and_eq_true] at hchk
    obtain ⟨hmem, hlt⟩ := hchk
    unfold memSymPair at hmem
    obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hmem
    rw [Bool.and_eq_true] at hp_eq
    have ha : p.1 = a := by simpa using hp_eq.1
    have hb : p.2 = b := by simpa using hp_eq.2
    have hxy : x a ≤ x b := by rw [← ha, ← hb]; exact hsym p hp_mem
    have hltR : (qrToQ (cur.hi b) : ℝ) < (qrToQ (cur.lo a) : ℝ) := by
      exact_mod_cast (qrVal_lt _ _).mp hlt
    have hxa : (qrToQ (cur.lo a) : ℝ) ≤ x a := (hx a).1
    have hxb : x b ≤ (qrToQ (cur.hi b) : ℝ) := (hx b).2
    linarith

end Kepler.Nli.Tier1Diet.W64b5b


