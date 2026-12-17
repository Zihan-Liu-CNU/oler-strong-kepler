/-
  Kepler.Text.Local.PentHexDirect.HexGeom

  Bridges Flyspeck's `ConvexLocalFan V E FF` (at `V.ncard = 6`) into `Poly6 d_min`
  (`Fin 6 → V3`) with exact `tauFun V E FF = tau6 v`!

  Reuses all azimuth/dihedral primitives from `PentGeom.lean` and `Poly6Base.lean`.
  Zero `sorry`, zero `native_decide`, zero `LocalAuto2..38` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.PentGeom
public import Kepler.Text.Local.PentHexDirect.Poly6Base

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open scoped BigOperators
open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical Complex

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## 1. Finite Helpers on `Fin 6` & 6-Vertex Fan Primitives -/

private lemma mem_dart1_endpoints6 {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {u w : V3} (hd : (u, w) ∈ dart1OfFan V E) : u ∈ V ∧ w ∈ V := by
  have he : {u, w} ∈ E := hd
  exact ⟨hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, he, by simp⟩),
         hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, he, by simp⟩)⟩

private lemma sigmaFan_of_two6 {V : Set V3} {E : Set (Set V3)} (_hfan : FAN 0 V E)
    {v u w : V3} (hne : u ≠ w) (hee : ee v E = {u, w}) :
    sigmaFan 0 Set.univ E v u = w := by
  have hse : setOfEdge v Set.univ E = ee v E := by ext z; simp [setOfEdge, ee]
  unfold sigmaFan
  rw [hse, hee]
  have hnot : ({u, w} : Set V3) ≠ {u} := by
    intro h
    have : w ∈ ({u} : Set V3) := by rw [← h]; simp
    exact hne (Set.mem_singleton_iff.mp this).symm
  rw [if_neg hnot]
  have hex : ∃ z, z ∈ ({u, w} : Set V3) ∧ z ≠ u ∧
      ∀ z1 ∈ ({u, w} : Set V3), z1 ≠ u → azim 0 v u z ≤ azim 0 v u z1 := by
    refine ⟨w, by simp, hne.symm, fun z1 hz1 hz1ne => ?_⟩
    rcases Set.mem_insert_iff.mp hz1 with rfl | hzw
    · exact (hz1ne rfl).elim
    · rw [Set.mem_singleton_iff.mp hzw]
  have hspec := Classical.epsilon_spec hex
  rcases Set.mem_insert_iff.mp hspec.1 with hzu | hzw
  · exact (hspec.2.1 hzu).elim
  · exact Set.mem_singleton_iff.mp hzw

private lemma dart1_ncard_eq_two_mul_V6 {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hdeg : ∀ u ∈ V, (ee u E).ncard = 2) :
    (dart1OfFan V E).ncard = 2 * V.ncard := by
  have hfinV : V.Finite := hfan.2.2.1.1
  have hfinD : (dart1OfFan V E).Finite := finite_dart1_fan hfan
  have hbi : hfinD.toFinset = hfinV.toFinset.biUnion (fun u =>
      (hfinV.subset (fun w (hw : w ∈ ee u E) =>
        hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))).toFinset.map
        ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨a, b⟩
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · intro hab; have hm := mem_dart1_endpoints6 hfan hab; exact ⟨a, hm.1, b, hab, rfl⟩
    · rintro ⟨u, -, w, hw, h⟩; cases h; exact hw
  rw [Set.ncard_eq_toFinset_card _ hfinD, Set.ncard_eq_toFinset_card _ hfinV, hbi, Finset.card_biUnion]
  · calc ∑ u ∈ hfinV.toFinset,
          ((hfinV.subset (fun w (hw : w ∈ ee u E) =>
            hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩))).toFinset.map
            ⟨fun w => (u, w), fun _ _ h => (Prod.mk.inj h).2⟩).card
        = ∑ u ∈ hfinV.toFinset, 2 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.card_map, ← Set.ncard_eq_toFinset_card (ee u E)
              (hfinV.subset (fun w (hw : w ∈ ee u E) =>
                hfan.1 (Set.mem_sUnion.mpr ⟨{u, w}, hw, by simp⟩)))]
            exact hdeg u (hfinV.mem_toFinset.mp hu)
      _ = 2 * hfinV.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro u1 _ u2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp1 hp2
    obtain ⟨w1, -, rfl⟩ := hp1; obtain ⟨w2, -, h2⟩ := hp2
    exact hne (Prod.mk.inj h2).1.symm

private lemma fin6_val_succ_mod (i : Fin 6) : (i + 1).val = (i.val + 1) % 6 := by
  fin_cases i <;> decide

private lemma fin6_ne_add_h (i d : Fin 6) (hd : d ≠ 0) : i ≠ i + d := by
  intro h; have := add_left_cancel (h.symm.trans (add_zero i).symm); exact hd this

private lemma isCyclic6_adj_or_skip2 (a b c : Fin 6) (h : IsCyclic6 a b c) :
    (b = a + 1) ∨ (c = b + 1) ∨ (a = c + 1) ∨ (b = a + 2 ∧ c = a + 4) := by
  revert h; unfold IsCyclic6; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-! ## 2. Exact Extraction Theorem `convexLocalFan_card6_to_Poly6` -/

/-- **MAIN 6-GON EXTRACTION THEOREM**:
Any 6-vertex `ConvexLocalFan V E FF` with `V ⊆ ballAnnulus`, perimeter edges in `[2, 2*h0]`,
and non-edges `≥ 2*h0` yields a cyclic `v : Fin 6 → V3` with `v ∈ Poly6 2.52` AND
`tauFun V E FF = tau6 v`! -/
theorem convexLocalFan_card6_to_Poly6
    {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hclf : ConvexLocalFan V E FF) (hball : V ⊆ ballAnnulus) (hcard : V.ncard = 6)
    (hdiag_in : ∀ v w : V3, v ≠ w → v ∈ V → w ∈ V → {v, w} ∉ E → 2 * h0 ≤ dist v w)
    (hedge_in : ∀ v w : V3, {v, w} ∈ E → 2 ≤ dist v w ∧ dist v w ≤ 2 * h0) :
    ∃ v : Fin 6 → V3, v ∈ Poly6 2.52 ∧ tauFun V E FF = tau6 v := by
  obtain ⟨⟨hfan, x0, hx0D, hFFeq, hdih, hdeg⟩, hconv⟩ := hclf
  set H := hypermapOfFan 0 V E hfan
  set f := H.faceMap
  have hD_coe : (H.darts : Set (V3 × V3)) = dart1OfFan V E := by
    dsimp [H, hypermapOfFan]; exact (finite_dart1_fan hfan).coe_toFinset
  have hD_card : H.darts.card = 12 := by
    have hc := dart1_ncard_eq_two_mul_V6 hfan hdeg
    rw [hcard] at hc; rw [← Set.ncard_coe_finset, hD_coe]; omega
  have hFF_card : FF.ncard = 6 := by have h1 := hdih.1; omega
  have hord : HasOrders f 6 := by rw [← hFF_card]; exact hdih.2.2.1
  have hd_mem_FF : ∀ n : ℕ, (f ^ n) x0 ∈ FF := fun n => by rw [hFFeq]; exact ⟨n, rfl⟩
  have hFF_sub_D : FF ⊆ (H.darts : Set (V3 × V3)) := by
    intro y hy; rw [hFFeq] at hy; obtain ⟨n, rfl⟩ := hy
    induction n with
    | zero => simpa using hx0D
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      by_contra hnot
      have h1 : f (f ((f ^ k) x0)) = f ((f ^ k) x0) := H.faceMap_permutes _ hnot
      have h2 : f ((f ^ k) x0) = (f ^ k) x0 := f.injective h1
      rw [h2] at hnot; exact hnot ih
  have hd_in_dart1 : ∀ n : ℕ, (f ^ n) x0 ∈ dart1OfFan V E := fun n =>
    hD_coe ▸ hFF_sub_D (hd_mem_FF n)
  have hf_on_dart1 : ∀ d ∈ dart1OfFan V E, f d = fFanPair 0 V E d := fun d hd => by
    dsimp [f, H, hypermapOfFan]
    exact apply_extendPerm_of_mem (by rw [(finite_dart1_fan hfan).coe_toFinset]; exact hd)
  have hf_fst : ∀ n : ℕ, ((f ^ (n + 1)) x0).1 = ((f ^ n) x0).2 := fun n => by
    rw [pow_succ', Equiv.Perm.mul_apply, hf_on_dart1 _ (hd_in_dart1 n)]; rfl
  have hf_mod : ∀ n : ℕ, (f ^ n) x0 = (f ^ (n % 6)) x0 := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, Equiv.Perm.mul_apply, pow_mul, hord.2, one_pow, Equiv.Perm.one_apply]
  let d : Fin 6 → V3 × V3 := fun i => (f ^ i.val) x0
  let v : Fin 6 → V3 := fun i => (d i).1
  have hd_eq : ∀ i : Fin 6, d i = (v i, v (i + 1)) := by
    intro i; refine Prod.ext rfl ?_
    change (d i).2 = ((f ^ (i + 1).val) x0).1
    rw [fin6_val_succ_mod, ← hf_mod (i.val + 1), hf_fst]
  have hd_mem_d1 : ∀ i : Fin 6, (v i, v (i + 1)) ∈ dart1OfFan V E := fun i => by
    rw [← hd_eq i]; exact hd_in_dart1 i.val
  have he_mem : ∀ i : Fin 6, {v i, v (i + 1)} ∈ E := fun i => hd_mem_d1 i
  have hFF_range : FF = Set.range d := by
    ext y; rw [hFFeq]; constructor
    · rintro ⟨n, rfl⟩; refine ⟨⟨n % 6, Nat.mod_lt n (by omega)⟩, (hf_mod n).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i.val, rfl⟩
  have hV_sub : V ⊆ Set.range v := by
    intro u hu
    have hne_ee : (ee u E).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hdeg u hu]; omega)
    obtain ⟨w, hw⟩ := hne_ee
    have huwD : (u, w) ∈ (H.darts : Set (V3 × V3)) := by rw [hD_coe]; exact hw
    have hcov := hdih.2.1 x0 hx0D; rw [← hFFeq] at hcov; rw [← hcov] at huwD
    rcases huwD with hmem | ⟨y, hy, hyEq⟩
    · rw [hFF_range] at hmem; obtain ⟨i, hi⟩ := hmem
      exact ⟨i, congrArg Prod.fst hi⟩
    · have hyD : y ∈ dart1OfFan V E := hD_coe ▸ hFF_sub_D hy
      have hn : H.nodeMap y = nFanPair 0 V E y := by
        dsimp [H, hypermapOfFan]
        exact apply_extendPerm_of_mem (by rw [(finite_dart1_fan hfan).coe_toFinset]; exact hyD)
      rw [hn] at hyEq
      rw [hFF_range] at hy; obtain ⟨i, rfl⟩ := hy
      exact ⟨i, (Prod.mk.inj hyEq).1⟩
  have hrange_sub : Set.range v ⊆ V := by
    rintro _ ⟨i, rfl⟩; exact (mem_dart1_endpoints6 hfan (hd_mem_d1 i)).1
  have hV_eq : V = Set.range v := Set.Subset.antisymm hV_sub hrange_sub
  have hv_inj : Function.Injective v := by
    have hcard_img : (Finset.univ.image v).card = 6 := by
      have hset : (Finset.univ.image v : Set V3) = V := by rw [hV_eq]; ext x; simp
      rw [← Set.ncard_coe_finset, hset, hcard]
    have hcard_eq : (Finset.univ.image v).card = (Finset.univ : Finset (Fin 6)).card := by
      simpa using hcard_img
    have hinjOn := Finset.card_image_iff.mp hcard_eq
    intro i j hij; exact hinjOn (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hd_inj : Function.Injective d := fun i j hij => hv_inj (congrArg Prod.fst hij)
  have hee_eq : ∀ i : Fin 6, ee (v i) E = {v (i + 1), v (i + 5)} := by
    intro i
    have hne15 : v (i + 1) ≠ v (i + 5) := fun h => by
      have := hv_inj h; revert this; fin_cases i <;> decide
    have he5 : {v i, v (i + 5)} ∈ E := by
      have h := he_mem (i + 5); rw [f6_51, Set.pair_comm] at h; exact h
    have hsub2 : ({v (i + 1), v (i + 5)} : Set V3) ⊆ ee (v i) E := by
      intro z hz; rcases hz with rfl | rfl; exact he_mem i; exact he5
    have hfin : (ee (v i) E).Finite :=
      hfan.2.2.1.1.subset (fun w hw => hfan.1 (Set.mem_sUnion.mpr ⟨{v i, w}, hw, by simp⟩))
    have hc1 : ({v (i + 1), v (i + 5)} : Set V3).ncard = 2 := Set.ncard_pair hne15
    have hc2 : (ee (v i) E).ncard = 2 := hdeg (v i) (hrange_sub ⟨i, rfl⟩)
    exact (Set.eq_of_subset_of_ncard_le hsub2 (by omega) hfin).symm
  have hnonE : ∀ i : Fin 6, ∀ k : Fin 6, (k = 2 ∨ k = 3 ∨ k = 4) → {v i, v (i + k)} ∉ E := by
    intro i k hk h
    have hmem : v (i + k) ∈ ee (v i) E := h
    rw [hee_eq i] at hmem
    rcases hmem with h1 | h5
    · have := hv_inj h1; rcases hk with rfl | rfl | rfl <;> (revert this; fin_cases i <;> decide)
    · have := hv_inj h5; rcases hk with rfl | rfl | rfl <;> (revert this; fin_cases i <;> decide)
  have h52 : (2 : ℝ) * h0 = 2.52 := by unfold h0; norm_num
  have hnorm : ∀ i : Fin 6, 2 ≤ ‖v i‖ ∧ ‖v i‖ ≤ 2.52 := by
    intro i
    have hb := hball (hrange_sub ⟨i, rfl⟩)
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
               dist_zero_right, not_lt] at hb
    exact ⟨hb.2, by linarith [hb.1]⟩
  have hedge : ∀ i : Fin 6, 2 ≤ dist (v i) (v (i + 1)) ∧ dist (v i) (v (i + 1)) ≤ 2.52 := by
    intro i; have h := hedge_in (v i) (v (i + 1)) (he_mem i); exact ⟨h.1, by linarith [h.2]⟩
  have hdiag2 : ∀ i : Fin 6, 2.52 ≤ dist (v i) (v (i + 2)) := by
    intro i
    have hne : v i ≠ v (i + 2) := fun h => by have := hv_inj h; revert this; fin_cases i <;> decide
    have h := hdiag_in (v i) (v (i + 2)) hne (hrange_sub ⟨i, rfl⟩) (hrange_sub ⟨i + 2, rfl⟩)
      (hnonE i 2 (Or.inl rfl))
    linarith
  have hdiag3 : ∀ i : Fin 6, 2.52 ≤ dist (v i) (v (i + 3)) := by
    intro i
    have hne : v i ≠ v (i + 3) := fun h => by have := hv_inj h; revert this; fin_cases i <;> decide
    have h := hdiag_in (v i) (v (i + 3)) hne (hrange_sub ⟨i, rfl⟩) (hrange_sub ⟨i + 3, rfl⟩)
      (hnonE i 3 (Or.inr (Or.inl rfl)))
    linarith
  have hcr12 : ∀ i : Fin 6,
      0 < ‖cross3 (v i) (v (i + 1))‖ ∧ 0 < ‖cross3 (v i) (v (i + 2))‖ ∧
      0 < ‖cross3 (v i) (v (i + 4))‖ ∧ 0 < ‖cross3 (v i) (v (i + 5))‖ :=
    fun i => cross3_pos_step12_6 (by norm_num) hnorm hedge hdiag2 i
  have hv_ne0 : ∀ i : Fin 6, v i ≠ 0 := fun i => norm_pos_iff.mp (by linarith [(hnorm i).1])
  have hsig : ∀ i : Fin 6, sigmaFan 0 Set.univ E (v i) (v (i + 1)) = v (i + 5) := by
    intro i
    have hne15 : v (i + 1) ≠ v (i + 5) := fun h => by have := hv_inj h; revert this; fin_cases i <;> decide
    exact sigmaFan_of_two6 hfan hne15 (hee_eq i)
  have hA : ∀ i : Fin 6, azimInFan (d i) E = azim 0 (v i) (v (i + 1)) (v (i + 5)) ∧
      wedgeInFanGe (d i) E = wedgeGe 0 (v i) (v (i + 1)) (v (i + 5)) := by
    intro i; rw [hd_eq i]
    have hgt : 1 < (ee (v i) E).ncard := by rw [hdeg (v i) (hrange_sub ⟨i, rfl⟩)]; omega
    exact ⟨by unfold azimInFan; simp [hgt, hsig i], by unfold wedgeInFanGe; simp [hgt, hsig i]⟩
  have hconv_i : ∀ i : Fin 6, azim 0 (v i) (v (i + 1)) (v (i + 5)) ≤ Real.pi ∧
      ∀ j : Fin 6, azim 0 (v i) (v (i + 1)) (v j) ≤ azim 0 (v i) (v (i + 1)) (v (i + 5)) := by
    intro i
    have hc := hconv (d i) (by rw [hFF_range]; exact ⟨i, rfl⟩)
    rw [(hA i).1, (hA i).2] at hc
    exact ⟨hc.1, fun j => (hc.2 (hrange_sub ⟨j, rfl⟩)).2⟩
  have hdet_adj : ∀ i j : Fin 6, 0 ≤ det3 (v i) (v (i + 1)) (v j) := by
    intro i j
    by_cases hcrj : 0 < ‖cross3 (v i) (v j)‖
    · exact (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) (hcr12 i).1 hcrj
        (le_trans ((hconv_i i).2 j) (hconv_i i).1)).1
    · have h0 : cross3 (v i) (v j) = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hcrj) (norm_nonneg _))
      rw [det3_swap, det3_cyclic, det3_cyclic]; unfold det3; rw [h0]
      have : dot3 (v (i + 1)) (0 : V3) = 0 := by unfold dot3; simp
      rw [this]; linarith
  have h252_sq8 : (2.52 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.52)]; exact Real.sqrt_le_sqrt (by norm_num)
  have haz12_lt : ∀ i : Fin 6, azim 0 (v i) (v (i + 1)) (v (i + 2)) < Real.pi := by
    intro i
    have hc1 := (hcr12 i).1; have hc2 := (hcr12 i).2.1
    rw [(det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2
      (le_trans ((hconv_i i).2 (i + 2)) (hconv_i i).1)).2]
    exact dihTri_lt_pi_of_adj_diag (hnorm i).1 (hnorm i).2 (hnorm (i + 1)).1 (hnorm (i + 1)).2
      (hnorm (i + 2)).1 (hnorm (i + 2)).2 (hedge i).1 (le_trans (hedge i).2 h252_sq8)
      (by have := (hedge (i + 1)).2; rw [f6_11] at this; exact le_trans this h252_sq8)
      (hdiag2 i) hc1 hc2
  -- Key 6-gon convexity lemma: `0 ≤ det3 (v i) (v (i+2)) (v (i+4))` for all `i : Fin 6`!
  have hdet_skip2 : ∀ i : Fin 6, 0 ≤ det3 (v i) (v (i + 2)) (v (i + 4)) := by
    intro i
    by_contra hneg; push Not at hneg
    obtain ⟨hc1, hc2, hc4, hc5⟩ := hcr12 i
    have hnc1 := not_collinear3_of_cross3_pos (hv_ne0 i) hc1
    have hnc2 := not_collinear3_of_cross3_pos (hv_ne0 i) hc2
    have hnc4 := not_collinear3_of_cross3_pos (hv_ne0 i) hc4
    have h12_lt := haz12_lt i
    have h14_le : azim 0 (v i) (v (i + 1)) (v (i + 4)) ≤ Real.pi := le_trans ((hconv_i i).2 (i + 4)) (hconv_i i).1
    have h14_lt_12 : azim 0 (v i) (v (i + 1)) (v (i + 4)) < azim 0 (v i) (v (i + 1)) (v (i + 2)) := by
      by_contra hge; push Not at hge
      have hadd := azim_add_of_le_p (hv_ne0 i) hnc1 hnc2 hnc4 hge
      have h24_le : azim 0 (v i) (v (i + 2)) (v (i + 4)) ≤ Real.pi := by
        linarith [azim_nonneg 0 (v i) (v (i + 1)) (v (i + 2))]
      have hnn := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc2 hc4 h24_le).1
      linarith
    have h12_pos : 0 < azim 0 (v i) (v (i + 1)) (v (i + 2)) :=
      lt_of_le_of_lt (azim_nonneg 0 (v i) (v (i + 1)) (v (i + 4))) h14_lt_12
    have hdet012_pos : 0 < det3 (v i) (v (i + 1)) (v (i + 2)) := by
      have ⟨hdnn, heq⟩ := det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2 h12_lt.le
      have hsin := (cos_sin_dihTri (by linarith [(hnorm i).1]) hc1 hc2 hdnn).2
      rw [← heq] at hsin
      have hspos := Real.sin_pos_of_pos_of_lt_pi h12_pos h12_lt
      rw [hsin] at hspos
      have hden := mul_pos hc1 hc2
      have := (lt_div_iff₀ hden).mp hspos
      nlinarith [(hnorm i).1]
    by_cases hcr3 : 0 < ‖cross3 (v i) (v (i + 3))‖
    · have h13_le : azim 0 (v i) (v (i + 1)) (v (i + 3)) ≤ Real.pi := le_trans ((hconv_i i).2 (i + 3)) (hconv_i i).1
      have h12_le_13 : azim 0 (v i) (v (i + 1)) (v (i + 2)) ≤ azim 0 (v i) (v (i + 1)) (v (i + 3)) :=
        azim_le_of_det3_nonneg (hv_ne0 i) hc1 hc2 hcr3 h12_lt h13_le
          (by have := hdet_adj (i + 2) i; rw [f6_21, det3_cyclic, det3_cyclic] at this; exact this)
      have h14_lt_13 : azim 0 (v i) (v (i + 1)) (v (i + 4)) < azim 0 (v i) (v (i + 1)) (v (i + 3)) :=
        lt_of_lt_of_le h14_lt_12 h12_le_13
      have hnc3 := not_collinear3_of_cross3_pos (hv_ne0 i) hcr3
      have hadd := azim_add_of_le_p (hv_ne0 i) hnc1 hnc4 hnc3 h14_lt_13.le
      have h43_pos : 0 < azim 0 (v i) (v (i + 4)) (v (i + 3)) := by linarith
      have h43_le : azim 0 (v i) (v (i + 4)) (v (i + 3)) ≤ Real.pi := by
        linarith [azim_nonneg 0 (v i) (v (i + 1)) (v (i + 4))]
      have h14_pos : 0 < azim 0 (v i) (v (i + 1)) (v (i + 4)) := by
        by_contra hle0
        have h14_zero : azim 0 (v i) (v (i + 1)) (v (i + 4)) = 0 :=
          le_antisymm (not_lt.mp hle0) (azim_nonneg _ _ _ _)
        have ⟨hd14_nn, hd14_eq⟩ := det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc4 h14_le
        rw [h14_zero] at hd14_eq
        -- `dihTri (v i) (v (i+1)) (v (i+4)) = 0` ⇒ `v (i+4) = a • v i + b • v (i+1)` with `b > 0`!
        have hcos1 : Real.cos (dihTri (v i) (v (i + 1)) (v (i + 4))) = 1 := by rw [← hd14_eq, Real.cos_zero]
        rw [(cos_sin_dihTri (by linarith [(hnorm i).1]) hc1 hc4 hd14_nn).1] at hcos1
        have hdot_eq : dot3 (cross3 (v i) (v (i + 1))) (cross3 (v i) (v (i + 4))) =
            ‖cross3 (v i) (v (i + 1))‖ * ‖cross3 (v i) (v (i + 4))‖ := by
          have := (div_eq_iff (mul_pos hc1 hc4).ne').mp hcos1; linarith
        set r := ‖cross3 (v i) (v (i + 4))‖ / ‖cross3 (v i) (v (i + 1))‖
        have hr_pos : 0 < r := div_pos hc4 hc1
        have hpar : cross3 (v i) (v (i + 4)) = r • cross3 (v i) (v (i + 1)) := by
          have hsq : ‖cross3 (v i) (v (i + 4)) - r • cross3 (v i) (v (i + 1))‖ ^ 2 = 0 := by
            rw [← dot3_self, dot3_sub_left, dot3_sub_right, dot3_sub_right,
                dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
                dot3_comm (cross3 (v i) (v (i + 4))) (cross3 (v i) (v (i + 1))),
                dot3_self, dot3_self, hdot_eq]
            dsimp only [r]; field_simp [hc1.ne']; ring
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        have hcr_zero : cross3 (v i) (v (i + 4) - r • v (i + 1)) = 0 := by
          have hp0 := congrArg (fun x : V3 => x.ofLp 0) hpar
          have hp1 := congrArg (fun x : V3 => x.ofLp 1) hpar
          have hp2 := congrArg (fun x : V3 => x.ofLp 2) hpar
          simp [cross3, PiLp.smul_apply] at hp0 hp1 hp2
          ext m; fin_cases m <;> (simp [cross3, PiLp.sub_apply, PiLp.smul_apply]; linarith)
        set a := dot3 (v i) (v (i + 4) - r • v (i + 1)) / ‖v i‖ ^ 2
        have hni_pos : 0 < ‖v i‖ := by linarith [(hnorm i).1]
        have hv4_eq : v (i + 4) = a • v i + r • v (i + 1) := by
          set w : V3 := v (i + 4) - r • v (i + 1)
          have hsq : ‖w - a • v i‖ ^ 2 = 0 := by
            have hlag : ‖v i‖ ^ 2 * ‖w‖ ^ 2 - dot3 (v i) w ^ 2 = 0 := by
              have h1 := dot3_cross3_cross3 (v i) w (v i) w
              rw [hcr_zero, dot3_self, norm_zero, zero_pow (by norm_num), dot3_self, dot3_self,
                  dot3_comm w (v i)] at h1
              linarith
            rw [← dot3_self, dot3_sub_left, dot3_sub_right w w (a • v i),
                dot3_sub_right (a • v i) w (a • v i),
                dot3_smul_left, dot3_smul_left, dot3_smul_right, dot3_smul_right,
                dot3_comm w (v i), dot3_self, dot3_self]
            dsimp only [a]; field_simp [hni_pos.ne']; nlinarith
          have h0 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
          ext m; have hm := congrArg (fun x : V3 => x.ofLp m) h0
          simp only [w, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hm ⊢; linarith
        -- From `det3 (v (i+1)) (v (i+2)) (v (i+4)) ≥ 0` and `det3 (v i) (v (i+1)) (v (i+2)) > 0`, `0 ≤ a`!
        have ha_nn : 0 ≤ a := by
          have hge := hdet_adj (i + 1) (i + 4); rw [f6_11] at hge
          rw [hv4_eq, det3_cyclic, det3_cyclic, det3_add_left, det3_smul_left, det3_smul_left,
              det3_self_left, mul_zero, add_zero] at hge
          nlinarith
        -- Pure algebraic contradiction: `v (i+4) = a • v i + r • v (i+1)` (`a ≥ 0, r > 0`) cannot have
        -- `dist(i, i+4) ≥ 2.52` and `dist(i+1, i+4) ≥ 2.52` while `dist(i, i+1) ≤ 2.52`!
        have hd01 : 0 < dot3 (v i) (v (i + 1)) := by
          have := dist_sq_eq_dot3 (v i) (v (i + 1))
          nlinarith [(hnorm i).1, (hnorm (i + 1)).1, (hedge i).1, (hedge i).2]
        have hd04 : dot3 (v i) (v (i + 4)) ≤ 0.5 * (‖v i‖ * ‖v (i + 4)‖) := by
          have hdist : 2.52 ≤ dist (v i) (v (i + 4)) := by
            rw [dist_comm]; have := hdiag2 (i + 4); rwa [f6_42] at this
          have := dist_sq_eq_dot3 (v i) (v (i + 4))
          have hsq : ‖v i‖ ^ 2 + ‖v (i + 4)‖ ^ 2 - 2.52 ^ 2 ≤ ‖v i‖ * ‖v (i + 4)‖ := by
            nlinarith [(hnorm i).1, (hnorm i).2, (hnorm (i + 4)).1, (hnorm (i + 4)).2,
              sq_nonneg (‖v i‖ - ‖v (i + 4)‖)]
          nlinarith
        have hd14 : dot3 (v (i + 1)) (v (i + 4)) ≤ 0.5 * (‖v (i + 1)‖ * ‖v (i + 4)‖) := by
          have hdist : 2.52 ≤ dist (v (i + 1)) (v (i + 4)) := by
            have := hdiag3 (i + 1); rwa [f6_13] at this
          have := dist_sq_eq_dot3 (v (i + 1)) (v (i + 4))
          have hsq : ‖v (i + 1)‖ ^ 2 + ‖v (i + 4)‖ ^ 2 - 2.52 ^ 2 ≤ ‖v (i + 1)‖ * ‖v (i + 4)‖ := by
            nlinarith [(hnorm (i + 1)).1, (hnorm (i + 1)).2, (hnorm (i + 4)).1, (hnorm (i + 4)).2,
              sq_nonneg (‖v (i + 1)‖ - ‖v (i + 4)‖)]
          nlinarith
        have hnorm4_le : 2 * ‖v (i + 4)‖ ≤ a * ‖v i‖ + r * ‖v (i + 1)‖ := by
          have hsq : ‖v (i + 4)‖ ^ 2 = a * dot3 (v i) (v (i + 4)) + r * dot3 (v (i + 1)) (v (i + 4)) := by
            conv_lhs => rw [← dot3_self]; arg 1; rw [hv4_eq]
            rw [dot3_add_left, dot3_smul_left, dot3_smul_left]
          have hle : ‖v (i + 4)‖ ^ 2 ≤ 0.5 * ‖v (i + 4)‖ * (a * ‖v i‖ + r * ‖v (i + 1)‖) := by
            nlinarith [mul_le_mul_of_nonneg_left hd04 ha_nn, mul_le_mul_of_nonneg_left hd14 hr_pos.le]
          nlinarith [(hnorm (i + 4)).1]
        have hnorm4_ge : a ^ 2 * ‖v i‖ ^ 2 + r ^ 2 * ‖v (i + 1)‖ ^ 2 ≤ ‖v (i + 4)‖ ^ 2 := by
          have hsq : ‖v (i + 4)‖ ^ 2 = a ^ 2 * ‖v i‖ ^ 2 + 2 * a * r * dot3 (v i) (v (i + 1)) + r ^ 2 * ‖v (i + 1)‖ ^ 2 := by
            rw [← dot3_self, hv4_eq, dot3_add_left, dot3_add_right, dot3_add_right,
                dot3_smul_left, dot3_smul_left, dot3_smul_left, dot3_smul_left,
                dot3_smul_right, dot3_smul_right, dot3_smul_right, dot3_smul_right,
                dot3_comm (v (i + 1)) (v i), dot3_self, dot3_self]; ring
          have har : 0 ≤ 2 * a * r * dot3 (v i) (v (i + 1)) := by positivity
          linarith
        have hsq_in : 4 * (a ^ 2 * ‖v i‖ ^ 2 + r ^ 2 * ‖v (i + 1)‖ ^ 2) ≤ (a * ‖v i‖ + r * ‖v (i + 1)‖) ^ 2 := by
          nlinarith [norm_nonneg (v (i + 4)), hnorm4_le, hnorm4_ge]
        have hr_sq : 0 < r ^ 2 * ‖v (i + 1)‖ ^ 2 := by have := (hnorm (i + 1)).1; positivity
        nlinarith [sq_nonneg (a * ‖v i‖ - r * ‖v (i + 1)‖)]
      have h43_lt : azim 0 (v i) (v (i + 4)) (v (i + 3)) < Real.pi := by linarith
      have ⟨hd43_nn, hd43_eq⟩ := det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc4 hcr3 h43_le
      have hsin := (cos_sin_dihTri (by linarith [(hnorm i).1]) hc4 hcr3 hd43_nn).2
      rw [← hd43_eq] at hsin
      have hspos := Real.sin_pos_of_pos_of_lt_pi h43_pos h43_lt
      rw [hsin] at hspos
      have hdet43_pos : 0 < det3 (v i) (v (i + 4)) (v (i + 3)) := by
        have := (lt_div_iff₀ (mul_pos hc4 hcr3)).mp hspos; nlinarith [(hnorm i).1]
      have hdet34_nn : 0 ≤ det3 (v i) (v (i + 3)) (v (i + 4)) := by
        have := hdet_adj (i + 3) i; rwa [f6_31, det3_cyclic, det3_cyclic] at this
      rw [det3_swap] at hdet43_pos; linarith
    · -- Antipodal `cross3 (v i) (v (i+3)) = 0` ⇒ `det3 (v i) (v (i+1)) (v (i+2)) = 0`, contradicting `hdet012_pos`!
      have hcr0 : ‖cross3 (v i) (v (i + 3))‖ = 0 := le_antisymm (not_lt.mp hcr3) (norm_nonneg _)
      have hups0 : upsX (‖v i‖ ^ 2) (‖v (i + 3)‖ ^ 2) (dist (v i) (v (i + 3)) ^ 2) = 0 := by
        have h4 := four_norm_cross3_sq_eq_upsX (v i) (v (i + 3)); rw [hcr0] at h4; linarith
      have hfac : upsX (‖v i‖ ^ 2) (‖v (i + 3)‖ ^ 2) (dist (v i) (v (i + 3)) ^ 2) =
          (‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (‖v i‖ + ‖v (i + 3)‖ - dist (v i) (v (i + 3))) *
          (‖v i‖ - ‖v (i + 3)‖ + dist (v i) (v (i + 3))) * (-‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3))) := by
        unfold upsX; ring
      rw [hfac] at hups0
      have hanti : dist (v i) (v (i + 3)) = ‖v i‖ + ‖v (i + 3)‖ := by
        have h1 : 0 < ‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3)) := by linarith [(hnorm i).1, (hnorm (i + 3)).1, hdiag3 i]
        have h3 : 0 < ‖v i‖ - ‖v (i + 3)‖ + dist (v i) (v (i + 3)) := by linarith [(hnorm i).1, (hnorm (i + 3)).2, hdiag3 i]
        have h4 : 0 < -‖v i‖ + ‖v (i + 3)‖ + dist (v i) (v (i + 3)) := by linarith [(hnorm i).2, (hnorm (i + 3)).1, hdiag3 i]
        rcases mul_eq_zero.mp hups0 with h123 | h40
        · rcases mul_eq_zero.mp h123 with h12' | h30
          · rcases mul_eq_zero.mp h12' with h10 | h20 <;> linarith
          · linarith
        · linarith
      have hdot_anti : dot3 (v i) (v (i + 3)) = -(‖v i‖ * ‖v (i + 3)‖) := by
        have := dist_sq_eq_dot3 (v i) (v (i + 3)); rw [hanti] at this; linarith
      have hlin0 : ‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3) = 0 := by
        have hsq : ‖‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)‖ ^ 2 = 0 := by
          rw [← dot3_self]
          have hexp : dot3 (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)) (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3)) =
              ‖v (i + 3)‖ ^ 2 * dot3 (v i) (v i) + 2 * ‖v i‖ * ‖v (i + 3)‖ * dot3 (v i) (v (i + 3)) +
              ‖v i‖ ^ 2 * dot3 (v (i + 3)) (v (i + 3)) := by unfold dot3; simp; ring
          rw [hexp, dot3_self, dot3_self, hdot_anti]; ring
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (‖v (i + 3)‖ • v i + ‖v i‖ • v (i + 3))])
      have hv3_eq : v (i + 3) = -(‖v (i + 3)‖ / ‖v i‖) • v i := by
        have hni : ‖v i‖ ≠ 0 := by linarith [(hnorm i).1]
        ext k; have hk := congrArg (fun x : V3 => x.ofLp k) hlin0
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hk ⊢
        field_simp [hni]; linarith
      have hle' : 0 ≤ det3 (v (i + 1)) (v (i + 2)) (v (i + 3)) := by
        have := hdet_adj (i + 1) (i + 3); rwa [f6_11] at this
      rw [hv3_eq, det3_smul_right, det3_cyclic, det3_cyclic] at hle'
      have hpos_r : 0 < ‖v (i + 3)‖ / ‖v i‖ := div_pos (by linarith [(hnorm (i + 3)).1]) (by linarith [(hnorm i).1])
      nlinarith
  have hdet : ∀ a b c : Fin 6, IsCyclic6 a b c → 0 ≤ det3 (v a) (v b) (v c) := by
    intro a b c hcyc
    rcases isCyclic6_adj_or_skip2 a b c hcyc with rfl | rfl | rfl | ⟨rfl, rfl⟩
    · exact hdet_adj a c
    · rw [det3_cyclic]; exact hdet_adj b a
    · rw [det3_cyclic, det3_cyclic]; exact hdet_adj c b
    · exact hdet_skip2 a
  have hang_eq : ∀ i : Fin 6, poly6Angle v i = azim 0 (v i) (v (i + 1)) (v (i + 5)) := by
    intro i
    obtain ⟨hc1, hc2, hc4, hc5⟩ := hcr12 i
    have hnc1 := not_collinear3_of_cross3_pos (hv_ne0 i) hc1
    have hnc2 := not_collinear3_of_cross3_pos (hv_ne0 i) hc2
    have hnc4 := not_collinear3_of_cross3_pos (hv_ne0 i) hc4
    have hnc5 := not_collinear3_of_cross3_pos (hv_ne0 i) hc5
    have h12_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc1 hc2
      (le_trans ((hconv_i i).2 (i + 2)) (hconv_i i).1)).2
    have hle_24 : azim 0 (v i) (v (i + 1)) (v (i + 2)) ≤ azim 0 (v i) (v (i + 1)) (v (i + 4)) :=
      azim_le_of_det3_nonneg (hv_ne0 i) hc1 hc2 hc4 (haz12_lt i)
        (le_trans ((hconv_i i).2 (i + 4)) (hconv_i i).1)
        (hdet_skip2 i)
    have hadd1 := azim_add_of_le_p (hv_ne0 i) hnc1 hnc4 hnc5 ((hconv_i i).2 (i + 4))
    have hadd2 := azim_add_of_le_p (hv_ne0 i) hnc1 hnc2 hnc4 hle_24
    have h24_le_pi : azim 0 (v i) (v (i + 2)) (v (i + 4)) ≤ Real.pi := by
      linarith [azim_nonneg 0 (v i) (v (i + 1)) (v (i + 2)), hadd2, (hconv_i i).2 (i + 4), (hconv_i i).1]
    have h45_le_pi : azim 0 (v i) (v (i + 4)) (v (i + 5)) ≤ Real.pi := by
      linarith [azim_nonneg 0 (v i) (v (i + 1)) (v (i + 4)), hadd1, (hconv_i i).1]
    have h24_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc2 hc4 h24_le_pi).2
    have h45_eq := (det3_nonneg_and_dihTri_of_azim_le_pi (hv_ne0 i) hc4 hc5 h45_le_pi).2
    unfold poly6Angle
    linarith
  have hmem : v ∈ Poly6 2.52 := ⟨hnorm, hedge, hdiag2, hdiag3, hdet, fun i => by rw [hang_eq i]; exact (hconv_i i).1⟩
  refine ⟨v, hmem, ?_⟩
  unfold tauFun tau6
  rw [hFF_card]
  have hfinFF : FF.Finite := by rw [hFF_range]; exact Set.finite_range d
  unfold setSum
  rw [dif_pos hfinFF]
  have hfs : hfinFF.toFinset = Finset.univ.image d := by ext y; simp [hFF_range]
  rw [hfs, Finset.sum_image (fun a _ b _ h => hd_inj h)]
  have hsum_eq : (∑ i : Fin 6, rhoFun ‖(d i).1‖ * azimInFan (d i) E) =
      ∑ i : Fin 6, rhoV ‖v i‖ * poly6Angle v i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfst : (d i).1 = v i := rfl
    rw [hfst, (hA i).1, hang_eq i, rho_rho_fun, ← rhoV_eq_rho]
  rw [hsum_eq, sol0V_eq_sol0]
  norm_num; ring

end Kepler.Text.Local.PentHexDirect
