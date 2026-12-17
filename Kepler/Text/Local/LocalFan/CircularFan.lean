module

public import Kepler.Text.Local.LocalFan.AffineIntersection

@[expose] public section

/-!
# Circular and Convex Local Fans (`local_lemmas.hl` Part 5, `KCHMAMG`, `PGSQVBL`)

Port of the circular-fan and convex-wedge theorems from Flyspeck
`local/local_lemmas.hl`:
* `DETER_RHO_NODE`, `CARD_RECUSIVE_EQ`, `LOOP_SET_DETER_FIRTS_ELMS`.
* `KCHMAMG`, `AZIM_PI_WEDGE_GE_CROSS_DOT`, `CONVEX_WEDGE_LE_PI`, `PGSQVBL`.
* `INTERIOR_ANGLE1_POS`, `IN_CONV_LINE_SEPERATABLE`, and `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- HOL `DETER_RHO_NODE` (local_lemmas.hl:3093): the rho-node is determined
by the dart. -/
theorem DETER_RHO_NODE (h : localFan_p2 V E FF) {v w : V3} (hw : (v, w) ∈ FF) :
    rhoNode1_p2 FF v = w := by
  have huniq : ∀ y : V3, (v, y) ∈ FF → y = w := by
    intro y hy
    exact (congrArg Prod.snd ((WRGCVDR_BIJ h).2.1 hw hy rfl)).symm
  exact epsilonFixed hw huniq

/-- HOL `CARD_RECUSIVE_EQ` (local_lemmas.hl:3101) — filled (LA5 mechanical
wave 2026-10-12): split the orbit segment at the last iterate
(`insert (f^[k-1] x)`), and run the `ncard` insert bookkeeping
(`Set.ncard_insert_of_notMem`); the image bound
`Set.ncard_image_le + Set.ncard_Iio_nat` kills the degenerate branch. -/
theorem CARD_RECUSIVE_EQ {α : Type*} (f : α → α) (x : α) {k : ℕ} (hk : 0 < k) :
    ({f^[n] x | n < k} : Set α).ncard = k ↔
      ({f^[n] x | n < k - 1} : Set α).ncard = k - 1 ∧
        ∀ i : ℕ, i < k - 1 → f^[i] x ≠ f^[k - 1] x := by
  have hsplit : ({f^[n] x | n < k} : Set α)
      = insert (f^[k - 1] x) ({f^[n] x | n < k - 1} : Set α) := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨n, hn, rfl⟩
      rcases Nat.lt_or_ge n (k - 1) with h | h
      · exact Or.inr ⟨n, h, rfl⟩
      · refine Or.inl ?_
        have hne : n = k - 1 := by omega
        rw [hne]
    · rintro (rfl | ⟨n, hn, rfl⟩)
      · exact ⟨k - 1, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
  have hfin2 : ({f^[n] x | n < k - 1} : Set α).Finite := FINTE_OF_N_FIRST_ELMS2 f x (k - 1)
  have hbound : ({f^[n] x | n < k - 1} : Set α).ncard ≤ k - 1 := by
    have him : ({f^[n] x | n < k - 1} : Set α) = (fun n : ℕ => f^[n] x) '' Set.Iio (k - 1) := rfl
    rw [him]
    calc Set.ncard ((fun n : ℕ => f^[n] x) '' Set.Iio (k - 1))
        ≤ Set.ncard (Set.Iio (k - 1)) := Set.ncard_image_le
      _ = k - 1 := Set.ncard_Iio_nat (k - 1)
  constructor
  · intro hcard
    have hnew : f^[k - 1] x ∉ ({f^[n] x | n < k - 1} : Set α) := by
      intro hmem2
      rw [hsplit, Set.insert_eq_of_mem hmem2] at hcard
      omega
    refine ⟨?_, ?_⟩
    · rw [hsplit, Set.ncard_insert_of_notMem hnew hfin2] at hcard
      omega
    · intro i hi hcon
      exact hnew ⟨i, hi, hcon⟩
  · rintro ⟨hsmall, hnew⟩
    have hnew2 : f^[k - 1] x ∉ ({f^[n] x | n < k - 1} : Set α) := by
      intro hmem2
      obtain ⟨i, hi, hcon⟩ := hmem2
      exact hnew i hi hcon
    rw [hsplit, Set.ncard_insert_of_notMem hnew2 hfin2]
    omega

/-- HOL `LE_CARDV_IMP_CARD_DETERED` (local_lemmas.hl:3129). -/
theorem LE_CARDV_IMP_CARD_DETERED {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V) :
    ∀ l : ℕ, l ≤ V.ncard → ({f^[n] v | n < l} : Set α).ncard = l := by
  obtain ⟨p, hp0, hpx, hdis, -, hcard⟩ := la5_orbit_cycle horb hv
  intro l hl
  rw [hcard] at hl
  have himage : ({f^[n] v | n < l} : Set α) = (fun n : ℕ => f^[n] v) '' Set.Iio l := rfl
  have hInj : Set.InjOn (fun n : ℕ => f^[n] v) (Set.Iio l) := by
    intro i hi j hj hcon
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hcon (hdis i j h (by have := Set.mem_Iio.mp hj; omega))
    · exact h
    · exact absurd hcon.symm (hdis j i h (by have := Set.mem_Iio.mp hi; omega))
  rw [himage, Set.InjOn.ncard_image hInj]
  exact Set.ncard_Iio_nat l


/-- HOL `LEMMA_SUBSET_ORBIT_MAP` (local_lemmas.hl:3149). -/
theorem LEMMA_SUBSET_ORBIT_MAP {α : Type*} (p : α → α) (x : α) (n : ℕ) :
    {p^[i] x | i ≤ n} ⊆ orbitF_p2 p x := by
  intro y hy
  obtain ⟨i, hi⟩ := hy
  exact ⟨i, hi.2⟩

/-- HOL `LEMMA_SUBSET_ORBIT_MAP_LT` (local_lemmas.hl:3153). -/
theorem LEMMA_SUBSET_ORBIT_MAP_LT {α : Type*} (p : α → α) (x : α) (n : ℕ) :
    {p^[i] x | i < n} ⊆ orbitF_p2 p x := by
  intro y hy
  obtain ⟨i, hi⟩ := hy
  exact ⟨i, hi.2⟩

/-- HOL `LOOP_SET_DETER_FIRTS_ELMS` (local_lemmas.hl:3161). -/
theorem LOOP_SET_DETER_FIRTS_ELMS {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) (v : α) (hv : v ∈ V) :
    {f^[n] v | n < V.ncard} = V := by
  obtain ⟨p, hp0, hpx, hdis, hset, hcard⟩ := la5_orbit_cycle horb hv
  rw [hcard]
  exact hset



/-- HOL `lemma_in_orbit_iter` (local_lemmas.hl:3186). -/
theorem lemma_in_orbit_iter {α : Type*} (p : α → α) (x : α) (i : ℕ) :
    p^[i] x ∈ orbitF_p2 p x :=
  ⟨i, rfl⟩

/-- HOL `SIN_SUB_PERIODIC` (local_lemmas.hl:3191). -/
theorem SIN_SUB_PERIODIC (x : ℝ) : Real.sin x = -Real.sin (x - Real.pi) := by
  rw [Real.sin_sub]
  simp [Real.cos_pi, Real.sin_pi]

/-- HOL `WHEN_A_B_POS_ARCV_STABLE` (Trigonometry2, trig2.hl:2665):
`!a b (x:real^N) y. &0 < a /\ &0 < b ==> arcV (vec 0) x y = arcV (vec 0) (a % x) (b % y)`.
Proof = the `la5_arcV_scale2` route (positive rescaling of either argument
cancels in `arcV 0 _ _` because `norm_smul` with a positive scalar is the
scalar itself). -/
theorem WHEN_A_B_POS_ARCV_STABLE {a b : ℝ} {x y : V3} (ha : 0 < a) (hb : 0 < b) :
    arcV 0 x y = arcV 0 (a • x) (b • y) := by
  have dot_smul_l : ∀ (t : ℝ) (p q : V3), (t • p).ofLp ⬝ᵥ q.ofLp = t * (p.ofLp ⬝ᵥ q.ofLp) :=
    fun t p q => smul_dotProduct t (p : Fin 3 → ℝ) (q : Fin 3 → ℝ)
  have dot_smul_r : ∀ (p : V3) (t : ℝ) (q : V3),
      p.ofLp ⬝ᵥ (t • q).ofLp = t * (p.ofLp ⬝ᵥ q.ofLp) := by
    intro p t q
    rw [show (t • q).ofLp = t • (q : Fin 3 → ℝ) from rfl, dotProduct_smul, smul_eq_mul]
  rw [arcV, arcV]
  have coez : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl
  simp only [coez, sub_zero, dist_eq_norm, dot_smul_l, dot_smul_r, norm_smul,
    Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
  field_simp

/-! ## Lane support (la5-bank-w1): circular-fan assembly for KCHMAMG
(local_lemmas.hl:3197). -/

/-- `dihV` at the origin with a base vector orthogonal to the two points is
the plane angle (HOL Trigonometry2.DIHV_FORMULAR at `vec 0`). -/
private theorem la5_dihv_eq_arcv {Ex x y : V3}
    (hxe : x ⬝ᵥ Ex = 0) (hye : y ⬝ᵥ Ex = 0)
    (hE : 0 < ((Ex : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ)) :
    dihV 0 Ex x y = arcV 0 x y := by
  unfold dihV
  simp only []
  simp only [sub_zero, hxe, hye, zero_smul, sub_zero]
  exact (WHEN_A_B_POS_ARCV_STABLE
    (a := ((Ex : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ))
    (b := ((Ex : V3) : Fin 3 → ℝ) ⬝ᵥ ((Ex : V3) : Fin 3 → ℝ)) hE hE).symm

/-- Interior-angle half of the circular-fan assembly. -/
private theorem la5_interior_angle_pi {u v w z : V3}
    (h : convexLocalFan_p2 V E FF) (hFF : (v, w) ∈ FF)
    (hdis : Disjoint ({0} : Set V3) ({v, w} : Set V3))
    (h0u : (0:V3) ≠ u)
    (hne : ¬(affGt ({0} : Set V3) ({v, w} : Set V3) ∩
      affLt ({0} : Set V3) ({u} : Set V3) = ∅))
    (hcol : ¬ Collinear ℝ ({0, v, w} : Set V3))
    (hsubV : ({u, v, w} : Set V3) ⊆ V)
    (hzV : z ∈ V) (hz0 : z ≠ 0)
    (hzP : z ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3))
    (hzline : z ∈ (affineSpan ℝ ({0, v, w} : Set V3) : Set V3)) :
    interiorAngle1_p2 0 FF z = Real.pi := by
  have hkeep := h
  obtain ⟨hlo, hcvx⟩ := h
  obtain ⟨x', hx'⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hset3 : ({0, v, w} : Set V3) = ({v, w, 0} : Set V3) := by
    ext z2; simp; tauto
  have h0mem : (0:V3) ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have hvP : v ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have hwP : w ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have huP : u ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    have hu3 := IN_AFF_HULL_3 (x := (0:V3)) hx'
    rw [hset3] at hu3
    exact hu3
  have hP : plane_p2 (affineSpan ℝ ({v, w, 0} : Set V3)) := by
    refine ⟨0, v, w, hcol, ?_⟩
    rw [hset3]
  have hsubP : ({u, v, w} : Set V3) ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h1 | h1
    · rw [h1]; exact huP
    · rcases h1 with h2 | h2
      · rw [h2]; exact hvP
      · rw [h2]; exact hwP
  obtain ⟨a, b, t, hsubab, htmem, haint⟩ :=
    EXISTS_INTERSECTION_PROPERPLY (x := (0:V3)) (z := z) hz0 hdis h0u hne hzline hcol
  have haV : a ∈ V := hsubV (hsubab (Set.mem_insert a ({b} : Set V3)))
  have hbV : b ∈ V := hsubV (hsubab (Set.mem_insert_of_mem a (Set.mem_singleton b)))
  have hnotb : ¬(b ∈ (affineSpan ℝ ({0, z} : Set V3) : Set V3)) := by
    intro hbm
    exact haint ((AFF2_ITR_CONV0_IMP_SAME_ENDS (x := (0:V3)) (y := z) htmem).2 hbm)
  have hdisOZ : (({a, b} : Set V3) ∩
      (affineSpan ℝ ({0, z} : Set V3) : Set V3)) = ∅ := by
    ext t2
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false]
    refine ⟨fun hpair => ?_, fun hcon => hcon.elim⟩
    obtain ⟨hza | hzb, hline⟩ := hpair
    · rw [hza] at hline; exact haint hline
    · rw [hzb] at hline; exact hnotb hline
  have ht1 : t ∈ (affineSpan ℝ ({z, 0} : Set V3) : Set V3) := by
    rw [Set.pair_comm]
    exact htmem.1
  have ht2 : t ∈ conv0_p2 ({b, a} : Set V3) := by
    have h2 : conv0_p2 ({b, a} : Set V3) = conv0_p2 ({a, b} : Set V3) := by
      rw [Set.pair_comm b a]
    rw [h2]
    exact htmem.2
  have hneOZ : ¬ (((affineSpan ℝ ({z, 0} : Set V3) : Set V3) ∩
      conv0_p2 ({b, a} : Set V3)) = ∅) :=
    Set.nonempty_iff_ne_empty.mp ⟨t, ht1, ht2⟩
  have hsubax : ({a, z, b} : Set V3) ⊆ V := by
    intro t2 ht2'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2'
    rcases ht2' with h1 | h1
    · rw [h1]; exact haV
    · rcases h1 with h2 | h2
      · rw [h2]; exact hzV
      · rw [h2]; exact hbV
  have hsub2 : ({0, a, z, b} : Set V3)
      ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    intro t2 ht2'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2'
    rcases ht2' with h1 | h1
    · rw [h1]; exact h0mem
    · rcases h1 with h2 | h2
      · rw [h2]; exact hsubP (hsubab (Set.mem_insert a ({b} : Set V3)))
      · rcases h2 with h3 | h3
        · rw [h3]; exact hzP
        · rw [h3]
          exact hsubP (hsubab (Set.mem_insert_of_mem a (Set.mem_singleton b)))
  exact (OZQVSFF (u := a) (v := z) (w := b)
    (P := affineSpan ℝ ({v, w, 0} : Set V3)) hkeep hsubax hP hsub2 hdisOZ hneOZ).1



/-- HOL `KCHMAMG` (local_lemmas.hl:3197): the circular-fan characterization. -/
theorem KCHMAMG (h : convexLocalFan_p2 V E FF) (hc : circular_p2 V E) :
    (∀ v ∈ V, interiorAngle1_p2 0 FF v = Real.pi) ∧
      (∃ A : Set V3, plane_p2 A ∧ (0:V3) ∈ A ∧ V ⊆ A ∧
        (∃ e : V3, (∀ x ∈ A, e ⬝ᵥ x = 0) ∧
          cyclicSet_p3 V 0 e ∧
          (∀ v ∈ V, azimCycle_p2 V 0 e v = rhoNode1_p2 FF v ∧
            azim 0 e v (rhoNode1_p2 FF v) = dihV 0 e v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) = arcV 0 v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) < Real.pi))) := by
  obtain ⟨v₀, w₀, u₀, hE₀, hu₀V, hne₀⟩ := hc
  have hkeep := h
  obtain ⟨hlo, hcvx⟩ := h
  have main : ∀ p q : V3, convexLocalFan_p2 V E FF → (p, q) ∈ FF →
      ¬(affGt ({0} : Set V3) ({p, q} : Set V3) ∩
        affLt ({0} : Set V3) ({u₀} : Set V3) = ∅) →
      (∀ z ∈ V, interiorAngle1_p2 0 FF z = Real.pi) ∧
      (∃ A : Set V3, plane_p2 A ∧ (0:V3) ∈ A ∧ V ⊆ A ∧
        (∃ e : V3, (∀ x ∈ A, e ⬝ᵥ x = 0) ∧
          cyclicSet_p3 V 0 e ∧
          (∀ z ∈ V, azimCycle_p2 V 0 e z = rhoNode1_p2 FF z ∧
            azim 0 e z (rhoNode1_p2 FF z) = dihV 0 e z (rhoNode1_p2 FF z) ∧
            azim 0 e z (rhoNode1_p2 FF z) = arcV 0 z (rhoNode1_p2 FF z) ∧
            azim 0 e z (rhoNode1_p2 FF z) < Real.pi))) := by
    intro p q hcl hFF hne'
    obtain ⟨hVsubA, hnc⟩ := LOFA_V_SUBSET_AFF_HULL hFF hcl hu₀V hne'
    have hclkeep := hcl
    obtain ⟨hlo, hcvx⟩ := hclkeep
    have hbij : Set.BijOn Prod.fst FF V := WRGCVDR_BIJ hlo
    have hp : p ∈ V := hbij.1 hFF
    have hrq : rhoNode1_p2 FF p = q := by
      have huniq : ∀ y : V3, (p, y) ∈ FF → y = q := fun y hy =>
        (congrArg Prod.snd ((WRGCVDR_BIJ hlo).2.1 hFF hy rfl)).symm
      exact epsilonFixed hFF huniq
    have hq : q ∈ V := by
      rw [← hrq]
      exact LOCAL_FAN_ORBIT_MAP_VITER hlo hp 1
    have hlokeep := hlo
    obtain ⟨-, -, -, -, -, hfan, -, -⟩ := hlokeep
    have h0V : (0:V3) ∉ V := hfan.2.2.2.1
    have horb : orbitF_p2 (rhoNode1_p2 FF) p = V := LOCAL_FAN_ORBIT_MAP_V hlo hp
    have hset3 : ({0, p, q} : Set V3) = ({p, q, 0} : Set V3) := by
      ext z2; simp; tauto
    have h0mem : (0:V3) ∈ (affineSpan ℝ ({p, q, 0} : Set V3) : Set V3) :=
      subset_affineSpan ℝ _ (by simp)
    have hdis0 : Disjoint ({0} : Set V3) ({p, q} : Set V3) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_singleton_iff] at ht1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2
      rcases ht2 with h2 | h2
      · rw [h2] at ht1
        exact h0V (ht1 ▸ hp)
      · rw [h2] at ht1
        exact h0V (ht1 ▸ hq)
    have h0u0 : (0:V3) ≠ u₀ := by
      intro hcon
      rw [hcon] at h0V
      exact h0V hu₀V
    have hsubV0 : ({u₀, p, q} : Set V3) ⊆ V := by
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with h1 | h1
      · rw [h1]; exact hu₀V
      · rcases h1 with h2 | h2
        · rw [h2]; exact hp
        · rw [h2]; exact hq
    have hang : ∀ z ∈ V, interiorAngle1_p2 0 FF z = Real.pi := by
      intro z hzV
      exact la5_interior_angle_pi hcl hFF hdis0 h0u0 hne' hnc hsubV0 hzV
        (fun hcon => h0V (by rw [← hcon]; exact hzV)) (hVsubA hzV)
        (by rw [hset3]; exact hVsubA hzV)
    obtain ⟨e, he0⟩ : ∃ e : V3, (WithLp.toLp 2 (crossProduct ((p : V3) : Fin 3 → ℝ)
        (((rhoNode1_p2 FF) p : V3) : Fin 3 → ℝ)) : V3) = e := ⟨_, rfl⟩
    have hecoe : ((e : V3) : Fin 3 → ℝ)
        = crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ) := by
      rw [← he0, hrq]
    have hne0 : e ≠ 0 := by
      intro hcon
      have h2 : (WithLp.toLp 2 (crossProduct ((p : V3) : Fin 3 → ℝ)
          ((q : V3) : Fin 3 → ℝ)) : V3) = 0 := by rw [← he0, hrq] at hcon; exact hcon
      exact hnc (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero] using h2))
    have h2e : 0 < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
      have h1 : (0:ℝ) < inner ℝ (e : V3) (e : V3) := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_iff.mpr (fun hcon => hne0 (norm_eq_zero.mp hcon))
      rw [inner_eq_dot] at h1
      exact h1
    have hdotA : ∀ x ∈ (affineSpan ℝ ({p, q, 0} : Set V3) : Set V3), e ⬝ᵥ x = 0 := by
      intro x hx
      obtain ⟨β, γ, hxβγ⟩ := la5_span3_extract (x := (0:V3)) (v := p) (w := q)
        (z := x) (by rw [hset3]; exact hx)
      have hx' : x = β • p + γ • q := by
        have h2 := hxβγ
        simp only [sub_zero] at h2
        rw [← h2]
      show ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0
      rw [hecoe, hx']
      show (crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (β • ((p : V3) : Fin 3 → ℝ) + γ • ((q : V3) : Fin 3 → ℝ)) = 0
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
      have hpp : (crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((p : V3) : Fin 3 → ℝ) = 0 :=
        (dotProduct_comm _ _).trans (dot_self_cross p q)
      have hqq : (crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((q : V3) : Fin 3 → ℝ) = 0 :=
        (dotProduct_comm _ _).trans (dot_cross_self p q)
      rw [hpp, hqq]
      ring
    have hVset : {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} = V :=
      LOOP_SET_DETER_FIRTS_ELMS (f := rhoNode1_p2 FF) (V := V)
        (fun y hy => LOCAL_FAN_ORBIT_MAP_V hlo hy) p hp
    have hiterC : (rhoNode1_p2 FF)^[V.ncard] p ∈ V :=
      LOCAL_FAN_ORBIT_MAP_VITER hlo hp _
    have hUinsert : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard}
        = insert ((rhoNode1_p2 FF)^[V.ncard] p)
          {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨n, hn, rfl⟩
        rcases Nat.lt_or_ge n V.ncard with h | h
        · exact Or.inr ⟨n, h, rfl⟩
        · have hnn : n = V.ncard := by omega
          rw [hnn]
          exact Or.inl rfl
      · rintro (hz | ⟨n, hn, hzn⟩)
        · exact ⟨V.ncard, by omega, hz.symm⟩
        · exact ⟨n, by omega, hzn⟩
    have hU : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} = V := by
      rw [hUinsert, hVset, Set.insert_eq_of_mem hiterC]
    have hP0 : plane_p2 (affineSpan ℝ ({p, q, 0} : Set V3)) := by
      refine ⟨0, p, q, hnc, ?_⟩
      rw [← hset3]
    obtain ⟨hcyc, hpos, hcycaz, -⟩ := KOMWBWC (v := p) (l := V.ncard) (U := V)
      (P := affineSpan ℝ ({p, q, 0} : Set V3)) (e := e) (ls := q) hlo hp hU hP0
      h0mem hVsubA he0
    refine ⟨hang, ⟨affineSpan ℝ ({p, q, 0} : Set V3), ⟨0, p, q, hnc, by rw [← hset3]⟩,
      h0mem, hVsubA, e, hdotA, hcyc, ?_⟩⟩
    intro z hzV
    have hncE : ∀ y ∈ V, ¬ Collinear3 0 e y := by
      intro y hy hc2
      exact CYCLIC_SET_IMP_NOT_COLLINEAR hcyc y hy
        ((la5_collinear3_rotate (a := y) (b := (0:V3)) (c := e)).mpr hc2)
    have hzV' : z ∈ {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := hVset.symm ▸ hzV
    obtain ⟨n, hn, hzn⟩ := hzV'
    have hrz : rhoNode1_p2 FF z = (rhoNode1_p2 FF)^[n + 1] p := by
      rw [Function.iterate_succ_apply', ← hzn]
    have hmix : 0 < (WithLp.toLp 2 (crossProduct ((e : V3) : Fin 3 → ℝ)
        ((z : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (rhoNode1_p2 FF z : V3) := by
      show (((WithLp.toLp 2 (crossProduct ((e : V3) : Fin 3 → ℝ)
          ((z : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) > 0
      rw [la5_dot_cross_cyclic, dotProduct_comm, hrz, ← hzn]
      exact hpos n hn
    have hpair := MIXED_PROD_POS_IMP_RANGE_AZIM (u := e) (v := z)
      (w := rhoNode1_p2 FF z) (hncE z hzV)
      (hncE _ (LOFA_IN_V_SO_DO_RHO_NODE_V hlo hzV)) hmix
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hcycaz z n hzn.symm hn
    · exact azim_dihv_same (hncE z hzV)
        (hncE _ (LOFA_IN_V_SO_DO_RHO_NODE_V hlo hzV)) hpair.2
    · have hzP : z ∈ (affineSpan ℝ ({p, q, 0} : Set V3) : Set V3) := hVsubA hzV
      have hsP : rhoNode1_p2 FF z ∈ (affineSpan ℝ ({p, q, 0} : Set V3) : Set V3) :=
        hVsubA (LOFA_IN_V_SO_DO_RHO_NODE_V hlo hzV)
      have hve' : z ⬝ᵥ e = 0 := by
        rw [dotProduct_comm]
        exact hdotA z hzP
      have hrve' : rhoNode1_p2 FF z ⬝ᵥ e = 0 := by
        rw [dotProduct_comm]
        exact hdotA _ hsP
      rw [azim_dihv_same (hncE z hzV)
          (hncE _ (LOFA_IN_V_SO_DO_RHO_NODE_V hlo hzV)) hpair.2]
      exact la5_dihv_eq_arcv hve' hrve' h2e
    · exact hpair.2
  rcases LOFA_IN_E_IMP_IN_FF hlo hE₀ with hF | hF
  · exact main v₀ w₀ hkeep hF hne₀
  · refine main w₀ v₀ hkeep hF ?_
    rw [Set.pair_comm w₀ v₀]
    exact hne₀
  -- DISCHARGED (la5-bank-w1 2026-10-27): assembly per the NEEDS map —
  -- (1) angles: la5_interior_angle_pi (EIP + OZQVSFF per V-point); (2) plane:
  -- LOFA_V_SUBSET_AFF_HULL + LOCAL_FAN_IN_FF_NOT_COLLINEAR; (3) e := p × q
  -- (dotA by la5_span3_extract + dot_self_cross/dot_cross_self); (4) azim cycle:
  -- KOMWBWC (U := V via LOOP_SET_DETER_FIRTS_ELMS + the ≤-insert lemma),
  -- azim < π via MIXED_PROD_POS_IMP_RANGE_AZIM + hpos cycling (la5_dot_cross_cyclic),
  -- azim = dihV via azim_dihv_same, dihV = arcV via la5_dihv_eq_arcv
  -- (WHEN_A_B_POS_ARCV_STABLE).

-- HOL `AZIM_EQ_0_GE_ALT2` (local_lemmas.hl:3477) 与 `WEDGE_GE_EQ_AFF_GE`
-- (local_lemmas.hl:3498) 已上移至 RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT 之前
-- （前向引用上移，内容原样；SUCCESEOR 波 2026-10-08 消费）。

/-- HOL `AZIM_PI_WEDGE_GE_SIN` (local_lemmas.hl:3672). -/
theorem AZIM_PI_WEDGE_GE_SIN {u v w ww : V3} (h : azim u v w ww = Real.pi) :
    wedgeGe_p2 u v w ww = {x : V3 | 0 ≤ Real.sin (azim u v w x)} := by
  have hrange : ∀ z : V3, azim u v w z < 2 * Real.pi := fun z => azim_lt_two_pi u v w z
  ext z
  simp only [wedgeGe_p2, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h] at h2
    exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
  · intro hsin
    refine ⟨azim_nonneg u v w z, ?_⟩
    rw [h]
    by_contra hcon
    exact absurd hsin (not_le.mpr
      (PI_TO_TWO_PI_NEG_SIN (azim u v w z) (not_le.mp hcon) (hrange z)))

/-- Lane support (LA5 mechanical wave 2026-10-12): the mixed-product
sin↔dot bridge (copy of Planarity's private `collinear3_zero_sub`). -/
private theorem la5_collinear3_zero_sub {x a b : V3} :
    Collinear3 x a b ↔ Collinear3 0 (a - x) (b - x) := by
  by_cases ha : a = x
  · subst ha
    rw [sub_self]
    constructor <;> · intro hcon; exact collinear3_of_eq rfl
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (sub_ne_zero.mpr ha)]
    simp only [sub_zero]

/-- HOL `AZIM_PI_WEDGE_GE_CROSS_DOT` (local_lemmas.hl:3702) — filled (LA5
mechanical wave 2026-10-12): half-space form via `AZIM_PI_WEDGE_GE_SIN`
plus the pointwise sign bridge `sin (azim u v w x) = t • mixed` (`t > 0`,
`JBDNJJB` at the origin after `azim_sub_self`); axis-collinear `x` give
zero on both sides (`azim` degenerate branch + `dot_self_cross`). -/
theorem AZIM_PI_WEDGE_GE_CROSS_DOT {u v w ww : V3} (h : azim u v w ww = Real.pi) :
    wedgeGe_p2 u v w ww = {x : V3 |
      0 ≤ ((WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ)
        ((w - u : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (x - u))} := by
  have hnc : ¬ Collinear3 u v w := by
    intro hcon
    rw [azim, if_pos (Or.inl hcon)] at h
    exact Real.pi_ne_zero h.symm
  have huv : u ≠ v := fun hcon => hnc (by rw [hcon]; exact collinear3_of_eq rfl)
  set N : V3 := WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ)
    ((w - u : V3) : Fin 3 → ℝ)) with hNdef
  have hNcoe : ((N : V3) : Fin 3 → ℝ) = crossProduct ((v - u : V3) : Fin 3 → ℝ)
      ((w - u : V3) : Fin 3 → ℝ) := by rw [hNdef]
  have hzero : ∀ y : V3, Collinear3 u v y → (N : V3) ⬝ᵥ (y - u) = 0 := by
    intro y hcol
    obtain ⟨s, hs⟩ := (collinear3_iff_smul (Ne.symm huv)).mp hcol
    have key : ((y - u : V3) : Fin 3 → ℝ) = s • ((v - u : V3) : Fin 3 → ℝ) :=
      congrArg (fun z : V3 => ((z : V3) : Fin 3 → ℝ)) hs
    have hp : (crossProduct ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((v - u : V3) : Fin 3 → ℝ) = 0 :=
      (dotProduct_comm ((crossProduct ((v - u : V3) : Fin 3 → ℝ)
        ((w - u : V3) : Fin 3 → ℝ))) ((v - u : V3) : Fin 3 → ℝ)).trans
        (dot_self_cross ((v - u : V3) : Fin 3 → ℝ) ((w - u : V3) : Fin 3 → ℝ))
    calc (N : V3) ⬝ᵥ (y - u)
        = dotProduct ((N : V3) : Fin 3 → ℝ) ((y - u : V3) : Fin 3 → ℝ) := rfl
      _ = s * dotProduct ((N : V3) : Fin 3 → ℝ) ((v - u : V3) : Fin 3 → ℝ) := by
          rw [key, dotProduct_smul, smul_eq_mul]
      _ = s * dotProduct (crossProduct ((v - u : V3) : Fin 3 → ℝ)
            ((w - u : V3) : Fin 3 → ℝ)) ((v - u : V3) : Fin 3 → ℝ) := by rw [hNcoe]
      _ = 0 := by rw [hp, mul_zero]
  rw [AZIM_PI_WEDGE_GE_SIN h]
  ext x
  simp only [Set.mem_setOf_eq]
  by_cases hcol : Collinear3 u v x
  · have haz : azim u v w x = 0 := by
      rw [azim]
      exact if_pos (Or.inr hcol)
    rw [haz, Real.sin_zero, hzero x hcol]
  · have hncw : ¬ Collinear3 0 (v - u) (w - u) := fun hc => hnc (la5_collinear3_zero_sub.mpr hc)
    have hncx : ¬ Collinear3 0 (v - u) (x - u) := fun hc => hcol (la5_collinear3_zero_sub.mpr hc)
    obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := (v - u : V3)) (v := (w - u : V3))
      (w := (x - u : V3)) hncw hncx
    rw [azim_sub_self, hsin]
    show (0:ℝ) ≤ t * ((N : V3) ⬝ᵥ (x - u)) ↔ 0 ≤ (N : V3) ⬝ᵥ (x - u)
    constructor
    · intro hs
      by_contra hcon
      push_neg at hcon
      exact absurd hs (not_le.mpr (mul_neg_of_pos_of_neg ht hcon))
    · intro hm
      exact mul_nonneg ht.le hm

/-- Lane support (LA5 mechanical wave 2026-10-12): a mixed-product
half-space in `V3` is convex (`convex_halfSpace_ge` on the linear
functional `x ↦ n ⬝ᵥ x`, transported through `dotProduct_sub`). -/
private theorem la5_convex_halfspace_dot (n u : V3) :
    Convex ℝ {x : V3 | 0 ≤ (n ⬝ᵥ (x - u))} := by
  have hlin : IsLinearMap ℝ (fun x : V3 => (n : Fin 3 → ℝ) ⬝ᵥ (x : Fin 3 → ℝ)) :=
    ⟨fun x y => dotProduct_add (n : Fin 3 → ℝ) (x : Fin 3 → ℝ) (y : Fin 3 → ℝ),
      fun c x => dotProduct_smul c (n : Fin 3 → ℝ) (x : Fin 3 → ℝ)⟩
  have h := convex_halfSpace_ge hlin ((n : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ))
  rwa [show {w : V3 | (n : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ)
        ≤ (n : Fin 3 → ℝ) ⬝ᵥ (w : Fin 3 → ℝ)}
      = {x : V3 | 0 ≤ (n ⬝ᵥ (x - u))} from by
    ext x
    simp only [Set.mem_setOf_eq]
    have hd : (n : Fin 3 → ℝ) ⬝ᵥ (((x : V3) : Fin 3 → ℝ) - ((u : V3) : Fin 3 → ℝ))
        = (n : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ)
          - (n : Fin 3 → ℝ) ⬝ᵥ ((u : V3) : Fin 3 → ℝ) :=
      dotProduct_sub _ _ _
    constructor
    · intro hm
      rw [hd]
      linarith
    · intro hm
      rw [hd] at hm
      linarith] at h

/-- HOL `AZIM_PI_CONVEX_WEDGE` (local_lemmas.hl:3717) — filled (LA5
mechanical wave 2026-10-12): the π-wedge is the mixed-product half-space
(`AZIM_PI_WEDGE_GE_CROSS_DOT`), and half-spaces are convex
(`la5_convex_halfspace_dot`). -/
theorem AZIM_PI_CONVEX_WEDGE {u v w ww : V3} (h : azim u v w ww = Real.pi) :
    Convex ℝ (wedgeGe_p2 u v w ww) := by
  rw [AZIM_PI_WEDGE_GE_CROSS_DOT h]
  exact la5_convex_halfspace_dot (WithLp.toLp 2 (crossProduct ((v - u : V3) : Fin 3 → ℝ)
    ((w - u : V3) : Fin 3 → ℝ))) u

/-- Lane support (LA5): `affGe` is convex — blends of admissible weight
functions are admissible (copy of PackingAuto12's private
`p12_convex_affGe`, not importable from here). -/
private theorem la5_convex_affGe {s t : Set V3} (hfin : (s ∪ t).Finite) :
    Convex ℝ (affGe s t) := by
  intro x hx y hy a b ha hb hab
  simp only [affGe, Affsign, Set.mem_setOf_eq] at hx hy
  obtain ⟨f1, _, hx1, hx2, hx3⟩ := hx
  obtain ⟨f2, _, hy1, hy2, hy3⟩ := hy
  refine ⟨fun p => a * f1 p + b * f2 p, hfin, ?_, ?_, ?_⟩
  · have key : ∀ (g : V3 → ℝ) (c : ℝ), ∑ q ∈ hfin.toFinset, (c * g q) • q
        = c • ∑ q ∈ hfin.toFinset, g q • q := by
      intro g c
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [smul_smul]
    have hsum1 : ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q) • q
        = ∑ q ∈ hfin.toFinset, ((a * f1 q) • q + (b * f2 q) • q) := by
      exact Finset.sum_congr rfl fun q _ => by rw [add_smul]
    rw [hsum1, Finset.sum_add_distrib, key, key, hx1, hy1]
  · intro p hp
    have h1 : 0 ≤ f1 p := hx2 p hp
    have h2 : 0 ≤ f2 p := hy2 p hp
    show 0 ≤ a * f1 p + b * f2 p
    exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  · show (∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)) = 1
    have h3' : ∑ q ∈ hfin.toFinset, (a * f1 q + b * f2 q)
        = a * ∑ q ∈ hfin.toFinset, f1 q + b * ∑ q ∈ hfin.toFinset, f2 q := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h3', hx3, hy3]
    simp
    linarith

/-- HOL `CONVEX_WEDGE_LE_PI` (local_lemmas.hl:3735) — filled (LA5 wave
2026-10-12): the `azim < π` branch is `WEDGE_GE_EQ_AFF_GE` (real) plus
convexity of `affGe` (`la5_convex_affGe`); the `azim = π` branch is
`AZIM_PI_CONVEX_WEDGE` (real). -/
theorem CONVEX_WEDGE_LE_PI {v0 v1 w1 w2 : V3} (h : azim v0 v1 w1 w2 ≤ Real.pi)
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3)) :
    Convex ℝ (wedgeGe_p2 v0 v1 w1 w2) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [WEDGE_GE_EQ_AFF_GE hlt hw1 hw2]
    exact la5_convex_affGe (by simp)
  · exact AZIM_PI_CONVEX_WEDGE heq

/-- HOL `wedge_in_fan_ge2` (local_lemmas.hl:3749). -/
theorem wedge_in_fan_ge2 (x : V3 × V3) (E : Set (Set V3)) :
    wedgeInFanGe_p2 x E =
      if 1 < (EE_p2 x.1 E).ncard then
        wedgeGe_p2 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2)
      else {y : V3 | True} := by
  by_cases h : 1 < (EE_p2 x.1 E).ncard
  · simp [wedgeInFanGe_p2, h]
  · simp [wedgeInFanGe_p2, h]

/-- HOL `azim_in_fan2` (local_lemmas.hl:3760). -/
theorem azim_in_fan2 (x : V3 × V3) (E : Set (Set V3)) :
    azimInFan_p2 x E =
      if 1 < (EE_p2 x.1 E).ncard then
        azim 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2)
      else 2 * Real.pi := by
  by_cases h : 1 < (EE_p2 x.1 E).ncard
  · simp [azimInFan_p2, h]
  · simp [azimInFan_p2, h]

/-- HOL `LOFA_IMP_NOT_INCLUDE_VEC0` (local_lemmas.hl:3769). -/
theorem LOFA_IMP_NOT_INCLUDE_VEC0 (h : localFan_p2 V E FF) : ¬((0:V3) ∈ V) :=
  fun h0 => (la5_FAN_of_localFan h).2.2.2.1 h0

/-- HOL `AZIM_SPEC_DEGENERATE` (local_lemmas.hl:3778). -/
theorem AZIM_SPEC_DEGENERATE (v0 v1 w1 : V3) :
    azim v0 v1 w1 v0 = 0 ∧ azim v0 v1 w1 v1 = 0 := by
  have h1 : Collinear3 v0 v1 w1 ∨ Collinear3 v0 v1 v0 :=
    Or.inr (collinear3_pair_left (rfl : v0 = v0))
  have h2 : Collinear3 v0 v1 w1 ∨ Collinear3 v0 v1 v1 :=
    Or.inr (collinear3_pair_right (rfl : v1 = v1))
  exact ⟨by rw [azim, if_pos h1], by rw [azim, if_pos h2]⟩

/-- HOL `CONDS_IN_CONV2` (local_lemmas.hl:3789). -/
theorem CONDS_IN_CONV2 {v w : V3} {t2 t3 : ℝ} (ht2 : 0 ≤ t2) (ht3 : 0 ≤ t3)
    (hne : ¬(t2 = 0 ∧ t3 = 0)) :
    (t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w ∈ convexHull ℝ ({v, w} : Set V3) := by
  have hpos : 0 < t2 + t3 := by
    by_contra hcon
    push_neg at hcon
    exact hne ⟨by linarith, by linarith⟩
  have hsum1 : t2 / (t2 + t3) + t3 / (t2 + t3) = 1 := by field_simp
  rw [convexHull_pair]
  simp only [segment, Set.mem_setOf_eq]
  have hco : 0 ≤ t2 + t3 := le_of_lt hpos
  refine ⟨t2 / (t2 + t3), t3 / (t2 + t3),
    div_nonneg ht2 hco, div_nonneg ht3 hco, by rw [hsum1], rfl⟩

/-- LA5 support (HOL `Topology.th1` special case, topology.hl:1080): the azim
ray-scaling bridge `azim 0 a b (t • p) = azim 0 a b p` for `0 < t`. The
degenerate branches are definitional; the main branch transports an
`AzimSpec 0 a b p θ` to `AzimSpec 0 a b (t • p) θ` by rescaling the `w2`
radial coefficient (`r2 ↦ t * r2`, `h2 ↦ t * h2v`) — the frame representation
of `t • p` follows from `p`'s by `smul_add`/`smul_smul`. -/
private theorem la5_azim_ray_scale {a b p : V3} {t : ℝ} (ht : 0 < t) :
    azim (0:V3) a b (t • p) = azim (0:V3) a b p := by
  by_cases hcol1 : Collinear3 (0:V3) a b
  · unfold azim
    rw [if_pos (Or.inl hcol1), if_pos (Or.inl hcol1)]
  · have ha0 : a ≠ 0 := fun he => hcol1 (collinear3_of_eq he)
    by_cases hcolp : Collinear3 (0:V3) a p
    · have hcolt : Collinear3 (0:V3) a (t • p) := by
        obtain ⟨c, hc⟩ := (collinear3_iff_smul ha0).mp hcolp
        refine (collinear3_iff_smul ha0).mpr ⟨t * c, ?_⟩
        simp only [sub_zero] at hc ⊢
        rw [hc, smul_smul]
      unfold azim
      rw [if_pos (Or.inr hcolt), if_pos (Or.inr hcolp)]
    · have hcolt : ¬ Collinear3 (0:V3) a (t • p) := by
        intro hc
        obtain ⟨c, hc2⟩ := (collinear3_iff_smul ha0).mp hc
        refine hcolp ((collinear3_iff_smul ha0).mpr ⟨c / t, ?_⟩)
        simp only [sub_zero] at hc2 ⊢
        have htz : t ≠ 0 := ne_of_gt ht
        have hsc : t * (c / t) = c := by field_simp
        have h5 : t • p = t • ((c / t) • a) := by
          rw [smul_smul, hsc]
          exact hc2
        exact (smul_right_injective V3 htz) h5
      obtain ⟨θ, hspec⟩ := azimSpec_exists hcol1 hcolp
      obtain ⟨hθ0, hθ1, h1v, h2v, hframes⟩ := hspec
      have hpθ : azim (0:V3) a b p = θ :=
        azim_eq_of_spec hcol1 hcolp ⟨hθ0, hθ1, h1v, h2v, hframes⟩
      rw [hpθ]
      apply azim_eq_of_spec hcol1 hcolt
      refine ⟨hθ0, hθ1, h1v, t * h2v, ?_⟩
      intro e1 e2 e3 hon hax hwv
      obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hwv
      refine ⟨ψ, r1, t * r2, hrep1, ?_, hr1, mul_pos ht hr2⟩
      simp only [sub_zero]
      have hrep2' : p = (r2 * Real.cos (ψ + θ)) • e1
          + (r2 * Real.sin (ψ + θ)) • e2 + h2v • a := by
        simpa using hrep2
      rw [hrep2']
      simp only [smul_add, smul_smul]
      rw [show (t * r2) * Real.cos (ψ + θ) = t * (r2 * Real.cos (ψ + θ)) from by ring,
          show (t * r2) * Real.sin (ψ + θ) = t * (r2 * Real.sin (ψ + θ)) from by ring]

/-- LA5 support: a member of `affGe {0} {v, w}` is a non-negative combination
`t2 • v + t3 • w` (no `v ≠ w` needed: the origin sits in the base set, so its
coefficient is unconstrained; absorbed pointwise by the origin term). -/
private theorem la5_affGe0_decomp {v w z : V3}
    (hz : z ∈ affGe ({0} : Set V3) ({v, w} : Set V3)) :
    ∃ t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ z = t2 • v + t3 • w := by
  obtain ⟨f, hfin, hsum, hpos, hone⟩ := hz
  have hFsub : ∀ q ∈ hfin.toFinset, q = 0 ∨ q = v ∨ q = w := by
    intro q hq
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    tauto
  have main : ∀ (F : Finset V3), (∀ q ∈ F, q = 0 ∨ q = v ∨ q = w) →
      ∃ t2 t3 : ℝ, 0 ≤ t2 ∧ 0 ≤ t3 ∧ ∑ q ∈ F, f q • q = t2 • v + t3 • w := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨0, 0, by norm_num, by norm_num, by simp⟩
    | @insert a F haF ih =>
      intro hFa
      obtain ⟨t2, t3, ht2, ht3, hsumF⟩ :=
        ih (fun q hq => hFa q (Finset.mem_insert_of_mem hq))
      rcases hFa a (Finset.mem_insert_self a F) with h0 | hv | hw
      · refine ⟨t2, t3, ht2, ht3, ?_⟩
        rw [Finset.sum_insert haF, hsumF, h0]
        simp
      · have hfap : 0 ≤ f a := by rw [hv]; exact hpos v (by simp)
        refine ⟨t2 + f a, t3, by linarith, ht3, ?_⟩
        rw [Finset.sum_insert haF, hsumF, hv]
        module
      · have hfap : 0 ≤ f a := by rw [hw]; exact hpos w (by simp)
        refine ⟨t2, t3 + f a, ht2, by linarith, ?_⟩
        rw [Finset.sum_insert haF, hsumF, hw]
        module
  obtain ⟨t2, t3, ht2, ht3, hs⟩ := main hfin.toFinset hFsub
  refine ⟨t2, t3, ht2, ht3, ?_⟩
  exact hsum.trans hs

/-- HOL `PGSQVBL` (local_lemmas.hl:3815) — filled (LA5 wave 2026-10-12): the
azim ray-scaling bridge `la5_azim_ray_scale` (HOL `Topology.th1` special case)
plus the fan-kit route of HOL 3815: the wedge `wedgeGe_p2 0 x.1 x.2 vv` is
convex by `CONVEX_WEDGE_LE_PI` (azim ≤ π from the convex-local-fan hypothesis,
non-collinearity from the two darts `x` and the rho-inverse dart `(vv, x.1)`);
it contains `conv {v, w}` and the origin, and every point of
`affGe {0} {v, w}` is a positive rescaling of a point of `conv {v, w}`
(`CONDS_IN_CONV2`) — the scaling drops out by the bridge. -/
theorem PGSQVBL (h : convexLocalFan_p2 V E FF) {v w : V3} (hvw : {v, w} ⊆ V)
    (hx : x ∈ FF) :
    affGe ({0} : Set V3) ({v, w} : Set V3) ⊆ wedgeInFanGe_p2 x E := by
  obtain ⟨hl, hconv⟩ := h
  have hxx := LOCAL_FAN_IMP_IN_V hl hx hx
  have hcard : (EE_p2 x.1 E).ncard = 2 := LOFA_CARD_EE_V_1 hl hxx.1
  obtain ⟨hazim0, hsub0⟩ := hconv x hx
  have h1lt : 1 < (EE_p2 x.1 E).ncard := by rw [hcard]; norm_num
  rw [azim_in_fan2, if_pos h1lt] at hazim0
  rw [wedge_in_fan_ge2, if_pos h1lt] at hsub0
  have hrho : rhoNode1_p2 FF x.1 = x.2 := DETER_RHO_NODE hl hx
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V hl hxx.1
  have hdart : (vv, x.1) ∈ FF := by
    rw [← hrv]
    exact (LOCAL_FAN_RHO_NODE_PROS hl).1 vv hvv
  have hEE : (EE_p2 x.1 E) = ({x.2, vv} : Set V3) := by
    rw [LOFA_IMP_EE_TWO_ELMS hl hvv hrv, hrho]
  have hcyc : azimCycle_p2 (EE_p2 x.1 E) (0:V3) x.1 x.2 = vv := by
    rw [hEE]
    exact AZIM_CYCLE_TWO_POINT_SET x.2 vv (0:V3) x.1
  rw [hcyc] at hazim0 hsub0
  have hcol1 : ¬ Collinear ℝ ({0, x.1, x.2} : Set V3) :=
    LOCAL_FAN_IN_FF_NOT_COLLINEAR hl hx
  have hcol2 : ¬ Collinear ℝ ({0, x.1, vv} : Set V3) := by
    intro hc
    rw [show ({0, x.1, vv} : Set V3) = {0, vv, x.1} from by
      ext q; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto] at hc
    exact LOCAL_FAN_IN_FF_NOT_COLLINEAR hl hdart hc
  have hwedge : Convex ℝ (wedgeGe_p2 (0:V3) x.1 x.2 vv) :=
    CONVEX_WEDGE_LE_PI hazim0 hcol1 hcol2
  have hconvV : convexHull ℝ ({v, w} : Set V3) ⊆ wedgeGe_p2 (0:V3) x.1 x.2 vv :=
    convexHull_min (Set.Subset.trans hvw hsub0) hwedge
  intro z hz
  rw [wedge_in_fan_ge2, if_pos h1lt, hcyc, wedgeGe_p2, Set.mem_setOf_eq]
  refine ⟨azim_nonneg _ _ _ _, ?_⟩
  obtain ⟨t2, t3, ht2, ht3, hzcoef⟩ := la5_affGe0_decomp hz
  by_cases hz0 : t2 + t3 = 0
  · have ht2z : t2 = 0 := by linarith
    have ht3z : t3 = 0 := by linarith
    have hzz : z = (0:V3) := by rw [hzcoef, ht2z, ht3z, zero_smul, zero_smul, zero_add]
    rw [hzz, (AZIM_SPEC_DEGENERATE (0:V3) x.1 x.2).1]
    exact azim_nonneg _ _ _ _
  · have hle : (0:ℝ) ≤ t2 + t3 := by linarith
    have htp : 0 < t2 + t3 := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact absurd heq.symm hz0
      · exact hlt
    have hsc : ∀ c : ℝ, (t2 + t3) * (c / (t2 + t3)) = c := by
      intro c
      field_simp
    have hkey : ∀ (c : ℝ) (q : V3), (t2 + t3) • ((c / (t2 + t3)) • q) = c • q := by
      intro c q
      rw [smul_smul, hsc c]
    have hscale : z = (t2 + t3) • ((t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w) := by
      rw [hzcoef, smul_add, hkey t2 v, hkey t3 w]
    have hpwedge : (t2 / (t2 + t3)) • v + (t3 / (t2 + t3)) • w
        ∈ wedgeGe_p2 (0:V3) x.1 x.2 vv :=
      hconvV (CONDS_IN_CONV2 ht2 ht3 (fun hc => hz0 (by rw [hc.1, hc.2, add_zero])))
    rw [hscale, la5_azim_ray_scale htp]
    exact hpwedge.2


/-- HOL `FST_EQ_IF_SAME_SND` (local_lemmas.hl:3939). -/
theorem FST_EQ_IF_SAME_SND (h : localFan_p2 V E FF) {w1 w2 v : V3}
    (h1 : (w1, v) ∈ FF) (h2 : (w2, v) ∈ FF) : w1 = w2 := by
  have hv1 : w1 ∈ V := (LOCAL_FAN_IMP_IN_V h h1 h1).1
  have hv2 : w2 ∈ V := (LOCAL_FAN_IMP_IN_V h h2 h2).1
  have hr1 : rhoNode1_p2 FF w1 = v := DETER_RHO_NODE h h1
  have hr2 : rhoNode1_p2 FF w2 = v := DETER_RHO_NODE h h2
  exact (LOFA_IMP_BIJ_VV h).2.1 hv1 hv2 (hr1.trans hr2.symm)

/-- HOL `PRE_IVS_RHO_NODE1_DETE` (local_lemmas.hl:3958). -/
theorem PRE_IVS_RHO_NODE1_DETE (h : localFan_p2 V E FF) {vv v : V3}
    (hv : (vv, v) ∈ FF) : ivsRhoNode1_p2 FF v = vv :=
  RHO_NODE_INVERSE_POINT hv fun ww hw => FST_EQ_IF_SAME_SND h hw hv

/-- HOL `IVS_RHO_NODE1_DETE` (local_lemmas.hl:3966). -/
theorem IVS_RHO_NODE1_DETE (h : localFan_p2 V E FF) {vv v : V3}
    (hv : (vv, v) ∈ FF) : ivsRhoNode1_p2 FF v = vv :=
  PRE_IVS_RHO_NODE1_DETE h hv

/-- HOL `AZIM_EQ_0_SYM2` (local_lemmas.hl:3973). -/
theorem AZIM_EQ_0_SYM2 (v0 v1 w1 w2 : V3) :
    azim v0 v1 w1 w2 = 0 ↔ azim v0 v1 w2 w1 = 0 := by
  have key0 : ∀ (a b : V3), Collinear3 v0 v1 a ∨ Collinear3 v0 v1 b →
      azim v0 v1 a b = 0 := by
    intro a b hc
    rw [azim, if_pos hc]
  by_cases h1 : Collinear3 v0 v1 w1
  · exact ⟨fun _ => key0 w2 w1 (Or.inr h1), fun _ => key0 w1 w2 (Or.inl h1)⟩
  · by_cases h2 : Collinear3 v0 v1 w2
    · exact ⟨fun _ => key0 w2 w1 (Or.inl h2), fun _ => key0 w1 w2 (Or.inr h2)⟩
    · exact azim_eq_zero_symm h1 h2

/-- HOL `LOCAL_FAN_IN_FF_IN_ORD_PAIRS2` (local_lemmas.hl:3979). -/
theorem LOCAL_FAN_IN_FF_IN_ORD_PAIRS2 (h : localFan_p2 V E FF) {x y : V3 × V3}
    (hx : x ∈ FF) (hy : y ∈ FF) :
    ({x.1, x.2} : Set V3) ∈ E ∧ ({y.1, y.2} : Set V3) ∈ E :=
  ⟨LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hx, LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hy⟩

/-- HOL `INTERIOR_ANGLE1_POS` (local_lemmas.hl:3989). -/
theorem INTERIOR_ANGLE1_POS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    0 < interiorAngle1_p2 0 FF v := by
  by_cases h0 : interiorAngle1_p2 0 FF v = 0
  · exfalso
    obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h hv
    have hdart : (vv, v) ∈ FF := by
      rw [← hrv]
      exact (LOCAL_FAN_RHO_NODE_PROS h).1 vv hvv
    have hivs : ivsRhoNode1_p2 FF v = vv := PRE_IVS_RHO_NODE1_DETE h hdart
    have hzero : azim 0 v (rhoNode1_p2 FF v) vv = 0 := by
      have h0' : azim 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v) = 0 := h0
      rwa [hivs] at h0'
    have hsym : azim 0 v vv (rhoNode1_p2 FF v) = 0 :=
      (AZIM_EQ_0_SYM2 0 v (rhoNode1_p2 FF v) vv).mp hzero
    have hfan : FAN (0:V3) V E := la5_FAN_of_localFan h
    have hE1 : ({v, rhoNode1_p2 FF v} : Set V3) ∈ E :=
      LOCAL_FAN_IN_FF_IN_ORD_PAIRS h ((LOCAL_FAN_RHO_NODE_PROS h).1 v hv)
    have hE2raw : ({vv, v} : Set V3) ∈ E := LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hdart
    have hE2 : ({v, vv} : Set V3) ∈ E := by
      have hEqSet : ({v, vv} : Set V3) = ({vv, v} : Set V3) := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hEqSet]
      exact hE2raw
    have hzero2 : azim 0 v vv vv = 0 := azim_self 0 v vv
    have hEq : rhoNode1_p2 FF v = vv :=
      unique_azim_point_fan (x := (0:V3)) (v := v) (u := vv)
        (w := rhoNode1_p2 FF v) (w1 := vv) hfan hE2 hE1 hE2
        (hsym.trans hzero2.symm)
    have hvi : rhoNode1_p2 FF (rhoNode1_p2 FF v) ≠ v := LOCAL_FAN_IMP_NOT_SEMI_IDE h hv
    exact hvi (by rw [hEq, hrv])
  · show 0 < azim 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)
    have hr := AZIM_RANGE 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)
    exact lt_of_le_of_ne hr.1 (fun hcon => h0 hcon.symm)

/-- Lane support (LA5 r3): two-point `affLt` witness construction (pair
distinct). -/
private theorem la5_affLt2_intro {p q y : V3} {s t : ℝ} (hpq : p ≠ q) (hst : s + t = 1)
    (ht : t < 0) (hy : y = s • p + t • q) : y ∈ affLt ({p} : Set V3) ({q} : Set V3) := by
  have hfin : ((({p} : Set V3) ∪ {q}) : Set V3).Finite := by simp
  have hEq : hfin.toFinset = ({p, q} : Finset V3) := by ext w; simp; tauto
  refine ⟨fun w => if w = q then t else s, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_insert (by simp [hpq] : ¬(p ∈ ({q} : Finset V3))),
      Finset.sum_singleton]
    simp only [hpq, reduceIte]
    exact hy
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    simp only [reduceIte]
    exact ht
  · rw [hEq, Finset.sum_insert (by simp [hpq] : ¬(p ∈ ({q} : Finset V3))),
      Finset.sum_singleton]
    simp only [hpq, reduceIte]
    exact hst

/-- HOL `FAN_IMP_NOT_IN_AFF_GE` (local_lemmas.hl:4034). -/
theorem FAN_IMP_NOT_IN_AFF_GE {x v w : V3} (hfan : FAN x V E)
    (hvw : ({v, w} : Set V3) ⊆ V) (hvw2 : v ≠ w) : ¬(v ∈ affGe ({x} : Set V3) ({w} : Set V3)) := by
  obtain ⟨-, -, -, h2, -, h7⟩ := hfan
  have hvV : v ∈ V := hvw (by simp)
  have hwV : w ∈ V := hvw (by simp)
  have hxv : x ≠ v := by
    intro h
    exact h2 (by rw [h]; exact hvV)
  by_contra hmem
  have hvin : v ∈ affGe ({x} : Set V3) ({v} : Set V3) :=
    CONDS_IN_HAFL_LINE (t := 1) (by norm_num) (by rw [one_smul])
  have hE1 : ({v} : Set V3) ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := by
    refine Set.mem_union_right _ ?_
    exact ⟨v, hvV, rfl⟩
  have hE2 : ({w} : Set V3) ∈ E ∪ {s | ∃ z ∈ V, s = {z}} := by
    refine Set.mem_union_right _ ?_
    exact ⟨w, hwV, rfl⟩
  have hkey : (v:V3) ∈ affGe ({x} : Set V3) ({v} : Set V3) ∩
      affGe ({x} : Set V3) ({w} : Set V3) := ⟨hvin, hmem⟩
  rw [h7 {v} hE1 {w} hE2] at hkey
  have hinter : (({v} : Set V3) ∩ {w} : Set V3) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    exact ⟨fun hz => hvw2 (hz.1.symm.trans hz.2), fun hz => hz.elim⟩
  rw [hinter] at hkey
  obtain ⟨f, hfin, hvec, -, hsum⟩ := hkey
  have hEq : hfin.toFinset = ({x} : Finset V3) := by ext z; simp
  rw [hEq] at hvec hsum
  simp only [Finset.sum_singleton] at hvec hsum
  exact hxv (by rw [hvec, hsum, one_smul])

/-- HOL `IN_AFF_LT_IMP_IN_CONV` (local_lemmas.hl:4061). -/
theorem IN_AFF_LT_IMP_IN_CONV {x a b : V3} (hdis : Disjoint ({x} : Set V3) ({b} : Set V3))
    (ha : a ∈ affLt ({x} : Set V3) ({b} : Set V3)) : x ∈ conv0_p2 ({a, b} : Set V3) := by
  obtain ⟨b0, hb0, htab⟩ := la5_affLt_extract ha
  have ha' : a = (1 - b0) • x + b0 • b := by
    rw [sub_eq_iff_eq_add.mp htab]
    module
  have hc : (1:ℝ) - b0 ≠ 0 := by linarith
  have hp1 : (0:ℝ) < 1 / (1 - b0) := div_pos (by norm_num) (by linarith)
  have hp2 : (0:ℝ) < -b0 / (1 - b0) := div_pos (by linarith) (by linarith)
  have h12 : (1:ℝ)/(1 - b0) + -b0/(1 - b0) = 1 := by
    rw [← add_div, show ((1:ℝ) + -b0) = 1 - b0 from by ring, div_self hc]
  have hterm : x = ((1:ℝ)/(1 - b0)) • a + ((-b0:ℝ)/(1 - b0)) • b := by
    have key : ((1:ℝ)/(1 - b0)) • a = x + (b0 / (1 - b0)) • b := by
      rw [ha', smul_add, smul_smul, smul_smul]
      rw [show ((1:ℝ)/(1 - b0) * (1 - b0)) = 1 from by field_simp,
        one_smul,
        show ((1:ℝ)/(1 - b0) * b0) = b0 / (1 - b0) from by ring]
    rw [key, add_assoc, ← add_smul,
      show ((b0:ℝ)/(1 - b0) + -b0/(1 - b0)) = 0 from by ring, zero_smul, add_zero]
  have hmem := IN_CONV0 (x := a) (y := b) (a := (1:ℝ)/(1 - b0)) (b := (-b0:ℝ)/(1 - b0)) hp1 hp2
  rw [h12, one_div_one, one_smul] at hmem
  rw [hterm]
  exact hmem

/-- HOL `FAN_SUB_NOT_EQ_COLL_IN_CONV0` (local_lemmas.hl:4090). -/
theorem FAN_SUB_NOT_EQ_COLL_IN_CONV0 {x v w : V3} (hfan : FAN x V E)
    (hvw : ({v, w} : Set V3) ⊆ V) (hvw2 : v ≠ w)
    (hcol : Collinear ℝ ({x, v, w} : Set V3)) : x ∈ conv0_p2 ({v, w} : Set V3) := by
  have h2 := hfan.2.2.2.1
  have hwV : w ∈ V := hvw (by simp)
  have hxw : x ≠ w := by
    intro h
    exact h2 (by rw [h]; exact hwV)
  have hdis : Disjoint ({x} : Set V3) ({w} : Set V3) := by
    refine Set.disjoint_iff_inter_eq_empty.mpr ?_
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    exact ⟨fun hz => hxw (hz.1.symm.trans hz.2), fun hz => hz.elim⟩
  have hcol2 : Collinear ℝ ({x, w, v} : Set V3) := by
    have heq : ({x, w, v} : Set V3) = ({x, v, w} : Set V3) := by
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [heq]
    exact hcol
  rcases (collinear_triple_iff (x := x) (v := w) (u := v)).mp hcol2 with hmem | hxw2
  · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    rw [AffineMap.lineMap_apply_module] at ht
    by_cases htc : 0 ≤ t
    · exact absurd (CONDS_IN_HAFL_LINE htc (by rw [← ht]; module))
        (FAN_IMP_NOT_IN_AFF_GE hfan hvw hvw2)
    · have ht0 : t < 0 := lt_of_not_ge htc
      have hvlt : v ∈ affLt ({x} : Set V3) ({w} : Set V3) :=
        la5_affLt2_intro hxw (by ring) ht0 ht.symm
      exact IN_AFF_LT_IMP_IN_CONV hdis hvlt
  · exact absurd hxw2 hxw

/-- Lane support (LA5): build an `affGe {p} {q}` membership from a two-point
affine decomposition with nonnegative second coefficient (pair distinct). -/
private theorem la5_affGe2_intro {p q y : V3} {s t : ℝ} (hpq : p ≠ q) (hst : s + t = 1)
    (ht : 0 ≤ t) (hy : y = s • p + t • q) : y ∈ affGe ({p} : Set V3) ({q} : Set V3) := by
  have hfin : ((({p} : Set V3) ∪ {q}) : Set V3).Finite := by simp
  have hEq : hfin.toFinset = ({p, q} : Finset V3) := by ext w; simp; tauto
  refine ⟨fun w => if w = q then t else s, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_insert (by simp [hpq] : ¬(p ∈ ({q} : Finset V3))),
      Finset.sum_singleton]
    simp only [hpq, reduceIte]
    exact hy
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    simp only [reduceIte]
    exact ht
  · rw [hEq, Finset.sum_insert (by simp [hpq] : ¬(p ∈ ({q} : Finset V3))),
      Finset.sum_singleton]
    simp only [hpq, reduceIte]
    exact hst

/-- Lane support (LA5): `conv0_p2` ignores the order of its two points. -/
theorem la5_conv02_comm {a b : V3} :
    conv0_p2 ({a, b} : Set V3) = conv0_p2 ({b, a} : Set V3) := by
  ext w
  constructor
  · intro h
    obtain ⟨f, hfin, hvec, hpos, hsum⟩ := h
    have hfin2 : ((∅ : Set V3) ∪ {b, a} : Set V3).Finite := by simp
    have hEq : hfin.toFinset = hfin2.toFinset := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [hEq] at hvec hsum
    refine ⟨f, hfin2, hvec, ?_, hsum⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hpos z (by simp)
    · exact hpos z (by simp)
  · intro h
    obtain ⟨f, hfin, hvec, hpos, hsum⟩ := h
    have hfin2 : ((∅ : Set V3) ∪ {a, b} : Set V3).Finite := by simp
    have hEq : hfin.toFinset = hfin2.toFinset := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    rw [hEq] at hvec hsum
    refine ⟨f, hfin2, hvec, ?_, hsum⟩
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hpos z (by simp)
    · exact hpos z (by simp)

/-- HOL `IN_CONV_LINE_SEPERATABLE` (local_lemmas.hl:4119). -/
theorem IN_CONV_LINE_SEPERATABLE {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    (affineSpan ℝ ({a, b} : Set V3) : Set V3) =
      affGe ({x} : Set V3) ({a} : Set V3) ∪ affGe ({x} : Set V3) ({b} : Set V3) := by
  by_cases hab : a = b
  · -- degenerate: a = b forces x = a and both sides collapse to {x}.
    have hxa : x = a := (IN_CONV0_EQ_EQ hx).mpr hab
    rw [← hab, ← hxa, Set.insert_eq_of_mem (Set.mem_singleton_iff.mpr rfl),
      AffineSubspace.coe_affineSpan_singleton, Set.union_self]
    ext z
    constructor
    · intro hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      have hfin : ((({x} : Set V3) ∪ {x}) : Set V3).Finite := by simp
      have hEq : hfin.toFinset = ({x} : Finset V3) := by ext w; simp
      show ∃ f : V3 → ℝ, ∃ h : (({x} : Set V3) ∪ {x}).Finite,
        x = ∑ w ∈ h.toFinset, f w • w ∧
          (∀ w ∈ ({x} : Set V3), 0 ≤ f w) ∧
          ∑ w ∈ h.toFinset, f w = 1
      refine ⟨fun _ => 1, hfin, ?_, ?_, ?_⟩
      · rw [hEq, Finset.sum_singleton]
        simp
      · intro w hw
        rw [Set.mem_singleton_iff] at hw
        rw [hw]
        simp
      · rw [hEq, Finset.sum_singleton]
    · intro hz
      obtain ⟨f, hfin, hvec, -, hsum⟩ := hz
      have hEq : hfin.toFinset = ({x} : Finset V3) := by ext w; simp
      rw [hEq] at hvec hsum
      simp only [Finset.sum_singleton] at hvec hsum
      rw [Set.mem_singleton_iff]
      rw [hvec, hsum, one_smul]
  · obtain ⟨α, β, hα, hβ, hsum, hxab⟩ := la5_conv02_extract hx
    have hα0 : α ≠ 0 := hα.ne'
    have hβ0 : β ≠ 0 := hβ.ne'
    have hxa : x ≠ a := fun h => hab ((IN_CONV0_EQ_EQ hx).mp h)
    have hx' : x ∈ conv0_p2 ({b, a} : Set V3) := by rw [la5_conv02_comm]; exact hx
    have hxb : x ≠ b := fun h => hab (((IN_CONV0_EQ_EQ hx').mp h).symm)
    have hsum' : (α + β) • a = (1:ℝ) • a := by rw [hsum, one_smul]
    have hsum'' : (α + β) • b = (1:ℝ) • b := by rw [hsum, one_smul]
    ext z
    constructor
    · intro hz
      rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
      obtain ⟨r, hr⟩ := hz
      rw [AffineMap.lineMap_apply_module] at hr
      -- hr : (1 - r) • a + r • b = z
      by_cases hca : 0 ≤ 1 - r / β
      · have hza : z = (r / β) • x + (1 - r / β) • a := by
          have h1 : (z - a : V3) = r • (b - a) := by
            rw [← hr]
            module
          have h2 : (x - a : V3) = β • (b - a) := by
            linear_combination (norm := module) hxab + hsum'
          have hzma : (z - a : V3) = (r / β) • (x - a) := by
            rw [h1, h2, smul_smul, div_mul_cancel₀ _ hβ0]
          rw [sub_eq_iff_eq_add.mp hzma, sub_smul]
          module
        exact Set.mem_union_left _ (la5_affGe2_intro hxa (by ring) hca hza)
      · have h1 : (1:ℝ) - r / β < 0 := not_le.mp hca
        have h2 : β ≤ r := by
          have hkey : (1:ℝ) < r / β := by linarith
          have h3 := mul_lt_mul_of_pos_right hkey hβ
          rw [div_mul_eq_mul_div, mul_div_cancel_right₀ _ hβ0, one_mul] at h3
          linarith
        have hsign : 0 ≤ 1 - (1 - r) / α := by
          rw [sub_nonneg, div_le_one hα]
          linarith
        have hzb : z = ((1 - r) / α) • x + (1 - (1 - r) / α) • b := by
          have h1b : (z - b : V3) = (1 - r) • (a - b) := by
            rw [← hr]
            module
          have h2b : (x - b : V3) = α • (a - b) := by
            linear_combination (norm := module) hxab + hsum''
          have hzmb : (z - b : V3) = ((1 - r) / α) • (x - b) := by
            rw [h1b, h2b, smul_smul, div_mul_cancel₀ _ hα0]
          rw [sub_eq_iff_eq_add.mp hzmb, sub_smul]
          module
        exact Set.mem_union_right _ (la5_affGe2_intro hxb (by ring) hsign hzb)
    · intro hz
      simp only [Set.mem_union] at hz
      rcases hz with hz | hz
      · obtain ⟨t, ht⟩ := affGe_ray hxa hz
        refine la5_affComb_mem_affSpan (α := (1 - t) * α + t) (β := (1 - t) * β) ?_ ?_
        · have e : (1 - t) * α + t + (1 - t) * β = (1 - t) * (α + β) + t := by ring
          rw [e, hsum]
          ring
        · rw [sub_eq_iff_eq_add.mp ht, hxab]
          module
      · obtain ⟨t, ht⟩ := affGe_ray hxb hz
        refine la5_affComb_mem_affSpan (α := (1 - t) * α) (β := (1 - t) * β + t) ?_ ?_
        · have e : (1 - t) * α + ((1 - t) * β + t) = (1 - t) * (α + β) + t := by ring
          rw [e, hsum]
          ring
        · rw [sub_eq_iff_eq_add.mp ht, hxab]
          module

/-- HOL `CVLF_LF_F` (local_lemmas.hl:4210). -/
theorem CVLF_LF_F (h : convexLocalFan_p2 V E FF) : localFan_p2 V E FF ∧ FAN 0 V E := by
  obtain ⟨HS, h1, h2, h3, h4, hFAN, h6⟩ := CVX_LO_IMP_LO h
  exact ⟨⟨HS, h1, h2, h3, h4, hFAN, h6⟩, hFAN⟩

/-- HOL `EMPTY_NOT_EXISTS_IN` (local_lemmas.hl:4217). -/
theorem EMPTY_NOT_EXISTS_IN {α : Type*} (a : Set α) : a = ∅ ↔ ¬ ∃ x, x ∈ a := by
  constructor
  · intro h hex
    obtain ⟨x, hx⟩ := hex
    rw [h] at hx
    exact hx
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact h ⟨x, hx⟩

/-- HOL `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI` (local_lemmas.hl:4222). Proof note:
part 1 is `FAN_SUB_NOT_EQ_COLL_IN_CONV0` on the lunar collinearity; part 2
instantiates `OZQVSFF` with (u' := v, v' := u, w' := w, P := affineSpan
{u,v,w}) after deriving the two OZQVSFF side conditions `{v,w} ∩ aff {0,u} =
∅` and `¬ collinear {u,v,w}` from `IN_CONV_LINE_SEPERATABLE` +
`FAN_IMP_NOT_IN_AFF_GE` + `AFF2_DET_BY_TWO_POINTS` +
`AFF2_ITR_CONV0_IMP_SAME_ENDS`. NOTE: `OZQVSFF` itself still carries its
placeholder body, so this proof inherits that placeholder-axiom dependency
(chain depth reduced by one; genuine closure lands together with
`OZQVSFF`). -/
theorem LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    (0:V3) ∈ conv0_p2 ({v, w} : Set V3) ∧
      (∀ u ∈ V \ {v, w}, interiorAngle1_p2 0 FF u = Real.pi ∧
        rhoNode1_p2 FF u ∈ affineSpan ℝ ({u, v, w} : Set V3) ∧
        ivsRhoNode1_p2 FF u ∈ affineSpan ℝ ({u, v, w} : Set V3)) := by
  obtain ⟨-, hvw, hvw2, hcol⟩ := hl
  obtain ⟨-, hFAN0⟩ := CVLF_LF_F h
  have h0c : (0:V3) ∈ conv0_p2 ({v, w} : Set V3) :=
    FAN_SUB_NOT_EQ_COLL_IN_CONV0 hFAN0 hvw hvw2 hcol
  refine ⟨h0c, ?_⟩
  intro u hu
  obtain ⟨huV, hnv⟩ := hu
  have huv : u ≠ v := by
    intro hcon
    exact hnv (by simp [hcon])
  have huw : u ≠ w := by
    intro hcon
    exact hnv (by simp [hcon])
  have h0V : (0:V3) ∉ V := hFAN0.2.2.2.1
  have hvV : v ∈ V := hvw (by simp)
  have hwV : w ∈ V := hvw (by simp)
  have h0v : (0:V3) ≠ v := by
    intro hcon
    exact h0V (by rw [hcon]; exact hvV)
  -- any member point sits in its own span
  have memIns : ∀ (z : V3) (S : Set V3), z ∈ S →
      z ∈ (affineSpan ℝ S : Set V3) := by
    intro z S hz
    have hz1 : ({z} : Set V3) ⊆ S := by
      intro a ha
      simp only [Set.mem_singleton_iff] at ha
      rw [ha]
      exact hz
    exact (SetLike.le_def.mp (affineSpan_mono ℝ hz1))
      ((AffineSubspace.mem_affineSpan_singleton ℝ V3).mpr rfl)
  obtain ⟨α, β, hα, hβ, hsum, h0vw⟩ := la5_conv02_extract h0c
  have h0span : (0:V3) ∈ (affineSpan ℝ ({v, w} : Set V3) : Set V3) :=
    la5_affComb_mem_affSpan hsum h0vw
  have affSpan_vw : (affineSpan ℝ ({v, w} : Set V3) : Set V3) =
      affGe ({0} : Set V3) ({v} : Set V3) ∪ affGe ({0} : Set V3) ({w} : Set V3) :=
    IN_CONV_LINE_SEPERATABLE h0c
  have hUV : ({u, v} : Set V3) ⊆ V := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact huV
    · exact hvV
  have hUW : ({u, w} : Set V3) ⊆ V := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact huV
    · exact hwV
  have hFv : ¬ (u ∈ affGe ({0} : Set V3) ({v} : Set V3)) :=
    FAN_IMP_NOT_IN_AFF_GE hFAN0 hUV huv
  have hFw : ¬ (u ∈ affGe ({0} : Set V3) ({w} : Set V3)) :=
    FAN_IMP_NOT_IN_AFF_GE hFAN0 hUW huw
  have hncol : ¬ Collinear ℝ ({u, v, w} : Set V3) := by
    intro hcol3
    have hcol4 : Collinear ℝ ({v, w, u} : Set V3) := by
      have heq : ({v, w, u} : Set V3) = ({u, v, w} : Set V3) := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [heq]
      exact hcol3
    rcases (collinear_triple_iff (x := v) (v := w) (u := u)).mp hcol4 with hu2 | hvw3
    · rw [← SetLike.mem_coe, affSpan_vw] at hu2
      simp only [Set.mem_union] at hu2
      rcases hu2 with hu2 | hu2
      · exact hFv hu2
      · exact hFw hu2
    · exact hvw2 hvw3
  have hvn : ¬ ((v:V3) ∈ (affineSpan ℝ ({0, u} : Set V3) : Set V3)) := by
    intro hv
    have h0u' : (0:V3) ∈ (affineSpan ℝ ({0, u} : Set V3) : Set V3) :=
      memIns 0 ({0, u} : Set V3) (by simp)
    have huu' : (u:V3) ∈ (affineSpan ℝ ({0, u} : Set V3) : Set V3) :=
      memIns u ({0, u} : Set V3) (by simp)
    have hsub01 : (({0, v} : Set V3) ⊆ ((affineSpan ℝ ({0, u} : Set V3) : Set V3))) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz0 | hzv
      · rw [hz0]
        exact h0u'
      · rw [hzv]
        exact hv
    have h0u_eq : (affineSpan ℝ ({0, u} : Set V3) : Set V3) =
        (affineSpan ℝ ({0, v} : Set V3) : Set V3) :=
      AFF2_DET_BY_TWO_POINTS hsub01 h0v
    have hsub0v : (({0, v} : Set V3) ⊆ ((affineSpan ℝ ({v, w} : Set V3) : Set V3))) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz0 | hzv
      · rw [hz0]
        exact h0span
      · rw [hzv]
        exact memIns v ({v, w} : Set V3) (by simp)
    have hvw_eq : (affineSpan ℝ ({v, w} : Set V3) : Set V3) =
        (affineSpan ℝ ({0, v} : Set V3) : Set V3) :=
      AFF2_DET_BY_TWO_POINTS hsub0v h0v
    have hu_vw : (u:V3) ∈ (affineSpan ℝ ({v, w} : Set V3) : Set V3) := by
      rw [hvw_eq, ← h0u_eq]
      exact huu'
    rw [affSpan_vw] at hu_vw
    simp only [Set.mem_union] at hu_vw
    rcases hu_vw with hcu | hcu
    · exact hFv hcu
    · exact hFw hcu
  have hwn : ¬ ((w:V3) ∈ (affineSpan ℝ ({0, u} : Set V3) : Set V3)) := by
    have h0in : (0:V3) ∈ ((affineSpan ℝ ({0, u} : Set V3) : Set V3) ∩
        conv0_p2 ({v, w} : Set V3)) :=
      Set.mem_inter (memIns 0 ({0, u} : Set V3) (by simp)) h0c
    intro hw
    exact hvn ((AFF2_ITR_CONV0_IMP_SAME_ENDS h0in).mpr hw)
  have hne : ¬(((affineSpan ℝ ({u, 0} : Set V3) : Set V3) ∩
      conv0_p2 ({w, v} : Set V3)) = ∅) := by
    intro hcon
    have hmem0 : (0:V3) ∈ ((affineSpan ℝ ({u, 0} : Set V3) : Set V3) ∩
        conv0_p2 ({w, v} : Set V3)) :=
      Set.mem_inter (memIns 0 ({u, 0} : Set V3) (by simp))
        (by rw [Set.pair_comm (a := w) (b := v)]; exact h0c)
    rw [hcon] at hmem0
    exact absurd hmem0 (by simp)
  have hdisj : (({v, w} : Set V3) ∩ (affineSpan ℝ ({0, u} : Set V3) : Set V3)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1
    rcases hz1 with rfl | rfl
    · exact hvn hz2
    · exact hwn hz2
  have hOZsub : (({v, u, w} : Set V3) ⊆ V) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hvV
    · exact huV
    · exact hwV
  have hOZP : plane_p2 (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) :=
    ⟨u, v, w, hncol, rfl⟩
  have hOZsub2 : (({0, v, u, w} : Set V3) ⊆
      (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz0 | hzv | hzu | hzw
    · rw [hz0]
      have hsubvw : (({v, w} : Set V3) ⊆
        (affineSpan ℝ ({u, v, w} : Set V3) : Set V3)) := by
        intro a ha
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with hav | haw
        · rw [hav]
          exact memIns v ({u, v, w} : Set V3) (by simp)
        · rw [haw]
          exact memIns w ({u, v, w} : Set V3) (by simp)
      exact S_SUBSET_IMP_AFF_S_TOO hsubvw h0span
    · rw [hzv]
      exact memIns v ({u, v, w} : Set V3) (by simp)
    · rw [hzu]
      exact memIns u ({u, v, w} : Set V3) (by simp)
    · rw [hzw]
      exact memIns w ({u, v, w} : Set V3) (by simp)
  obtain ⟨hang, hrho, hivs⟩ :=
    OZQVSFF (V := V) (E := E) (FF := FF) (u := v) (v := u) (w := w)
      (P := (affineSpan ℝ ({u, v, w} : Set V3)))
      h hOZsub hOZP hOZsub2 hdisj hne
  exact ⟨hang, hrho, hivs⟩


end Kepler.Text
