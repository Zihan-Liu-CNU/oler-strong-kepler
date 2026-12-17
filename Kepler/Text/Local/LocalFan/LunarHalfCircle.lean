module

public import Kepler.Text.Local.LocalFan.CircularFan

@[expose] public section

/-!
# Lunar Local Fans and Half-Circle Inclusion (`local_lemmas.hl` Part 6)

Port of the lunar-fan half-circle and monotonicity theorems from Flyspeck
`local/local_lemmas.hl`:
* `AFF_GE_MONO_TRANS`, `HALF_CIRCULAR_IN_PLANE`, `RHO_NODE1_MONO_WITH_AZIM`.
* `IN_CONV0_IMP_AZIM_PI`, `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT`,
  `LOFA_IMP_ITER_RHO_NODE_ID`.
* `NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT`, `NOT_INTERSECTION_BWT_AFF_GTS`, and `LUNAR_COMM`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- Lane support (LA5): re-coefficients a signed affine combination onto a
larger support pair. The sign condition survives verbatim because the new
target side `t2` is contained in `t1`, and the enlarged support only adds
zero coefficients. -/
private theorem la5_affsign_mono {sgn : ℝ → Prop} {s1 t1 s2 t2 : Set V3} {v : V3}
    (h1 : Affsign sgn s1 t1 v) (ht2 : t2 ⊆ t1)
    (hsub : s1 ∪ t1 ⊆ s2 ∪ t2) (hf2 : (s2 ∪ t2).Finite) :
    Affsign sgn s2 t2 v := by
  obtain ⟨f, hfin1, hvec, hcond, hone⟩ := h1
  have hle : hfin1.toFinset ⊆ hf2.toFinset := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw ⊢
    exact hsub hw
  let g : V3 → ℝ := fun w => if w ∈ s1 ∪ t1 then f w else 0
  have hgmem : ∀ w ∈ hfin1.toFinset, g w = f w := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    show (if w ∈ s1 ∪ t1 then f w else 0) = f w
    rw [if_pos hw]
  have hgzero : ∀ w ∈ hf2.toFinset, w ∉ hfin1.toFinset → g w • w = 0 := by
    intro w _ hwout
    rw [Set.Finite.mem_toFinset] at hwout
    show (if w ∈ s1 ∪ t1 then f w else 0) • w = 0
    rw [if_neg hwout, zero_smul]
  have hgzero' : ∀ w ∈ hf2.toFinset, w ∉ hfin1.toFinset → g w = 0 := by
    intro w _ hwout
    rw [Set.Finite.mem_toFinset] at hwout
    show (if w ∈ s1 ∪ t1 then f w else 0) = 0
    rw [if_neg hwout]
  refine ⟨g, hf2, ?_, ?_, ?_⟩
  · rw [hvec]
    calc ∑ w ∈ hfin1.toFinset, f w • w
        = ∑ w ∈ hfin1.toFinset, g w • w :=
          Finset.sum_congr rfl (fun w hw => by rw [hgmem w hw])
      _ = ∑ w ∈ hf2.toFinset, g w • w := Finset.sum_subset hle hgzero
  · intro w hw
    have hw1 : w ∈ t1 := ht2 hw
    have hw' : w ∈ s1 ∪ t1 := Set.mem_union_right s1 hw1
    show sgn (if w ∈ s1 ∪ t1 then f w else 0)
    rw [if_pos hw']
    exact hcond w hw1
  · calc ∑ w ∈ hf2.toFinset, g w
        = ∑ w ∈ hfin1.toFinset, g w := (Finset.sum_subset hle hgzero').symm
      _ = ∑ w ∈ hfin1.toFinset, f w :=
          Finset.sum_congr rfl (fun w hw => hgmem w hw)
      _ = 1 := hone

/-- HOL `AFF_GE_MONO_TRANS` (local_lemmas.hl:4336). -/
theorem AFF_GE_MONO_TRANS {S X Y : Set V3} (hsub : S ⊆ X) :
    affGe (X \ S) (Y ∪ S) ⊆ affGe X Y := by
  intro v hv
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hv
  have hfXY : (X ∪ Y).Finite := by
    refine hfin.subset ?_
    intro w hw
    simp only [Set.mem_union] at hw
    rcases hw with hw | hw
    · by_cases hws : w ∈ S
      · exact Set.mem_union_right (X \ S) (Set.mem_union_right Y hws)
      · exact Set.mem_union_left (Y ∪ S) ⟨hw, hws⟩
    · exact Set.mem_union_right (X \ S) (Set.mem_union_left S hw)
  refine la5_affsign_mono ⟨f, hfin, hvec, hpos, hone⟩
    (fun w hw => Set.mem_union_left S hw) ?_ hfXY
  intro w hw
  rcases hw with hw | hw
  · exact Set.mem_union_left Y hw.1
  rcases hw with hw | hw
  · exact Set.mem_union_right X hw
  · exact Set.mem_union_left Y (hsub hw)

theorem AFF_GT_MONO_TRANS {S X Y : Set V3} (hsub : S ⊆ X) :
    affGt (X \ S) (Y ∪ S) ⊆ affGt X Y := by
  intro v hv
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hv
  have hfXY : (X ∪ Y).Finite := by
    refine hfin.subset ?_
    intro w hw
    simp only [Set.mem_union] at hw
    rcases hw with hw | hw
    · by_cases hws : w ∈ S
      · exact Set.mem_union_right (X \ S) (Set.mem_union_right Y hws)
      · exact Set.mem_union_left (Y ∪ S) ⟨hw, hws⟩
    · exact Set.mem_union_right (X \ S) (Set.mem_union_left S hw)
  refine la5_affsign_mono ⟨f, hfin, hvec, hpos, hone⟩
    (fun w hw => Set.mem_union_left S hw) ?_ hfXY
  intro w hw
  rcases hw with hw | hw
  · exact Set.mem_union_left Y hw.1
  rcases hw with hw | hw
  · exact Set.mem_union_right X hw
  · exact Set.mem_union_left Y (hsub hw)


/-- HOL `LOFA_IMP_BIJ_FF_V` (local_lemmas.hl:4412). -/
theorem LOFA_IMP_BIJ_FF_V (h : localFan_p2 V E FF) : Set.BijOn Prod.fst FF V :=
  WRGCVDR_BIJ h

/-- HOL `LOFA_IMP_CARD_FF_V_EQ` (local_lemmas.hl:4415). -/
theorem LOFA_IMP_CARD_FF_V_EQ (h : localFan_p2 V E FF) : FF.ncard = V.ncard := by
  have hbij : Set.BijOn Prod.fst FF V := LOFA_IMP_BIJ_FF_V h
  have himg : Prod.fst '' FF = V := by
    ext x
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hbij.1 hd
    · intro hx
      exact hbij.2.2 hx
  rw [← himg, Set.InjOn.ncard_image hbij.2.1]

/-- HOL `FIRST_IN_AFF` (local_lemmas.hl:4423). -/
theorem FIRST_IN_AFF (a : V3) (S : Set V3) :
    a ∈ (affineSpan ℝ (insert a S) : Set V3) :=
  subset_affineSpan ℝ (insert a S) (Set.mem_insert a S)

/-- HOL `HALF_CIRCULAR_IN_PLANE` (local_lemmas.hl:4431) — filled (LA5
downstream wave 2026-10-08): mirrors the HOL induction on `l ≤ n`. Step
case consumes the second component of `LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`
(`rho u ∈ aff {u, v, w}`) at `u := rho^[m] v` — legal since the two
non-revisit side conditions come from `LOFA_IMP_DIS_ELMS` (i := 0 and
i := m against n) plus `LOCAL_FAN_ORBIT_MAP_VITER` (u ∈ V) — and
transports `aff {u, v, w} ⊆ aff {0, v, rho v}` via `affineSpan_le.mpr`
(the HOL `S_SUBSET_IMP_AFF_S_TOO` step), with `w` itself in the plane
from `0 ∈ conv0 {v, w}` (`IN_CONV0_IMP_AFF_EQ`). -/
theorem HALF_CIRCULAR_IN_PLANE (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E)
    (hn : n < V.ncard) (hw : w = (rhoNode1_p2 FF)^[n] v) :
    {(rhoNode1_p2 FF)^[l] v | l ≤ n} ⊆ affineSpan ℝ ({0, v, rhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  obtain ⟨h0c, hsec⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl
  obtain ⟨-, hvw, -, -⟩ := hl
  have hvV : v ∈ V := hvw (by simp)
  have hsub01 : ({(0:V3), v} : Set V3) ⊆ ({(0:V3), v, rhoNode1_p2 FF v} : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    tauto
  -- w lies in the big span: 0 ∈ conv0 {v,w} → aff {v,w} = aff {v,0} ⊆ aff {0,v,ρ v}
  have hwaff : w ∈ (affineSpan ℝ ({(0:V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3) := by
    have h1 : w ∈ (affineSpan ℝ ({v, w} : Set V3) : Set V3) := mem_affineSpan _ (by simp)
    rw [IN_CONV0_IMP_AFF_EQ h0c] at h1
    have hset : ({v, (0:V3)} : Set V3) = ({(0:V3), v} : Set V3) := by ext z; simp; tauto
    rw [hset] at h1
    exact affineSpan_mono ℝ hsub01 h1
  -- induction over the iterates
  have key : ∀ l : ℕ, l ≤ n →
      (rhoNode1_p2 FF)^[l] v ∈ (affineSpan ℝ ({(0:V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3) := by
    intro l
    induction l with
    | zero =>
      intro _
      exact subset_affineSpan ℝ _ (by simp)
    | succ m ih =>
      intro hle
      rw [Function.iterate_succ_apply']
      by_cases hm0 : m = 0
      · rw [hm0, Function.iterate_zero_apply]
        exact subset_affineSpan ℝ _ (by simp)
      · have hcard : FF.ncard = V.ncard := LOFA_IMP_CARD_FF_V_EQ hlo
        have hmn : m < n := Nat.lt_of_succ_le hle
        have hltF : n < FF.ncard := by rw [hcard]; exact hn
        have hltm : m < FF.ncard := by rw [hcard]; omega
        have hmV : (rhoNode1_p2 FF)^[m] v ∈ V := LOCAL_FAN_ORBIT_MAP_VITER hlo hvV m
        -- non-revisit of v (DIS_ELMS instance i := 0) and of w (= rho^[n] v)
        have hne1 : (rhoNode1_p2 FF)^[m] v ≠ v := by
          intro hc
          exact (LOFA_IMP_DIS_ELMS hlo hvV hltm) 0 (by omega)
            (by rw [hc, Function.iterate_zero_apply])
        have hnew : (rhoNode1_p2 FF)^[m] v ≠ w := by
          intro hc
          have hcontra := LOFA_IMP_DIS_ELMS (h := hlo) (hv := hvV) (l := n) hltF m hmn
          exact hcontra (hc.trans hw).symm
        have hmnot : (rhoNode1_p2 FF)^[m] v ∉ ({v, w} : Set V3) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨hne1, hnew⟩
        have hmemo := hsec ((rhoNode1_p2 FF)^[m] v) ⟨hmV, hmnot⟩
        refine (affineSpan_le.mpr ?_) hmemo.2.1
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ih (by omega)
        · exact subset_affineSpan ℝ _ (by simp)
        · exact hwaff
  intro x hx
  obtain ⟨l, hlle, rfl⟩ := hx
  exact key l hlle

/-- HOL `LOFA_IMP_AZIM_RHO_NODE_ST` (local_lemmas.hl:4517). -/
theorem LOFA_IMP_AZIM_RHO_NODE_ST (h : localFan_p2 V E FF) {v e : V3} (hv : v ∈ V)
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ¬(azim 0 e v (rhoNode1_p2 FF v) = 0 ∨ azim 0 e v (rhoNode1_p2 FF v) = Real.pi) := by
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv
  have hne0 : e ≠ 0 := by
    intro hz
    refine hchar.2.2 ?_
    have h2 : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = 0 := by rw [he, hz]
    exact COLLINEAR_CROSS_0.mpr (by simpa [sub_zero] using h2)
  have hdotpos : 0 < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
    have h1 : (0:ℝ) < inner ℝ (e : V3) (e : V3) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_iff.mpr (fun hcon => hne0 (norm_eq_zero.mp hcon))
    rw [inner_eq_dot] at h1
    exact h1
  have hcross : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3)
      = ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by rw [he]
  obtain ⟨-, -, -, hazim0, hazimπ⟩ :=
    la5_noncol_triple_of_dot_cross_pos (a := v) (b := rhoNode1_p2 FF v) (c := e)
      (by rw [hcross]; exact hdotpos)
  intro hcon
  rcases hcon with h | h
  · exact hazim0.ne h.symm
  · exact hazimπ.ne h

/-- HOL `LOFA_IMP_DIS_ELMS2` (local_lemmas.hl:4546). -/
theorem LOFA_IMP_DIS_ELMS2 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ i l : ℕ, i < l → l < FF.ncard →
      (rhoNode1_p2 FF)^[l] v ≠ (rhoNode1_p2 FF)^[i] v :=
  fun i l hi hl => LOFA_IMP_DIS_ELMS h hv hl i hi

/-- HOL `RHO_NODE1_MONO_WITH_AZIM` (local_lemmas.hl:4557). -/
theorem RHO_NODE1_MONO_WITH_AZIM (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ n m : ℕ, n < m → m < V.ncard → m ≤ l →
      azim 0 e v ((rhoNode1_p2 FF)^[n] v) < azim 0 e v ((rhoNode1_p2 FF)^[m] v) := by
  have hmemV : ∀ m : ℕ, (rhoNode1_p2 FF)^[m] v ∈ V := LOCAL_FAN_ITER_RHO_NODE_IN_V h hv
  have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1_p2 FF)^[m] v ∈ U := by
    intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv
  have hne0 : e ≠ 0 := by
    intro hz
    refine hchar.2.2 ?_
    have h2 : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = 0 := by rw [he, hz]
    exact COLLINEAR_CROSS_0.mpr (by simpa [sub_zero] using h2)
  have hcyc := LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he
  have hnc : ∀ z : V3, z ∈ U → ¬ Collinear3 0 e z := fun z hz hc =>
    CYCLIC_SET_IMP_NOT_COLLINEAR hcyc z hz
      ((la5_collinear3_rotate (a := z) (b := (0:V3)) (c := e)).mpr hc)
  have hcard : FF.ncard = V.ncard := by
    have hfinFF : FF.Finite := by
      obtain ⟨HS, -, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
      refine Set.Finite.subset HS.darts.finite_toSet ?_
      rw [hFx]
      exact HS.face_subset_darts hx
    exact BIJ_IMP_CARD_EQ (WRGCVDR_BIJ h) hfinFF
  -- 单级严格递增（SEQUENCE 以 v 为视角）
  have hrung : ∀ i : ℕ, i + 1 < V.ncard → i < l →
      azim 0 e v ((rhoNode1_p2 FF)^[i] v) < azim 0 e v ((rhoNode1_p2 FF)^[i + 1] v) := by
    intro i hi hl
    by_cases hi0 : i = 0
    · simp only [hi0, Function.iterate_zero, id_eq, Function.iterate_one]
      have hvv : azim 0 e v v = 0 := azim_self 0 e v
      have hst := LOFA_IMP_AZIM_RHO_NODE_ST h hv he
      have hnz : azim 0 e v (rhoNode1_p2 FF v) ≠ 0 := fun hcon => hst (Or.inl hcon)
      have hpos : 0 < azim 0 e v (rhoNode1_p2 FF v) :=
        lt_of_le_of_ne (azim_nonneg 0 e v (rhoNode1_p2 FF v))
          (fun hcon => hnz hcon.symm)
      rw [hvv]
      exact hpos
    · have hiff : i + 1 < FF.ncard := by rw [hcard]; exact hi
      have hiF : i < FF.ncard := by omega
      have hne1 : (rhoNode1_p2 FF)^[i] v ≠ v := LOFA_IMP_DIS_ELMS h hv hiF 0 (by omega)
      have hne2 : (rhoNode1_p2 FF)^[i + 1] v ≠ v :=
        LOFA_IMP_DIS_ELMS h hv hiff 0 (by omega)
      rw [Function.iterate_succ_apply']
      exact SEQUENCE_OF_RHO_NODE_IS_SUC h hv hU hP h0 hsub he
        ((rhoNode1_p2 FF)^[i] v) i rfl hl v (hUmem 0 (by omega))
        (fun hcon => hne1 hcon.symm)
        (fun hcon => hne2 (by rw [Function.iterate_succ_apply', ← hcon]))
  -- 对 m 归纳
  intro n m hnm hmv hml
  have key : ∀ k : ℕ, k ≤ m → ∀ n : ℕ, n < k →
      azim 0 e v ((rhoNode1_p2 FF)^[n] v) < azim 0 e v ((rhoNode1_p2 FF)^[k] v) := by
    intro k
    induction k with
    | zero => intro _ n hn; exact absurd hn (Nat.not_lt_zero n)
    | succ k ih =>
      intro hkm n hn
      by_cases hn' : n = k
      · rw [hn']
        exact hrung k (by omega) (by omega)
      · have hprev := ih (by omega) n (by omega)
        have hrun := hrung k (by omega) (by omega)
        have hsplit := sum4_azim_fan (x := (0:V3)) (v := e) (u := v)
          (w1 := (rhoNode1_p2 FF)^[k] v) (w2 := (rhoNode1_p2 FF)^[k + 1] v)
          hne0 (hnc v (hUmem 0 (by omega))) (hnc _ (hUmem k (by omega)))
          (hnc _ (hUmem (k + 1) (by omega))) hrun.le
        have hnn : 0 ≤ azim 0 e ((rhoNode1_p2 FF)^[k] v)
            ((rhoNode1_p2 FF)^[k + 1] v) := azim_nonneg _ _ _ _
        linarith
  exact key m (Nat.le_refl m) n hnm

/-- HOL `DISJOINT_IMP_Z_IN_AFF_GT` (local_lemmas.hl:4682). -/
theorem DISJOINT_IMP_Z_IN_AFF_GT {x y z : V3}
    (h : Disjoint ({x, y} : Set V3) ({z} : Set V3)) :
    z ∈ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have hfin : ((({x, y} ∪ {z}) : Set V3) : Set V3).Finite := by simp
  have hEq : hfin.toFinset = ({x, y, z} : Finset V3) := by
    ext w
    simp [Set.Finite.mem_toFinset, Set.disjoint_left.mp h]
    tauto
  unfold affGt
  refine ⟨fun w => if w = z then 1 else 0, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_eq_single_of_mem z (by simp)]
    · simp
    · intro w _ hwz
      simp [hwz]
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    rw [hw]
    simp
  · rw [hEq, Finset.sum_eq_single_of_mem z (by simp)]
    · simp
    · intro w _ hwz
      simp [hwz]

/-- HOL `LOFA_IMP_DIS_ELMS23` (local_lemmas.hl:4691). -/
theorem LOFA_IMP_DIS_ELMS23 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ i l : ℕ, i < l → l < V.ncard →
      (rhoNode1_p2 FF)^[l] v ≠ (rhoNode1_p2 FF)^[i] v := by
  intro i l hi hl
  exact LOFA_IMP_DIS_ELMS2 h hv i l hi ((LOFA_IMP_CARD_FF_V_EQ h) ▸ hl)

/-- HOL `NOT_COLL_IMP_COPL` (local_lemmas.hl:4701). -/
theorem NOT_COLL_IMP_COPL {v w : V3} (h : ¬ Collinear ℝ ({0, v, w} : Set V3)) :
    ¬ Coplanar ({0, v, w, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) : V3)} : Set V3) := by
  have hncross : (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro hc
    exact h (by
      simpa using (COLLINEAR_CROSS_0 (x := (0:V3)) (y := v) (z := w)).mpr
        (la5_toLp_eq_zero.mpr (by simpa using hc)))
  intro hcop
  have hmem := la5_coplanar_diff_span (x := (0:V3)) (y := v) (z := w)
    (t := (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) : V3)) hcop h
  obtain ⟨a, b, hnab⟩ := Submodule.mem_span_pair.mp hmem
  have h2 : a • (((v : V3) : Fin 3 → ℝ)) + b • (((w : V3) : Fin 3 → ℝ))
      = (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) := by
    simpa using congrArg (fun a : V3 => (a : Fin 3 → ℝ)) hnab
  have hdotn : ((v : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) = 0 := dot_self_cross _ _
  have hdotw : ((w : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((w : V3) : Fin 3 → ℝ)) = 0 := dot_cross_self _ _
  have hpos : 0 < (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ))
      ⬝ᵥ (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) :=
    (dot_self_pos_iff _).mpr hncross
  have hnn : (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ))
      ⬝ᵥ (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) = 0 := by
    nth_rewrite 2 [← h2]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm,
      hdotn, dotProduct_comm, hdotw]
    simp
  rw [hnn] at hpos
  exact lt_irrefl _ hpos

/-- HOL `COLL_IFF_COLL_CROSS` (local_lemmas.hl:4707). -/
theorem COLL_IFF_COLL_CROSS {v w : V3} :
    Collinear ℝ ({0, v, w} : Set V3) ↔
      Collinear ℝ ({0, v, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) : V3)} : Set V3) := by
  have hkey : Collinear ℝ ({0, v, w} : Set V3) →
      (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) : V3) = 0 := fun hcol => by
    simpa using (COLLINEAR_CROSS_0 (x := (0:V3)) (y := v) (z := w)).mp hcol
  constructor
  · intro hcol
    rw [hkey hcol]
    simpa using collinear_pair ℝ v 0
  · intro hcol
    by_contra hnc
    have hcross : (crossProduct ((v : V3) : Fin 3 → ℝ) ((w : V3) : Fin 3 → ℝ)) ≠ 0 := by
      intro h0
      exact hnc (by
        simpa using (COLLINEAR_CROSS_0 (x := (0:V3)) (y := v) (z := w)).mpr
          (la5_toLp_eq_zero.mpr (by simpa using h0)))
    have hv0 : (v : V3) ≠ 0 := by
      intro h0
      refine hnc ?_
      simp only [h0, map_zero, LinearMap.zero_apply, WithLp.toLp_zero]
      exact collinear_triple_iff.mpr (Or.inr rfl)
    have hmem : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) : V3) ∈ affineSpan ℝ ({0, v} : Set V3) :=
      (collinear_triple_iff.mp hcol).resolve_right (fun hh => hv0 hh.symm)
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    have hexp : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) : V3) = t • v := by
      rw [← ht]
      simp [AffineMap.lineMap_apply]
    have hdot : ((WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) ⬝ᵥ ((v : V3) : Fin 3 → ℝ) = 0 :=
      (dotProduct_comm (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((w : V3) : Fin 3 → ℝ)) ((v : V3) : Fin 3 → ℝ)).trans (dot_self_cross v w)
    have h2 : t * (((v : V3) : Fin 3 → ℝ) ⬝ᵥ ((v : V3) : Fin 3 → ℝ)) = 0 := by
      have h3 : ((t • (v : V3) : V3) : Fin 3 → ℝ) ⬝ᵥ ((v : V3) : Fin 3 → ℝ)
          = t * (((v : V3) : Fin 3 → ℝ) ⬝ᵥ ((v : V3) : Fin 3 → ℝ)) := by
        rw [la5_coe_smul, smul_dotProduct]
        simp
      rw [← h3, ← hexp]
      exact hdot
    have hvv : (((v : V3) : Fin 3 → ℝ) ⬝ᵥ ((v : V3) : Fin 3 → ℝ)) ≠ 0 := by
      intro h0
      have hv1 : ((v : V3) : Fin 3 → ℝ) = 0 := dotProduct_self_eq_zero.mp h0
      have hv2 : (v : V3) = 0 := by
        apply WithLp.ofLp_injective 2
        simpa using hv1
      exact hv0 hv2
    rcases mul_eq_zero.mp h2 with h' | h'
    · rw [h'] at hexp
      exact hcross (la5_toLp_eq_zero.mp (by simpa using hexp))
    · exact absurd h' hvv

/-- HOL `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` (local_lemmas.hl:4719). -/
theorem LOCAL_FAN_CHARACTER_OF_RHO_NODE2 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ¬ Collinear ℝ ({0, v, rhoNode1_p2 FF v} : Set V3) :=
  (LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv).2.2

private theorem la5_span_pair_eq {a b x : V3}
    (hx : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3))
    (hb : b ∈ (affineSpan ℝ ({a, x} : Set V3) : Set V3)) :
    affineSpan ℝ ({a, b} : Set V3) = affineSpan ℝ ({a, x} : Set V3) := by
  refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_le.mpr ?_)
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_affineSpan _ (by simp)
    · exact hb
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_affineSpan _ (by simp)
    · exact hx

/-- Lane support (LA5): the affine span of a pair is insensitive to the
order of the pair. -/
private theorem la5_affSpan_pair_comm {a b : V3} :
    affineSpan ℝ ({a, b} : Set V3) = affineSpan ℝ ({b, a} : Set V3) := by
  refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_le.mpr ?_)
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_affineSpan _ (by simp)
    · exact mem_affineSpan _ (by simp)
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_affineSpan _ (by simp)
    · exact mem_affineSpan _ (by simp)

/-- HOL `IN_CONV0_IMP_COLL_IFF` (local_lemmas.hl:5014). -/
theorem IN_CONV0_IMP_COLL_IFF {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    Collinear ℝ ({a, x, v} : Set V3) ↔ Collinear ℝ ({a, b, v} : Set V3) := by
  rw [collinear_triple_iff, collinear_triple_iff]
  by_cases hab : a = b
  · have hxa : x = a := (IN_CONV0_EQ_EQ hx).mpr hab
    subst hab
    subst hxa
    exact Iff.rfl
  · obtain ⟨α, β, hα, hβ, hsum, hxab⟩ := la5_conv02_extract hx
    have hxa : x ≠ a := fun h => hab ((IN_CONV0_EQ_EQ hx).mp h)
    have hxAB : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) :=
      la5_affComb_mem_affSpan hsum hxab
    have hbx : b ∈ (affineSpan ℝ ({a, x} : Set V3) : Set V3) :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨1 / β, (la5_conv02_partner hsum hβ.ne' hxab).symm⟩
    have hspan : affineSpan ℝ ({a, b} : Set V3) = affineSpan ℝ ({a, x} : Set V3) :=
      la5_span_pair_eq hxAB hbx
    constructor
    · rintro (hmem | h)
      · refine Or.inl ?_
        rw [hspan]
        exact hmem
      · exact absurd h.symm hxa
    · rintro (hmem | h)
      · refine Or.inl ?_
        rw [← hspan]
        exact hmem
      · exact absurd h hab

/-- HOL `IN_CONV0_IMP_COLL_ENDS_AFF` (local_lemmas.hl:5019). -/
theorem IN_CONV0_IMP_COLL_ENDS_AFF {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    Collinear ℝ ({a, x, v} : Set V3) ↔ Collinear ℝ ({b, x, v} : Set V3) := by
  rw [collinear_triple_iff, collinear_triple_iff]
  by_cases hab : a = b
  · have hxa : x = a := (IN_CONV0_EQ_EQ hx).mpr hab
    subst hab
    subst hxa
    exact Iff.rfl
  · obtain ⟨α, β, hα, hβ, hsum, hxab⟩ := la5_conv02_extract hx
    have hx' : x ∈ conv0_p2 ({b, a} : Set V3) := by rw [la5_conv02_comm]; exact hx
    obtain ⟨γ, δ, hγ, hδ, hsum', hxab'⟩ := la5_conv02_extract hx'
    have hxa : x ≠ a := fun h => hab ((IN_CONV0_EQ_EQ hx).mp h)
    have hxb : x ≠ b := fun h => hab (((IN_CONV0_EQ_EQ hx').mp h).symm)
    have hxAB : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) :=
      la5_affComb_mem_affSpan hsum hxab
    have hxBA : x ∈ (affineSpan ℝ ({b, a} : Set V3) : Set V3) :=
      la5_affComb_mem_affSpan hsum' hxab'
    have hbx : b ∈ (affineSpan ℝ ({a, x} : Set V3) : Set V3) :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨1 / β, (la5_conv02_partner hsum hβ.ne' hxab).symm⟩
    have hax : a ∈ (affineSpan ℝ ({b, x} : Set V3) : Set V3) :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
        ⟨1 / δ, (la5_conv02_partner hsum' hδ.ne' hxab').symm⟩
    have hspanAB : affineSpan ℝ ({a, b} : Set V3) = affineSpan ℝ ({a, x} : Set V3) :=
      la5_span_pair_eq hxAB hbx
    have hspanBA : affineSpan ℝ ({b, a} : Set V3) = affineSpan ℝ ({b, x} : Set V3) :=
      la5_span_pair_eq hxBA hax
    constructor
    · rintro (hmem | h)
      · refine Or.inl ?_
        rw [← hspanBA, ← la5_affSpan_pair_comm, hspanAB]
        exact hmem
      · exact absurd h.symm hxa
    · rintro (hmem | h)
      · refine Or.inl ?_
        rw [← hspanAB, la5_affSpan_pair_comm, hspanBA]
        exact hmem
      · exact absurd h.symm hxb

/-- HOL `IN_CONV0_IMP_AZIM_PI` (local_lemmas.hl:5031). -/
theorem IN_CONV0_IMP_AZIM_PI {x a b e : V3} (hcol : ¬ Collinear ℝ ({x, a, e} : Set V3))
    (hx : x ∈ conv0_p2 ({a, b} : Set V3)) : azim x e a b = Real.pi := by
  obtain ⟨α, β, hα, hβ, hsum, hxab⟩ := la5_conv02_extract hx
  have hβ0 : β ≠ 0 := hβ.ne'
  have hsum'' : (α + β) • b = (1:ℝ) • b := by rw [hsum, one_smul]
  have hex : e ≠ x := by
    intro h
    apply hcol
    refine collinear_triple_iff.mpr (Or.inl ?_)
    rw [h]
    exact mem_affineSpan _ (by simp)
  have hset1 : ({x, e, a} : Set V3) = {x, a, e} := by ext w; simp; tauto
  have h1 : ¬ Collinear3 x e a := fun hc => hcol (by rw [← hset1]; exact hc)
  have hse : ({a, x, e} : Set V3) = {x, a, e} := by ext w; simp; tauto
  have hcol' : ¬ Collinear ℝ ({a, x, e} : Set V3) := fun hc => hcol (by rw [← hse]; exact hc)
  have hset2 : ({x, e, b} : Set V3) = {b, x, e} := by ext w; simp; tauto
  have h2 : ¬ Collinear ℝ ({x, e, b} : Set V3) := by
    intro hc
    rw [hset2] at hc
    exact hcol' ((IN_CONV0_IMP_COLL_ENDS_AFF hx).mpr hc)
  have e0 : (1:ℝ) - α = β := by linarith
  have hxa' : (x - a : V3) = β • (b - a) := by
    rw [hxab, ← e0]
    module
  have hbx : α • (b - a) = b - x := by
    linear_combination (norm := module) hxab + hsum''
  have hbx2 : b - x = (α / β) • (x - a) := by
    rw [← hbx, hxa', smul_smul, div_mul_cancel₀ _ hβ0]
  have hsub : (b - x) = -(α / β) • (a - x) := by
    rw [hbx2]
    module
  obtain ⟨θ, hspec⟩ := azimSpec_exists h1 h2
  have hazim : azim x e a b = θ := azim_eq_of_spec h1 h2 hspec
  have myspec : AzimSpec x e a b Real.pi := by
    refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos],
      ((a - x : V3) ⬝ᵥ (e - x)) / (dist e x) ^ 2,
      ((b - x : V3) ⬝ᵥ (e - x)) / (dist e x) ^ 2, ?_⟩
    intro e1 e2 e3 hon hax hex
    have hd : 0 < dist e x := dist_pos.mpr hex
    have hzA : zOf e1 e2 (a - x) ≠ 0 := (zOf_ne_zero_iff hon hax hex a).mpr h1
    set A := zOf e1 e2 (a - x) with hA
    have hApos : 0 < ‖A‖ := norm_pos_iff.mpr hzA
    have hnA : A = ‖A‖ * Complex.exp (Complex.arg A * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I A).symm
    have hdecA := rep_of_zOf hon hax hex a (Complex.arg A) ‖A‖ hnA
    have hdecA2 : (α / β) • (a - x)
        = ((α / β) * (‖A‖ * Real.cos (Complex.arg A))) • e1
          + ((α / β) * (‖A‖ * Real.sin (Complex.arg A))) • e2
          + ((α / β) * (((a - x : V3) ⬝ᵥ e3) / dist e x)) • (e - x) := by
      nth_rewrite 1 [hdecA]
      rw [smul_add, smul_smul, smul_add, smul_smul, smul_smul]
    have hco3 : ∀ y : V3, ((y - x : V3) ⬝ᵥ (e - x)) = dist e x * ((y - x : V3) ⬝ᵥ e3) := by
      intro y
      have q1 : ((y - x : V3) ⬝ᵥ (e - x)) = inner ℝ (y - x) (e - x) :=
        (inner_eq_dot (y - x) (e - x)).symm
      have q2 : inner ℝ (e - x) (y - x) = dist e x * inner ℝ e3 (y - x) := by
        rw [hax, real_inner_smul_left]
      have q3 : inner ℝ e3 (y - x) = inner ℝ (y - x) e3 := by rw [real_inner_comm]
      have q4 : ((y - x : V3) ⬝ᵥ e3) = inner ℝ (y - x) e3 :=
        (inner_eq_dot (y - x) e3).symm
      rw [q1, real_inner_comm, q2, q3, ← q4]
    have hc3a : ((a - x : V3) ⬝ᵥ (e - x)) / (dist e x) ^ 2
        = ((a - x : V3) ⬝ᵥ e3) / dist e x := by
      rw [hco3 a]
      field_simp
    have hc3b : ((b - x : V3) ⬝ᵥ (e - x)) / (dist e x) ^ 2
        = ((b - x : V3) ⬝ᵥ e3) / dist e x := by
      rw [hco3 b]
      field_simp
    have hkab : ((b - x : V3) ⬝ᵥ e3) = -(α / β) * ((a - x : V3) ⬝ᵥ e3) := by
      rw [hsub, ← inner_eq_dot, real_inner_smul_left, ← inner_eq_dot]
    refine ⟨Complex.arg A, ‖A‖, (α / β) * ‖A‖, ?_, ?_, hApos,
      mul_pos (div_pos hα hβ) hApos⟩
    · rw [hc3a]
      exact rep_of_zOf hon hax hex a (Complex.arg A) ‖A‖ hnA
    · rw [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, hc3b, hkab]
      linear_combination (norm := module) hbx2 - hdecA2
  rw [hazim]
  exact azimSpec_unique hex hspec myspec

set_option maxHeartbeats 10000000 in
/-- HOL `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT` (local_lemmas.hl:4726).
FILLED (LA5 SUCCESEOR-downstream wave 2026-10-12; was: orbit-wave NEEDS on
`FIRST_AZIM_CYCLE_EQ_RHO_NODE` + `RHO_NODE1_MONO_WITH_AZIM`, both real by
the POS_DIRECT roots + SUCCESEOR wave). Recipe is recorded in the proof
body's lead comment. -/
theorem LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) ⊆
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12): recipe of the NEEDS
  -- note below — i from LOOP_SET_DETER_FIRTS_ELMS, the arc placed in
  -- P = aff {0,v,ρ v} by HALF_CIRCULAR_IN_PLANE, strict azim growth along the
  -- orbit from RHO_NODE1_MONO_WITH_AZIM, the endpoint angle π from
  -- IN_CONV0_IMP_AZIM_PI (lunar coin `0 ∈ conv0 {v,w}`), and the affGt
  -- membership via JBDNJJB (sin of the azimuth) + barycentric extraction:
  -- a span point `z = α•v + β•ρ v` has `(e×v)⬝z = β‖e‖²`, so `sin > 0`
  -- forces `β > 0` (affGt_pair_iff witness).
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlun : lunar_p2 v w V E := hl
  obtain ⟨h0c, -⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl
  obtain ⟨-, hvw, -, -⟩ := hl
  have hvV : v ∈ V := hvw (Set.mem_insert v ({w} : Set V3))
  have hwV : w ∈ V := hvw (Set.mem_insert_of_mem v (Set.mem_singleton w))
  have hVne0 : ∀ z : V3, z ∈ V → z ≠ 0 := FAN_IMP_V_DIFF (la5_FAN_of_localFan hlo)
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV
  have hdeter := LOOP_SET_DETER_FIRTS_ELMS (fun _u hu => LOCAL_FAN_ORBIT_MAP_V hlo hu) v hvV
  obtain ⟨i, hiV, rfl⟩ : w ∈ {(rhoNode1_p2 FF)^[n] v | n < V.ncard} := by
    rw [hdeter]; exact hwV
  refine ⟨i, hiV, rfl, ?_⟩
  obtain ⟨e, he⟩ : ∃ e : V3, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Set V3, {(rhoNode1_p2 FF)^[n] v | n ≤ i} = U := ⟨_, rfl⟩
  have hUsub : ∀ m : ℕ, m ≤ i → (rhoNode1_p2 FF)^[m] v ∈ U := fun m hm => by
    rw [← hU]; exact ⟨m, hm, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Set V3,
      (affineSpan ℝ ({(0:V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3) = P := ⟨_, rfl⟩
  have h0P : (0:V3) ∈ P := by rw [← hP]; exact mem_affineSpan ℝ (Set.mem_insert _ _)
  have hsubP : U ⊆ P := by
    intro z hz
    rw [← hU] at hz
    rw [← hP]
    exact HALF_CIRCULAR_IN_PLANE h hlun hiV rfl hz
  have hPplane : plane_p2 P := by
    rw [← hP]
    exact ⟨(0:V3), v, rhoNode1_p2 FF v, hchar.2.2, rfl⟩
  have hcyc := LOCAL_FAN_IMP_CYCLIC_SET hlo hvV hU hPplane h0P hsubP he
  have hnc : ∀ z : V3, z ∈ U → ¬ Collinear3 z 0 e := CYCLIC_SET_IMP_NOT_COLLINEAR hcyc
  have hmono := RHO_NODE1_MONO_WITH_AZIM hlo hvV hU hPplane h0P hsubP he
  have hpi : azim 0 e v ((rhoNode1_p2 FF)^[i] v) = Real.pi :=
    IN_CONV0_IMP_AZIM_PI (x := (0:V3)) (a := v)
      (b := (rhoNode1_p2 FF)^[i] v) (e := e)
      (fun hc => hnc v (hUsub 0 (Nat.zero_le i))
        ((la5_collinear3_swap23 (a := v) (b := e) (c := (0:V3))).mp
          ((la5_collinear3_rotate (a := (0:V3)) (b := v) (c := e)).mp hc)))
      h0c
  intro z
  rintro ⟨l, ⟨hl0, hli⟩, rfl⟩
  have hlt1 : azim 0 e v v < azim 0 e v ((rhoNode1_p2 FF)^[l] v) := by
    simpa using hmono 0 l hl0 (by omega) (by omega)
  have hlt2 : azim 0 e v ((rhoNode1_p2 FF)^[l] v) < Real.pi := by
    have hrun := hmono l i hli hiV (Nat.le_refl i)
    rwa [hpi] at hrun
  have hsinpos : 0 < Real.sin (azim 0 e v ((rhoNode1_p2 FF)^[l] v)) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := azim_self 0 e v; linarith) hlt2
  have h1 := JBDNJJB (u := e) (v := v) (w := (rhoNode1_p2 FF)^[l] v)
    (fun hc => hnc v (hUsub 0 (Nat.zero_le i))
      ((la5_collinear3_rotate (a := e) (b := v) (c := (0:V3))).mp
        ((la5_collinear3_rotate (a := (0:V3)) (b := e) (c := v)).mp hc)))
    (fun hc => hnc _ (hUsub l (by omega))
      ((la5_collinear3_rotate (a := e) (b := ((rhoNode1_p2 FF)^[l] v))
        (c := (0:V3))).mp
        ((la5_collinear3_rotate (a := (0:V3)) (b := e)
          (c := ((rhoNode1_p2 FF)^[l] v))).mp hc)))
  obtain ⟨t, ht, hsin⟩ := h1
  have hzP : (rhoNode1_p2 FF)^[l] v ∈ P := hsubP (hUsub l (by omega))
  have hzspan : (rhoNode1_p2 FF)^[l] v ∈ Submodule.span ℝ ({v, rhoNode1_p2 FF v} : Set V3) :=
    la5_affSpan_origin_mem_span (by rw [← hP] at hzP; exact hzP)
  obtain ⟨α, β, hzab⟩ := Submodule.mem_span_pair.mp hzspan
  have hzfin : (((rhoNode1_p2 FF)^[l] v : V3) : Fin 3 → ℝ)
      = α • ((v : V3) : Fin 3 → ℝ) + β • ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ) := by
    rw [← hzab]; rfl
  have hefin : ((e : V3) : Fin 3 → ℝ)
      = crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ) := by
    rw [← he, WithLp.ofLp_toLp]
  have hd0 : (crossProduct (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ((v : V3) : Fin 3 → ℝ))
      ⬝ᵥ ((v : V3) : Fin 3 → ℝ) = 0 := by
    rw [la5_dot_cross_cyclic, cross_self, dotProduct_zero]
  have hX0 : crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro h0
    exact hchar.2.2 (COLLINEAR_CROSS_0.mpr (by simpa using la5_toLp_eq_zero.mpr h0))
  have hnn : 0 < (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
      (crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) := by
    have h2 : (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ≠ 0 := fun hcon =>
      hX0 (dotProduct_self_eq_zero.mp hcon)
    have h3 : (0:ℝ) ≤ (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    exact lt_of_le_of_ne h3 (Ne.symm h2)
  have hdR : (crossProduct (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ((v : V3) : Fin 3 → ℝ))
      ⬝ᵥ ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)
      = (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) := by
    rw [la5_dot_cross_cyclic]
  have htp : 0 < t * ((crossProduct (((e : V3) : Fin 3 → ℝ)) ((v : V3) : Fin 3 → ℝ))
      ⬝ᵥ (((rhoNode1_p2 FF)^[l] v : V3) : Fin 3 → ℝ)) := by
    rw [← hsin]; exact hsinpos
  rw [hefin, hzfin, dotProduct_add, dotProduct_smul, dotProduct_smul] at htp
  simp only [smul_eq_mul] at htp
  rw [hd0, hdR, mul_zero, zero_add] at htp
  -- 0 < t * (β * ‖e‖²) ⟹ 0 < β
  have hβ : 0 < β := by
    by_contra hcon
    push_neg at hcon
    rcases eq_or_lt_of_le hcon with hβ0 | hβlt
    · rw [hβ0, zero_mul, mul_zero] at htp
      exact lt_irrefl (0:ℝ) htp
    · have h2 : 0 < (-(β)) * ((crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
          (crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ))) :=
        mul_pos (neg_pos.mpr hβlt) hnn
      have h4 : (0:ℝ) < t * ((-(β)) * ((crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
          (crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)))) := mul_pos ht h2
      have h3 : t * (β * ((crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
          (crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ))))
          + t * ((-(β)) * ((crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
          (crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)))) = 0 := by ring
      have h5 : t * (β * ((crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
          (crossProduct ((v : V3) : Fin 3 → ℝ)
          ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)))) < 0 := by linarith
      exact absurd htp (not_lt.mpr h5.le)
  refine (affGt_pair_iff (v0 := (0:V3)) (v1 := v) (x := rhoNode1_p2 FF v)
    (y := (rhoNode1_p2 FF)^[l] v) (Ne.symm (hVne0 v hvV))
    (fun hcon => hVne0 (rhoNode1_p2 FF v)
      (LOCAL_FAN_ITER_RHO_NODE_IN_V hlo hvV 1) hcon)
    hchar.1).mpr ⟨β, hβ, α, ?_⟩
  · rw [sub_zero, sub_zero, ← hzab]; module

/-- HOL `LOOP_SET_ITER_CARD_ID` (local_lemmas.hl:4930). -/
theorem LOOP_SET_ITER_CARD_ID {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V) : f^[V.ncard] v = v := by
  obtain ⟨p, hp0, hpx, hdis, -, hcard⟩ := la5_orbit_cycle horb hv
  rw [hcard]
  exact hpx


/-- HOL `LOFA_IMP_ITER_RHO_NODE_ID` (local_lemmas.hl:4991) — filled (orbit
wave 2026-10-08) by `LOOP_SET_ITER_CARD_ID` on the orbit half. -/
theorem LOFA_IMP_ITER_RHO_NODE_ID (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard] v = v :=
  LOOP_SET_ITER_CARD_ID (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) hv


/-- HOL `CONV_SUBSET_AFF_GE` (local_lemmas.hl:4999). Deviation note: the
Lean `Affsign` encoding needs a finite support-set, hence `hS`. -/
theorem CONV_SUBSET_AFF_GE {S SS : Set V3} (hS : S.Finite) (hSS : SS.Finite) :
    convexHull ℝ SS ⊆ (affGe S SS : Set V3) := by
  refine convexHull_min ?_ Affsign_convex
  intro w hw
  have hfin : (((S ∪ SS) : Set V3) : Set V3).Finite := by simp [hS, hSS]
  have hmem : w ∈ hfin.toFinset := by simp [Set.Finite.mem_toFinset, hw]
  refine ⟨fun z => if z = w then 1 else 0, hfin, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem w hmem (fun u _ hu => by simp [hu])]
    simp
  · intro z hz
    by_cases hz2 : z = w <;> simp [hz2]
  · rw [Finset.sum_eq_single_of_mem w hmem (fun u _ hu => by simp [hu])]
    simp

/-- HOL `CONV0_SUBSET_AFF_GT` (local_lemmas.hl:5003). Deviation note: `hS`
(finite support-set) is required by the Lean `Affsign` encoding. -/
theorem CONV0_SUBSET_AFF_GT {S SS : Set V3} (hS : S.Finite) :
    conv0_p2 SS ⊆ (affGt S SS : Set V3) := by
  intro v hv
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hv
  have hSSfin : SS.Finite := hfin.subset (by simp)
  refine la5_affsign_mono ⟨f, hfin, hvec, hpos, hone⟩ (fun w hw => hw) ?_ (hS.union hSSfin)
  intro w hw
  simp only [Set.mem_union] at hw ⊢
  rcases hw with hw | hw
  · exact absurd hw (Set.notMem_empty w)
  · exact Or.inr hw

/-- HOL `collinear_fan22` (local_lemmas.hl:5011). -/
theorem collinear_fan22 (x v u : V3) :
    Collinear ℝ ({x, v, u} : Set V3) ↔
      u ∈ (affineSpan ℝ ({x, v} : Set V3) : Set V3) ∨ x = v :=
  collinear_triple_iff

/-- HOL `AFF_GT_MONO` (local_lemmas.hl:5064). -/
theorem AFF_GT_MONO {X Y S : Set V3} (hS : S ⊆ Y) :
    affGt X Y ⊆ affGt (X ∪ S) (Y \ S) := by
  intro v hv
  refine la5_affsign_mono hv (fun w hw => hw.1) ?_ ?_
  · intro w hw
    simp only [Set.mem_union] at hw ⊢
    rcases hw with hw | hw
    · exact Or.inl (Or.inl hw)
    · by_cases hws : w ∈ S
      · exact Or.inl (Or.inr hws)
      · exact Or.inr ⟨hw, hws⟩
  · obtain ⟨f, hfin, hvec, hpos, hone⟩ := hv
    have hXfin : X.Finite := hfin.subset (fun w hw => Or.inl hw)
    have hYfin : Y.Finite := hfin.subset (fun w hw => Or.inr hw)
    have hSfin : S.Finite := hYfin.subset hS
    exact (hXfin.union hSfin).union (hYfin.subset (fun w hw => hw.1))

/-- HOL `AFF_GT_SUB_AFF_UNION` (local_lemmas.hl:5076). -/
theorem AFF_GT_SUB_AFF_UNION (X Y : Set V3) :
    affGt X Y ⊆ (affineSpan ℝ (X ∪ Y) : Set V3) := by
  intro v hv
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hv
  have hsum1 : ∑ w ∈ hfin.toFinset.attach, f (w : V3) = 1 := by
    rw [Finset.sum_attach]; exact hone
  have hAC : (hfin.toFinset.attach).affineCombination ℝ
      (fun w : ↥(hfin.toFinset) => (w : V3)) (fun w => f (w : V3))
      = ∑ w ∈ hfin.toFinset, f w • w := by
    rw [hfin.toFinset.attach.affineCombination_eq_linear_combination
      (p := fun w : ↥(hfin.toFinset) => (w : V3)) (w := fun w => f (w : V3)) hsum1]
    exact Finset.sum_attach (s := hfin.toFinset) (f := fun w : V3 => f w • w)
  have hmem : (hfin.toFinset.attach).affineCombination ℝ
      (fun w : ↥(hfin.toFinset) => (w : V3)) (fun w => f (w : V3))
      ∈ affineSpan ℝ (Set.range (fun w : ↥(hfin.toFinset) => (w : V3))) :=
    affineCombination_mem_affineSpan hsum1 (fun w : ↥(hfin.toFinset) => (w : V3))
  rw [Subtype.range_coe_subtype] at hmem
  have hset : ({x | x ∈ hfin.toFinset} : Set V3) = (X ∪ Y : Set V3) := hfin.coe_toFinset
  rw [hset] at hmem
  rw [hvec, ← hAC]
  exact hmem

/-- HOL `SIN_AZIM_NEG_PI_LT` (local_lemmas.hl:5085). -/
theorem SIN_AZIM_NEG_PI_LT (x y u v : V3) :
    Real.sin (azim x y u v) < 0 ↔ Real.pi < azim x y u v := by
  have hrange := azim_nonneg x y u v
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h0 : (0:ℝ) ≤ Real.sin (azim x y u v) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hrange hcon
    exact lt_irrefl _ (lt_of_lt_of_le h h0)
  · intro h
    have h2 := azim_lt_two_pi x y u v
    have h3 : Real.sin (azim x y u v - Real.pi) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h4 : Real.sin (azim x y u v) = -Real.sin (azim x y u v - Real.pi) := by
      rw [Real.sin_sub]
      simp [Real.cos_pi, Real.sin_pi]
    linarith

/-- Lane support (LA5): an affine combination of three points of an affine
subspace stays in the subspace. -/
theorem la5_affComb3_in_span {t a b c : V3} {α β γ : ℝ} (hsum : α + β + γ = 1)
    (ht : t = α • a + β • b + γ • c) {S : AffineSubspace ℝ V3}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) : t ∈ S := by
  have hdir : (t -ᵥ c : V3) ∈ S.direction := by
    have h1 : (t -ᵥ c : V3) = α • (a -ᵥ c) + β • (b -ᵥ c) := by
      have hγ : γ = 1 - α - β := by linarith
      rw [vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, ht, hγ, sub_smul, sub_smul, one_smul]
      module
    rw [vsub_eq_sub] at h1 ⊢
    have hac : (a - c : V3) ∈ S.direction := AffineSubspace.vsub_mem_direction ha hc
    have hbc : (b - c : V3) ∈ S.direction := AffineSubspace.vsub_mem_direction hb hc
    rw [h1]
    exact S.direction.add_mem (S.direction.smul_mem α hac) (S.direction.smul_mem β hbc)
  have h2 : (t -ᵥ c : V3) +ᵥ c ∈ S := AffineSubspace.vadd_mem_of_mem_direction hdir hc
  have h3 : (t -ᵥ c : V3) +ᵥ c = t := by rw [vadd_eq_add, vsub_eq_sub, sub_add_cancel]
  rw [← h3]
  exact h2

/-- Lane support (LA5): an affine combination of three points lies in their
affine span. -/
private theorem la5_affComb3_mem_affSpan {a b c t : V3} {α β γ : ℝ} (hsum : α + β + γ = 1)
    (ht : t = α • a + β • b + γ • c) :
    t ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) :=
  la5_affComb3_in_span hsum ht (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))
    (mem_affineSpan _ (by simp))

/-- HOL `NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT` (local_lemmas.hl:5105).
NEEDS (orbit wave 2026-10-08): `LOFA_IMP_ITER_RHO_NODE_ID` is now real
(WRGCVDR orbit half). Remaining blocker =
`LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT` (see its NEEDS);
`LOCAL_FAN_CHARACTER_OF_RHO_NODE2` was purified by the B5 wave. -/
theorem NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, w = (rhoNode1_p2 FF)^[i] v ∧ i + 1 < V.ncard ∧
      ¬((rhoNode1_p2 FF)^[i + 1] v ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3)) := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12) on the HOL route
  -- (5105): i from `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT` (now real); the
  -- i + 1 < CARD V bound rules out i + 1 = CARD V (there ρ w = v collapses
  -- ¬collinear {0, w, ρ w} onto the lunar collinearity {0, v, w}); the
  -- exclusion assumes membership, gets π < azim 0 e v (ρ^[i+1] v) from
  -- RHO_NODE1_MONO_WITH_AZIM + IN_CONV0_IMP_AZIM_PI, turns it into
  -- sin < 0 (SIN_AZIM_NEG_PI_LT), while the barycentric extraction of the
  -- GT membership gives (e×v)⬝z = β‖e‖² > 0, i.e. sin > 0 by JBDNJJB.
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlun : lunar_p2 v w V E := hl
  obtain ⟨h0c, -⟩ := LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl
  obtain ⟨-, hvw, -, hcol⟩ := hl
  have hvV : v ∈ V := hvw (Set.mem_insert v ({w} : Set V3))
  have hwV : w ∈ V := hvw (Set.mem_insert_of_mem v (Set.mem_singleton w))
  have hVne0 : ∀ z : V3, z ∈ V → z ≠ 0 := FAN_IMP_V_DIFF (la5_FAN_of_localFan hlo)
  have hcharV := LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV
  have hcharW := LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hwV
  obtain ⟨i, hiV, harc⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT h hlun
  have hi1 : i + 1 < V.ncard := by
    by_contra hcon
    push_neg at hcon
    have hEq : i + 1 = V.ncard := by omega
    have hiter : (rhoNode1_p2 FF)^[i + 1] v = v := by
      rw [hEq]; exact LOFA_IMP_ITER_RHO_NODE_ID hlo hvV
    have hrhow : rhoNode1_p2 FF w = v := by
      rw [harc.1]
      exact (Function.iterate_succ_apply' (rhoNode1_p2 FF) i v).symm.trans hiter
    apply hcharW.2.2
    rw [hrhow]
    exact (la5_collinear3_swap23 (a := (0:V3)) (b := v) (c := w)).mp hcol
  refine ⟨i, harc.1, hi1, ?_⟩
  intro hmemGT
  obtain ⟨β, hβpos, α, hα⟩ := (affGt_pair_iff (v0 := (0:V3)) (v1 := v)
    (x := rhoNode1_p2 FF v) (y := (rhoNode1_p2 FF)^[i + 1] v)
    (Ne.symm (hVne0 v hvV))
    (fun hcon => hVne0 (rhoNode1_p2 FF v)
      (LOCAL_FAN_ITER_RHO_NODE_IN_V hlo hvV 1) (by rw [hcon]))
    hcharV.1).mp hmemGT
  obtain ⟨e, he⟩ : ∃ e : V3, (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Set V3, {(rhoNode1_p2 FF)^[n] v | n ≤ i + 1} = U := ⟨_, rfl⟩
  have hUsub : ∀ m : ℕ, m ≤ i + 1 → (rhoNode1_p2 FF)^[m] v ∈ U := fun m hm => by
    rw [← hU]; exact ⟨m, hm, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Set V3,
      (affineSpan ℝ ({(0:V3), v, rhoNode1_p2 FF v} : Set V3) : Set V3) = P := ⟨_, rfl⟩
  have h0P : (0:V3) ∈ P := by rw [← hP]; exact mem_affineSpan ℝ (Set.mem_insert _ _)
  have hsubP : U ⊆ P := by
    intro z hz
    rw [← hU] at hz
    rw [← hP]
    by_cases hz1 : z = (rhoNode1_p2 FF)^[i + 1] v
    · rw [hz1]
      have hz' : (rhoNode1_p2 FF)^[i + 1] v
          = (1 - β - α) • (0:V3) + α • v + β • rhoNode1_p2 FF v := by
        have h2 := hα
        simp only [sub_zero] at h2
        rw [h2]
        module
      exact la5_affComb3_mem_affSpan (a := (0:V3)) (b := v) (c := rhoNode1_p2 FF v)
        (t := (rhoNode1_p2 FF)^[i + 1] v) (α := 1 - β - α) (β := α) (γ := β)
        (by ring) hz'
    · obtain ⟨m, hm, rfl⟩ := hz
      have hm' : m ≤ i := by
        by_contra hml
        push_neg at hml
        have hme : m = i + 1 := by omega
        exact hz1 (by rw [hme])
      exact HALF_CIRCULAR_IN_PLANE h hlun hiV harc.1 ⟨m, hm', rfl⟩
  have hPplane : plane_p2 P := by
    rw [← hP]
    exact ⟨(0:V3), v, rhoNode1_p2 FF v, hcharV.2.2, rfl⟩
  have hcyc := LOCAL_FAN_IMP_CYCLIC_SET hlo hvV hU hPplane h0P hsubP he
  have hnc : ∀ z : V3, z ∈ U → ¬ Collinear3 z 0 e := CYCLIC_SET_IMP_NOT_COLLINEAR hcyc
  have hmono := RHO_NODE1_MONO_WITH_AZIM hlo hvV hU hPplane h0P hsubP he
  have hpi : azim 0 e v ((rhoNode1_p2 FF)^[i] v) = Real.pi :=
    IN_CONV0_IMP_AZIM_PI (x := (0:V3)) (a := v)
      (b := (rhoNode1_p2 FF)^[i] v) (e := e)
      (fun hc => hnc v (hUsub 0 (Nat.zero_le _))
        ((la5_collinear3_swap23 (a := v) (b := e) (c := (0:V3))).mp
          ((la5_collinear3_rotate (a := (0:V3)) (b := v) (c := e)).mp hc)))
      (by rw [← harc.1]; exact h0c)
  have hgt : Real.pi < azim 0 e v ((rhoNode1_p2 FF)^[i + 1] v) := by
    have hrun := hmono i (i + 1) (by omega) (by omega) (by omega)
    rwa [hpi] at hrun
  have hsinNeg : Real.sin (azim 0 e v ((rhoNode1_p2 FF)^[i + 1] v)) < 0 :=
    (SIN_AZIM_NEG_PI_LT 0 e v ((rhoNode1_p2 FF)^[i + 1] v)).mpr hgt
  obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := e) (v := v) (w := (rhoNode1_p2 FF)^[i + 1] v)
    (fun hc => hnc v (hUsub 0 (Nat.zero_le _))
      ((la5_collinear3_rotate (a := e) (b := v) (c := (0:V3))).mp
        ((la5_collinear3_rotate (a := (0:V3)) (b := e) (c := v)).mp hc)))
    (fun hc => hnc _ (hUsub (i + 1) (Nat.le_refl _))
      ((la5_collinear3_rotate (a := e) (b := ((rhoNode1_p2 FF)^[i + 1] v))
        (c := (0:V3))).mp
        ((la5_collinear3_rotate (a := (0:V3)) (b := e)
          (c := ((rhoNode1_p2 FF)^[i + 1] v))).mp hc)))
  have hzfin : (((rhoNode1_p2 FF)^[i + 1] v : V3) : Fin 3 → ℝ)
      = β • ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)
        + α • ((v : V3) : Fin 3 → ℝ) := by
    have hz' : (rhoNode1_p2 FF)^[i + 1] v
        = β • rhoNode1_p2 FF v + α • v := by
      have h2 := hα
      simp only [sub_zero] at h2
      rw [h2]
    rw [hz']; rfl
  have hefin : ((e : V3) : Fin 3 → ℝ)
      = crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ) := by
    rw [← he, WithLp.ofLp_toLp]
  have hX0 : crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro h0
    exact hcharV.2.2 (COLLINEAR_CROSS_0.mpr (by simpa using la5_toLp_eq_zero.mpr h0))
  have hnn : 0 < (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
      (crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) := by
    have h2 : (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ≠ 0 := fun hcon =>
      hX0 (dotProduct_self_eq_zero.mp hcon)
    have h3 : (0:ℝ) ≤ (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    exact lt_of_le_of_ne h3 (Ne.symm h2)
  have hd0 : (crossProduct (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ((v : V3) : Fin 3 → ℝ))
      ⬝ᵥ ((v : V3) : Fin 3 → ℝ) = 0 := by
    rw [la5_dot_cross_cyclic, cross_self, dotProduct_zero]
  have hdR : (crossProduct (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ((v : V3) : Fin 3 → ℝ))
      ⬝ᵥ ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)
      = (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) ⬝ᵥ
        (crossProduct ((v : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) := by
    rw [la5_dot_cross_cyclic]
  have htp : t * ((crossProduct (((e : V3) : Fin 3 → ℝ)) ((v : V3) : Fin 3 → ℝ))
      ⬝ᵥ (((rhoNode1_p2 FF)^[i + 1] v : V3) : Fin 3 → ℝ)) < 0 := by
    rw [← hsin]; exact hsinNeg
  rw [hefin, hzfin, dotProduct_add, dotProduct_smul, dotProduct_smul] at htp
  simp only [smul_eq_mul, hd0, hdR, mul_zero] at htp
  rw [add_zero] at htp
  exact absurd htp (not_lt.mpr (le_of_lt (mul_pos ht (mul_pos hβpos hnn))))

/-- HOL `FOR_AFF_GT_NOT_INTERSECTION` (local_lemmas.hl:5226). -/
theorem FOR_AFF_GT_NOT_INTERSECTION {x y u v : V3} {a1 b1 a2 b2 t tt : ℝ}
    (h : a1 • x + b1 • y + t • u = a2 • x + b2 • y + tt • v)
    (ht : 0 < t) (htt : 0 < tt)
    (hs1 : a1 + b1 + t = 1) (hs2 : a2 + b2 + tt = 1) :
    u = ((a2 - a1) / t) • x + ((b2 - b1) / t) • y + (tt / t) • v ∧
      (a2 - a1) / t + (b2 - b1) / t + tt / t = 1 ∧ 0 < tt / t := by
  have h2 : t • u = (a2 - a1) • x + (b2 - b1) • y + tt • v := by
    linear_combination (norm := module) h
  refine ⟨?_, ?_, div_pos htt ht⟩
  · rw [← inv_smul_smul₀ ht.ne' u, h2, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  · field_simp
    linarith

/-- HOL `NOT_COLL_RHONODE_SND_POINT` (local_lemmas.hl:5265). -/
theorem NOT_COLL_RHONODE_SND_POINT (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) : ¬ Collinear ℝ ({0, v, rhoNode1_p2 FF w} : Set V3) := by
  -- B5 free-cascade wave: the HOL route (local_lemmas.hl:5265, first tactic
  -- `NHANH LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`) — blocked only by LUNAR's
  -- placeholder era; all inputs are real since `54cb5660` (LUNAR) and the
  -- B5 fill of LOCAL_FAN_CHARACTER_OF_RHO_NODE.
  have h0c : (0:V3) ∈ conv0_p2 ({v, w} : Set V3) := (LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1
  obtain ⟨-, hvw, hvw2, -⟩ := hl
  obtain ⟨hlo, hFAN0⟩ := CVLF_LF_F h
  have h0V : (0:V3) ∉ V := hFAN0.2.2.2.1
  have hvV : v ∈ V := hvw (by simp)
  have hwV : w ∈ V := hvw (by simp)
  have h0cwv : (0:V3) ∈ conv0_p2 ({w, v} : Set V3) := by
    rw [show ({w, v} : Set V3) = {v, w} by ext z; simp; tauto]
    exact h0c
  have s1 : ({0, v} : Set V3) = {v, 0} := by ext z; simp; tauto
  have s3 : ({v, w} : Set V3) = {w, v} := by ext z; simp; tauto
  have s5 : ({w, 0} : Set V3) = {0, w} := by ext z; simp; tauto
  have e1 : (affineSpan ℝ ({0, v} : Set V3) : Set V3)
      = (affineSpan ℝ ({v, 0} : Set V3) : Set V3) := by rw [s1]
  have e2 : (affineSpan ℝ ({v, 0} : Set V3) : Set V3)
      = (affineSpan ℝ ({v, w} : Set V3) : Set V3) := (IN_CONV0_IMP_AFF_EQ h0c).symm
  have e3 : (affineSpan ℝ ({v, w} : Set V3) : Set V3)
      = (affineSpan ℝ ({w, v} : Set V3) : Set V3) := by rw [s3]
  have e4 : (affineSpan ℝ ({w, v} : Set V3) : Set V3)
      = (affineSpan ℝ ({w, 0} : Set V3) : Set V3) := IN_CONV0_IMP_AFF_EQ h0cwv
  have e5 : (affineSpan ℝ ({w, 0} : Set V3) : Set V3)
      = (affineSpan ℝ ({0, w} : Set V3) : Set V3) := by rw [s5]
  have hEq : (affineSpan ℝ ({0, v} : Set V3) : Set V3)
      = (affineSpan ℝ ({0, w} : Set V3) : Set V3) :=
    e1.trans (e2.trans (e3.trans (e4.trans e5)))
  rw [collinear_fan22]
  intro hcon
  rcases hcon with hrin | h0v
  · exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hwV
      ((collinear_fan22 0 w (rhoNode1_p2 FF w)).mpr
        (Or.inl (by rw [← hEq]; exact hrin)))
  · exact h0V (by rw [h0v]; exact hvV)

theorem la5_affGt212_extract {x y z u : V3}
    (hu : u ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    ∃ gx gy gz : ℝ, 0 < gz ∧ gx + gy + gz = 1 ∧ u = gx • x + gy • y + gz • z := by
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := hu
  have hposz : 0 < f z := hpos z (by simp)
  by_cases hxy : x = y
  · subst hxy
    by_cases hxz : x = z
    · subst hxz
      have hEq : hfin.toFinset = ({x} : Finset V3) := by
        ext w
        simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hEq] at hvec hone
      simp only [Finset.sum_singleton] at hvec hone
      exact ⟨0, 0, f x, hposz, by linarith,
        by rw [zero_smul, zero_add, zero_add]; exact hvec⟩
    · have hEq : hfin.toFinset = ({x, z} : Finset V3) := by
        ext w
        simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hEq] at hvec hone
      simp only [Finset.sum_insert (by simp [hxz] : ¬(x ∈ ({z} : Finset V3))),
        Finset.sum_singleton] at hvec hone
      refine ⟨f x, 0, f z, hposz, by linarith, ?_⟩
      rw [zero_smul, add_zero]
      exact hvec
  · by_cases hxz : x = z
    · subst hxz
      have hEq : hfin.toFinset = ({x, y} : Finset V3) := by
        ext w
        simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hEq] at hvec hone
      simp only [Finset.sum_insert (by simp [hxy] : ¬(x ∈ ({y} : Finset V3))),
        Finset.sum_singleton] at hvec hone
      refine ⟨0, f y, f x, hposz, by linarith, ?_⟩
      rw [hvec, zero_smul, zero_add]
      abel
    · by_cases hyz : y = z
      · subst hyz
        have hEq : hfin.toFinset = ({x, y} : Finset V3) := by
          ext w
          simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hEq] at hvec hone
        simp only [Finset.sum_insert (by simp [hxy] : ¬(x ∈ ({y} : Finset V3))),
          Finset.sum_singleton] at hvec hone
        refine ⟨f x, 0, f y, hposz, by linarith, ?_⟩
        rw [zero_smul, add_zero]
        exact hvec
      · have hfin2 : ((({x} ∪ {y, z} : Set V3)) : Set V3).Finite := by simp
        have hEq : hfin.toFinset = hfin2.toFinset := by
          ext w
          simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hEq] at hvec hone
        rw [sum_insert_pair_v hfin2 hxy hxz hyz] at hvec
        rw [sum_insert_pair_s hfin2 hxy hxz hyz] at hone
        exact ⟨f x, f y, f z, hposz, by linarith, hvec⟩

/-- HOL `NOT_INTERSECTION_BWT_AFF_GTS` (local_lemmas.hl:5295).  NEEDS
(B5 audit 2026-10-10): `NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT` (orbit side);
`NOT_COLL_RHONODE_SND_POINT` (closed by the B5 wave),
`LOCAL_FAN_CHARACTER_OF_RHO_NODE2` (purified), HOL `Fan.th3a`
(≈ `sum4_azim_fan` kit, available). -/
theorem NOT_INTERSECTION_BWT_AFF_GTS (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) ∩
      affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) = ∅ := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12) on the HOL route
  -- (5295): a common point x has barycentric expansions over {0, v, ρ w} and
  -- {0, v, ρ v} (la5_affGt212_extract, positive gt-coefficients); pairing the
  -- equal sums via FOR_AFF_GT_NOT_INTERSECTION exhibits ρ w = combo of
  -- {0, v, ρ v} with positive ρ v-coefficient t3'/t3, i.e. ρ^[i+1] v ∈
  -- affGt {0, v} {ρ v} after w = ρ^[i] v — against NEXT_OPOSITE.
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlun : lunar_p2 v w V E := hl
  have hVne0 : ∀ z : V3, z ∈ V → z ≠ 0 := FAN_IMP_V_DIFF (la5_FAN_of_localFan hlo)
  have hvV : v ∈ V := hl.2.1 (Set.mem_insert v ({w} : Set V3))
  obtain ⟨i, hiV, -, hnmem⟩ := NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT h hlun
  by_contra hne
  obtain ⟨x, hx1, hx2⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨t1', t2', t3', ht3', hsum', hxw⟩ := la5_affGt212_extract hx1
  obtain ⟨t1, t2, t3, ht3, hsum, hxv2⟩ := la5_affGt212_extract hx2
  have heq : t1' • (0:V3) + t2' • v + t3' • rhoNode1_p2 FF w
      = t1 • (0:V3) + t2 • v + t3 • rhoNode1_p2 FF v := hxw.symm.trans hxv2
  obtain ⟨hrw, -, hcoeff⟩ := FOR_AFF_GT_NOT_INTERSECTION
    (x := (0:V3)) (y := v) (u := rhoNode1_p2 FF w) (v := rhoNode1_p2 FF v)
    (a1 := t1') (b1 := t2') (t := t3') (a2 := t1) (b2 := t2) (tt := t3)
    heq ht3' ht3 hsum' hsum
  have hrhow : rhoNode1_p2 FF w = (rhoNode1_p2 FF)^[i + 1] v := by
    rw [hiV]
    exact (Function.iterate_succ_apply' (rhoNode1_p2 FF) i v).symm
  refine hnmem (hrhow ▸ ?_)
  refine (affGt_pair_iff (v0 := (0:V3)) (v1 := v) (x := rhoNode1_p2 FF v)
    (y := rhoNode1_p2 FF w) (Ne.symm (hVne0 v hvV))
    (fun hcon => hVne0 (rhoNode1_p2 FF v)
      (LOCAL_FAN_ITER_RHO_NODE_IN_V hlo hvV 1) hcon)
    (LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV).1).mpr
    ⟨t3 / t3', hcoeff, (t2 - t2') / t3', ?_⟩
  rw [hrw, sub_zero, sub_zero]
  module

/-- HOL `LUNAR_COMM` (local_lemmas.hl:5322). -/
theorem LUNAR_COMM (v w : V3) (V : Set V3) (E : Set (Set V3)) :
    lunar_p2 v w V E ↔ lunar_p2 w v V E := by
  unfold lunar_p2
  constructor <;> intro h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hset : ({w, v} : Set V3) = {v, w} := by ext z; simp; tauto
    have hc : ({0, w, v} : Set V3) = {0, v, w} := by ext z; simp; tauto
    exact ⟨h1, by rw [hset]; exact h2, h3.symm, by rw [hc]; exact h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hset : ({v, w} : Set V3) = {w, v} := by ext z; simp; tauto
    have hc : ({0, v, w} : Set V3) = {0, w, v} := by ext z; simp; tauto
    exact ⟨h1, by rw [hset]; exact h2, h3.symm, by rw [hc]; exact h4⟩


end Kepler.Text
