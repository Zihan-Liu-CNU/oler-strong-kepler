module

public import Kepler.Text.Local.LocalFan.Localization
public import Kepler.Text.Local.LocalFan.WrgcvdrCizmrrh
public import Kepler.Text.Fan.TopologyFan

@[expose] public section

/-!
# Local Fan Orbit Kit and Plane Orientation (`local_lemmas.hl` Part 1)

Port of the foundational local-fan orbit, collinearity, coplanarity, and
cyclic-set orientation lemmas from Flyspeck `local/local_lemmas.hl`:
* `epsilonFixed`, `Affsign_convex`, `collinear_triple_iff`.
* `LOCAL_FAN_IMP_IN_V`, `LOCAL_FAN_RHO_NODE_PROS`, `COLLINEAR_CROSS_0`,
  `COPLANAR_IFF_CROSS_DOT`, `LOCAL_FAN_CHARACTER_OF_RHO_NODE`.
* `LOCAL_FAN_ORBIT_MAP_V`, `LOCAL_FAN_IMP_CYCLIC_SET`,
  `RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT`, `AZIM_RANGE`, `MIXED_PROD_POS_IMP_RANGE_AZIM`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Port support (not in HL) -/

/-- `Classical.epsilon` collapse when the predicate holds at one point only
(rendering HOL `(@w. P w)` under a uniqueness hypothesis). -/
theorem epsilonFixed {α : Type*} [Nonempty α] {p : α → Prop} {a : α} (hpa : p a)
    (huniq : ∀ y, p y → y = a) : Classical.epsilon p = a := by
  by_contra hne
  exact hne (huniq _ (Classical.epsilon_spec ⟨a, hpa⟩))

/-- Port support: the non-negative `Affsign` body-set is convex (the
implicit convexity of HOL `aff_ge` / `conv` cones). -/
theorem Affsign_convex {s t : Set V3} :
    Convex ℝ {v : V3 | Affsign (fun x : ℝ => 0 ≤ x) s t v} := by
  intro a ha b hb m n hm hn hmn
  obtain ⟨f1, h1, hv1, hs1, hsum1⟩ := ha
  obtain ⟨f2, h2, hv2, hs2, hsum2⟩ := hb
  have hEq : h1.toFinset = h2.toFinset := by
    ext w; simp [Set.Finite.mem_toFinset]
  have hv2' : b = ∑ w ∈ h1.toFinset, f2 w • w := by rw [hv2, hEq]
  have hsum2' : ∑ w ∈ h1.toFinset, f2 w = 1 := by rw [← hEq]; exact hsum2
  refine ⟨fun w => m * f1 w + n * f2 w, h1, ?_, ?_, ?_⟩
  · rw [hv1, hv2', Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
  · intro w hw
    have h1w : 0 ≤ f1 w := hs1 w hw
    have h2w : 0 ≤ f2 w := hs2 w hw
    nlinarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, hsum2']
    simpa using hmn

/-- Port support: collinearity of a triple through the second point
(`u` on the line `xv`, or the degenerate first-two-points case). -/
theorem collinear_triple_iff {x v u : V3} :
    Collinear ℝ ({x, v, u} : Set V3) ↔ u ∈ affineSpan ℝ ({x, v} : Set V3) ∨ x = v := by
  constructor
  · intro hcol
    obtain ⟨p₀, r, hr⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
    obtain ⟨a, ha⟩ := hr x (by simp)
    obtain ⟨b, hb⟩ := hr v (by simp)
    obtain ⟨c, hc⟩ := hr u (by simp)
    simp only [vadd_eq_add] at ha hb hc
    rcases eq_or_ne x v with hx | hx
    · exact Or.inr hx
    · have hba : b - a ≠ 0 := by
        intro h0
        apply hx
        have h2 : x - v = 0 := by
          rw [ha, hb, sub_eq_zero.mp h0]
          abel
        exact sub_eq_zero.mp h2
      refine Or.inl (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(c - a) / (b - a), ?_⟩)
      have hsub : v - x = (b - a) • r := by rw [hb, ha]; module
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      rw [hsub, smul_smul, div_mul_cancel₀ _ hba, ha, hc]
      module
  · intro h
    rcases h with hmem | hx
    · refine ((collinear_insert_of_mem_affineSpan_pair (p₁ := u) (p₂ := x)
        (p₃ := v) hmem).subset ?_)
      intro z hz; simp at hz ⊢; tauto
    · rw [hx]
      simpa using collinear_pair ℝ v u


/-! ## HL lines 46-533: local-fan structure kit and FAN darts -/

/-- HOL `LOCAL_FAN_IMP_IN_V` (local_lemmas.hl:46). The HL conclusion
`x IN V /\ y IN V` is a dart statement (elements of `FF` are darts; the
HOL proof transports via `face H x SUBSET dart H` + `UNIONS E SUBSET V`;
cf. `LOCAL_FAN_IMP_IN_V2` below). -/
theorem LOCAL_FAN_IMP_IN_V (h : localFan_p2 V E FF) {d1 d2 : V3 × V3}
    (hd1 : d1 ∈ FF) (hd2 : d2 ∈ FF) :
    d1.1 ∈ V ∧ d1.2 ∈ V ∧ d2.1 ∈ V ∧ d2.2 ∈ V := by
  obtain ⟨HS, hd, -, -, -, hfan, ⟨x, hx, hFx⟩, -⟩ := h
  have hfaceSub := HS.face_subset_darts hx
  have hmem : ∀ z : V3 × V3, z ∈ FF → z ∈ dartsOfHyp_p2 E V := by
    intro z hz
    rw [hFx] at hz
    rw [← hd]
    exact hfaceSub hz
  have hV : ∀ z : V3 × V3, z ∈ dartsOfHyp_p2 E V → z.1 ∈ V ∧ z.2 ∈ V := by
    intro z hz
    have hEsub : (⋃₀ E) ⊆ V := hfan.1
    rcases Set.mem_or_mem_of_mem_union (show z ∈ (ordPairs_p2 E ∪ selfPairs_p2 E V) from hz) with
      ho | hs
    · exact ⟨(Set.subset_sUnion_of_mem ho).trans hEsub (Set.mem_insert z.1 ({z.2} : Set V3)),
        (Set.subset_sUnion_of_mem ho).trans hEsub (Set.mem_insert_of_mem z.1 rfl)⟩
    · exact ⟨hs.2.1, by rw [← hs.1]; exact hs.2.1⟩
  have e1 := hV d1 (hmem d1 hd1)
  have e2 := hV d2 (hmem d2 hd2)
  exact ⟨e1.1, e1.2, e2.1, e2.2⟩

/-- HOL `LOCAL_FAN_RHO_NODE_PROS` (local_lemmas.hl:69): the rho-node maps
`V` onto successor darts, and every dart is `(FST x, rho_node1 FF (FST x))`. -/
theorem LOCAL_FAN_RHO_NODE_PROS (h : localFan_p2 V E FF) :
    (∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF) ∧
      ∀ x ∈ FF, x = (x.1, rhoNode1_p2 FF x.1) := by
  -- B5 free-cascade wave (2026-10-10): WRGCVDR_BIJ (LocalAuto2) went real in
  -- the LA2 p2-mirror wave (`454b9479`); this 15-line derivation was queued in
  -- docs/la3-wrgcvdr-handoff.md ("LOCAL_FAN_RHO_NODE_PROS 仅 15 行可导").
  obtain ⟨hmap, hinj, hsurj⟩ := WRGCVDR_BIJ h
  have hleft : ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF := by
    intro x hx
    obtain ⟨d, hd, hfd⟩ := hsurj hx
    have hdeq : (x, d.2) = d := Prod.ext hfd.symm rfl
    have hmemFF : (x, d.2) ∈ FF := by
      rw [hdeq]
      exact hd
    exact Classical.epsilon_spec (p := fun w => (x, w) ∈ FF) ⟨d.2, hmemFF⟩
  refine ⟨hleft, ?_⟩
  intro d hd
  have hsucc : (d.1, rhoNode1_p2 FF d.1) ∈ FF := hleft d.1 (hmap hd)
  exact (hinj hsucc hd rfl).symm

/-- HOL `ORTHONORMAL_CYCLIC` (local_lemmas.hl:106): a finite set lying in
the hyperplane through 0 perpendicular to `x - y`, disjoint from
`affine hull {x,y}`, is `cyclic_set U x y`. -/
theorem ORTHONORMAL_CYCLIC {x y : V3} {U : Set V3} (hxy : ¬(x = y))
    (hfin : U.Finite)
    (hdot : ∀ u1 ∈ U, ∀ u2 ∈ U, (u1 - u2) ⬝ᵥ (x - y) = 0)
    (hinter : U ∩ affineSpan ℝ ({x, y} : Set V3) = ∅) :
    cyclicSet_p3 U x y := by
  refine ⟨hxy, hfin, ?_, hinter⟩
  intro p hp q hq h hpq
  have hx' : ((x : V3) : Fin 3 → ℝ) - ((y : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro h0
    exact hxy (sub_eq_zero.mp (WithLp.ofLp_injective 2 (by
      rw [WithLp.ofLp_sub 2, WithLp.ofLp_zero 2]
      exact h0)))
  have hnorm : (((x : V3) : Fin 3 → ℝ) - ((y : V3) : Fin 3 → ℝ)) ⬝ᵥ
      (((x : V3) : Fin 3 → ℝ) - ((y : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro h0
    exact hx' (dotProduct_self_eq_zero.mp h0)
  have h1 : (p - q) ⬝ᵥ (x - y) = 0 := hdot p hp q hq
  rw [hpq, WithLp.ofLp_smul 2, WithLp.ofLp_sub 2, dotProduct_comm,
    dotProduct_smul, smul_eq_mul] at h1
  rcases mul_eq_zero.mp h1 with h0 | h0
  · rw [h0, zero_smul, sub_eq_zero] at hpq
    exact hpq
  · exact absurd h0 hnorm

/-- HOL `FAN_SINGLETON_V_DARTS` (local_lemmas.hl:126). -/
theorem FAN_SINGLETON_V_DARTS {v : V3} (hfan : FAN 0 V E) (hV : V = {v}) :
    dartsOfHyp_p2 E V = ({(v, v)} : Set (V3 × V3)) := by
  have hEsub : (⋃₀ E) ⊆ V := hfan.1
  have hEE : EE_p2 v E = ∅ := by
    ext w
    simp only [EE_p2, Set.mem_setOf_eq, Set.mem_singleton_iff,
      Set.mem_empty_iff_false]
    constructor
    · intro hw
      exfalso
      have h2 : ({v, w} : Set V3) ⊆ V := (Set.subset_sUnion_of_mem hw).trans hEsub
      have hwV : w ∈ V := h2 (Set.mem_insert_of_mem v rfl)
      have hwv : w = v := by rw [hV] at hwV; exact hwV
      rw [hwv] at hw
      obtain ⟨hf, hc⟩ := hfan.2.1 _ hw
      have h3 : hf.toFinset = ({v} : Finset V3) := by
        ext z
        simp [Set.Finite.mem_toFinset]
      rw [h3] at hc
      simp at hc
    · intro h; exact absurd h (by simp)
  ext d
  constructor
  · intro hd
    rcases Set.mem_or_mem_of_mem_union
      (show d ∈ (ordPairs_p2 E ∪ selfPairs_p2 E V) from hd) with ho | hs
    · have h2 : ({d.1, d.2} : Set V3) ⊆ V := (Set.subset_sUnion_of_mem ho).trans hEsub
      have hde : d = (d.1, d.2) := Prod.mk.eta
      have hd1' : d.1 ∈ V := h2 (Set.mem_insert d.1 ({d.2} : Set V3))
      have hd2' : d.2 ∈ V := h2 (Set.mem_insert_of_mem d.1 rfl)
      have hd1 : d.1 = v := by rw [hV] at hd1'; exact hd1'
      have hd2 : d.2 = v := by rw [hV] at hd2'; exact hd2'
      rw [hde, hd1, hd2]
      simp
    · have hde : d = (d.1, d.2) := Prod.mk.eta
      have h3 : d.1 = d.2 ∧ d.1 ∈ V ∧ EE_p2 d.1 E = ∅ := hs
      have hdd1 : d.1 ∈ V := h3.2.1
      have hdv : d.1 = v := by rw [hV] at hdd1; exact hdd1
      rw [hde, ← h3.1, hdv]
      simp
  · intro hd
    rw [hd]
    exact Or.inr ⟨rfl, by rw [hV]; simp, hEE⟩

/-- HOL `FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS` (local_lemmas.hl:154). -/
theorem FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS (hfan : FAN 0 V E) {y : V3 × V3}
    (hy : y ∈ dartsOfHyp_p2 E V) : (y.1 = y.2 ↔ y ∈ selfPairs_p2 E V) := by
  constructor
  · intro h
    rcases Set.mem_or_mem_of_mem_union
      (show y ∈ (ordPairs_p2 E ∪ selfPairs_p2 E V) from hy) with ho | hs
    · exfalso
      obtain ⟨hf, hc⟩ := hfan.2.1 _ ho
      have h1 : ({y.1, y.2} : Set V3) = ({y.1} : Set V3) := by
        simp [← h]
      have h2 : hf.toFinset = ({y.1} : Finset V3) := by
        ext z
        simp [← h, Set.Finite.mem_toFinset]
      rw [h2] at hc
      simp at hc
    · exact hs
  · intro h
    exact h.1

/-- HOL `FAN_FST_EQ_SND_SUPPER_EQ` (local_lemmas.hl:171): a self-pair dart
is fixed by `ee_of_hyp`, `nn_of_hyp` and `ff_of_hyp`. -/
theorem FAN_FST_EQ_SND_SUPPER_EQ (hfan : FAN 0 V E) {y : V3 × V3}
    (hy : y.1 = y.2) :
    eeOfHyp_p2 0 V E y = y ∧ nnOfHyp_p2 0 V E y = y ∧ ffOfHyp_p2 0 V E y = y := by
  obtain ⟨y1, y2⟩ := y
  have hy' : y1 = y2 := hy
  have hEEself : (y1, y2) ∈ dartsOfHyp_p2 E V → EE_p2 y1 E = ∅ := fun hd =>
    ((FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS hfan hd).mp hy').2.2
  by_cases hd : (y1, y2) ∈ dartsOfHyp_p2 E V
  · have h1 : EE_p2 y1 E = ∅ := hEEself hd
    have h2 : EE_p2 y2 E = ∅ := by rw [← hy']; exact h1
    have h3 : azimCycle_p2 (EE_p2 y1 E) 0 y1 y2 = y2 := by
      rw [h1]
      exact if_pos (by simp)
    unfold eeOfHyp_p2 nnOfHyp_p2 ffOfHyp_p2
    refine ⟨?_, ?_, ?_⟩
    · rw [if_pos hd, hy']
    · rw [if_pos hd, h3, hy']
    · rw [if_pos hd, hy', h2]
      simp [ivsAzimCycle_p2]
  · unfold eeOfHyp_p2 nnOfHyp_p2 ffOfHyp_p2
    exact ⟨if_neg hd, if_neg hd, if_neg hd⟩

/-- Lane support (LA5): the `FAN 0 V E` component of a local fan. -/
theorem la5_FAN_of_localFan (h : localFan_p2 V E FF) : FAN 0 V E := by
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h
  exact hfan

/-- Lane support (LA5): a local-fan face is contained in the dart set. -/
theorem la5_FF_subset_darts (h : localFan_p2 V E FF) :
    FF ⊆ dartsOfHyp_p2 E V := by
  obtain ⟨HS, hd, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
  have hsub := HS.face_subset_darts hx
  intro d hdF
  rw [hFx] at hdF
  rw [← hd]
  exact hsub hdF

/-- Lane support (LA5): both endpoints of a dart lie in `V`. -/
theorem la5_dart_mem_V (hfan : FAN 0 V E) {d : V3 × V3}
    (hd : d ∈ dartsOfHyp_p2 E V) : d.1 ∈ V ∧ d.2 ∈ V := by
  have hEsub : (⋃₀ E) ⊆ V := hfan.1
  rcases Set.mem_or_mem_of_mem_union (show d ∈ (ordPairs_p2 E ∪ selfPairs_p2 E V) from hd) with
    ho | hs
  · exact ⟨(Set.subset_sUnion_of_mem ho).trans hEsub (Set.mem_insert d.1 ({d.2} : Set V3)),
      (Set.subset_sUnion_of_mem ho).trans hEsub (Set.mem_insert_of_mem d.1 rfl)⟩
  · exact ⟨hs.2.1, by rw [← hs.1]; exact hs.2.1⟩

/-- Lane support (LA5): a local-fan face is never a singleton (cardinality
engine: `dih2k` forces `CARD dart = 2 * CARD FF`). -/
private theorem la5_not_face_card_one (h : localFan_p2 V E FF) (h1 : FF.ncard = 1) :
    False := by
  have hsub0 := la5_FF_subset_darts h
  obtain ⟨HS, hd, h2, h3, h4, hfan, ⟨x, hx, hFx⟩, hdih⟩ := h
  have hsub : FF ⊆ (↑HS.darts : Set (V3 × V3)) := by
    intro z hz
    rw [hd]
    exact hsub0 hz
  have hfin : FF.Finite := (HS.darts.finite_toSet).subset hsub
  have hne0 : ∃ e, e ∈ FF := by
    by_contra h0
    push_neg at h0
    rw [Set.eq_empty_iff_forall_notMem.mpr h0, Set.ncard_empty] at h1
    norm_num at h1
  obtain ⟨e, heF⟩ := hne0
  have he : FF = {e} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨heF, ?_⟩
    intro z hz
    by_contra hne
    have hsub2 : ({e, z} : Set (V3 × V3)) ⊆ FF := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with h | h
      · exact h ▸ heF
      · exact h ▸ hz
    have h2c : ({e, z} : Set (V3 × V3)).ncard = 2 := Set.ncard_pair (fun h => hne h.symm)
    have hle := Set.ncard_le_ncard hsub2 hfin
    rw [h2c] at hle
    omega
  have hcard2 : HS.darts.card = 2 := by rw [hdih.1, h1]
  have heD : e ∈ (↑HS.darts : Set (V3 × V3)) := hsub (by rw [he]; simp)
  have hmem : e ∈ dartsOfHyp_p2 E V := by rw [← hd]; exact heD
  have hfx : e ∈ HS.face x := by rw [← hFx, he]; simp
  obtain ⟨m, hm⟩ := hfx
  rcases eq_or_ne e.1 e.2 with hself | hne2
  · have hfixF : (HS.faceMap : V3 × V3 → V3 × V3) e = e := by
      rw [h4]; exact (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.2
    have hfixN : (HS.nodeMap : V3 × V3 → V3 × V3) e = e := by
      rw [h3]; exact (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.1
    have hfaceE1 : HS.face e = {e} := orbitMap_eq_singleton hfixF
    have hunion := hdih.2.1 e heD
    rw [hfaceE1, Set.image_singleton, hfixN, Set.union_self] at hunion
    rw [← Set.ncard_coe_finset, hunion] at hcard2
    simp at hcard2
  · have hfe : (ffOfHyp_p2 0 V E e).1 = e.2 := by
      simp only [ffOfHyp_p2, if_pos hmem]
    have hfaceE : (HS.faceMap : V3 × V3 → V3 × V3) e ∈ HS.face x := by
      refine ⟨m + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hm]
    rw [← hFx, he] at hfaceE
    have hfixed : (HS.faceMap : V3 × V3 → V3 × V3) e = e := by
      simpa using hfaceE
    rw [h4] at hfixed
    refine hne2 ?_
    have hff := congrArg Prod.fst hfixed
    rw [hfe] at hff
    exact hff.symm

/-- Lane support (LA5): a self-pair dart inside the face collapses the face
to a singleton. -/
private theorem la5_face_singleton_of_mem_self {d : V3 × V3} (h : localFan_p2 V E FF)
    (hdF : d ∈ FF) (hself : d.1 = d.2) : FF = {d} := by
  obtain ⟨HS, hd, -, -, h4, hfan, ⟨x, hx, hFx⟩, -⟩ := h
  have hsub := HS.face_subset_darts hx
  have hdD : d ∈ (↑HS.darts : Set (V3 × V3)) := by
    rw [hFx] at hdF
    exact hsub hdF
  have hmem : d ∈ dartsOfHyp_p2 E V := by rw [← hd]; exact hdD
  have hfixD : (HS.faceMap : V3 × V3 → V3 × V3) d = d := by
    rw [h4]; exact (FAN_FST_EQ_SND_SUPPER_EQ hfan hself).2.2
  have hpow : ∀ n : ℕ, ((HS.faceMap : Equiv.Perm (V3 × V3)) ^ n) d = d := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Equiv.Perm.mul_apply, hfixD, ih]
  obtain ⟨m, hm⟩ := by rw [hFx] at hdF; exact hdF
  have hxd : x = d := Equiv.injective (HS.faceMap ^ m) (hm.trans (hpow m).symm)
  rw [hFx, hxd]
  show orbitMap (HS.faceMap : Equiv.Perm (V3 × V3)) d = ({d} : Set (V3 × V3))
  exact orbitMap_eq_singleton hfixD

/-- Lane support (LA5): transport of vanishing through the `V3` /
`Fin 3 → ℝ` type synonym. -/
theorem la5_toLp_eq_zero {f : Fin 3 → ℝ} : (WithLp.toLp 2 f : V3) = 0 ↔ f = 0 := by
  constructor
  · intro h
    simpa [WithLp.ofLp_toLp, WithLp.ofLp_zero] using
      congrArg (fun w : V3 => (w : Fin 3 → ℝ)) h
  · intro h
    subst h
    rfl

/-- Lane support (LA5): scalar multiplication transports through the type
synonym. -/
theorem la5_coe_smul (t : ℝ) (a : V3) :
    ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

/-- Lane support (LA5): `Set.range ![p, q, r]` is the three-point set. -/
private theorem la5_range3 {p q r : V3} :
    (Set.range ![p, q, r] : Set V3) = ({p, q, r} : Set V3) := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro hw
    rcases Set.mem_insert_iff.mp hw with rfl | h
    · exact ⟨0, rfl⟩
    rcases Set.mem_insert_iff.mp h with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- HOL `COLLINEAR_CROSS_0` (local_lemmas.hl:190). Cross rendered via
`crossProduct` and the `WithLp.toLp` idiom. -/
theorem COLLINEAR_CROSS_0 {x y z : V3} :
    Collinear ℝ ({x, y, z} : Set V3) ↔
      (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) = 0 := by
  constructor
  · intro hcol
    rcases collinear_triple_iff.mp hcol with hmem | hxy
    · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
      have hz : (z - x : V3) = t • ((y - x : V3)) := by
        rw [← ht]
        simp [AffineMap.lineMap_apply]
      have hz' : ((z - x : V3) : Fin 3 → ℝ) = t • ((y - x : V3) : Fin 3 → ℝ) :=
        congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hz
      rw [hz', map_smul, cross_self, smul_zero]
      exact la5_toLp_eq_zero.mpr rfl
    · rw [hxy]
      simp
  · intro h0
    have h0' : (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) = 0 := la5_toLp_eq_zero.mp h0
    rcases eq_or_ne x y with hxy | hxy
    · exact collinear_triple_iff.mpr (Or.inr hxy)
    · refine collinear_triple_iff.mpr (Or.inl ?_)
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      have hvy : ((y - x : V3) : Fin 3 → ℝ) ≠ 0 := by
        intro h
        rw [WithLp.ofLp_eq_zero] at h
        exact hxy (sub_eq_zero.mp h).symm
      have hnc : ¬((crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) ≠ 0) := fun hne => hne h0'
      have hLI : ¬ LinearIndependent ℝ ![((y - x : V3) : Fin 3 → ℝ),
          ((z - x : V3) : Fin 3 → ℝ)] :=
        crossProduct_ne_zero_iff_linearIndependent.not.mp hnc
      have hdep : ∃ a : ℝ, ((z - x : V3) : Fin 3 → ℝ) = a • ((y - x : V3) : Fin 3 → ℝ) := by
        by_contra hdep
        push Not at hdep
        exact hLI ((LinearIndependent.pair_iff' hvy).mpr fun a hne => hdep a hne.symm)
      obtain ⟨a, ha⟩ := hdep
      have hz2 : (z : V3) - x = a • ((y : V3) - x) :=
        WithLp.ofLp_injective 2 (ha.trans (la5_coe_smul a ((y : V3) - x)).symm)
      refine ⟨a, ?_⟩
      have hz3 : (z : V3) = x + ((z : V3) - x) := by
        abel
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      rw [hz3, hz2]
      module

/-- HOL `DET_CROSS` (local_lemmas.hl:198). -/
theorem DET_CROSS (x y z : V3) :
    Matrix.det (Matrix.of fun i j => (![x, y, z] : Fin 3 → V3) i j) =
      (crossProduct ((x : V3) : Fin 3 → ℝ) ((y : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((z : V3) : Fin 3 → ℝ) := by
  rw [dotProduct_comm, triple_product_permutation (z : Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (y : Fin 3 → ℝ)]
  exact (triple_product_eq_det (x : Fin 3 → ℝ) (y : Fin 3 → ℝ) (z : Fin 3 → ℝ)).symm

/-- Lane support (LA5): evaluation of the three-element vector at the
indices 0, 1, 2 (rfl-transports for `simp only`). -/
private theorem la5_cons_val_zero' {α : Type*} (u v w : α) :
    (![u, v, w] : Fin 3 → α) 0 = u := rfl

private theorem la5_cons_val_one' {α : Type*} (u v w : α) :
    (![u, v, w] : Fin 3 → α) 1 = v := rfl

private theorem la5_cons_val_two {α : Type*} (u v w : α) :
    (![u, v, w] : Fin 3 → α) 2 = w := rfl

/-- Lane support (LA5): three linearly independent vectors span (in any
3-dimensional real module). -/
private theorem la5_span3 {M : Type*} [AddCommGroup M] [Module ℝ M]
    (h3 : Fintype.card (Fin 3) = Module.finrank ℝ M) {p q n u : M}
    (hLI : LinearIndependent ℝ ![p, q, n]) :
    ∃ a1 a2 a3 : ℝ, u = a1 • p + a2 • q + a3 • n := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ M := h3
  let b := basisOfLinearIndependentOfCardEqFinrank hLI hcard
  have hcoe : ⇑b = ![p, q, n] := coe_basisOfLinearIndependentOfCardEqFinrank _ hcard
  have hsum0 := b.sum_repr u
  rw [hcoe] at hsum0
  simp [Fin.sum_univ_three] at hsum0
  refine ⟨b.repr u 0, b.repr u 1, b.repr u 2, hsum0.symm⟩

/-- Lane support (LA5): non-collinearity of `{x, y, z}` gives linear
independence of the two difference vectors (Pi level). -/
private theorem la5_notcollinear_li {x y z : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    LinearIndependent ℝ ![((y - x : V3) : Fin 3 → ℝ), ((z - x : V3) : Fin 3 → ℝ)] := by
  have hne : ¬((crossProduct ((y - x : V3) : Fin 3 → ℝ)
      ((z - x : V3) : Fin 3 → ℝ)) = 0) := fun h =>
    hcol ((COLLINEAR_CROSS_0 (x := x) (y := y) (z := z)).mpr
      (la5_toLp_eq_zero.mpr h))
  exact crossProduct_ne_zero_iff_linearIndependent.mp hne

/-- Lane support (LA5): a point in the affine hull of four coplanar points
whose first three are non-collinear lies on the difference span. -/
theorem la5_coplanar_diff_span {x y z t : V3}
    (hcop : Coplanar ({x, y, z, t} : Set V3))
    (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    (t - x : V3) ∈ Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  have hLI := la5_notcollinear_li hcol
  obtain ⟨u, v, w, hsub⟩ := hcop
  have hxK : x ∈ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) := hsub (by simp)
  have hyK : y ∈ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) := hsub (by simp)
  have htK : t ∈ (affineSpan ℝ ({u, v, w} : Set V3) : Set V3) := hsub (by simp)
  have hp : (y - x : V3) ∈ (affineSpan ℝ ({u, v, w} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction hyK hxK
  have hq : (z - x : V3) ∈ (affineSpan ℝ ({u, v, w} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction (hsub (by simp)) hxK
  have hr : (t - x : V3) ∈ (affineSpan ℝ ({u, v, w} : Set V3)).direction :=
    AffineSubspace.vsub_mem_direction htK hxK
  have hLIV3 : LinearIndependent ℝ ![(y - x : V3), (z - x : V3)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hPi : (∑ j, g j • ((![((y - x : V3) : Fin 3 → ℝ), ((z - x : V3) : Fin 3 → ℝ)] :
        Fin 2 → (Fin 3 → ℝ)) j)) = 0 := by
      simpa using congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hg
    exact Fintype.linearIndependent_iff.mp hLI g hPi i
  have hset : (Set.range ![y - x, z - x] : Set V3) = ({y - x, z - x} : Set V3) := by
    ext s
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro hs
      rcases Set.mem_insert_iff.mp hs with rfl | hs
      · exact ⟨0, rfl⟩
      · exact ⟨1, by simpa using (Set.mem_singleton_iff.mp hs).symm⟩
  have hf2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![y - x, z - x] : Set V3)) = 2 := by
    have := finrank_span_eq_card (R := ℝ) (M := V3) hLIV3
    simpa using this
  have hvs : vectorSpan ℝ ({u, v, w} : Set V3)
      = vectorSpan ℝ (Set.range ![u, v, w] : Set V3) := by
    rw [la5_range3]
  have hfrK : Module.finrank ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction ≤ 2 := by
    rw [direction_affineSpan, hvs]
    exact finrank_vectorSpan_range_le ℝ ![u, v, w] (by norm_num)
  haveI hfdK : FiniteDimensional ℝ (affineSpan ℝ ({u, v, w} : Set V3)).direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  have hle : Submodule.span ℝ (Set.range ![y - x, z - x] : Set V3)
      ≤ (affineSpan ℝ ({u, v, w} : Set V3)).direction := by
    rw [Submodule.span_le, hset]
    rintro s (rfl | rfl)
    · exact hp
    · exact hq
  have hEq : Submodule.span ℝ ({y - x, z - x} : Set V3)
      = (affineSpan ℝ ({u, v, w} : Set V3)).direction := by
    rw [← hset]
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hfrK.trans hf2.ge))
  exact hEq ▸ hr

/-- HOL `COPLANAR_IFF_CROSS_DOT` (local_lemmas.hl:203). -/
theorem COPLANAR_IFF_CROSS_DOT {x y z t : V3} :
    Coplanar ({x, y, z, t} : Set V3) ↔
      (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (t - x) = 0 := by
  constructor
  · intro hcop
    by_cases hcol : Collinear ℝ ({x, y, z} : Set V3)
    · have hz := (COLLINEAR_CROSS_0 (x := x) (y := y) (z := z)).mp hcol
      rw [hz]
      simp
    · have hmem := la5_coplanar_diff_span hcop hcol
      obtain ⟨a, b, hrab⟩ := Submodule.mem_span_pair.mp hmem
      have hrabPi : ((t : V3) : Fin 3 → ℝ) - ((x : V3) : Fin 3 → ℝ)
          = a • (((y - x : V3) : Fin 3 → ℝ)) + b • (((z - x : V3) : Fin 3 → ℝ)) :=
        (congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hrab).symm
      have hd1 : (crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((y - x : V3) : Fin 3 → ℝ) = 0 :=
        (dotProduct_comm _ _).trans (dot_self_cross _ _)
      have hd2 : (crossProduct ((y - x : V3) : Fin 3 → ℝ) ((z - x : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((z - x : V3) : Fin 3 → ℝ) = 0 :=
        (dotProduct_comm _ _).trans (dot_cross_self _ _)
      rw [hrabPi, dotProduct_add, dotProduct_smul, dotProduct_smul, hd1, hd2]
      ring
  · intro h0
    have h0' : (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ ((t - x : V3) : Fin 3 → ℝ) = 0 := h0
    by_cases hcol : Collinear ℝ ({x, y, z} : Set V3)
    · rcases eq_or_ne x y with hxy | hxy
      · -- x = y: use the triple {x, z, t}
        refine ⟨x, z, t, ?_⟩
        intro s hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with hs | hs
        · rw [hs]; exact mem_affineSpan _ (by simp)
        rcases hs with hs | hs
        · rw [hs, ← hxy]; exact mem_affineSpan _ (by simp)
        rcases hs with hs | hs
        · rw [hs]; exact mem_affineSpan _ (by simp)
        · rw [hs]; exact mem_affineSpan _ (by simp)
      · -- x ≠ y: z lies on the line through x, y
        have hzmem : z ∈ affineSpan ℝ ({x, y} : Set V3) :=
          (collinear_triple_iff.mp hcol).resolve_right hxy
        refine ⟨x, y, t, ?_⟩
        intro s hs
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with hs | hs
        · rw [hs]; exact mem_affineSpan _ (by simp)
        rcases hs with hs | hs
        · rw [hs]; exact mem_affineSpan _ (by simp)
        rcases hs with hs | hs
        · rw [hs]
          have hsub2 : ({x, y} : Set V3) ⊆ ({x, y, t} : Set V3) := by
            intro p hp
            simp at hp ⊢
            tauto
          exact (affineSpan_mono ℝ hsub2) hzmem
        · rw [hs]; exact mem_affineSpan _ (by simp)
    · -- main case: decompose and kill the cross component
      have hLI2 := la5_notcollinear_li hcol
      have hpne : ((y - x : V3) : Fin 3 → ℝ) ≠ 0 := by
        intro hhp
        have h1 : (y - x : V3) = 0 :=
          WithLp.ofLp_injective 2 (by simpa using hhp)
        exact hcol (collinear_triple_iff.mpr (Or.inr (sub_eq_zero.mp h1).symm))
      have hncross : (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) ≠ 0 := by
        intro hc
        exact hcol ((COLLINEAR_CROSS_0 (x := x) (y := y) (z := z)).mpr
          (la5_toLp_eq_zero.mpr hc))
      have hdotn : ((y - x : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) = 0 := dot_self_cross _ _
      have hdotn2 : ((z - x : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) = 0 := dot_cross_self _ _
      have hnnpos : 0 < (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) := (dot_self_pos_iff _).mpr hncross
      have hLI3 : LinearIndependent ℝ ![((y - x : V3) : Fin 3 → ℝ),
          ((z - x : V3) : Fin 3 → ℝ), (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ))] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        simp only [Fin.sum_univ_three, la5_cons_val_zero', la5_cons_val_one',
          la5_cons_val_two] at hg
        have hd : (g 0 • (((y - x : V3) : Fin 3 → ℝ))
              + g 1 • (((z - x : V3) : Fin 3 → ℝ))
              + g 2 • (crossProduct ((y - x : V3) : Fin 3 → ℝ)
                ((z - x : V3) : Fin 3 → ℝ)))
            ⬝ᵥ (crossProduct ((y - x : V3) : Fin 3 → ℝ)
              ((z - x : V3) : Fin 3 → ℝ)) = 0 := by
          rw [hg, zero_dotProduct]
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
          smul_dotProduct] at hd
        simp only [hdotn, hdotn2, smul_zero, add_zero, zero_add] at hd
        have hgn : g 2 = 0 := by
          rcases smul_eq_zero.mp hd with h' | h'
          · exact h'
          · exact absurd h' hnnpos.ne'
        rw [hgn, zero_smul, add_zero] at hg
        have hsum2 : (∑ j, (fun j => g (Fin.castSucc j)) j •
            ((![((y - x : V3) : Fin 3 → ℝ), ((z - x : V3) : Fin 3 → ℝ)] :
              Fin 2 → (Fin 3 → ℝ)) j)) = 0 := by
          simpa using hg
        fin_cases i
        · exact Fintype.linearIndependent_iff.mp hLI2 (fun j => g (Fin.castSucc j))
            hsum2 ⟨0, by norm_num⟩
        · exact Fintype.linearIndependent_iff.mp hLI2 (fun j => g (Fin.castSucc j))
            hsum2 ⟨1, by norm_num⟩
        · exact hgn
      obtain ⟨a, b, c, hdecomp⟩ := la5_span3 (M := (Fin 3 → ℝ)) (by simp) hLI3
        (u := ((t - x : V3) : Fin 3 → ℝ))
      have hkey : c * ((crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ))) = 0 := by
        have h1 : (crossProduct ((y - x : V3) : Fin 3 → ℝ)
            ((z - x : V3) : Fin 3 → ℝ)) ⬝ᵥ ((t - x : V3) : Fin 3 → ℝ) = 0 := h0'
        rw [hdecomp, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
          dotProduct_smul, dotProduct_comm, dot_self_cross, dotProduct_comm,
          dot_cross_self] at h1
        simpa using h1
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp hkey with h' | h'
        · exact h'
        · exact absurd h' hnnpos.ne'
      rw [hc0, zero_smul, add_zero] at hdecomp
      refine ⟨x, y, z, ?_⟩
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs
      · rw [hs]; exact mem_affineSpan _ (by simp)
      rcases hs with hs | hs
      · rw [hs]; exact mem_affineSpan _ (by simp)
      rcases hs with hs | hs
      · rw [hs]; exact mem_affineSpan _ (by simp)
      · -- s = t
        rw [hs]
        have htx : (t : V3) - x = a • ((y : V3) - x) + b • ((z : V3) - x) := by
          refine WithLp.ofLp_injective 2 ?_
          rw [show (WithLp.ofLp (a • ((y : V3) - x) + b • ((z : V3) - x) : V3))
              = a • (((y : V3) - x : V3) : Fin 3 → ℝ)
                + b • (((z : V3) - x : V3) : Fin 3 → ℝ) from rfl]
          exact hdecomp
        have h1 : (t : V3) = x + (t - x) := by
          abel
        rw [h1, htx]
        have hyA : y -ᵥ x ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
          AffineSubspace.vsub_mem_direction (mem_affineSpan _ (by simp))
            (mem_affineSpan _ (by simp))
        have hzA : z -ᵥ x ∈ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
          AffineSubspace.vsub_mem_direction (mem_affineSpan _ (by simp))
            (mem_affineSpan _ (by simp))
        have hxM : x ∈ (affineSpan ℝ ({x, y, z} : Set V3) : Set V3) := mem_affineSpan _ (by simp)
        rw [add_comm x (a • ((y : V3) - x) + b • ((z : V3) - x))]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (((affineSpan ℝ ({x, y, z} : Set V3)).direction).add_mem
            (((affineSpan ℝ ({x, y, z} : Set V3)).direction).smul_mem a hyA)
            (((affineSpan ℝ ({x, y, z} : Set V3)).direction).smul_mem b hzA)) hxM

/-- HOL `CROSS_DOT_COPLANAR` (local_lemmas.hl:211). -/
theorem CROSS_DOT_COPLANAR {x y z : V3} :
    (WithLp.toLp 2 (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((y : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ z = 0 ↔
      Coplanar ({0, x, y, z} : Set V3) := by
  have h := COPLANAR_IFF_CROSS_DOT (x := (0:V3)) (y := x) (z := y) (t := z)
  have hbridge : ((WithLp.toLp 2 (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((y : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) ⬝ᵥ ((z : V3) : Fin 3 → ℝ) = 0 ↔
      ((WithLp.toLp 2 (crossProduct ((x - (0:V3) : V3) : Fin 3 → ℝ)
      ((y - (0:V3) : V3) : Fin 3 → ℝ)) : V3) : Fin 3 → ℝ) ⬝ᵥ
      ((z - (0:V3) : V3) : Fin 3 → ℝ) = 0 := by
    simp [sub_zero]
  exact hbridge.trans h.symm

/-- HOL `SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ` (local_lemmas.hl:219). -/
theorem SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ {a b c x y z : V3}
    (hsub : ({a, b, c} : Set V3) ⊆ affineSpan ℝ ({x, y, z} : Set V3))
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({x, y, z} : Set V3) = affineSpan ℝ ({a, b, c} : Set V3) := by
  have hAI : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  have hA2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ![a, b, c] : Set V3)) = 2 :=
    hAI.finrank_vectorSpan (by norm_num)
  have hK2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ![x, y, z] : Set V3)) ≤ 2 :=
    finrank_vectorSpan_range_le ℝ ![x, y, z] (by norm_num)
  have hAK : affineSpan ℝ ({a, b, c} : Set V3) ≤ affineSpan ℝ ({x, y, z} : Set V3) :=
    affineSpan_le.mpr hsub
  have hdirA : (affineSpan ℝ ({a, b, c} : Set V3)).direction
      = vectorSpan ℝ (Set.range ![a, b, c] : Set V3) := by
    rw [direction_affineSpan, ← la5_range3]
  have hdirK : (affineSpan ℝ ({x, y, z} : Set V3)).direction
      = vectorSpan ℝ (Set.range ![x, y, z] : Set V3) := by
    rw [direction_affineSpan, ← la5_range3]
  haveI hfdA : FiniteDimensional ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  haveI hfdK : FiniteDimensional ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.toFinite _)
  have hfdA2 : Module.finrank ℝ (affineSpan ℝ ({a, b, c} : Set V3)).direction = 2 := by
    rw [hdirA]
    exact hA2
  have hfdK2 : Module.finrank ℝ (affineSpan ℝ ({x, y, z} : Set V3)).direction ≤ 2 := by
    rw [hdirK]
    exact hK2
  have hdirEq : (affineSpan ℝ ({a, b, c} : Set V3)).direction
      = (affineSpan ℝ ({x, y, z} : Set V3)).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hAK)
      (le_antisymm (Submodule.finrank_mono (AffineSubspace.direction_le hAK))
        (hfdK2.trans hfdA2.ge))
  refine (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirEq ?_ hAK).symm
  rw [affineSpan_nonempty]
  exact ⟨a, by simp⟩

/-- HOL `THREE_NOT_COLL_DETER_PLANE` (local_lemmas.hl:258). -/
theorem THREE_NOT_COLL_DETER_PLANE {P : Set V3} {a b c : V3} (hP : plane_p2 P)
    (hsub : ({a, b, c} : Set V3) ⊆ P)
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set V3)) :
    affineSpan ℝ ({a, b, c} : Set V3) = P := by
  obtain ⟨u, v, w, hnc, hPdef⟩ := hP
  have hsub2 : ({a, b, c} : Set V3) ⊆ affineSpan ℝ ({u, v, w} : Set V3) := by
    rw [← hPdef]
    exact hsub
  have h := SUBSET_NOT_COLLINEAR_AFFINE_HULL_EQ (a := a) (b := b) (c := c) (x := u) (y := v)
    (z := w) hsub2 hcol
  rw [hPdef, h]

/-- HOL `LOCAL_FAN_NOT_V_SING` (local_lemmas.hl:266). -/
theorem LOCAL_FAN_NOT_V_SING (h : localFan_p2 V E FF) : ¬ ∃ v : V3, V = {v} := by
  rintro ⟨v, rfl⟩
  obtain ⟨HS, hd, -, -, -, hfan, -, hdih⟩ := h
  have hcard : HS.darts.card = 1 := by
    rw [← Set.ncard_coe_finset, hd, FAN_SINGLETON_V_DARTS hfan rfl]
    simp
  rw [hdih.1] at hcard
  omega

/-- HOL `LOCAL_FAN_NOT_SING_FF` (local_lemmas.hl:288). -/
theorem LOCAL_FAN_NOT_SING_FF (h : localFan_p2 V E FF) :
    ¬ ∃ x : V3 × V3, FF = {x} := by
  rintro ⟨d, rfl⟩
  exact la5_not_face_card_one h (by simp)

/-- HOL `LOCAL_FAN_IN_FF_DISTINCT` (local_lemmas.hl:309). -/
theorem LOCAL_FAN_IN_FF_DISTINCT (h : localFan_p2 V E FF) {d : V3 × V3}
    (hd : d ∈ FF) : d.1 ≠ d.2 := by
  intro hself
  have h1 : FF = {d} := la5_face_singleton_of_mem_self h hd hself
  exact la5_not_face_card_one h (by rw [h1]; simp)


/-- HOL `LOCAL_FAN_IN_FF_IN_ORD_PAIRS` (local_lemmas.hl:338). -/
theorem LOCAL_FAN_IN_FF_IN_ORD_PAIRS (h : localFan_p2 V E FF) {d : V3 × V3}
    (hd : d ∈ FF) : d ∈ ordPairs_p2 E := by
  have hdD : d ∈ dartsOfHyp_p2 E V := la5_FF_subset_darts h hd
  have hne := LOCAL_FAN_IN_FF_DISTINCT h hd
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h
  rcases Set.mem_or_mem_of_mem_union hdD with ho | hs
  · exact ho
  · exact absurd ((FAN_IN_DARTS_FST_EQ_SND_SELF_PAIRS hfan hdD).mpr hs) hne

/-- HOL `LOCAL_FAN_IN_FF_NOT_COLLINEAR` (local_lemmas.hl:364). -/
theorem LOCAL_FAN_IN_FF_NOT_COLLINEAR (h : localFan_p2 V E FF) {d : V3 × V3}
    (hd : d ∈ FF) : ¬ Collinear ℝ ({0, d.1, d.2} : Set V3) := by
  have hE := LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hd
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h
  exact hfan.2.2.2.2.1 _ hE

/-- HOL `LOCAL_FAN_CHARACTER_OF_RHO_NODE` (local_lemmas.hl:377). -/
theorem LOCAL_FAN_CHARACTER_OF_RHO_NODE (h : localFan_p2 V E FF) {v : V3}
    (hv : v ∈ V) :
    rhoNode1_p2 FF v ≠ v ∧ (v, rhoNode1_p2 FF v) ∈ ordPairs_p2 E ∧
      ¬ Collinear ℝ ({0, v, rhoNode1_p2 FF v} : Set V3) := by
  -- B5 free-cascade wave: HOL route (local_lemmas.hl:377) — the dart
  -- `(v, rho v)` comes from LOCAL_FAN_RHO_NODE_PROS (now real, WRGCVDR_BIJ
  -- cascade), then the three proven IN_FF lemmas read off the conjuncts.
  -- (conjunct-by-conjunct `intro` avoids unifying projections against the
  -- epsilon-shaped goal type: 54cb5660's whnf-heartbeat mine.)
  have hdart : (v, rhoNode1_p2 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS h).1 v hv
  refine ⟨?_, ?_, ?_⟩
  · intro hcon
    exact LOCAL_FAN_IN_FF_DISTINCT h hdart hcon.symm
  · exact LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hdart
  · -- t3b-form (probe r4): the direct `exact LOCAL_FAN_IN_FF_NOT_COLLINEAR h hdart`
    -- hangs in the postponed-unification isDefEq path (300k-cap whnf timeout);
    -- ascribing the projection-shaped type first, then exacting, is instant.
    have hnc : ¬ Collinear ℝ ({0, (v, rhoNode1_p2 FF v).1, (v, rhoNode1_p2 FF v).2} : Set V3) :=
      LOCAL_FAN_IN_FF_NOT_COLLINEAR h hdart
    exact hnc

/-- HOL `graph2` (local_lemmas.hl:393). -/
theorem graph2 (E : Set (Set V3)) :
    Graph E ↔ ∀ e ∈ E, e.Finite ∧ e.ncard = 2 := by
  constructor
  · intro h e he
    obtain ⟨hf, hc⟩ := h e he
    refine ⟨hf, ?_⟩
    rw [Set.ncard_eq_toFinset_card e hf]
    exact hc
  · intro h e he
    obtain ⟨hf, hc⟩ := h e he
    refine ⟨hf, ?_⟩
    rw [← Set.ncard_eq_toFinset_card e hf]
    exact hc

/-- HOL `GRAPH_WITH_SET2` (local_lemmas.hl:396). -/
theorem GRAPH_WITH_SET2 (h : Graph E) : ∀ a b : V3, ({a, b} : Set V3) ∈ E → a ≠ b := by
  intro a b he
  obtain ⟨hf, hc⟩ := ((graph2 E).mp h) _ he
  intro h0
  have hcard : ({a, b} : Set V3).ncard = 1 := by
    rw [h0]
    simp
  rw [hcard] at hc
  simp at hc

/-- HOL `FAN_V_TWO_ELMS_IN_E_DARTS2` (local_lemmas.hl:403). -/
theorem FAN_V_TWO_ELMS_IN_E_DARTS2 {v1 v2 : V3} (hfan : FAN 0 V E)
    (hV : V = {v1, v2}) (he : ({v1, v2} : Set V3) ∈ E) :
    dartsOfHyp_p2 E V = ({(v1, v2), (v2, v1)} : Set (V3 × V3)) := by
  obtain ⟨hsub0, hgraph, hfin, hapex, hfan6, hfan7⟩ := hfan
  have hVmem : ∀ z ∈ V, z = v1 ∨ z = v2 := by
    intro z hz
    rw [hV] at hz
    simpa using hz
  have hno1 : ∀ z : V3, ({z} : Set V3) ∉ E := by
    intro z hz
    obtain ⟨hf, hc⟩ := hgraph _ hz
    have h1 : hf.toFinset = ({z} : Finset V3) := by
      ext w
      simp [Set.Finite.mem_toFinset]
    rw [h1] at hc
    simp at hc
  have hv2EE : v2 ∈ EE_p2 v1 E := by
    show ({v1, v2} : Set V3) ∈ E
    exact he
  have hv1EE : v1 ∈ EE_p2 v2 E := by
    show ({v2, v1} : Set V3) ∈ E
    rw [Set.pair_comm]
    exact he
  have hselfE : selfPairs_p2 E V = ∅ := by
    ext p
    constructor
    · intro h3
      simp only [selfPairs_p2, Set.mem_setOf_eq] at h3
      rcases hVmem p.1 h3.2.1 with z | z
      · rw [z] at h3
        rw [h3.2.2] at hv2EE
        exact absurd hv2EE (by simp)
      · rw [z] at h3
        rw [h3.2.2] at hv1EE
        exact absurd hv1EE (by simp)
    · intro h3
      exact absurd h3 (by simp)
  have hord : ordPairs_p2 E = ({(v1, v2), (v2, v1)} : Set (V3 × V3)) := by
    ext p
    simp only [ordPairs_p2, Set.mem_setOf_eq]
    constructor
    · intro ho
      have hsub : ({p.1, p.2} : Set V3) ⊆ {v1, v2} := by
        rw [← hV]
        exact (Set.subset_sUnion_of_mem ho).trans hsub0
      have hm1 : p.1 = v1 ∨ p.1 = v2 := by
        simpa using hsub (Set.mem_insert p.1 ({p.2} : Set V3))
      have hm2 : p.2 = v1 ∨ p.2 = v2 := by
        simpa using hsub (Set.mem_insert_of_mem p.1 rfl)
      rcases hm1 with z1 | z1
      · rcases hm2 with z2 | z2
        · exfalso
          refine hno1 v1 ?_
          have heq : ({p.1, p.2} : Set V3) = ({v1} : Set V3) := by
            simp [z1, z2]
          rw [← heq]
          exact ho
        · left
          exact (by
            have hpe : (p.1, p.2) = p := Prod.mk.eta
            rw [← hpe, z1, z2])
      · rcases hm2 with z2 | z2
        · right
          exact (by
            have hpe : (p.1, p.2) = p := Prod.mk.eta
            rw [← hpe, z1, z2]
            simp)
        · exfalso
          refine hno1 v2 ?_
          have heq : ({p.1, p.2} : Set V3) = ({v2} : Set V3) := by
            simp [z1, z2]
          rw [← heq]
          exact ho
    · intro ho
      rcases Set.mem_insert_iff.mp ho with h | h
      · rw [h]
        exact he
      · rw [h, Set.pair_comm]
        exact he
  ext d
  show d ∈ (ordPairs_p2 E ∪ selfPairs_p2 E V) ↔
    d ∈ ({(v1, v2), (v2, v1)} : Set (V3 × V3))
  rw [hselfE, hord]
  constructor
  · intro hd
    rcases Set.mem_or_mem_of_mem_union hd with h | h
    · exact h
    · exact absurd h (by simp)
  · intro hd
    exact Set.mem_union_left _ hd

/-- HOL `FAN_IN_E_DIFF` (local_lemmas.hl:434). -/
theorem FAN_IN_E_DIFF (hfan : FAN 0 V E) : ∀ x y : V3, ({x, y} : Set V3) ∈ E →
    (x, y) ≠ (y, x) := by
  intro x y he h0
  have h1 : x ≠ y := GRAPH_WITH_SET2 hfan.2.1 x y he
  exact absurd (by rw [Prod.mk.injEq] at h0; exact h0.1) h1

/-- HOL `LOCAL_FAN_NOT_TWO_V_IN_E` (local_lemmas.hl:441). -/
theorem LOCAL_FAN_NOT_TWO_V_IN_E (h : localFan_p2 V E FF) :
    ¬ ∃ v1 v2 : V3, V = {v1, v2} ∧ ({v1, v2} : Set V3) ∈ E := by
  have hkeep := h
  rintro ⟨v1, v2, rfl, he⟩
  obtain ⟨HS, hd, -, -, -, hfan, -, hdih⟩ := h
  have hne : (v1:V3) ≠ v2 := GRAPH_WITH_SET2 hfan.2.1 v1 v2 he
  have hcard : HS.darts.card = 2 := by
    rw [← Set.ncard_coe_finset, hd, FAN_V_TWO_ELMS_IN_E_DARTS2 hfan rfl he]
    simp [hne]
  rw [hdih.1] at hcard
  exact la5_not_face_card_one hkeep (by omega)

/-- HOL `LOCAL_FAN_ORBIT_MAP_V` (local_lemmas.hl:469) — filled (orbit wave
2026-10-08) by the generic-WRGCVDR orbit half `WRGCVDR_ORBIT` (LocalAuto2,
localization.hl:365; HOL WRGCVDR.hl:2622 second conjunct, with
`hro := rho_node1 FF` from `LOCAL_FAN_RHO_NODE_PROS`). -/
theorem LOCAL_FAN_ORBIT_MAP_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    orbitF_p2 (rhoNode1_p2 FF) v = V :=
  WRGCVDR_ORBIT h v hv

/-- HOL `LOCAL_FAN_RHO_NODE_PROS2` (local_lemmas.hl:486): the conjunction of
`LOCAL_FAN_RHO_NODE_PROS` in swapped order. -/
theorem LOCAL_FAN_RHO_NODE_PROS2 (h : localFan_p2 V E FF) :
    (∀ x ∈ FF, x = (x.1, rhoNode1_p2 FF x.1)) ∧
      ∀ x ∈ V, (x, rhoNode1_p2 FF x) ∈ FF :=
  ⟨(LOCAL_FAN_RHO_NODE_PROS h).2, (LOCAL_FAN_RHO_NODE_PROS h).1⟩

/-- HOL `FINTE_OF_N_FIRST_ELMS2` (local_lemmas.hl:490). -/
theorem FINTE_OF_N_FIRST_ELMS2 {α : Type*} (f : α → α) (x : α) (i : ℕ) :
    ({f^[n] x | n < i} : Set α).Finite :=
  Set.Finite.image (fun n => f^[n] x) (Set.finite_Iio i)

/-- LA5 support: a lineMap parametrization of an affineSpan-pair member gives
the direction-vector decomposition `q - a = r • (b - a)`. -/
private theorem la5_lineMap_sub {a b q : V3} {r : ℝ}
    (hr : AffineMap.lineMap a b r = q) : q - a = r • (b - a) := by
  rw [← hr, AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [add_sub_cancel_right]

/-- HOL `PLANE_AFFINE_HUL_INTER_P` (local_lemmas.hl:497) — filled (LA5 wave
2026-10-12): every `q` in the intersection satisfies `q - x = r • u` with
`u = (y - x) cross (z - x)` (lineMap parametrization of the 2-point span),
while `q ∈ P` makes `{x, y, z, q}` coplanar inside the spanning triple, so
`COPLANAR_IFF_CROSS_DOT` gives `u ⬝ᵥ (q - x) = 0`, i.e. `r * (u ⬝ᵥ u) = 0`:
either `r = 0` or `u ⬝ᵥ u = 0` (whence `u = 0`), and both force `q = x`.
(The plane's non-collinearity is not needed — the coplanarity only uses
`{x, y, z, q} ⊆ P = affineSpan {u₀, v₀, w₀}`.) -/
theorem PLANE_AFFINE_HUL_INTER_P {P : Set V3} {x y z : V3} (hP : plane_p2 P)
    (hsub : ({x, y, z} : Set V3) ⊆ P) :
    ((affineSpan ℝ ({x, (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
      ((z - x : V3) : Fin 3 → ℝ)) : V3) + x} : Set V3) : Set V3) ∩ P) = {x} := by
  obtain ⟨u0, v0, w0, -, hPdef⟩ := hP
  ext q
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨haff, hqP⟩
    obtain ⟨r, hr⟩ :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mp (SetLike.mem_coe.mp haff)
    have hu : (q - x : V3) = r • ((WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) + x - x) := la5_lineMap_sub hr
    rw [add_sub_cancel_right] at hu
    have hcop : Coplanar ({x, y, z, q} : Set V3) := by
      refine ⟨u0, v0, w0, ?_⟩
      intro a ha
      refine hPdef.subset ?_
      rcases Set.mem_insert_iff.mp ha with h | h
      · subst h
        exact hsub (by simp)
      rcases Set.mem_insert_iff.mp h with h2 | h2
      · subst h2
        exact hsub (by simp)
      rcases Set.mem_insert_iff.mp h2 with h3 | h3
      · subst h3
        exact hsub (by simp)
      · subst h3
        exact hqP
    have hd0 : (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (q - x) = 0 :=
      COPLANAR_IFF_CROSS_DOT.mp hcop
    have huPi : ((q : V3) : Fin 3 → ℝ) - ((x : V3) : Fin 3 → ℝ)
        = r • ((WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
          ((z - x : V3) : Fin 3 → ℝ)) : Fin 3 → ℝ)) :=
      congrArg (fun w : V3 => (w : Fin 3 → ℝ)) hu
    rw [huPi, dotProduct_smul, smul_eq_mul] at hd0
    by_cases hcu : (WithLp.toLp 2 (crossProduct ((y - x : V3) : Fin 3 → ℝ)
        ((z - x : V3) : Fin 3 → ℝ)) : V3) = 0
    · have hzx : (q - x : V3) = 0 := by rw [hu, hcu, smul_zero]
      rw [sub_eq_zero.mp hzx]
    · rcases mul_eq_zero.mp hd0 with hr0 | hz2
      · have hzx : (q - x : V3) = 0 := by rw [hu, hr0, zero_smul]
        rw [sub_eq_zero.mp hzx]
      · refine absurd hz2 ?_
        intro h0
        exact hcu (inner_self_eq_zero.mp (by rw [inner_eq_dot]; exact h0))
  · rintro rfl
    refine ⟨SetLike.mem_coe.mpr (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨0, ?_⟩),
      hsub (by simp)⟩
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, zero_smul, zero_add]

/-- HOL `FAN_IMP_V_DIFF` (local_lemmas.hl:526). -/
theorem FAN_IMP_V_DIFF {x : V3} (hfan : FAN x V E) : ∀ v ∈ V, v ≠ x := by
  intro v hv he
  exact hfan.2.2.2.1 (he ▸ hv)

/-- HOL `LOCAL_FAN_IMP_CYCLIC_SET` (local_lemmas.hl:534) — filled (azim-cycle
wave 2026-10-08): `ORTHONORMAL_CYCLIC` consumes the orthonormality side
(every `u ∈ U` satisfies `u ⬝ e = 0` — for `l = 0` by `dot_self_cross`, else
by `COPLANAR_IFF_CROSS_DOT` on `{0, v, ρ v, u} ⊆ P`); finiteness is the
`Iic l` image, and `U ∩ aff {0, e} = ∅` follows since a point `t • e ∈ U`
forces `t = 0` against `fan2`. -/
theorem LOCAL_FAN_IMP_CYCLIC_SET (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3}
    (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U) {P : Set V3} (hP : plane_p2 P)
    (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    cyclicSet_p3 U 0 e := by
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv
  have horbit : orbitF_p2 (rhoNode1_p2 FF) v = V := LOCAL_FAN_ORBIT_MAP_V h hv
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h
  have he0 : e ≠ 0 := by
    intro hz
    apply hchar.2.2
    have h2 : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = 0 := by rw [he, hz]
    exact COLLINEAR_CROSS_0.mpr (by simpa [sub_zero] using h2)
  have hfin : U.Finite := by
    rw [← hU]
    exact (Set.finite_Iic l).image (fun n : ℕ => (rhoNode1_p2 FF)^[n] v)
  have hmemV : ∀ u : V3, u ∈ U → u ∈ V := by
    intro u hu
    rw [← hU] at hu
    obtain ⟨n, -, hnu⟩ := hu
    rw [← horbit]
    exact ⟨n, hnu⟩
  have hdot : ∀ u ∈ U, ((u : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
    by_cases hl : l = 0
    · have hU0 : U = {v} := by
        rw [← hU]
        ext y
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hn, hny⟩
          have hn0 : n = 0 := by omega
          subst hn0
          simpa using hny.symm
        · intro hy
          exact ⟨0, by omega, hy.symm⟩
      intro u hu
      rw [hU0, Set.mem_singleton_iff] at hu
      subst hu
      rw [← he]
      exact dot_self_cross _ _
    · intro u hu
      have hrho1 : rhoNode1_p2 FF v ∈ U := by
        rw [← hU]
        exact ⟨1, by omega, rfl⟩
      have huP : u ∈ P := hsub hu
      have hvP : v ∈ P := hsub (by rw [← hU]; exact ⟨0, by omega, rfl⟩)
      have hrP : rhoNode1_p2 FF v ∈ P := hsub hrho1
      obtain ⟨a, b, c, -, hPdef⟩ := hP
      have hcop : Coplanar ({(0:V3), v, rhoNode1_p2 FF v, u} : Set V3) :=
        ⟨a, b, c, by
          rw [← hPdef]
          intro y hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact h0
          · exact hvP
          · exact hrP
          · exact huP⟩
      have hcop2 := (COPLANAR_IFF_CROSS_DOT (x := (0:V3)) (y := v)
        (z := rhoNode1_p2 FF v) (t := u)).mp hcop
      rw [← he]
      simpa [sub_zero, dotProduct_comm] using hcop2
  have hse : ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) ≠ 0 := by
    intro hz
    exact he0 (WithLp.ofLp_injective 2 (dotProduct_self_eq_zero.mp hz))
  refine ⟨fun hcon => he0 hcon.symm, hfin, ?_, ?_⟩
  · intro p hp q hq h hh
    have hpe := hdot p hp
    have hqe := hdot q hq
    have h4 : ((p - q : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
      rw [WithLp.ofLp_sub 2, sub_dotProduct, hpe, hqe]
      simp
    rw [hh] at h4
    have hkey : h * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
      simpa [dotProduct_smul, WithLp.ofLp_smul 2, dotProduct_sub, dotProduct_zero,
        sub_zero, WithLp.ofLp_zero 2] using h4
    rcases mul_eq_zero.mp hkey with h1 | h1
    · rw [h1, zero_smul] at hh
      exact sub_eq_zero.mp hh
    · exact absurd h1 hse
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyU, hyA⟩
    have hyV : y ∈ V := hmemV y hyU
    have hyne : y ≠ 0 := by
      intro hz
      subst hz
      exact hfan.2.2.2.1 hyV
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hyA
    have hye : y = t • e := by rw [← ht, AffineMap.lineMap_apply]; simp
    have h0' : t * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
      have h5 := hdot y hyU
      rw [hye] at h5
      simpa [dotProduct_smul, WithLp.ofLp_smul 2] using h5
    rcases mul_eq_zero.mp h0' with h1 | h1
    · rw [h1, zero_smul] at hye
      exact hyne hye
    · exact absurd h1 hse

/-- HOL `LOCAL_FAN_ITER_RHO_NODE_IN_V` (local_lemmas.hl:652) — filled (orbit
wave 2026-10-08): the orbit closure `LOCAL_FAN_ORBIT_MAP_V` contains every
iterate. -/
theorem LOCAL_FAN_ITER_RHO_NODE_IN_V (h : localFan_p2 V E FF) {v : V3}
    (hv : v ∈ V) : ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v ∈ V := by
  intro i
  have h1 : (rhoNode1_p2 FF)^[i] v ∈ orbitF_p2 (rhoNode1_p2 FF) v := ⟨i, rfl⟩
  rwa [LOCAL_FAN_ORBIT_MAP_V h hv] at h1


/-- HOL `ORD2_ORBIT_MAP` (local_lemmas.hl:663). -/
theorem ORD2_ORBIT_MAP {α : Type*} {f : α → α} {x : α} (h : f (f x) = x) :
    orbitF_p2 f x = ({x, f x} : Set α) := by
  have hiter : ∀ n : ℕ, f^[n] x = x ∨ f^[n] x = f x := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases m with _ | k
      · exact Or.inr rfl
      · rcases ih with h1 | h1
        · rw [Function.iterate_succ_apply', h1]
          exact Or.inr rfl
        · rw [Function.iterate_succ_apply', h1, h]
          exact Or.inl rfl
  ext y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := hy
    rcases hiter n with h1 | h1
    · exact Or.inl (hn.symm.trans h1)
    · exact Or.inr (hn.symm.trans h1)
  · intro hy
    rcases hy with h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩

/-- HOL `LOCAL_FAN_IMP_NOT_SEMI_IDE` (local_lemmas.hl:671) — filled (EE-chain
wave 2026-10-08): if `ρ²v = v` then `ORD2_ORBIT_MAP` collapses the rho-orbit
to `{v, ρ v}`, which `LOCAL_FAN_ORBIT_MAP_V` makes all of `V`, while
`(v, ρ v) ∈ FF` (LOCAL_FAN_RHO_NODE_PROS) puts `{v, ρ v} ∈ E` — contradicting
`LOCAL_FAN_NOT_TWO_V_IN_E` (the two-dart face would force `FF.ncard = 1`
against `dih2k`'s `2 * k` count). -/
theorem LOCAL_FAN_IMP_NOT_SEMI_IDE (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    rhoNode1_p2 FF (rhoNode1_p2 FF v) ≠ v := by
  intro hcon
  have hV := LOCAL_FAN_ORBIT_MAP_V h hv
  rw [ORD2_ORBIT_MAP hcon] at hV
  have hdart : (v, rhoNode1_p2 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS h).1 v hv
  have he : ({v, rhoNode1_p2 FF v} : Set V3) ∈ E :=
    LOCAL_FAN_IN_FF_IN_ORD_PAIRS h hdart
  exact LOCAL_FAN_NOT_TWO_V_IN_E h ⟨v, rhoNode1_p2 FF v, hV.symm, he⟩

/-- 探针支撑：affineSpan {0,a,b} 成员的二元系数分解。 -/
private theorem la5_pos_affSpan_origin {a b z : V3}
    (hz : z ∈ (affineSpan ℝ ({(0:V3), a, b} : Set V3) : Set V3)) :
    ∃ s t : ℝ, z = s • a + t • b := by
  have hle : affineSpan ℝ ({(0:V3), a, b} : Set V3) ≤
      (Submodule.span ℝ ({a, b} : Set V3)).toAffineSubspace := by
    refine affineSpan_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | hx
    · exact Submodule.zero_mem _
    · rcases hx with rfl | rfl
      · exact Submodule.subset_span (by simp)
      · exact (Submodule.mem_span_pair).mpr ⟨0, 1, by simp⟩
  obtain ⟨s, t, hs⟩ := Submodule.mem_span_pair.mp (hle hz)
  exact ⟨s, t, hs.symm⟩

/-- HOL `RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT` (local_lemmas.hl:689) — filled
(POS_DIRECT wave 2026-10-08). Induction on `i`: base `i = 0` is `e ⬝ e > 0`
from the non-collinearity of `{0, v, ρ v}` (`COLLINEAR_CROSS_0`); the step
writes `pz = ρ² px` into the plane `P = aff {0, px, py}`
(`THREE_NOT_COLL_DETER_PLANE`): coefficient `s < 0` folds the goal back to the
IH through skew-symmetry (`cross_anticomm` + `cross_self`), while `s ≥ 0`
drives both `w`-signs into the `fan7` collapse
`affGe {0} {a,b} ∩ affGe {0} {c} = affGe {0} ∅ = {0}` — `pz = 0`
against `fan2`, `s = 0` against `¬ collinear {0, py, pz}`. -/
theorem RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) {l : ℕ} {U : Set V3}
    (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U) {P : Set V3} (hP : plane_p2 P)
    (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ i : ℕ, i < l →
      0 < ((WithLp.toLp 2 (crossProduct
          (((rhoNode1_p2 FF)^[i] v : V3) : Fin 3 → ℝ)
          (((rhoNode1_p2 FF)^[i + 1] v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3)) := by
  have hmemV : ∀ n : ℕ, (rhoNode1_p2 FF)^[n] v ∈ V := LOCAL_FAN_ITER_RHO_NODE_IN_V h hv
  have hkeep := h
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h
  have hVne0 : ∀ z : V3, z ∈ V → z ≠ 0 := FAN_IMP_V_DIFF hfan
  have hUmem : ∀ n : ℕ, n ≤ l → (rhoNode1_p2 FF)^[n] v ∈ U := by
    intro n hn
    rw [← hU]
    exact ⟨n, hn, rfl⟩
  -- 基例准备：e ≠ 0 与 e ⬝ e > 0
  have hne0 : e ≠ 0 := by
    intro hz
    refine (LOCAL_FAN_CHARACTER_OF_RHO_NODE hkeep hv).2.2 ?_
    have h2 : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = 0 := by rw [he]; exact hz
    have h3 : (WithLp.toLp 2 (crossProduct ((v - 0 : V3) : Fin 3 → ℝ)
        (((rhoNode1_p2 FF v : V3) - 0 : V3) : Fin 3 → ℝ)) : V3) = 0 := by
      simpa only [sub_zero] using h2
    exact COLLINEAR_CROSS_0.mpr h3
  have hdotpos : 0 < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
    have h1 : (0:ℝ) < inner ℝ (e : V3) (e : V3) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_iff.mpr (fun hcon => hne0 (norm_eq_zero.mp hcon))
    rw [inner_eq_dot] at h1
    exact h1
  intro i
  induction i with
  | zero =>
    intro _
    show 0 < ((WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3))
    rw [he]
    exact hdotpos
  | succ k ih =>
    intro hil
    -- px, py, pz 命名与基本事实
    set px : V3 := (rhoNode1_p2 FF)^[k] v with hpxdef
    set py : V3 := (rhoNode1_p2 FF)^[k + 1] v with hpydef
    set pz : V3 := (rhoNode1_p2 FF)^[k + 2] v with hpzdef
    have hpyeq : rhoNode1_p2 FF px = py :=
      (Function.iterate_succ_apply' (rhoNode1_p2 FF) k v).symm
    have hpyeq2 : rhoNode1_p2 FF py = pz :=
      (Function.iterate_succ_apply' (rhoNode1_p2 FF) (k + 1) v).symm
    have hpxV : px ∈ V := hmemV k
    have hpyV : py ∈ V := hmemV (k + 1)
    have hpzV : pz ∈ V := hmemV (k + 2)
    have hpx0 : px ≠ 0 := hVne0 px hpxV
    have hpy0 : py ≠ 0 := hVne0 py hpyV
    have hpz0 : pz ≠ 0 := hVne0 pz hpzV
    have hpxne0 : (0:V3) ≠ px := fun hcon => hpx0 hcon.symm
    have hpyne0 : (0:V3) ≠ py := fun hcon => hpy0 hcon.symm
    have hpxpy : (px, py) ∈ FF := by
      rw [← hpyeq]
      exact (LOCAL_FAN_RHO_NODE_PROS hkeep).1 px hpxV
    have hpypz : (py, pz) ∈ FF := by
      rw [← hpyeq2]
      exact (LOCAL_FAN_RHO_NODE_PROS hkeep).1 py hpyV
    have hpxE : ({px, py} : Set V3) ∈ E :=
      LOCAL_FAN_IN_FF_IN_ORD_PAIRS hkeep hpxpy
    have hpyE : ({py, pz} : Set V3) ∈ E :=
      LOCAL_FAN_IN_FF_IN_ORD_PAIRS hkeep hpypz
    have hnc : ¬ Collinear ℝ ({(0:V3), px, py} : Set V3) := by
      rw [← hpyeq]
      exact (LOCAL_FAN_CHARACTER_OF_RHO_NODE hkeep hpxV).2.2
    have hnc2 : ¬ Collinear ℝ ({(0:V3), py, pz} : Set V3) := by
      rw [← hpyeq2]
      exact (LOCAL_FAN_CHARACTER_OF_RHO_NODE hkeep hpyV).2.2
    have hpxne : px ≠ py := by
      intro hcon
      refine hnc ?_
      rw [hcon]
      simpa using collinear_pair ℝ (0:V3) py
    have hpxne2 : px ≠ pz := by
      intro hcon
      refine LOCAL_FAN_IMP_NOT_SEMI_IDE hkeep hpxV ?_
      rw [hpyeq, hpyeq2]
      exact hcon.symm
    have hpzne : py ≠ pz := by
      intro hcon
      refine hnc2 ?_
      rw [hcon]
      simpa using collinear_pair ℝ (0:V3) pz
    have hk2 : k + 2 ≤ l := by omega
    -- U/P 成员
    have hsub0 : ({(0:V3), px, py} : Set V3) ⊆ P := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact h0
      · rcases hz with rfl | rfl
        · exact hsub (hUmem k (by omega))
        · exact hsub (hUmem (k + 1) (by omega))
    have hspan : affineSpan ℝ ({(0:V3), px, py} : Set V3) = P :=
      THREE_NOT_COLL_DETER_PLANE hP hsub0 hnc
    have hpzP : pz ∈ P := hsub (hUmem (k + 2) (by omega))
    obtain ⟨s, w, hpzcombo⟩ := la5_pos_affSpan_origin (by rw [hspan]; exact hpzP)
    -- IH（像素层换算）
    have ihk : 0 < (crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ) := ih (by omega)
    -- 反对称：py × px = -(px × py)
    have hskew : (crossProduct ((py : V3) : Fin 3 → ℝ) ((px : V3) : Fin 3 → ℝ))
        = -((crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ))) :=
      (cross_anticomm ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ)).symm
    -- 目标换算
    rw [show (WithLp.toLp 2 (crossProduct ((py : V3) : Fin 3 → ℝ)
      ((pz : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3)
      = (crossProduct ((py : V3) : Fin 3 → ℝ) ((pz : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ) from rfl]
    rw [show (crossProduct ((py : V3) : Fin 3 → ℝ) ((pz : V3) : Fin 3 → ℝ)) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ)
      = -((s:ℝ) * ((crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((e : V3) : Fin 3 → ℝ))) from by
      rw [hpzcombo, WithLp.ofLp_add 2, WithLp.ofLp_smul 2, WithLp.ofLp_smul 2,
        map_add, map_smul, map_smul, add_dotProduct, smul_dotProduct, cross_self,
        smul_zero, zero_dotProduct, hskew, neg_dotProduct]
      ring]
    have hcontrad : (0:ℝ) ≤ s → False := by
      intro hsw
      by_cases hw : 0 ≤ w
      · -- w ≥ 0：pz ∈ aff_ge {0} {px,py}，fan7 收缩出 pz = 0
        have hdisj01 : Disjoint ({(0:V3)} : Set V3) ({px, py} : Set V3) := by
          refine Set.disjoint_left.mpr ?_
          intro u hu1 hu2
          rcases Set.mem_insert_iff.mp hu2 with h | h
          · exact hpxne0 ((Set.mem_singleton_iff.mp hu1).symm.trans h)
          · exact hpyne0 ((Set.mem_singleton_iff.mp hu1).symm.trans
              (Set.mem_singleton_iff.mp h))
        have hpzw : pz ∈ affGe ({(0:V3)} : Set V3) ({px, py} : Set V3) := by
          rw [mem_affGe_singleton_pair hdisj01 hpxne]
          refine ⟨1 - s - w, s, w, hsw, hw, by linarith, ?_⟩
          rw [hpzcombo]
          simp
        have hpzself : pz ∈ affGe ({(0:V3)} : Set V3) ({pz} : Set V3) := by
          rw [mem_affGe_singleton (x := (0:V3)) (v := pz) (fun hcon => hpz0 hcon.symm)]
          exact ⟨0, 1, by norm_num, by norm_num, by simp⟩
        have h7 := hfan.2.2.2.2.2 ({px, py} : Set V3) (Set.mem_union_left _ hpxE)
          ({pz} : Set V3) (Set.mem_union_right _ ⟨pz, hpzV, rfl⟩)
        have hempty : (({px, py} : Set V3) ∩ {pz} : Set V3) = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr ?_
          intro z hz
          obtain ⟨h1, h2⟩ := hz
          rcases Set.mem_insert_iff.mp h1 with h1 | h1
          · exact hpxne2 (h1.symm.trans h2)
          · exact hpzne (h1.symm.trans h2)
        have hint : pz ∈ affGe ({(0:V3)} : Set V3) ({px, py} : Set V3) ∩
            affGe ({(0:V3)} : Set V3) ({pz} : Set V3) := ⟨hpzw, hpzself⟩
        rw [h7, hempty] at hint
        have hcollapse : ∀ z2 : V3, z2 ∈ affGe ({(0:V3)} : Set V3) (∅ : Set V3) →
            z2 = 0 := by
          intro z2 hz2
          simp only [affGe, Set.mem_setOf_eq, Affsign] at hz2
          obtain ⟨f, hfin, hval, -, hsum⟩ := hz2
          have hTs : hfin.toFinset = ({(0:V3)} : Finset V3) := by
            ext w2
            simpa using hfin.mem_toFinset w2
          rw [hTs] at hval hsum
          rw [Finset.sum_singleton] at hsum
          simpa [hsum] using hval
        exact hpz0 (hcollapse pz hint)
      · -- w < 0：s • px ∈ aff_ge {0} {py,pz} ∩ aff_ge {0} {px}，fan7 收缩出 s = 0
        have hwneg : w < 0 := by linarith
        have hdisj2 : Disjoint ({(0:V3)} : Set V3) ({py, pz} : Set V3) := by
          refine Set.disjoint_left.mpr ?_
          intro u hu1 hu2
          rcases Set.mem_insert_iff.mp hu2 with h | h
          · exact hpyne0 ((Set.mem_singleton_iff.mp hu1).symm.trans h)
          · exact hpz0 (h.symm.trans (Set.mem_singleton_iff.mp hu1))
        have hspx1 : s • px ∈ affGe ({(0:V3)} : Set V3) ({py, pz} : Set V3) := by
          rw [mem_affGe_singleton_pair hdisj2 hpzne]
          refine ⟨w, -w, 1, by linarith, by norm_num, by linarith, ?_⟩
          rw [hpzcombo]
          simp
        have hspx2 : s • px ∈ affGe ({(0:V3)} : Set V3) ({px} : Set V3) := by
          rw [mem_affGe_singleton hpxne0]
          refine ⟨1 - s, s, hsw, by linarith, ?_⟩
          simp
        have h7 := hfan.2.2.2.2.2 ({py, pz} : Set V3) (Set.mem_union_left _ hpyE)
          ({px} : Set V3) (Set.mem_union_right _ ⟨px, hpxV, rfl⟩)
        have hempty : (({py, pz} : Set V3) ∩ {px} : Set V3) = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.mpr ?_
          intro z hz
          obtain ⟨h1, h2⟩ := hz
          rcases Set.mem_insert_iff.mp h1 with h1 | h1
          · exact hpxne (h2.symm.trans h1)
          · exact hpxne2 (h2.symm.trans (Set.mem_singleton_iff.mp h1))
        have hint : s • px ∈ affGe ({(0:V3)} : Set V3) ({py, pz} : Set V3) ∩
            affGe ({(0:V3)} : Set V3) ({px} : Set V3) := ⟨hspx1, hspx2⟩
        rw [h7, hempty] at hint
        have hcollapse : ∀ z2 : V3, z2 ∈ affGe ({(0:V3)} : Set V3) (∅ : Set V3) →
            z2 = 0 := by
          intro z2 hz2
          simp only [affGe, Set.mem_setOf_eq, Affsign] at hz2
          obtain ⟨f, hfin, hval, -, hsum⟩ := hz2
          have hTs : hfin.toFinset = ({(0:V3)} : Finset V3) := by
            ext w2
            simpa using hfin.mem_toFinset w2
          rw [hTs] at hval hsum
          rw [Finset.sum_singleton] at hsum
          simpa [hsum] using hval
        have hspx0 : s • px = 0 := hcollapse (s • px) hint
        rcases smul_eq_zero.mp hspx0 with h0 | h0
        · -- s = 0：pz = w • py 与 hnc2 矛盾
          refine hnc2 ?_
          rw [collinear_triple_iff (x := (0:V3)) (v := py) (u := pz)]
          refine Or.inl ?_
          have hpz2 : pz = w • py := by
            rw [h0] at hpzcombo
            simpa using hpzcombo
          rw [hpz2]
          rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
          refine ⟨w, ?_⟩
          rw [AffineMap.lineMap_apply]
          simp only [vsub_eq_sub, vadd_eq_add]
          simp
        · exact hpx0 h0
    rcases lt_trichotomy (0:ℝ) s with hs | hs | hs
    · exact absurd (le_of_lt hs) hcontrad
    · exact absurd (le_of_eq hs) hcontrad
    · -- s < 0：目标直取
      rw [show -((s:ℝ) * ((crossProduct ((px : V3) : Fin 3 → ℝ)
          ((py : V3) : Fin 3 → ℝ)) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)))
        = (-s) * ((crossProduct ((px : V3) : Fin 3 → ℝ) ((py : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) from by ring]
      exact mul_pos (by linarith) ihk


/-- HOL `AZIM_RANGE` (local_lemmas.hl:918). -/
theorem AZIM_RANGE (v w w1 w2 : V3) :
    0 ≤ azim v w w1 w2 ∧ azim v w w1 w2 < 2 * Real.pi :=
  ⟨azim_nonneg v w w1 w2, azim_lt_two_pi v w w1 w2⟩

/-- HOL `PI_TO_TWO_PI_NEG_SIN` (local_lemmas.hl:924). -/
theorem PI_TO_TWO_PI_NEG_SIN : ∀ x : ℝ, Real.pi < x → x < 2 * Real.pi →
    Real.sin x < 0 := by
  intro x h1 h2
  have h3 : Real.sin (x - Real.pi) > 0 :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [show Real.sin x = -Real.sin (x - Real.pi) from by
    rw [Real.sin_sub]; simp [Real.cos_pi, Real.sin_pi]]
  linarith

/-- HOL `MIXED_PROD_POS_IMP_RANGE_AZIM` (local_lemmas.hl:937) — filled
(azim-cycle wave 2026-10-08): `JBDNJJB` (Planarity) writes `sin ∘ azim` as a
positive multiple of the mixed product, so the sine is positive; on
`[0, 2π)` (`AZIM_RANGE`) the sine vanishes only at `0` and `π`, and
`PI_TO_TWO_PI_NEG_SIN` kills the `(π, 2π)` half. -/
theorem MIXED_PROD_POS_IMP_RANGE_AZIM {u v w : V3}
    (h1 : ¬ Collinear ℝ ({0, u, v} : Set V3))
    (h2 : ¬ Collinear ℝ ({0, u, w} : Set V3))
    (h3 : 0 < (WithLp.toLp 2 (crossProduct ((u : V3) : Fin 3 → ℝ)
      ((v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (w : V3)) :
    0 < azim 0 u v w ∧ azim 0 u v w < Real.pi := by
  obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := u) (v := v) (w := w) h1 h2
  have h4 : (crossProduct ((u : V3) : Fin 3 → ℝ) ((v : V3) : Fin 3 → ℝ))
      ⬝ᵥ ((w : V3) : Fin 3 → ℝ) > 0 := h3
  have hpos : 0 < Real.sin (azim 0 u v w) := by
    rw [hsin]
    exact mul_pos ht h4
  have hr := AZIM_RANGE 0 u v w
  have hne0 : azim 0 u v w ≠ 0 := by
    intro h0
    rw [h0, Real.sin_zero] at hpos
    exact lt_irrefl 0 hpos
  have hnepi : azim 0 u v w ≠ Real.pi := by
    intro h0
    rw [h0, Real.sin_pi] at hpos
    exact lt_irrefl 0 hpos
  by_cases hle : Real.pi ≤ azim 0 u v w
  · have hlt : Real.pi < azim 0 u v w := lt_of_le_of_ne hle (Ne.symm hnepi)
    have hneg := PI_TO_TWO_PI_NEG_SIN (azim 0 u v w) hlt hr.2
    linarith
  · exact ⟨lt_of_le_of_ne hr.1 (Ne.symm hne0), lt_of_not_ge hle⟩


end Kepler.Text
