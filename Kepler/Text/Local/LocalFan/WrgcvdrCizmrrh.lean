module

public import Kepler.Text.Local.LocalFan.FanHypermap

@[expose] public section

/-!
# Fan Localization (`WRGCVDR`) and Generic/Circular/Lunar Trichotomy (`CIZMRRH`)

Port of the capstone theorems of Flyspeck `local/WRGCVDR.hl`:
* `WRGCVDR`: localization of a fan face preserves the local-fan structure and bijections.
* `IMP_FAN_V_PRIME_E_PRIME`, `DIH2K_IMP_SIMPLE_HYPERMAP`, `FAN7_SIMPLE`.
* `CIZMRRH` (Definition 7.8 trichotomy): every convex local fan is generic, circular, or lunar.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## WRGCVDR main theorem; localization defs; Definition 7.8 trichotomy
(WRGCVDR.hl:2622–2725, 2780–2863, 2868–2888, 2920–3328) -/

/-- WRGCVDR.hl:2622 `WRGCVDR` (the file's name theorem): on a local fan the
face-start map `hro` (with the two compatibility hypotheses) makes `V` an
`orbit_map` of itself. -/
theorem WRGCVDR {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) (hro : V3 → V3) :
    Set.BijOn (fun d : V3 × V3 => d.1) FF V ∧
      ((∀ x ∈ V, (x, hro x) ∈ FF) →
        (∀ x ∈ FF, x = (x.1, hro x.1)) →
        ∀ x ∈ V, V = orbitF_p3 hro x) := by
  refine ⟨BIJ_BETWEEN_FF_AND_V _hlf, ?_⟩
  intro h1 h2 x hxV
  obtain ⟨H, hd, he, hn, hf, hfan, ⟨z, hzd, hFF⟩, hdih⟩ := ‹localFan_p3 V E FF›
  have hxFF : (x, hro x) ∈ FF := h1 x hxV
  -- `FF` is the face of every one of its darts
  have hfaceEq : ∀ d ∈ FF, H.face d = FF := by
    intro d hdF
    have hmem : d ∈ H.face z := by rw [← hFF]; exact hdF
    rw [hFF]
    exact (H.face_eq_of_mem hmem).symm
  have hFx : H.face (x, hro x) = FF := hfaceEq _ hxFF
  -- on `FF` the face map is `d ↦ (d.2, hro d.2)` (by the hypothesis `h2`)
  have hstep : ∀ d ∈ FF, (H.faceMap : V3 × V3 → V3 × V3) d = (d.2, hro d.2) := by
    intro d hdF
    have hdart : d ∈ dartsOfHyp_p3 E V :=
      LOCAL_FAN_IMP_FF_SUBSET_DARTS ‹localFan_p3 V E FF› hdF
    have hmemF : (H.faceMap : V3 × V3 → V3 × V3) d ∈ FF := by
      have hfmem : (H.faceMap : V3 × V3 → V3 × V3) d ∈ H.face d := by
        rw [p3_faceEqOrbit]
        exact ⟨1, by rw [Function.iterate_one]⟩
      rw [← hfaceEq d hdF]
      exact hfmem
    have h2' := h2 _ hmemF
    have hfst : ((H.faceMap : V3 × V3 → V3 × V3) d).1 = d.2 := by
      rw [hf]
      rw [show ffOfHyp_p3 0 V E d =
        if d ∈ dartsOfHyp_p3 E V then (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) 0 d.2 d.1) else d
        from rfl, if_pos hdart]
    rw [h2', hfst]
  -- the face-map iterates of `(x, hro x)` are `(hro^[n] x, hro^[n+1] x)`
  have hiter : ∀ n : ℕ,
      (H.faceMap : V3 × V3 → V3 × V3)^[n] (x, hro x) = (hro^[n] x, hro^[n+1] x) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hmemF : (hro^[k] x, hro^[k+1] x) ∈ FF := by
        rw [← ih]
        have hfm : (H.faceMap : V3 × V3 → V3 × V3)^[k] (x, hro x) ∈ H.face (x, hro x) := by
          rw [p3_faceEqOrbit]
          exact ⟨k, rfl⟩
        rw [hFx] at hfm
        exact hfm
      rw [hstep _ hmemF]
      simp only [Function.iterate_succ_apply']
  ext y
  constructor
  · -- `V ⊆ orbit`: the first component of a face iterate is a `hro`-iterate of `x`
    intro hyV
    have hyFF : (y, hro y) ∈ FF := h1 y hyV
    have hmem : (y, hro y) ∈ H.face (x, hro x) := by
      rw [hFx]
      exact hyFF
    rw [p3_faceEqOrbit] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hfst : hro^[n] x = y := by
      have := congrArg Prod.fst ((hiter n).symm.trans hn)
      simpa using this
    exact ⟨n, hfst⟩
  · -- `orbit ⊆ V`: every iterate stays in `FF`, whose first components lie in `V`
    rintro ⟨n, rfl⟩
    have hmemF : (hro^[n] x, hro^[n+1] x) ∈ FF := by
      rw [← hiter n]
      have hfm : (H.faceMap : V3 × V3 → V3 × V3)^[n] (x, hro x) ∈ H.face (x, hro x) := by
        rw [p3_faceEqOrbit]
        exact ⟨n, rfl⟩
      rw [hFx] at hfm
      exact hfm
    have hmaps : ∀ a ∈ FF, (fun d : V3 × V3 => d.1) a ∈ V :=
      (BIJ_BETWEEN_FF_AND_V ‹localFan_p3 V E FF›).1
    exact hmaps _ hmemF

/-- WRGCVDR.hl:2780 `IMP_FAN_V_PRIME_E_PRIME`. -/
theorem IMP_FAN_V_PRIME_E_PRIME {v : V3} {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (_hfan : FAN v V E)
    (_hH : ∃ H : Hypermap (V3 × V3),
      (↑H.darts : Set (V3 × V3)) = dartsOfHyp_p3 E V ∧
      (H.edgeMap : V3 × V3 → V3 × V3) = eeOfHyp_p3 v V E ∧
      (H.nodeMap : V3 × V3 → V3 × V3) = nnOfHyp_p3 v V E ∧
      (H.faceMap : V3 × V3 → V3 × V3) = ffOfHyp_p3 v V E ∧
      ∃ x ∈ H.darts, FF = H.face x) :
    FAN v (vPrime_p3 V FF) (ePrime_p3 E FF) := by
  obtain ⟨hUn, hGraph, hfan1, hfan2, hfan6, hfan7⟩ := _hfan
  obtain ⟨H, hdarts, hedge, hnode, hface, x, hxd, hxFF⟩ := _hH
  -- FF is a face of H, hence a subset of the darts, hence of `dartsOfHyp`
  have hFFsub : ∀ d ∈ FF, d ∈ (↑H.darts : Set (V3 × V3)) := by
    intro d hd
    rw [hxFF] at hd
    exact H.face_subset_darts hxd hd
  have hFFdarts : ∀ d ∈ FF, d ∈ dartsOfHyp_p3 E V := by
    intro d hd
    rw [← hdarts]
    exact hFFsub d hd
  -- `H.face` is constant on FF
  have hfaceEq : ∀ d ∈ FF, (H.face d : Set (V3 × V3)) = FF := by
    intro d hd
    rw [hxFF] at hd
    rw [hxFF]
    exact (H.face_eq_of_mem hd).symm
  -- face map value on FF (the `ff_of_hyp` computation)
  have hffd : ∀ d ∈ FF, (H.faceMap : V3 × V3 → V3 × V3) d
      = (d.2, ivsAzimCycle_p3 (EE_p3 d.2 E) v d.2 d.1) := by
    intro d hd
    rw [hface, ffOfHyp_p3, if_pos (hFFdarts d hd)]
  -- second-end supply: every face dart `(a,b)` has an `ff`-successor `(b,c)` in FF
  have hstep : ∀ d ∈ FF, ∃ c : V3, (d.2, c) ∈ FF := by
    intro d hd
    have hmem : H.faceMap d ∈ H.face d := by
      simpa using H.pow_faceMap_mem_face d 1
    rw [hfaceEq d hd] at hmem
    rw [hffd d hd] at hmem
    exact ⟨_, hmem⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ⋃₀ (ePrime) ⊆ vPrime
    intro z hz
    obtain ⟨e, he, hze⟩ := hz
    obtain ⟨a, b, rfl, hEab, hab⟩ := he
    have hab' : (a, b) ∈ dartsOfHyp_p3 E V := hFFdarts (a, b) hab
    have hend := IN_DARTS_HYP_IMP_FST_SND_IN_V hUn hab'
    rcases Set.mem_insert_iff.mp hze with hza | hzb
    · rw [hza]
      exact ⟨hend.1, b, hab⟩
    · rw [Set.mem_singleton_iff] at hzb
      rw [hzb]
      obtain ⟨c, hbc⟩ := hstep (a, b) hab
      exact ⟨hend.2, c, hbc⟩
  · -- Graph (ePrime)
    intro e he
    obtain ⟨a, b, rfl, hEab, -⟩ := he
    exact hGraph {a, b} hEab
  · -- fan1 : finite and nonempty
    refine ⟨hfan1.1.subset (fun z hz => hz.1), ?_⟩
    have hxFFmem : x ∈ FF := by rw [hxFF]; exact H.mem_face_self x
    have hx1 : x.1 ∈ V :=
      (IN_DARTS_HYP_IMP_FST_SND_IN_V hUn (by rw [← hdarts]; exact hxd)).1
    refine Set.nonempty_iff_ne_empty.mp ⟨x.1, hx1, x.2, ?_⟩
    simpa using hxFFmem
  · -- fan2 : apex off the slice vertex set
    intro h0
    exact hfan2 h0.1
  · -- fan6
    intro e he
    obtain ⟨a, b, rfl, hEab, -⟩ := he
    exact hfan6 {a, b} hEab
  · -- fan7 : transfer through `ePrime ⊆ E`, singletons through `vPrime ⊆ V`
    intro e1 he1 e2 he2
    refine hfan7 e1 ?_ e2 ?_
    · rcases (Set.mem_union _ _ _).mp he1 with h | h
      · obtain ⟨a, b, rfl, hEab, -⟩ := h
        exact Set.mem_union_left _ hEab
      · obtain ⟨u, hu, rfl⟩ := Set.mem_setOf_eq.mp h
        exact Set.mem_union_right _ (Set.mem_setOf_eq.mpr ⟨u, hu.1, rfl⟩)
    · rcases (Set.mem_union _ _ _).mp he2 with h | h
      · obtain ⟨a, b, rfl, hEab, -⟩ := h
        exact Set.mem_union_left _ hEab
      · obtain ⟨u, hu, rfl⟩ := Set.mem_setOf_eq.mp h
        exact Set.mem_union_right _ (Set.mem_setOf_eq.mpr ⟨u, hu.1, rfl⟩)

/-- WRGCVDR.hl:2857 `E_PRIME_SUBSET_E`. -/
theorem E_PRIME_SUBSET_E (E : Set (Set V3)) (FF : Set (V3 × V3)) :
    ePrime_p3 E FF ⊆ E := by
  intro x he
  obtain ⟨v, w, rfl, hE, -⟩ := he
  exact hE

/-- WRGCVDR.hl:2868 `CYCLIC_MAP_IMP_CIRCLE_ITSELF`. -/
theorem CYCLIC_MAP_IMP_CIRCLE_ITSELF {α : Type*} {f : α → α} {W : Set α}
    (h : ∀ x ∈ W, W = orbitF_p3 f x) {y : α} (hy : y ∈ W) : ∃ x ∈ W, y = f x := by
  have h1 : f y ∈ W := by
    have hmem := IN_ORBIT_MAP_IMP_F_Y (f := f) (x := y) (y := y) (X_IN_ITS_ORBIT f y)
    rw [← h y hy] at hmem
    exact hmem
  have h2 : y ∈ orbitF_p3 f (f y) := by
    rw [← h (f y) h1]
    exact hy
  obtain ⟨n, hn⟩ := h2
  have hm : f^[n] y ∈ W := by
    rw [h y hy]
    exact ⟨n, rfl⟩
  refine ⟨f^[n] y, hm, ?_⟩
  symm
  rw [show f (f^[n] y) = f^[n + 1] y from (Function.iterate_succ_apply' f n y).symm,
    Function.iterate_succ_apply]
  exact hn

/-- WRGCVDR.hl:589 `DIH2K_IMP_PRE_SIMPLE_HYP`. -/
theorem DIH2K_IMP_PRE_SIMPLE_HYP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ∉ H.face x :=
  p3_preSimple ‹dih2k_p3 H k› ‹k ≠ 0›

/-- WRGCVDR.hl:641 `DIH2K_IMP_SIMPLE_HYPERMAP`. -/
theorem DIH2K_IMP_SIMPLE_HYPERMAP {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) : H.Simple :=
  p3_simple ‹dih2k_p3 H k› ‹k ≠ 0›

/-- WRGCVDR.hl:717 `DIH_IMP_EVERY_NODE_INTER_FACE`. -/
theorem DIH_IMP_EVERY_NODE_INTER_FACE {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) :
    ∀ x ∈ H.darts, ∀ y ∈ H.darts, ∃ d, d ∈ H.node x ∧ d ∈ H.face y := by
  intro x hx y hy
  exact p3_everyNode ‹dih2k_p3 H k› hx hy

/-- WRGCVDR.hl:2920 `DIH2K_IMP_NODE_MAP_X_DIFF_X`. -/
theorem DIH2K_IMP_NODE_MAP_X_DIFF_X {α : Type*} [DecidableEq α] {H : Hypermap α} {k : ℕ}
    (_hd : dih2k_p3 H k) (_hk : k ≠ 0) :
    ∀ x ∈ H.darts, (H.nodeMap : α → α) x ≠ x := by
  intro x hx h0
  refine p3_preSimple ‹dih2k_p3 H k› ‹k ≠ 0› x hx ?_
  rw [h0]
  exact H.mem_face_self x

/-- WRGCVDR.hl:2938 `FAN7_SIMPLE`. -/
theorem FAN7_SIMPLE {V : Set V3} {E : Set (Set V3)} {x : V3} (h : fan7 x V E)
    (a b : V3) (ha : a ∈ V) (hb : b ∈ V) :
    affGe {x} ({a} : Set V3) ∩ affGe {x} ({b} : Set V3) =
      affGe {x} (({a} ∩ {b} : Set V3)) := by
  have h1 := h {a} (Set.mem_union_right _ ⟨a, ha, rfl⟩)
    {b} (Set.mem_union_right _ ⟨b, hb, rfl⟩)
  simpa using h1

/-- WRGCVDR.hl:2927 `FAN_IMP_NOT_EMPTY_DARTS`. -/
theorem FAN_IMP_NOT_EMPTY_DARTS {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) : dartsOfHyp_p3 E V ≠ ∅ := by
  have hvne : V ≠ ∅ := hfan.2.2.1.2
  obtain ⟨u, hu⟩ : V.Nonempty := by
    by_contra hnc
    exact hvne (Set.eq_empty_iff_forall_notMem.mpr fun w hw => hnc ⟨w, hw⟩)
  by_cases hE : EE_p3 u E = ∅
  · intro hEq
    have hm : (u, u) ∈ dartsOfHyp_p3 E V := Set.mem_union_right _ ⟨rfl, hu, hE⟩
    rw [hEq] at hm
    exact absurd hm (fun hc => hc)
  · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr hE
    have hwo : {u, w} ∈ E := hw
    intro hEq
    have hm : (u, w) ∈ dartsOfHyp_p3 E V := Set.mem_union_left _ hwo
    rw [hEq] at hm
    exact absurd hm (fun hc => hc)

/-- WRGCVDR.hl:2948 `FAN_IMP_DIFF`. -/
theorem FAN_IMP_DIFF {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ∀ v ∈ (V ∪ ⋃₀ E), v ≠ x := by
  intro v hv
  rcases (Set.mem_union _ _ _).mp hv with h | h
  · intro he
    subst he
    exact hfan.2.2.2.1 h
  · intro he
    subst he
    exact hfan.2.2.2.1 (hfan.1 h)

/-! ### Private kit for the trichotomy block (wsewpch-w3b lane) -/

/-- `aff_gt s t ⊆ aff_ge s t`（sgn `0 < x` 蕴含 `0 ≤ x`）。 -/
private theorem w3b_affGt_sub_affGe {s t : Set V3} : affGt s t ⊆ affGe s t := by
  intro z hz
  simp only [affGt, affGe, Set.mem_setOf_eq, Affsign] at hz ⊢
  obtain ⟨f, hfin, hv, hpos, hone⟩ := hz
  exact ⟨f, hfin, hv, fun w hw => le_of_lt (hpos w hw), hone⟩

/-- `aff_ge {x} ∅ = {x}`。 -/
private theorem w3b_affGe_empty (x : V3) : affGe {x} (∅ : Set V3) = {x} := by
  ext y
  simp only [affGe, Set.mem_setOf_eq, Affsign, Set.mem_singleton_iff]
  constructor
  · rintro ⟨f, hfin, hsum, -, hone⟩
    have hTeq : hfin.toFinset = ({x} : Finset V3) := by ext z; simp
    rw [hTeq, Finset.sum_singleton] at hsum hone
    rw [hsum, hone, one_smul]
  · intro heq
    rw [heq]
    have hfin : ({x} ∪ (∅ : Set V3)).Finite :=
      (Set.finite_singleton x).union Set.finite_empty
    have hTeq : hfin.toFinset = ({x} : Finset V3) := by
      ext z
      simp
    refine ⟨fun _ => 1, hfin, ?_, ?_, ?_⟩
    · rw [hTeq]
      simp
    · intro z hz
      simp at hz
    · rw [hTeq]
      simp

/-- `aff_ge {x} {v}` 的带号射线提取（系数 `t ≥ 0`）。 -/
private theorem w3b_affGe_single_ray {x v z : V3} (hxv : x ≠ v) (hmem : z ∈ affGe {x} {v}) :
    ∃ t : ℝ, 0 ≤ t ∧ z = (1 - t) • x + t • v := by
  obtain ⟨f, hfin, hvz, hpos, hone⟩ := hmem
  rw [sum_insert_single_s hfin hxv] at hone
  rw [sum_insert_single_v hfin hxv] at hvz
  refine ⟨f v, hpos v (Set.mem_singleton_iff.mpr rfl), ?_⟩
  have hfx : f x = 1 - f v := by linarith
  rw [hvz, hfx]

/-- `aff_lt {x} {v}` 的带号射线提取（系数 `t < 0`）。 -/
private theorem w3b_affLt_single_ray {x v z : V3} (hxv : x ≠ v) (hmem : z ∈ affLt {x} {v}) :
    ∃ t : ℝ, t < 0 ∧ z = (1 - t) • x + t • v := by
  obtain ⟨f, hfin, hvz, hneg, hone⟩ := hmem
  rw [sum_insert_single_s hfin hxv] at hone
  rw [sum_insert_single_v hfin hxv] at hvz
  refine ⟨f v, hneg v (Set.mem_singleton_iff.mpr rfl), ?_⟩
  have hfx : f x = 1 - f v := by linarith
  rw [hvz, hfx]

/-- `aff_ge {x} {v}` 的组合成员构造。 -/
private theorem w3b_affGe_single_intro {x v z : V3} (hxv : x ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hy : z = (1 - t) • x + t • v) : z ∈ affGe {x} {v} := by
  have hfin : ({x} ∪ {v} : Set V3).Finite :=
    (Set.finite_singleton x).union (Set.finite_singleton v)
  refine ⟨fun w => if w = v then t else 1 - t, hfin, ?_, ?_, ?_⟩
  · rw [sum_insert_single_v hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    exact hy
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    simp only [hw, if_pos rfl, if_true]
    exact ht
  · rw [sum_insert_single_s hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    ring

/-- `aff_lt {x} {v}` 的组合成员构造。 -/
private theorem w3b_affLt_single_intro {x v z : V3} (hxv : x ≠ v) (t : ℝ) (ht : t < 0)
    (hy : z = (1 - t) • x + t • v) : z ∈ affLt {x} {v} := by
  have hfin : ({x} ∪ {v} : Set V3).Finite :=
    (Set.finite_singleton x).union (Set.finite_singleton v)
  refine ⟨fun w => if w = v then t else 1 - t, hfin, ?_, ?_, ?_⟩
  · rw [sum_insert_single_v hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    exact hy
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    simp only [hw, if_pos rfl, if_true]
    exact ht
  · rw [sum_insert_single_s hfin hxv]
    simp only [if_neg hxv, if_pos rfl, if_true]
    ring

/-- 两点锥成员的三系数提取。 -/
private theorem w3b_affGe_pair_ray {x u v z : V3} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (hmem : z ∈ affGe {x} {u, v}) :
    ∃ a b c : ℝ, a + b + c = 1 ∧ 0 ≤ b ∧ 0 ≤ c ∧ z = a • x + b • u + c • v := by
  obtain ⟨f, hfin, hvz, hsign, hone⟩ := hmem
  have hT : hfin.toFinset = ({x, u, v} : Finset V3) := by
    apply Finset.ext
    intro w
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    try tauto
  rw [hT, Finset.sum_insert (by simp [hxu, hxv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton] at hone
  rw [hT, Finset.sum_insert (by simp [hxu, hxv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton] at hvz
  rw [← add_assoc] at hone hvz
  exact ⟨f x, f u, f v, hone, hsign u (by simp), hsign v (by simp), hvz⟩

/-- 两点锥成员的三系数构造。 -/
private theorem w3b_affGe_pair_intro {x u v z : V3} (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    {a b c : ℝ} (habc : a + b + c = 1) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hz : z = a • x + b • u + c • v) : z ∈ affGe {x} {u, v} := by
  show Affsign (fun r => (0:ℝ) ≤ r) ({x} : Set V3) ({u, v} : Set V3) z
  refine Affsign.of_triple (x := x) (v := u) (u := v) (y := z) b c hb hc ?_ hxu hxv huv
  have h1 : 1 - b - c = a := by linarith
  rw [h1]
  exact hz

/-- `Collinear3 a b c → Collinear3 a c b`。 -/
private theorem w3b_col3_swap {a b c : V3} (h : Collinear3 a b c) : Collinear3 a c b := by
  have hset : ({a, c, b} : Set V3) = {a, b, c} := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  show Collinear ℝ ({a, c, b} : Set V3)
  rw [hset]
  exact h


/-! ## Affine-sign lemmas and the generic/circular/lunar trichotomy
(WRGCVDR.hl:2954–3328) -/

/-- WRGCVDR.hl:2954 `AFF_GE_TO_AFF_GT2_GE1`. -/
theorem AFF_GE_TO_AFF_GT2_GE1 {x u v : V3} (hu : u ≠ x) (hv : v ≠ x) :
    affGe {x} {u, v} = affGt {x} {u, v} ∪ affGe {x} {u} ∪ affGe {x} {v} := by
  by_cases huv : u = v
  · rw [huv]
    have hset : ({v, v} : Set V3) = {v} := by ext z; simp
    rw [hset]
    ext z
    constructor
    · intro hz
      exact Set.mem_union_right (affGt {x} {v} ∪ affGe {x} {v}) hz
    · intro hz
      rcases (Set.mem_union _ _ _).mp hz with h | h
      · rcases (Set.mem_union _ _ _).mp h with h | h
        · exact w3b_affGt_sub_affGe h
        · exact h
      · exact h
  · have hxu : x ≠ u := Ne.symm hu
    have hxv : x ≠ v := Ne.symm hv
    ext z
    constructor
    · intro hz
      obtain ⟨a, b, c, habc, hb, hc, hzabc⟩ := w3b_affGe_pair_ray hxu hxv huv hz
      rcases lt_trichotomy b 0 with hb0 | hb0 | hb0
      · exact absurd hb0 (by linarith)
      · rw [hb0] at habc hzabc
        simp only [add_zero, zero_smul] at habc hzabc
        have ha : a = 1 - c := by linarith
        rw [ha] at hzabc
        exact Set.mem_union_right (affGt {x} {u, v} ∪ affGe {x} {u})
          (w3b_affGe_single_intro hxv c hc hzabc)
      · rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
        · exact absurd hc0 (by linarith)
        · rw [hc0] at habc hzabc
          simp only [add_zero, zero_smul] at habc hzabc
          have ha : a = 1 - b := by linarith
          rw [ha] at hzabc
          exact Set.mem_union_left (affGe {x} {v})
            (Set.mem_union_right (affGt {x} {u, v})
              (w3b_affGe_single_intro hxu b hb hzabc))
        · have hz' : z = (1 - b - c) • x + b • u + c • v := by
            have h1 : 1 - b - c = a := by linarith
            rw [h1]
            exact hzabc
          exact Set.mem_union_left (affGe {x} {v})
            (Set.mem_union_left (affGe {x} {u})
              (Affsign.of_triple (x := x) (v := u) (u := v) (y := z) b c hb0 hc0 hz'
                hxu hxv huv))
    · intro hz
      rcases (Set.mem_union _ _ _).mp hz with h | h
      · rcases (Set.mem_union _ _ _).mp h with h | h
        · exact w3b_affGt_sub_affGe h
        · obtain ⟨t, ht, hzt⟩ := w3b_affGe_single_ray hxu h
          have habc : (1 - t) + t + 0 = 1 := by ring
          have hz' : z = (1 - t) • x + t • u + (0:ℝ) • v := by
            rw [zero_smul, add_zero]
            exact hzt
          exact w3b_affGe_pair_intro hxu hxv huv habc ht (le_refl 0) hz'
      · obtain ⟨t, ht, hzt⟩ := w3b_affGe_single_ray hxv h
        have habc : (1 - t) + 0 + t = 1 := by ring
        have hz' : z = (1 - t) • x + (0:ℝ) • u + t • v := by
          rw [zero_smul, add_zero]
          exact hzt
        exact w3b_affGe_pair_intro hxu hxv huv habc (le_refl 0) ht hz'


/-- WRGCVDR.hl:3011 `AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL`. -/
theorem AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL {u v : V3} (hv : v ≠ 0) (hu : u ≠ 0)
    (hne : affGe {0} {v} ∩ affLt {0} {u} ≠ ∅) :
    u ≠ v ∧ Collinear3 0 u v := by
  obtain ⟨z, hz12⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hz1, hz2⟩ := (mem_inter_iff z _ _).mp hz12
  obtain ⟨t, ht, hzt⟩ := w3b_affGe_single_ray (x := (0:V3)) (v := v) (Ne.symm hv) hz1
  obtain ⟨s, hs, hzs⟩ := w3b_affLt_single_ray (x := (0:V3)) (v := u) (Ne.symm hu) hz2
  rw [smul_zero, zero_add] at hzt hzs
  have huvne : u ≠ v := by
    intro heq
    rw [heq] at hzs
    have hts : (t - s) • v = (0:V3) := by
      rw [sub_smul, ← hzt, hzs, sub_self]
    rcases smul_eq_zero.mp hts with h1 | h1
    · rw [← sub_eq_zero.mp h1] at hs
      linarith
    · exact hv h1
  refine ⟨huvne, ?_⟩
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hzt
    have hz0 : s • u = (0:V3) := by rw [← hzs, hzt]
    rcases smul_eq_zero.mp hz0 with h1 | h1
    · exact absurd h1 (by linarith)
    · exact hu h1
  have hveq : v = (s / t) • u := by
    apply smul_right_injective V3 ht0
    show t • v = t • ((s / t) • u)
    rw [← hzt, smul_smul]
    rw [show t * (s / t) = s from by field_simp]
    exact hzs
  exact (collinear3_iff_smul (v := (0:V3)) (w := u) (w1 := v) hu).mpr
    ⟨s / t, by rw [sub_zero, sub_zero]; exact hveq⟩

/-- 探针辅助：generic 臂的 lunar 排除内核。 -/
private theorem w3b_lunar_absent {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hlf : localFan_p3 V E FF) (hgen : generic_p3 V E) {p q : V3}
    (hsub : {p, q} ⊆ V) (hpq : p ≠ q) (hcol : Collinear3 0 p q) : False := by
  obtain ⟨H, hdarts, -, hnode, -, hfan, -, hdih⟩ := hlf
  have hf2 : (0:V3) ∉ V := hfan.2.2.2.1
  have hpV : p ∈ V := hsub (Set.mem_insert p {q})
  have hqV : q ∈ V := hsub (by simp)
  have hp0 : p ≠ 0 := fun he => hf2 (by rw [← he]; exact hpV)
  have hq0 : q ≠ 0 := fun he => hf2 (by rw [← he]; exact hqV)
  have hdne : dartsOfHyp_p3 E V ≠ ∅ := FAN_IMP_NOT_EMPTY_DARTS hfan
  have hk0 : FF.ncard ≠ 0 := by
    intro h0
    rw [h0] at hdih
    have hc0 : H.darts.card = 0 := by rw [hdih.1]
    have hE : H.darts = ∅ := Finset.card_eq_zero.mp hc0
    exact hdne (by rw [← hdarts, hE]; simp)
  obtain ⟨q', hq'V, hdart⟩ := IN_V_OF_FAN_EXISTS_DART hfan.1 hpV
  have hq'0 : q' ≠ 0 := fun he => hf2 (by rw [← he]; exact hq'V)
  have hdartH : (p, q') ∈ H.darts := Finset.mem_coe.mp (by rw [hdarts]; exact hdart)
  rcases (Set.mem_union _ _ _).mp hdart with hord | hself
  · -- 真边（ord-pair）
    have hE : {p, q'} ∈ E := hord
    have hpq'ne : p ≠ q' := by
      intro he
      obtain ⟨hfin, hcard⟩ := hfan.2.1 {p, q'} hE
      have hset : ({p, q'} : Set V3) = {q'} := by
        rw [he]; ext z; simp
      have hc1 : hfin.toFinset = ({q'} : Finset V3) := by
        ext z
        simp only [Set.Finite.mem_toFinset, hset, Set.mem_singleton_iff,
          Finset.mem_singleton]
      rw [hc1, Finset.card_singleton] at hcard
      exact absurd hcard (by norm_num)
    obtain ⟨t, ht⟩ := (collinear3_iff_smul (v := (0:V3)) (w := p) (w1 := q) hp0).mp hcol
    simp only [sub_zero] at ht
    rcases lt_trichotomy t 0 with ht0 | ht0 | ht0
    · -- t < 0：-q ∈ aff_ge {0} {p,q'} ∩ aff_lt {0} {q}
      have hnegq : -q = (1 - (-t) - 0) • (0:V3) + (-t) • p + (0:ℝ) • q' := by
        rw [smul_zero, zero_smul, add_zero, zero_add, neg_smul, ← ht]
      have hge : (-q) ∈ affGe ({0} : Set V3) {p, q'} :=
        Affsign.of_triple (x := (0:V3)) (v := p) (u := q') (y := -q) (-t) 0
          (by linarith) (le_refl 0) hnegq (Ne.symm hp0) (Ne.symm hq'0) hpq'ne
      have hlt : (-q) ∈ affLt ({0} : Set V3) {q} :=
        w3b_affLt_single_intro (x := (0:V3)) (v := q) (z := -q) (Ne.symm hq0) (-1)
          (by norm_num) (by rw [smul_zero, zero_add, neg_one_smul])
      have hmem : (-q) ∈ affGe ({0} : Set V3) {p, q'} ∩ affLt ({0} : Set V3) {q} :=
        Set.mem_inter hge hlt
      rw [hgen p q' q hE hqV] at hmem
      exact hmem
    · -- t = 0：q = 0
      rw [ht0, zero_smul] at ht
      exact hq0 ht
    · -- 0 < t：同射线矛盾（fan7）
      have hqp : q ∈ affGe {0} {p} :=
        w3b_affGe_single_intro (x := (0:V3)) (v := p) (z := q) (Ne.symm hp0) t
          (le_of_lt ht0) (by rw [smul_zero, zero_add]; exact ht)
      have hqq : q ∈ affGe {0} {q} :=
        w3b_affGe_single_intro (x := (0:V3)) (v := q) (z := q) (Ne.symm hq0) 1
          (by norm_num) (by rw [smul_zero, zero_add, one_smul])
      have h12 := FAN7_SIMPLE hfan.2.2.2.2.2 p q hpV hqV
      rw [Set.singleton_inter_of_notMem (fun hm => hpq (Set.mem_singleton_iff.mp hm)),
        w3b_affGe_empty] at h12
      have hmem : q ∈ ({0} : Set V3) := by rw [← h12]; exact mem_inter hqp hqq
      exact hq0 (Set.mem_singleton_iff.mp hmem)
  · -- 自配对：node 映射不动点
    obtain ⟨-, -, hEE0⟩ := hself
    have hEE : EE_p3 p E = ∅ := hEE0
    have hfix : (H.nodeMap : V3 × V3 → V3 × V3) (p, q') ≠ (p, q') :=
      DIH2K_IMP_NODE_MAP_X_DIFF_X hdih hk0 _ hdartH
    refine hfix ?_
    rw [hnode]
    simp only [nnOfHyp_p3, if_pos hdart]
    simp only [hEE, W_SUBSET_SINGLETON_IMP_IDE (Set.empty_subset {q'})]


/-- WRGCVDR.hl:3056 `CIZMRRH`: a local fan is generically placed, or
circular, or lunar — exclusively. -/
theorem CIZMRRH {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (_hlf : localFan_p3 V E FF) :
    generic_p3 V E ∧ ¬(circular_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      circular_p3 V E ∧ ¬(generic_p3 V E ∨ ∃ v w, lunar_p3 (v, w) V E) ∨
      (∃ v w, lunar_p3 (v, w) V E) ∧ ¬(generic_p3 V E ∨ circular_p3 V E) := by
  by_cases hgen : generic_p3 V E
  · refine Or.inl ⟨hgen, ?_⟩
    intro hneg
    rcases hneg with hc | hd0
    · have hc' : ∃ a b c : V3, {a, b} ∈ E ∧ c ∈ V ∧
          ¬(affGt ({0} : Set V3) {a, b} ∩ affLt ({0} : Set V3) {c} = ∅) := hc
      obtain ⟨a, b, c, he, hu, hgt⟩ := hc'
      obtain ⟨z, hz12⟩ := Set.nonempty_iff_ne_empty.mpr hgt
      obtain ⟨hz1, hz2⟩ := (mem_inter_iff z _ _).mp hz12
      have hmem : z ∈ affGe ({0} : Set V3) {a, b} ∩ affLt ({0} : Set V3) {c} :=
        Set.mem_inter (w3b_affGt_sub_affGe hz1) hz2
      rw [hgen a b c he hu] at hmem
      exact hmem
    · obtain ⟨d, e, hd⟩ := hd0
      have hd' : ¬circular_p3 V E ∧ {d, e} ⊆ V ∧ d ≠ e ∧ Collinear3 0 d e := hd
      exact w3b_lunar_absent _hlf hgen hd'.2.1 hd'.2.2.1 hd'.2.2.2
  · by_cases hcirc : circular_p3 V E
    · refine Or.inr (Or.inl ⟨hcirc, ?_⟩)
      intro hneg
      rcases hneg with hg | hd0
      · exact hgen hg
      · obtain ⟨d, e, hd⟩ := hd0
        have hd' : ¬circular_p3 V E ∧ {d, e} ⊆ V ∧ d ≠ e ∧ Collinear3 0 d e := hd
        exact hd'.1 hcirc
    · have hgen' : ¬∀ v w u : V3, {v, w} ∈ E → u ∈ V →
          affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅ := hgen
      push_neg at hgen'
      obtain ⟨v, w, u, he, hu, hne⟩ := hgen'
      obtain ⟨z, hz12⟩ := hne
      obtain ⟨hz1, hz2⟩ := (mem_inter_iff z _ _).mp hz12
      obtain ⟨-, -, -, -, -, hfan, -, -⟩ := _hlf
      have hsubU : ⋃₀ E ⊆ V := hfan.1
      have hvE : v ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{v, w}, he, Set.mem_insert v {w}⟩
      have hwE : w ∈ ⋃₀ E := Set.mem_sUnion.mpr ⟨{v, w}, he, Set.mem_insert_of_mem v rfl⟩
      have hv0 : v ≠ 0 := FAN_IMP_DIFF hfan v (Or.inr hvE)
      have hw0 : w ≠ 0 := FAN_IMP_DIFF hfan w (Or.inr hwE)
      have hu0 : u ≠ 0 := FAN_IMP_DIFF hfan u (Or.inl hu)
      have hz1' : z ∈ affGe ({0} : Set V3) {v, w} := hz1
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [AFF_GE_TO_AFF_GT2_GE1 (x := (0:V3)) hv0 hw0] at hz1
        rcases (Set.mem_union _ _ _).mp hz1 with hzgt | hzw
        · rcases (Set.mem_union _ _ _).mp hzgt with hzgt' | hzv
          · exact absurd ⟨v, w, u, he, hu,
              Set.nonempty_iff_ne_empty.mp ⟨z, hzgt', hz2⟩⟩ hcirc
          · obtain ⟨hne2, hcol⟩ :=
              AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL (u := u) (v := v) hv0 hu0
                (Set.nonempty_iff_ne_empty.mp ⟨z, hzv, hz2⟩)
            refine ⟨v, u, ?_⟩
            refine ⟨hcirc, ?_, Ne.symm hne2, w3b_col3_swap hcol⟩
            intro z2 hz2'
            rcases Set.mem_insert_iff.mp hz2' with rfl | hz2'
            · exact hsubU hvE
            · rw [Set.mem_singleton_iff.mp hz2']
              exact hu
        · obtain ⟨hne2, hcol⟩ :=
            AFF_GE_INTER_AFF_LT_IMP_NOT_EQ_COL (u := u) (v := w) hw0 hu0
              (Set.nonempty_iff_ne_empty.mp ⟨z, hzw, hz2⟩)
          refine ⟨w, u, ?_⟩
          refine ⟨hcirc, ?_, Ne.symm hne2, w3b_col3_swap hcol⟩
          intro z2 hz2'
          rcases Set.mem_insert_iff.mp hz2' with rfl | hz2'
          · exact hsubU hwE
          · rw [Set.mem_singleton_iff.mp hz2']
            exact hu
      · rintro (hg | hc)
        · have hmem : z ∈ affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} :=
            Set.mem_inter hz1' hz2
          rw [hg v w u he hu] at hmem
          exact hmem
        · exact hcirc hc

end Kepler.Text
