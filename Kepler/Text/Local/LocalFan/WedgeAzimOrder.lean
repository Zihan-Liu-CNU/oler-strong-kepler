module

public import Kepler.Text.Local.LocalFan.OrbitKit

@[expose] public section

/-!
# Local Fan Wedge Geometry and Azimuth Ordering (`local_lemmas.hl` Part 2, `KOMWBWC`)

Port of the affine-wedge and cyclic azimuth ordering theorems from Flyspeck
`local/local_lemmas.hl`:
* `COLLINEAR_ONCE_VEC_0`, `AFF_GE11`, `AFF_GE22`, `WEDGE_GE_EQ_AFF_GE`.
* `RHO_NODE_IS_SUCCESEOR_AZIM`, `FIRST_AZIM_CYCLE_EQ_RHO_NODE`,
  `SEQUENCE_OF_RHO_NODE_IS_SUC`, `V_AZIM_SMALLEST_ELMS`, `AZIM_LAST_POINT_IN_RHO_SET`.
* `LOFA_IMP_DIS_ELMS` and `KOMWBWC`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- HOL `COLLINEAR_ONCE_VEC_0` (local_lemmas.hl:973). -/
theorem COLLINEAR_ONCE_VEC_0 {x : V3} (hx : x ≠ 0) (y : V3) :
    Collinear ℝ ({0, x, y} : Set V3) ↔ ∃ t : ℝ, y = t • x := by
  have hx' : (0:V3) ≠ x := fun h => hx h.symm
  constructor
  · intro hcol
    rcases (collinear_triple_iff (x := (0:V3)) (v := x) (u := y)).mp hcol with
      hmem | h0
    · obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
      refine ⟨r, ?_⟩
      have h2 := hr
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero,
        smul_zero, add_zero] at h2
      exact h2.symm
    · exact absurd h0 hx'
  · intro ht
    obtain ⟨t, ht2⟩ := ht
    have hmem : y ∈ affineSpan ℝ ({0, x} : Set V3) :=
      mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, by
        rw [AffineMap.lineMap_apply, ht2]
        simp⟩
    exact (collinear_triple_iff (x := (0:V3)) (v := x) (u := y)).mpr
      (Or.inl hmem)

/-- HOL `AFF_GE11` (local_lemmas.hl:984). -/
theorem AFF_GE11 (x v : V3) (hxv : x ≠ v) :
    affGe ({x} : Set V3) ({v} : Set V3) =
      {y : V3 | ∃ t1 t2 : ℝ, 0 ≤ t2 ∧ t1 + t2 = 1 ∧ y = t1 • x + t2 • v} := by
  have hfin : (({x} ∪ {v} : Set V3) : Set V3).Finite := by simp
  have hEq : hfin.toFinset = ({x, v} : Finset V3) := by
    ext w
    simp [Set.Finite.mem_toFinset, hxv]
    tauto
  ext y
  constructor
  · intro hy
    obtain ⟨f, hf, hy2, hsgn, hsum⟩ := hy
    rw [hEq] at hy2 hsum
    have hy3 : y = f x • x + f v • v := by simpa [hxv] using hy2
    have hs3 : f x + f v = 1 := by simpa [hxv] using hsum
    exact ⟨f x, f v, hsgn v (by simp), hs3, hy3⟩
  · intro hy
    obtain ⟨t1, t2, ht2, hsum, hy2⟩ := hy
    refine ⟨fun w => if w = v then t2 else if w = x then t1 else 0, hfin, ?_, ?_, ?_⟩
    · rw [hy2, hEq]
      simp [hxv]
    · intro w hw
      simp only [Set.mem_singleton_iff] at hw
      rw [hw]
      simp
      exact ht2
    · rw [hEq]
      simp [hxv, hsum]

/-- HOL `X_IN_AFF_GE11` (local_lemmas.hl:990). -/
theorem X_IN_AFF_GE11 (x c : V3) (hcx : c ≠ x) : x ∈ affGe ({c} : Set V3) ({x} : Set V3) := by
  rw [AFF_GE11 c x hcx]
  refine ⟨0, 1, by norm_num, by norm_num, ?_⟩
  simp

/-- HOL `FAN_IN_AFF_GE_IMP_EQ` (local_lemmas.hl:996) — filled (POS_DIRECT
wave 2026-10-08): fan7 on `e1 = {a, b} ∈ E` and `e2 = {v}` (singleton of `V`)
collapses the intersection `affGe {x} {a,b} ∩ affGe {x} {v}` to
`affGe {x} ∅ = {x}` once `v ∉ {a, b}`; `v` sits in the intersection
(`X_IN_AFF_GE11`) while `fan2` keeps `v ≠ x` — contradiction. -/
theorem FAN_IN_AFF_GE_IMP_EQ {x a b v : V3} (hfan : FAN x V E) (hv : v ∈ V)
    (he : ({a, b} : Set V3) ∈ E) (hmem : v ∈ affGe ({x} : Set V3) ({a, b} : Set V3)) :
    v = a ∨ v = b := by
  by_cases hcase : v = a ∨ v = b
  · exact hcase
  · exfalso
    have hvx : v ≠ x := FAN_IMP_V_DIFF hfan v hv
    have h7 := hfan.2.2.2.2.2 ({a, b} : Set V3) (Set.mem_union_left _ he) ({v} : Set V3)
      (Set.mem_union_right _ ⟨v, hv, rfl⟩)
    have habv : (({a, b} : Set V3) ∩ {v} : Set V3) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      intro z hz
      have h1 : z ∈ ({a, b} : Set V3) := hz.1
      have h2 : z = v := hz.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h | h
      · exact hcase (Or.inl (h2.symm.trans h))
      · exact hcase (Or.inr (h2.symm.trans h))
    have hv2 : v ∈ affGe ({x} : Set V3) ({v} : Set V3) := X_IN_AFF_GE11 v x (Ne.symm hvx)
    have hint : v ∈ affGe ({x} : Set V3) ({a, b} : Set V3) ∩
        affGe ({x} : Set V3) ({v} : Set V3) := ⟨hmem, hv2⟩
    rw [h7, habv] at hint
    -- v ∈ affGe {x} ∅ → v = x
    have hcollapse : ∀ z : V3, z ∈ affGe ({x} : Set V3) (∅ : Set V3) → z = x := by
      intro z hz
      simp only [affGe, Set.mem_setOf_eq, Affsign] at hz
      obtain ⟨f, hfin, hval, -, hsum⟩ := hz
      have hTs : hfin.toFinset = ({x} : Finset V3) := by
        ext w
        simpa using hfin.mem_toFinset w
      rw [hTs] at hval hsum
      rw [Finset.sum_singleton] at hsum
      simpa [hsum] using hval
    exact hvx (hcollapse v hint)

/-- HOL `AFF_GE22` (local_lemmas.hl:1030) — filled (POS_DIRECT wave
2026-10-08): mirror of `affGt2_2` (Planarity) with `0 <` weakened to `0 ≤`.
The Disjoint hypothesis excludes only cross-set coincidences, so the four
coincidence branches (`a = b`, `x = y`, both, neither) are taken separately;
in each, the finset-sum support is identified through an explicit set-level
`hset` bridge and the coefficient function is an `if`-chain. -/
theorem AFF_GE22 (a b x y : V3) (hdis : Disjoint ({a, b} : Set V3) ({x, y} : Set V3)) :
    affGe ({a, b} : Set V3) ({x, y} : Set V3) =
      {z : V3 | ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧
        aa + bb + xx + yy = 1 ∧ z = aa • a + bb • b + xx • x + yy • y} := by
  have hd' := Set.disjoint_left.mp hdis
  have hax : a ≠ x := fun he => hd' (Set.mem_insert _ _) (by rw [he]; simp)
  have hay : a ≠ y := fun he => hd' (Set.mem_insert _ _) (by rw [he]; simp)
  have hbx : b ≠ x := fun he =>
    hd' (Set.mem_insert_of_mem _ (Set.mem_singleton b)) (by rw [he]; simp)
  have hby : b ≠ y := fun he =>
    hd' (Set.mem_insert_of_mem _ (Set.mem_singleton b)) (by rw [he]; simp)
  ext z
  simp only [affGe, Set.mem_setOf_eq, Affsign]
  constructor
  · rintro ⟨f, hfin, hval, hpos, hsum⟩
    by_cases hab : a = b
    · by_cases hxy : x = y
      · -- a = b, x = y: 求和集 {a, x}
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hT : hfin.toFinset = ({a, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax]), Finset.sum_singleton] at hval hsum
        refine ⟨f a, 0, f x, 0, hpos x (by simp), by norm_num, by linarith, ?_⟩
        rw [← hab, ← hxy, hval]
        simp
      · -- a = b: 求和集 {a, x, y}
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x, y} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hT : hfin.toFinset = ({a, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax, hay]),
          Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hsum
        refine ⟨f a, 0, f x, f y, hpos x (by simp), hpos y (by simp), by linarith, ?_⟩
        rw [← hab, hval]
        module
    · by_cases hxy : x = y
      · -- x = y: 求和集 {a, b, x}
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, b, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
          tauto
        have hT : hfin.toFinset = ({a, b, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax, hab]),
          Finset.sum_insert (by simp [hbx]), Finset.sum_singleton] at hval hsum
        refine ⟨f a, f b, f x, 0, hpos x (by simp), by norm_num, by linarith, ?_⟩
        rw [← hxy, hval]
        module
      · -- 四点互异
        have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          simp
          tauto
        rw [hT] at hval hsum
        rw [Finset.sum_insert (by simp [hax, hay, hab]),
          Finset.sum_insert (by simp [hbx, hby]),
          Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hsum
        exact ⟨f a, f b, f x, f y, hpos x (by simp), hpos y (by simp), by linarith,
          by rw [hval]; abel⟩
  · rintro ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩
    have hfin : (({a, b} : Set V3) ∪ ({x, y} : Set V3)).Finite :=
      ((Set.finite_singleton b).insert a).union ((Set.finite_singleton y).insert x)
    by_cases hab : a = b
    · by_cases hxy : x = y
      · -- a = b, x = y: f 在 {a, x} 上
        have hzy' : z = (aa + bb) • a + (xx + yy) • x := by
          rw [hzy, hab, ← hxy]; module
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hTeq : hfin.toFinset = ({a, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        refine ⟨fun w => if w = x then xx + yy else aa + bb, hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax]), Finset.sum_singleton]
          show z = (if a = x then xx + yy else aa + bb) • a +
            (if x = x then xx + yy else aa + bb) • x
          rw [if_neg hax, if_pos (rfl : x = x)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]; show 0 ≤ (if x = x then (xx + yy : ℝ) else aa + bb)
            rw [if_pos (rfl : x = x)]; linarith
          · rw [hw]; show 0 ≤ (if y = x then (xx + yy : ℝ) else aa + bb)
            rw [if_pos hxy.symm]; linarith
        · rw [hTeq, Finset.sum_insert (by simp [hax]), Finset.sum_singleton]
          show (if a = x then xx + yy else aa + bb) +
            (if x = x then xx + yy else aa + bb) = 1
          rw [if_neg hax, if_pos (rfl : x = x)]
          linarith
      · -- a = b: f 在 {a, x, y} 上
        have hzy' : z = (aa + bb) • a + (xx • x + yy • y) := by
          rw [hzy, hab]; module
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, x, y} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
        have hTeq : hfin.toFinset = ({a, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        refine ⟨fun w => if w = x then xx else if w = y then yy else aa + bb,
          hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show z = (if a = x then xx else if a = y then yy else aa + bb) • a +
            ((if x = x then xx else if x = y then yy else aa + bb) • x +
              (if y = x then xx else if y = y then yy else aa + bb) • y)
          rw [if_neg hax, if_neg hay, if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            show 0 ≤ (if x = x then (xx : ℝ) else if x = y then yy else aa + bb)
            rw [if_pos (rfl : x = x)]
            exact hxx
          · rw [hw]
            show 0 ≤ (if y = x then (xx : ℝ) else if y = y then yy else aa + bb)
            rw [if_neg (Ne.symm hxy), if_pos (rfl : y = y)]
            exact hyy
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show (if a = x then xx else if a = y then yy else aa + bb) +
            ((if x = x then xx else if x = y then yy else aa + bb) +
              (if y = x then xx else if y = y then yy else aa + bb)) = 1
          rw [if_neg hax, if_neg hay, if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          linarith
    · by_cases hxy : x = y
      · -- x = y: f 在 {a, b, x} 上
        have hzy' : z = aa • a + (bb • b + (xx + yy) • x) := by
          rw [hzy, ← hxy]; module
        have hset : (({a, b} : Set V3) ∪ ({x, y} : Set V3)) = ({a, b, x} : Set V3) := by
          ext w
          rw [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          simp [hab, hxy]
          tauto
        have hTeq : hfin.toFinset = ({a, b, x} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, hset]
          simp
        refine ⟨fun w => if w = x then xx + yy else if w = b then bb else aa,
          hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax, hab]),
            Finset.sum_insert (by simp [hbx]), Finset.sum_singleton]
          show z = (if a = x then xx + yy else if a = b then bb else aa) • a +
            ((if b = x then xx + yy else if b = b then bb else aa) • b +
              (if x = x then xx + yy else if x = b then bb else aa) • x)
          rw [if_neg hax, if_neg hab, if_neg hbx, if_pos (rfl : b = b),
            if_pos (rfl : x = x)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            show 0 ≤ (if x = x then (xx + yy : ℝ) else if x = b then bb else aa)
            rw [if_pos (rfl : x = x)]
            linarith
          · rw [hw]
            show 0 ≤ (if y = x then (xx + yy : ℝ) else if y = b then bb else aa)
            rw [if_pos hxy.symm]
            linarith
        · rw [hTeq, Finset.sum_insert (by simp [hax, hab]),
            Finset.sum_insert (by simp [hbx]), Finset.sum_singleton]
          show (if a = x then xx + yy else if a = b then bb else aa) +
            ((if b = x then xx + yy else if b = b then bb else aa) +
              (if x = x then xx + yy else if x = b then bb else aa)) = 1
          rw [if_neg hax, if_neg hab, if_neg hbx, if_pos (rfl : b = b),
            if_pos (rfl : x = x)]
          linarith
      · -- 四点互异: f 在 {a, b, x, y} 上
        have hzy' : z = aa • a + (bb • b + (xx • x + yy • y)) := by
          rw [hzy]; abel
        have hTeq : hfin.toFinset = ({a, b, x, y} : Finset V3) := by
          ext w
          rw [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          simp
          tauto
        refine ⟨fun w => if w = x then xx else if w = y then yy else
          if w = b then bb else aa, hfin, ?_, ?_, ?_⟩
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay, hab]),
            Finset.sum_insert (by simp [hbx, hby]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show z = (if a = x then xx else if a = y then yy else if a = b then bb else aa) • a +
            ((if b = x then xx else if b = y then yy else if b = b then bb else aa) • b +
              ((if x = x then xx else if x = y then yy else if x = b then bb else aa) • x +
                (if y = x then xx else if y = y then yy else if y = b then bb else aa) • y))
          rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
            if_pos (rfl : b = b), if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          exact hzy'
        · intro w hw
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
          rcases hw with hw | hw
          · rw [hw]
            show 0 ≤ (if x = x then (xx : ℝ) else if x = y then yy else
              if x = b then bb else aa)
            rw [if_pos (rfl : x = x)]
            exact hxx
          · rw [hw]
            show 0 ≤ (if y = x then (xx : ℝ) else if y = y then yy else
              if y = b then bb else aa)
            rw [if_neg (Ne.symm hxy), if_pos (rfl : y = y)]
            exact hyy
        · rw [hTeq, Finset.sum_insert (by simp [hax, hay, hab]),
            Finset.sum_insert (by simp [hbx, hby]),
            Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
          show (if a = x then xx else if a = y then yy else if a = b then bb else aa) +
            ((if b = x then xx else if b = y then yy else if b = b then bb else aa) +
              ((if x = x then xx else if x = y then yy else if x = b then bb else aa) +
                (if y = x then xx else if y = y then yy else if y = b then bb else aa))) = 1
          rw [if_neg hax, if_neg hay, if_neg hab, if_neg hbx, if_neg hby,
            if_pos (rfl : b = b), if_pos (rfl : x = x), if_neg (Ne.symm hxy),
            if_pos (rfl : y = y)]
          linarith

/-- HOL `AZIM_EQ_0_GE_ALT2` (local_lemmas.hl:3477) — filled (POS_DIRECT wave
2026-10-08; 前向引用上移). On the `v0v1`-line the azim degenerates to 0 by
definition; off it, `azim_eq_zero_iff_alt` gives the `affGt` version and the
`Affsign` witness carries over from `0 <` to `0 ≤` (conversely a `w`-coefficient
of 0 would put `x` on the line, contra). -/
theorem AZIM_EQ_0_GE_ALT2 (v0 v1 w x : V3) (hw : ¬ Collinear ℝ ({v0, v1, w} : Set V3)) :
    azim v0 v1 w x = 0 ↔ x ∈ affGe ({v0, v1} : Set V3) ({w} : Set V3) := by
  have hw' : ¬ Collinear3 v0 v1 w := hw
  have hv0v1 : v0 ≠ v1 := fun he => hw' (collinear3_of_eq he.symm)
  have hw0 : w ≠ v0 := fun he => hw' (collinear3_pair_left he)
  have hw1' : w ≠ v1 := fun he => hw' (collinear3_pair_right he)
  have hdisj : Disjoint ({v0, v1} : Set V3) ({w} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu1 with h | h
    · exact hw0 ((Set.mem_singleton_iff.mp hu2).symm.trans h)
    · exact hw1' ((Set.mem_singleton_iff.mp hu2).symm.trans
        (Set.mem_singleton_iff.mp h))
  by_cases hxc : Collinear ℝ ({v0, v1, x} : Set V3)
  · -- x 在 v0v1 线上：两侧恒真
    have hax0 : azim v0 v1 w x = 0 := by
      unfold azim
      exact if_pos (Or.inr hxc)
    have hline : x ∈ affineSpan ℝ ({v0, v1} : Set V3) := by
      rcases (collinear_triple_iff (x := v0) (v := v1) (u := x)).mp hxc with h | h
      · exact h
      · exact absurd h hv0v1
    refine ⟨fun _ => ?_, fun _ => hax0⟩
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
    rw [mem_affGe_pair hdisj hv0v1]
    refine ⟨1 - t, t, 0, by norm_num, by norm_num, ?_⟩
    rw [AffineMap.lineMap_apply] at ht
    simp only [vsub_eq_sub, vadd_eq_add] at ht
    rw [← ht]
    module
  · -- 非退化 x：经 affGt 版本（azim_eq_zero_iff_alt）与 affGt ⊆ affGe
    rw [azim_eq_zero_iff_alt hw' hxc]
    constructor
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      exact ⟨f, hfin, hval, fun u hu => le_of_lt (hpos u hu), hsum⟩
    · rintro ⟨f, hfin, hval, hpos, hsum⟩
      -- 展开求和（支撑集 {v0, v1, w}）；hval0/hsum0 保留原形式供 Affsign 目标使用
      have hval0 := hval
      have hsum0 := hsum
      have hT : hfin.toFinset = ({v0, v1, w} : Finset V3) := by
        ext z
        rw [hfin.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        simp [Set.mem_singleton_iff]
        tauto
      rw [hT] at hval hsum
      rw [Finset.sum_insert (by simp [hv0v1, Ne.symm hw0]),
        Finset.sum_insert (by simp [Ne.symm hw1']), Finset.sum_singleton] at hval hsum
      by_cases hfw : f w = 0
      · -- f w = 0：x 落在 v0v1 线上，与 hxc 矛盾（空支）
        exfalso
        have hx2 : x = f v0 • v0 + f v1 • v1 := by rw [hfw] at hval; simpa using hval
        have hfv0 : f v0 = 1 - f v1 := by linarith
        rw [hfv0] at hx2
        have hxmem : x ∈ affineSpan ℝ ({v0, v1} : Set V3) :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨f v1, by
            rw [AffineMap.lineMap_apply]
            simp only [vsub_eq_sub, vadd_eq_add]
            rw [hx2]
            module⟩
        exact hxc ((collinear_triple_iff (x := v0) (v := v1) (u := x)).mpr
          (Or.inl hxmem))
      · refine ⟨f, hfin, hval0, fun u hu => ?_, hsum0⟩
        rw [Set.mem_singleton_iff] at hu
        rw [hu]
        exact lt_of_le_of_ne (hpos w (by simp)) (Ne.symm hfw)

/-- HOL `WEDGE_GE_EQ_AFF_GE` (local_lemmas.hl:3498) — filled (POS_DIRECT wave
2026-10-08; 前向引用上移). HOL route: `AZIM_EQ_0_GE_ALT2` collapses the
azimuthal 0-boundary onto `affGe {v0,v1} {w1}`; the azim-equal boundary lands
in `affGt {v0,v1} {w2}` (AZIM_EQ_ALT); the open interior is
`wedge = affGt {v0,v1} {w1,w2}` (WEDGE_LUNE_GT); conversely AFF_GE22 members
split on `yy = 0` / `xx = 0` / strict interior. -/
theorem WEDGE_GE_EQ_AFF_GE {v0 v1 w1 w2 : V3} (hlt : azim v0 v1 w1 w2 < Real.pi)
    (hw1 : ¬ Collinear ℝ ({v0, v1, w1} : Set V3))
    (hw2 : ¬ Collinear ℝ ({v0, v1, w2} : Set V3)) :
    wedgeGe_p2 v0 v1 w1 w2 = affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
  have hw1' : ¬ Collinear3 v0 v1 w1 := hw1
  have hw2' : ¬ Collinear3 v0 v1 w2 := hw2
  have hv0v1 : v0 ≠ v1 := fun he => hw1' (collinear3_of_eq he.symm)
  have hw1v0 : w1 ≠ v0 := fun he => hw1' (collinear3_pair_left he)
  have hw1v1 : w1 ≠ v1 := fun he => hw1' (collinear3_pair_right he)
  have hw2v0 : w2 ≠ v0 := fun he => hw2' (collinear3_pair_left he)
  have hw2v1 : w2 ≠ v1 := fun he => hw2' (collinear3_pair_right he)
  have hdisj12 : Disjoint ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu2 with h2 | h2
    · rcases Set.mem_insert_iff.mp hu1 with h1 | h1
      · exact hw1v0 (h2.symm.trans h1)
      · exact hw1v1 (h2.symm.trans (Set.mem_singleton_iff.mp h1))
    · rcases Set.mem_insert_iff.mp hu1 with h1 | h1
      · exact hw2v0 ((Set.mem_singleton_iff.mp h2).symm.trans h1)
      · exact hw2v1 ((Set.mem_singleton_iff.mp h2).symm.trans
          (Set.mem_singleton_iff.mp h1))
  have hdisj1 : Disjoint ({v0, v1} : Set V3) ({w1} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu1 with h1 | h1
    · exact hw1v0 ((Set.mem_singleton_iff.mp hu2).symm.trans h1)
    · exact hw1v1 ((Set.mem_singleton_iff.mp hu2).symm.trans
        (Set.mem_singleton_iff.mp h1))
  have hdisj2 : Disjoint ({v0, v1} : Set V3) ({w2} : Set V3) := by
    refine Set.disjoint_left.mpr ?_
    intro u hu1 hu2
    rcases Set.mem_insert_iff.mp hu1 with h1 | h1
    · exact hw2v0 ((Set.mem_singleton_iff.mp hu2).symm.trans h1)
    · exact hw2v1 ((Set.mem_singleton_iff.mp hu2).symm.trans
        (Set.mem_singleton_iff.mp h1))
  -- 单调包：affGe {v0,v1} {w1} / {w2} / affGt {v0,v1} {w1,w2} 均含于 affGe {v0,v1} {w1,w2}
  have hMono1 : ∀ z : V3, z ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    obtain ⟨t1, t2, t3, ht3, hsumt, hzq⟩ := (mem_affGe_pair hdisj1 hv0v1).mp hz
    rw [AFF_GE22 v0 v1 w1 w2 hdisj12]
    exact ⟨t1, t2, t3, 0, ht3, by norm_num, by linarith, by rw [hzq]; simp⟩
  have hMono2 : ∀ z : V3, z ∈ affGe ({v0, v1} : Set V3) ({w2} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    obtain ⟨t1, t2, t3, ht3, hsumt, hzq⟩ := (mem_affGe_pair hdisj2 hv0v1).mp hz
    rw [AFF_GE22 v0 v1 w1 w2 hdisj12]
    exact ⟨t1, t2, 0, t3, by norm_num, ht3, by linarith, by rw [hzq]; simp⟩
  have hMono3 : ∀ z : V3, z ∈ affGt ({v0, v1} : Set V3) ({w1, w2} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    rw [affGt2_2 hdisj12] at hz
    obtain ⟨t1, t2, t3, t4, ht3, ht4, hsumt, hzq⟩ := hz
    rw [AFF_GE22 v0 v1 w1 w2 hdisj12]
    exact ⟨t1, t2, t3, t4, le_of_lt ht3, le_of_lt ht4, hsumt, hzq⟩
  have hMono4 : ∀ z : V3, z ∈ affGt ({v0, v1} : Set V3) ({w2} : Set V3) →
      z ∈ affGe ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
    intro z hz
    obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hz
    have hzq' : z = (1 - c - h) • v0 + h • v1 + c • w2 := by
      have h2 : z = v0 + (c • (w2 - v0) + h • (v1 - v0)) := by
        rw [← hzq]; module
      rw [h2]; module
    have hz2 : z ∈ affGe ({v0, v1} : Set V3) ({w2} : Set V3) := by
      rw [mem_affGe_pair hdisj2 hv0v1]
      exact ⟨1 - c - h, h, c, le_of_lt hc, by ring, hzq'⟩
    exact hMono2 z hz2
  by_cases hw20 : azim v0 v1 w1 w2 = 0
  · -- 退化：wedgeGe = {azim w1 z = 0} = affGe {v0,v1} {w1}
    ext z
    constructor
    · rintro ⟨hle1, hle2⟩
      rw [hw20] at hle2
      have hz0 : azim v0 v1 w1 z = 0 := le_antisymm hle2 hle1
      exact hMono1 z ((AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mp hz0)
    · rintro hz
      rw [AFF_GE22 v0 v1 w1 w2 hdisj12] at hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := hz
      have hw2m : w2 ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) :=
        (AZIM_EQ_0_GE_ALT2 v0 v1 w1 w2 hw1).mp hw20
      obtain ⟨t1, t2, t3, ht3, hsumt, hw2q⟩ := (mem_affGe_pair hdisj1 hv0v1).mp hw2m
      have hyyt : yy * t1 + yy * t2 + yy * t3 = yy := by
        rw [← mul_add, ← mul_add, hsumt, mul_one]
      have hyy3 : 0 ≤ yy * t3 := mul_nonneg hyy ht3
      have hz1m : z ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) := by
        rw [mem_affGe_pair hdisj1 hv0v1]
        refine ⟨aa + yy * t1, bb + yy * t2, xx + yy * t3, by linarith, ?_, ?_⟩
        · linarith
        · rw [hzy, hw2q]
          simp only [smul_add, smul_smul, add_smul]
          abel
      have hz0 : azim v0 v1 w1 z = 0 := (AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mpr hz1m
      refine ⟨azim_nonneg v0 v1 w1 z, ?_⟩
      rw [hw20, hz0]
  · -- 主情形：0 < azim v0 v1 w1 w2 < π
    have h0w2 : 0 < azim v0 v1 w1 w2 :=
      lt_of_le_of_ne (azim_nonneg v0 v1 w1 w2) (Ne.symm hw20)
    ext z
    constructor
    · rintro ⟨hle1, hle2⟩
      by_cases hz0 : azim v0 v1 w1 z = 0
      · exact hMono1 z ((AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mp hz0)
      · have hzlt : 0 < azim v0 v1 w1 z := lt_of_le_of_ne hle1 (Ne.symm hz0)
        have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := by
          intro hcol
          exact hz0 (by
            unfold azim
            exact if_pos (Or.inr hcol))
        by_cases heq : azim v0 v1 w1 z = azim v0 v1 w1 w2
        · -- w2 侧边界
          have hzGt : z ∈ affGt ({v0, v1} : Set V3) ({w2} : Set V3) :=
            (azim_eq_azim_iff_alt hw1' hncz hw2').mp heq
          exact hMono4 z hzGt
        · -- 严格内侧：wedge = affGt {v0,v1} {w1,w2}
          have hzW : z ∈ Kepler.Geom.wedge v0 v1 w1 w2 := by
            simp only [Kepler.Geom.wedge, Set.mem_setOf_eq]
            exact ⟨hncz, hzlt, lt_of_le_of_ne hle2 heq⟩
          have hwEq := wedge_eq_affGt hw1' hw2' h0w2 hlt
          rw [hwEq] at hzW
          exact hMono3 z hzW
    · rintro hz
      rw [AFF_GE22 v0 v1 w1 w2 hdisj12] at hz
      obtain ⟨aa, bb, xx, yy, hxx, hyy, hone, hzy⟩ := hz
      by_cases hyy0 : yy = 0
      · -- w1 侧：azim w1 z = 0
        have hz1m : z ∈ affGe ({v0, v1} : Set V3) ({w1} : Set V3) := by
          rw [mem_affGe_pair hdisj1 hv0v1]
          refine ⟨aa, bb, xx, hxx, by linarith, ?_⟩
          rw [hyy0] at hzy
          simpa using hzy
        have haz0 : azim v0 v1 w1 z = 0 := (AZIM_EQ_0_GE_ALT2 v0 v1 w1 z hw1).mpr hz1m
        refine ⟨azim_nonneg v0 v1 w1 z, ?_⟩
        rw [haz0]
        exact azim_nonneg v0 v1 w1 w2
      · -- yy > 0
        have hyypos : 0 < yy := lt_of_le_of_ne hyy (Ne.symm hyy0)
        by_cases hxx0 : xx = 0
        · -- w2 侧：azim w1 z = azim w1 w2
          have hzy2 : z - v0 = yy • (w2 - v0) + bb • (v1 - v0) := by
            have h1 : z = aa • v0 + bb • v1 + yy • w2 := by
              rw [hxx0] at hzy; simpa using hzy
            have haa : aa = 1 - bb - yy := by
              have hxx1 : xx = 0 := hxx0
              linarith
            rw [haa] at h1
            rw [h1]
            module
          have hzGt : z ∈ affGt ({v0, v1} : Set V3) ({w2} : Set V3) :=
            affGt_pair_iff hv0v1 hw2v0 hw2v1 |>.mpr ⟨yy, hyypos, bb, hzy2⟩
          -- 射线成员推出非共线
          have hncz : ¬ Collinear ℝ ({v0, v1, z} : Set V3) := by
            intro hcol
            obtain ⟨c, hc, h, hzq⟩ := (affGt_pair_iff hv0v1 hw2v0 hw2v1).mp hzGt
            rcases (collinear_triple_iff (x := v0) (v := v1) (u := z)).mp hcol with
              hmem | h01
            · obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
              have ht2 : z - v0 = t • (v1 - v0) := by
                rw [← ht, AffineMap.lineMap_apply]
                simp only [vsub_eq_sub, vadd_eq_add]
                module
              have h3 : c • (w2 - v0) + h • (v1 - v0) = t • (v1 - v0) := by
                rw [← hzq]; exact ht2
              have hstep : c • (w2 - v0) = (t - h) • (v1 - v0) := by
                have h4 : (t - h) • (v1 - v0) = t • (v1 - v0) - h • (v1 - v0) := by
                  rw [sub_smul]
                rw [h4, ← h3]
                abel
              have h5 : c • (w2 - v0) = c • (((t - h) / c) • (v1 - v0)) := by
                rw [smul_smul, mul_comm c ((t - h) / c),
                  div_mul_cancel₀ (t - h) (ne_of_gt hc)]
                exact hstep
              have h6 : w2 - v0 = ((t - h) / c) • (v1 - v0) :=
                smul_right_injective _ (ne_of_gt hc) h5
              have hwm : w2 ∈ affineSpan ℝ ({v0, v1} : Set V3) :=
                mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(t - h) / c, by
                  rw [AffineMap.lineMap_apply]
                  simp only [vsub_eq_sub, vadd_eq_add]
                  rw [← h6]
                  module⟩
              exact hw2 ((collinear_triple_iff (x := v0) (v := v1) (u := w2)).mpr
                (Or.inl hwm))
            · exact absurd h01 hv0v1
          have heq := (azim_eq_azim_iff_alt hw1' hncz hw2').mpr hzGt
          exact ⟨azim_nonneg v0 v1 w1 z, le_of_eq heq⟩
        · -- 严格内侧
          have hzGt : z ∈ affGt ({v0, v1} : Set V3) ({w1, w2} : Set V3) := by
            rw [affGt2_2 hdisj12]
            simp only [Set.mem_setOf_eq]
            exact ⟨aa, bb, xx, yy, lt_of_le_of_ne hxx (Ne.symm hxx0),
              hyypos, hone, hzy⟩
          have hwEq := wedge_eq_affGt hw1' hw2' h0w2 hlt
          rw [← hwEq] at hzGt
          simp only [Kepler.Geom.wedge, Set.mem_setOf_eq] at hzGt
          obtain ⟨-, h1, h2⟩ := hzGt
          exact ⟨le_of_lt h1, le_of_lt h2⟩

/-- Lane support (LA5 SUCCESEOR wave): scalar triple product cyclicity
`(a × b) ⬝ c = a ⬝ (b × c)`. -/
theorem la5_dot_cross_cyclic (a b c : Fin 3 → ℝ) :
    (crossProduct a b) ⬝ᵥ c = a ⬝ᵥ (crossProduct b c) := by
  rw [dotProduct_comm, triple_product_permutation c a b]

/-- Lane support (LA5 SUCCESEOR wave): a positive scalar triple product
`(a × b) ⬝ c > 0` forces the three coordinate pairs through the origin to be
non-collinear and pins the azimuth `azim 0 c a b` into `(0, π)`. -/
theorem la5_noncol_triple_of_dot_cross_pos {a b c : V3}
    (hpos : 0 < (crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((c : V3) : Fin 3 → ℝ)) :
    ¬ Collinear ℝ ({(0:V3), a, b} : Set V3) ∧
      ¬ Collinear ℝ ({(0:V3), a, c} : Set V3) ∧
      ¬ Collinear ℝ ({(0:V3), b, c} : Set V3) ∧
      0 < azim 0 c a b ∧ azim 0 c a b < Real.pi := by
  have hab : (crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro hz
    rw [hz] at hpos
    simp at hpos
  have hncAB : ¬ Collinear ℝ ({(0:V3), a, b} : Set V3) := by
    intro hcon
    have h0 := (COLLINEAR_CROSS_0 (x := (0:V3)) (y := a) (z := b)).mp hcon
    simp only [sub_zero] at h0
    exact hab (la5_toLp_eq_zero.mp h0)
  have hdotAC : (crossProduct ((a : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((b : V3) : Fin 3 → ℝ)
      = -((crossProduct ((a : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((c : V3) : Fin 3 → ℝ)) := by
    have hcbswap : crossProduct ((c : V3) : Fin 3 → ℝ) ((b : V3) : Fin 3 → ℝ)
        = -(crossProduct ((b : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ)) :=
      (cross_anticomm b c).symm
    rw [la5_dot_cross_cyclic, hcbswap, dotProduct_neg, ← la5_dot_cross_cyclic a b c]
  have hac : (crossProduct ((a : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro hz
    have h1 : (crossProduct ((a : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((b : V3) : Fin 3 → ℝ) = 0 := by rw [hz]; simp
    rw [hdotAC] at h1
    linarith
  have hncAC : ¬ Collinear ℝ ({(0:V3), a, c} : Set V3) := by
    intro hcon
    have h0 := (COLLINEAR_CROSS_0 (x := (0:V3)) (y := a) (z := c)).mp hcon
    simp only [sub_zero] at h0
    exact hac (la5_toLp_eq_zero.mp h0)
  have hbc : (crossProduct ((b : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ)) ≠ 0 := by
    intro hz
    have h1 : (crossProduct ((b : V3) : Fin 3 → ℝ) ((c : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((a : V3) : Fin 3 → ℝ) = 0 := by rw [hz]; simp
    rw [la5_dot_cross_cyclic, triple_product_permutation b c a, dotProduct_comm] at h1
    linarith
  have hncBC : ¬ Collinear ℝ ({(0:V3), b, c} : Set V3) := by
    intro hcon
    have h0 := (COLLINEAR_CROSS_0 (x := (0:V3)) (y := b) (z := c)).mp hcon
    simp only [sub_zero] at h0
    exact hbc (la5_toLp_eq_zero.mp h0)
  have hncCA : ¬ Collinear ℝ ({(0:V3), c, a} : Set V3) := by
    intro hc
    exact hncAC (Collinear.subset (s₁ := ({(0:V3), a, c} : Set V3))
      (s₂ := ({(0:V3), c, a} : Set V3))
      (fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto) hc)
  have hncCB : ¬ Collinear ℝ ({(0:V3), c, b} : Set V3) := by
    intro hc
    exact hncBC (Collinear.subset (s₁ := ({(0:V3), b, c} : Set V3))
      (s₂ := ({(0:V3), c, b} : Set V3))
      (fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto) hc)
  have h4 : 0 < (crossProduct ((c : V3) : Fin 3 → ℝ) ((a : V3) : Fin 3 → ℝ))
        ⬝ᵥ ((b : V3) : Fin 3 → ℝ) := by
    rw [la5_dot_cross_cyclic, dotProduct_comm]
    exact hpos
  exact ⟨hncAB, hncAC, hncBC, MIXED_PROD_POS_IMP_RANGE_AZIM hncCA hncCB h4⟩

/-- Lane support (LA5 SUCCESEOR wave): barycentric extraction from the affine
span of `insert 0 {v, w}` (the origin belongs to the set, so the affine hull
is the linear span of the two other points). -/
theorem la5_affSpan_origin_mem_span {v w z : V3}
    (hmem : z ∈ affineSpan ℝ (insert (0:V3) ({v, w} : Set V3))) :
    z ∈ Submodule.span ℝ ({v, w} : Set V3) := by
  rw [mem_affineSpan_iff_exists] at hmem
  obtain ⟨p₁, hp₁, u, hu, rfl⟩ := hmem
  have hv1mem : (0:V3) ∈ insert (0:V3) ({v, w} : Set V3) := Set.mem_insert 0 _
  have hvspeq : vectorSpan ℝ (insert (0:V3) ({v, w} : Set V3))
      = Submodule.span ℝ
        ((fun y : V3 => (0:V3) -ᵥ y) '' (insert (0:V3) ({v, w} : Set V3))) :=
    vectorSpan_eq_span_vsub_set_left ℝ hv1mem
  rw [hvspeq] at hu
  have himg_le : (fun y : V3 => (0:V3) -ᵥ y) '' (insert (0:V3) ({v, w} : Set V3)) ⊆
      Submodule.span ℝ ({v, w} : Set V3) := by
    rintro u2 ⟨y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy0 | hyv | hyw
    · rw [hy0]
      show (0:V3) - (0:V3) ∈ Submodule.span ℝ ({v, w} : Set V3)
      rw [sub_self]
      exact Submodule.zero_mem _
    · rw [hyv]
      show (0:V3) - v ∈ Submodule.span ℝ ({v, w} : Set V3)
      rw [zero_sub]
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert v ({w} : Set V3)))
    · rw [hyw]
      show (0:V3) - w ∈ Submodule.span ℝ ({v, w} : Set V3)
      rw [zero_sub]
      exact Submodule.neg_mem _ (Submodule.subset_span
        (Set.mem_insert_of_mem v (Set.mem_singleton w)))
  have hle : Submodule.span ℝ
      ((fun y : V3 => (0:V3) -ᵥ y) '' (insert (0:V3) ({v, w} : Set V3))) ≤
      Submodule.span ℝ ({v, w} : Set V3) := Submodule.span_le.mpr himg_le
  have hu' : u ∈ Submodule.span ℝ ({v, w} : Set V3) := hle hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁
  rcases hp₁ with hp0 | hpv | hpw
  · rw [hp0]
    show u +ᵥ (0:V3) ∈ Submodule.span ℝ ({v, w} : Set V3)
    show u + (0:V3) ∈ Submodule.span ℝ ({v, w} : Set V3)
    rwa [add_zero]
  · rw [hpv]
    exact Submodule.add_mem _ hu' (Submodule.subset_span (Set.mem_insert v ({w} : Set V3)))
  · rw [hpw]
    exact Submodule.add_mem _ hu' (Submodule.subset_span
      (Set.mem_insert_of_mem v (Set.mem_singleton w)))

/-- Lane support (LA5 SUCCESEOR wave): 3-cycle rotation invariance of
collinearity. -/
theorem la5_collinear3_rotate {a b c : V3} :
    Collinear ℝ ({a, b, c} : Set V3) ↔ Collinear ℝ ({b, c, a} : Set V3) := by
  constructor <;> intro h
  · exact Collinear.subset (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) h
  · exact Collinear.subset (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) h

/-- Lane support (LA5 SUCCESEOR wave): transposition invariance of
collinearity. -/
theorem la5_collinear3_swap23 {a b c : V3} :
    Collinear ℝ ({a, b, c} : Set V3) ↔ Collinear ℝ ({a, c, b} : Set V3) := by
  constructor <;> intro h
  · exact Collinear.subset (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) h
  · exact Collinear.subset (fun z hz => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      tauto) h

set_option maxHeartbeats 10000000 in
/-- HOL `RHO_NODE_IS_SUCCESEOR_AZIM` (local_lemmas.hl:1034). -/
theorem RHO_NODE_IS_SUCCESEOR_AZIM (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF)^[n] v → n < l →
      ∀ y : V3, y ∈ U → y ≠ x → y ≠ rhoNode1_p2 FF x →
        azim 0 e x (rhoNode1_p2 FF x) < azim 0 e x y := by
  have hkeep := h
  obtain ⟨-, -, -, -, -, hfan0, -, -⟩ := h
  have hfan : FAN (0:V3) V E := la5_FAN_of_localFan hkeep
  have hmemV : ∀ m : ℕ, (rhoNode1_p2 FF)^[m] v ∈ V := LOCAL_FAN_ITER_RHO_NODE_IN_V hkeep hv
  have hVne0 : ∀ z : V3, z ∈ V → z ≠ 0 := FAN_IMP_V_DIFF hfan0
  have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1_p2 FF)^[m] v ∈ U := by
    intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
  intro x n hxn hnl y hyU hyx hyrho
  have hpos := RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT hkeep hv hU hP h0 hsub he n hnl
  subst hxn
  set x : V3 := (rhoNode1_p2 FF)^[n] v
  set sx : V3 := (rhoNode1_p2 FF)^[n + 1] v
  have hsx : sx = rhoNode1_p2 FF x := Function.iterate_succ_apply' (rhoNode1_p2 FF) n v
  -- 混积正 ⇒ 三件非共线 + azim 0 e x sx ∈ (0, π)
  have hposF : 0 < (crossProduct ((x : V3) : Fin 3 → ℝ)
      ((sx : V3) : Fin 3 → ℝ)) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := hpos
  obtain ⟨hncXS, hncXE, hncSE, hazim0, hazimπ⟩ :=
    la5_noncol_triple_of_dot_cross_pos (a := x) (b := sx) (c := e) hposF
  have hxV : x ∈ V := hmemV n
  have hx0 : (0:V3) ≠ x := fun hcon => hVne0 x hxV hcon.symm
  have hsx0 : (0:V3) ≠ sx := fun hcon => hVne0 sx (hmemV (n + 1)) hcon.symm
  have hxsx : x ≠ sx := by
    intro hcon
    exact hncXS (by rw [hcon]; simpa using collinear_pair ℝ (0:V3) sx)
  -- 扇坍缩分支
  by_cases hyCone : y ∈ affGe ({(0:V3)} : Set V3) ({x, sx} : Set V3)
  · exfalso
    have hyV : y ∈ V := by
      rw [← hU] at hyU
      obtain ⟨k, hkle, hyk⟩ := hyU
      rw [← hyk]
      exact hmemV k
    have hdart : (x, sx) ∈ FF := by
      rw [hsx]
      exact (LOCAL_FAN_RHO_NODE_PROS hkeep).1 x hxV
    have hE : ({x, sx} : Set V3) ∈ E := LOCAL_FAN_IN_FF_IN_ORD_PAIRS hkeep hdart
    rcases FAN_IN_AFF_GE_IMP_EQ hfan hyV hE hyCone with h1 | h1
    · exact hyx h1
    · exact hyrho (h1.trans hsx)
  · -- 主情形：y 落在平面 P = aff {0, x, sx} 内但不在扇楔内
    have hxU : x ∈ U := hUmem n (by omega)
    have hsxU : sx ∈ U := hUmem (n + 1) (by omega)
    have hPsub : ({(0:V3), x, sx} : Set V3) ⊆ P := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact h0
      · exact hsub hxU
      · exact hsub hsxU
    have hPdet : affineSpan ℝ ({(0:V3), x, sx} : Set V3) = P :=
      THREE_NOT_COLL_DETER_PLANE hP hPsub hncXS
    have hyP : y ∈ (affineSpan ℝ ({(0:V3), x, sx} : Set V3) : Set V3) := by
      rw [hPdet]
      exact hsub hyU
    have hyspan : y ∈ Submodule.span ℝ ({x, sx} : Set V3) :=
      la5_affSpan_origin_mem_span hyP
    obtain ⟨a, b, hyab⟩ := Submodule.mem_span_pair.mp hyspan
    have hdis : Disjoint ({(0:V3), e} : Set V3) ({x, sx} : Set V3) := by
      refine Set.disjoint_left.mpr ?_
      intro z hz1 hz2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
      rcases hz1 with h1e | h1e <;> rcases hz2 with h2 | h2
      · exact hx0 (h1e.symm.trans h2)
      · exact hsx0 (h1e.symm.trans h2)
      · exact hncXE (by
          have hex : (e:V3) = x := h1e.symm.trans h2
          rw [hex]
          simpa using collinear_pair ℝ (0:V3) x)
      · exact hncSE (by
          have hex : (e:V3) = sx := h1e.symm.trans h2
          rw [hex]
          simpa using collinear_pair ℝ (0:V3) sx)
    -- 点积消元：y ∈ affGe {0,e} {x,sx} 迫使 e-系数为零
    have hnotGt : ¬ (y ∈ affGe ({(0:V3), e} : Set V3) ({x, sx} : Set V3)) := by
      intro hmemGt
      rw [AFF_GE22 (0:V3) e x sx hdis, Set.mem_setOf_eq] at hmemGt
      obtain ⟨t1, t2, t3, t4, ht3, ht4, hsum, hyeq⟩ := hmemGt
      have hd : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ)) = 0 := by
        rw [← cross_anticomm sx x, dotProduct_neg, dot_cross_self sx x]
        norm_num
      have hsd : (((sx : V3) : Fin 3 → ℝ)) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ)) = 0 := dot_cross_self x _
      have hed : ((e : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ))
          = (crossProduct ((x : V3) : Fin 3 → ℝ) ((sx : V3) : Fin 3 → ℝ))
            ⬝ᵥ ((e : V3) : Fin 3 → ℝ) :=
        dotProduct_comm _ _
      have hco : ((a • x + b • sx : V3) : Fin 3 → ℝ)
          = a • ((x : V3) : Fin 3 → ℝ) + b • ((sx : V3) : Fin 3 → ℝ) := rfl
      have h1 : ((y : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ)) = 0 := by
        rw [← hyab, hco, add_dotProduct, smul_dotProduct, smul_dotProduct, hd, hsd]
        simp
      have h2 : ((y : V3) : Fin 3 → ℝ) ⬝ᵥ (crossProduct ((x : V3) : Fin 3 → ℝ)
          ((sx : V3) : Fin 3 → ℝ))
          = t2 * ((crossProduct ((x : V3) : Fin 3 → ℝ) ((sx : V3) : Fin 3 → ℝ))
            ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) := by
        have hyeq' : ((t2 • e + t3 • x + t4 • sx : V3) : Fin 3 → ℝ)
            = t2 • ((e : V3) : Fin 3 → ℝ) + t3 • ((x : V3) : Fin 3 → ℝ)
              + t4 • ((sx : V3) : Fin 3 → ℝ) := rfl
        rw [hyeq, smul_zero, zero_add, hyeq', add_dotProduct, add_dotProduct, smul_dotProduct,
          smul_dotProduct, smul_dotProduct, hed, hd, hsd]
        ring
      rw [h2] at h1
      have ht2z : t2 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact h
        · rw [h] at hposF
          exact absurd hposF (by norm_num)
      rw [ht2z] at hyeq
      simp only [smul_zero, add_zero] at hyeq
      exact hyCone (Affsign.of_triple (x := (0:V3)) (v := x) (u := sx) t3 t4
        ht3 ht4 (by rw [hyeq]; simp)
        (fun hcon => hx0 hcon) (fun hcon => hsx0 hcon) hxsx)
    -- y ∉ wedgeGe 0 e x sx ⇒ azim 严格大
    have hwedgeGeEq : wedgeGe_p2 0 e x sx = affGe ({(0:V3), e} : Set V3) ({x, sx} : Set V3) :=
      WEDGE_GE_EQ_AFF_GE hazimπ
        (fun hc => hncXE ((la5_collinear3_swap23 (a := (0:V3)) (b := e) (c := x)).mp hc))
        (fun hc => hncSE ((la5_collinear3_swap23 (a := (0:V3)) (b := e) (c := sx)).mp hc))
    have hnotWedge : y ∉ wedgeGe_p2 0 e x sx := by
      rw [hwedgeGeEq]
      exact hnotGt
    rw [wedgeGe_p2, Set.mem_setOf_eq] at hnotWedge
    rw [← hsx]
    have hage : 0 ≤ azim 0 e x y := azim_nonneg 0 e x y
    rcases not_and_or.mp hnotWedge with h1 | h2
    · exact absurd hage h1
    · exact lt_of_not_ge h2

/-- HOL `FIRST_AZIM_CYCLE_EQ_RHO_NODE` (local_lemmas.hl:1204). -/
theorem FIRST_AZIM_CYCLE_EQ_RHO_NODE (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF)^[n] v → n < l →
      azimCycle_p2 U 0 e x = rhoNode1_p2 FF x := by
  intro x n hxn hnl
  have hmemV : ∀ m : ℕ, (rhoNode1_p2 FF)^[m] v ∈ V := LOCAL_FAN_ITER_RHO_NODE_IN_V h hv
  have hchar := LOCAL_FAN_CHARACTER_OF_RHO_NODE h hv
  have hne0 : e ≠ 0 := by
    intro hz
    refine hchar.2.2 ?_
    have h2 : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
        ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = 0 := by rw [he, hz]
    exact COLLINEAR_CROSS_0.mpr (by simpa [sub_zero] using h2)
  have hcyc := LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he
  obtain ⟨hne0c, hfinU, hlineU, hinterU⟩ := hcyc
  have hpos := RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT h hv hU hP h0 hsub he n hnl
  rw [hxn]
  set x : V3 := (rhoNode1_p2 FF)^[n] v
  obtain ⟨-, hncXE, -, -, -⟩ :=
    la5_noncol_triple_of_dot_cross_pos (a := x) (b := (rhoNode1_p2 FF)^[n + 1] v) (c := e) hpos
  have hxV : x ∈ V := hmemV n
  have hne : rhoNode1_p2 FF x ≠ x := (LOCAL_FAN_CHARACTER_OF_RHO_NODE h hxV).1
  have hrhoU : rhoNode1_p2 FF x ∈ U := by
    rw [← hU]
    exact ⟨n + 1, by omega, Function.iterate_succ_apply' (rhoNode1_p2 FF) n v⟩
  have hsubU : ¬ (U ⊆ {x}) := by
    intro hcon
    exact hne (Set.mem_singleton_iff.mp (hcon hrhoU))
  have hcoll : ¬ Collinear ℝ ({x, (0:V3), e} : Set V3) := by
    intro hc
    exact hncXE ((la5_collinear3_swap23 (a := (0:V3)) (b := e) (c := x)).mp
      ((la5_collinear3_rotate (a := x) (b := (0:V3)) (c := e)).mp hc))
  refine IDENTIFY_AZIM_CYCLE_p2 hne0c hfinU hlineU hinterU hsubU hcoll hne hrhoU ?_
  intro q hq hqx
  by_cases hrq : q = rhoNode1_p2 FF x
  · rw [hrq]
    exact Or.inr ⟨rfl, le_refl _⟩
  · exact Or.inl (RHO_NODE_IS_SUCCESEOR_AZIM h hv hU hP h0 hsub he x n rfl hnl q hq hqx hrq)

/-- HOL `SEQUENCE_OF_RHO_NODE_IS_SUC` (local_lemmas.hl:1270). -/
theorem SEQUENCE_OF_RHO_NODE_IS_SUC (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) :
    ∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF)^[n] v → n < l →
      ∀ y : V3, y ∈ U → y ≠ x → y ≠ rhoNode1_p2 FF x →
        azim 0 e y x < azim 0 e y (rhoNode1_p2 FF x) := by
  intro x n hxn hnl y hyU hyx hyrho
  have hmemV : ∀ m : ℕ, (rhoNode1_p2 FF)^[m] v ∈ V := LOCAL_FAN_ITER_RHO_NODE_IN_V h hv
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
  have hxU : x ∈ U := by
    rw [← hU, hxn]
    exact ⟨n, by omega, rfl⟩
  have hsxU : rhoNode1_p2 FF x ∈ U := by
    rw [← hU]
    refine ⟨n + 1, by omega, ?_⟩
    rw [hxn]
    exact Function.iterate_succ_apply' (rhoNode1_p2 FF) n v
  have hncx : ¬ Collinear3 0 e x := hnc x hxU
  have hncsx : ¬ Collinear3 0 e (rhoNode1_p2 FF x) := hnc _ hsxU
  have hncy : ¬ Collinear3 0 e y := hnc y hyU
  have hsuc := RHO_NODE_IS_SUCCESEOR_AZIM h hv hU hP h0 hsub he x n hxn hnl y hyU hyx hyrho
  have hsum := sum4_azim_fan (x := (0:V3)) (v := e) (u := x)
    (w1 := rhoNode1_p2 FF x) (w2 := y) hne0 hncx hncsx hncy hsuc.le
  -- azim 0 e x (ρx) > 0
  have hposx : 0 < azim 0 e x (rhoNode1_p2 FF x) := by
    have hne : azim 0 e x (rhoNode1_p2 FF x) ≠ 0 := by
      intro hcon
      have hposF : 0 < (crossProduct ((e : V3) : Fin 3 → ℝ) ((x : V3) : Fin 3 → ℝ)) ⬝ᵥ
          (((rhoNode1_p2 FF)^[n + 1] v : V3) : Fin 3 → ℝ) := by
        have h0 := RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT h hv hU hP h0 hsub he n hnl
        rw [← hxn] at h0
        rw [la5_dot_cross_cyclic e x ((rhoNode1_p2 FF)^[n + 1] v), dotProduct_comm]
        exact h0
      obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := e) (v := x) (w := rhoNode1_p2 FF x) hncx hncsx
      rw [Function.iterate_succ_apply', ← hxn] at hposF
      rw [hcon, Real.sin_zero] at hsin
      have h2 : t * ((crossProduct ((e : V3) : Fin 3 → ℝ) ((x : V3) : Fin 3 → ℝ)) ⬝ᵥ
          ((rhoNode1_p2 FF x : V3) : Fin 3 → ℝ)) = 0 := hsin.symm
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (ne_of_gt ht)
      · rw [h] at hposF
        exact absurd hposF (by norm_num)
    exact lt_of_le_of_ne (azim_nonneg 0 e x (rhoNode1_p2 FF x)) (fun hcon => hne hcon.symm)
  by_cases hmid : azim 0 e (rhoNode1_p2 FF x) y = 0
  · exfalso
    rw [hmid, add_zero] at hsum
    rw [hsum] at hsuc
    exact lt_irrefl _ hsuc
  · have hxy0 : azim 0 e x y ≠ 0 :=
      fun hcon => lt_irrefl _ (lt_of_le_of_lt (azim_nonneg 0 e x (rhoNode1_p2 FF x))
        (by rwa [hcon] at hsuc))
    have hayx : azim 0 e y x = 2 * Real.pi - azim 0 e x y := by
      rw [azim_compl hncx hncy, if_neg hxy0]
    have haysx : azim 0 e y (rhoNode1_p2 FF x) =
        2 * Real.pi - azim 0 e (rhoNode1_p2 FF x) y := by
      rw [azim_compl hncsx hncy, if_neg hmid]
    rw [hayx, haysx, hsum]
    linarith

/-- HOL `V_AZIM_SMALLEST_ELMS` (local_lemmas.hl:1469). -/
theorem V_AZIM_SMALLEST_ELMS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1_p2 FF)^[l] v = ls)
    (hlsne : ∀ i : ℕ, i < l → ls ≠ (rhoNode1_p2 FF)^[i] v) :
    ∀ y : V3, y ∈ U → y ≠ v → y ≠ ls → azim 0 e ls v < azim 0 e ls y := by
  intro y hyU hyv hyls
  have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1_p2 FF)^[m] v ∈ U := by
    intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
  have hlsU : ls ∈ U := by rw [← hls]; exact hUmem l (Nat.le_refl l)
  have hchain : ∀ i : ℕ, 0 < i → i < l →
      azim 0 e ls v < azim 0 e ls ((rhoNode1_p2 FF)^[i] v) := by
    intro i
    induction i with
    | zero => intro h0; exact absurd h0 (by norm_num)
    | succ i ih =>
      intro hi0 hill
      by_cases hii : i = 0
      · rw [hii]
        have h1l : 1 < l := by omega
        exact SEQUENCE_OF_RHO_NODE_IS_SUC h hv hU hP h0 hsub he v 0 rfl (by omega) ls hlsU
          (hlsne 0 (by omega)) (fun hcon => hlsne 1 h1l (by rw [Function.iterate_succ_apply']; exact hcon))
      · have hilt : i < l := by omega
        have hprev := ih (by omega) hilt
        have hstep := SEQUENCE_OF_RHO_NODE_IS_SUC h hv hU hP h0 hsub he
          ((rhoNode1_p2 FF)^[i] v) i rfl hilt ls hlsU (hlsne i hilt)
          (fun hcon => hlsne (i + 1) (by omega) (by rw [Function.iterate_succ_apply']; exact hcon))
        rw [Function.iterate_succ_apply']
        exact lt_trans hprev hstep
  rw [← hU] at hyU
  obtain ⟨k, hkle, hyk⟩ := hyU
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk] at hyk
    exact (hyv hyk.symm).elim
  · by_cases hkl : k = l
    · rw [hkl] at hyk
      exact (hyls (hyk.symm.trans hls)).elim
    · rw [← hyk]
      exact hchain k hk (by omega)


/-- HOL `AZIM_LAST_POINT_IN_RHO_SET` (local_lemmas.hl:1566). -/
theorem AZIM_LAST_POINT_IN_RHO_SET (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1_p2 FF)^[l] v = ls)
    (hlsne : ∀ i : ℕ, i < l → ls ≠ (rhoNode1_p2 FF)^[i] v) :
    azimCycle_p2 U 0 e ls = v := by
  by_cases hl0 : l = 0
  · have hUv : U = {v} := by
      rw [← hU]
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨m, hm, hz⟩
        have hm0 : m = 0 := by omega
        rw [hm0, Function.iterate_zero_apply] at hz
        exact hz.symm
      · intro hz
        refine ⟨0, by omega, ?_⟩
        rw [Function.iterate_zero_apply]
        exact hz.symm
    have hvls : ls = v := by simp only [← hls, hl0, Function.iterate_zero_apply]
    rw [hvls]
    have hsub2 : U ⊆ {v} := by rw [hUv]
    rw [azimCycle_p2, if_pos hsub2]
  · have hUmem : ∀ m : ℕ, m ≤ l → (rhoNode1_p2 FF)^[m] v ∈ U := by
      intro m hm; rw [← hU]; exact ⟨m, hm, rfl⟩
    have hlsU : ls ∈ U := by rw [← hls]; exact hUmem l (Nat.le_refl l)
    have hcoll : ¬ Collinear ℝ ({ls, (0:V3), e} : Set V3) :=
      CYCLIC_SET_IMP_NOT_COLLINEAR (LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he) ls hlsU
    have hcyc := LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he
    obtain ⟨hne0c, hfinU, hlineU, hinterU⟩ := hcyc
    have hvU : v ∈ U := hUmem 0 (by omega)
    have hlsU : ls ∈ U := by rw [← hls]; exact hUmem l (Nat.le_refl l)
    have hvls : v ≠ ls := fun hcon => hlsne 0 (by omega) hcon.symm
    have hsubU : ¬ (U ⊆ {ls}) := by
      intro hcon
      exact hvls (Set.mem_singleton_iff.mp (hcon hvU))
    refine IDENTIFY_AZIM_CYCLE_p2 hne0c hfinU hlineU hinterU hsubU hcoll hvls hvU ?_
    intro q hq hqls
    by_cases hvq : q = v
    · rw [hvq]
      exact Or.inr ⟨rfl, le_refl _⟩
    · exact Or.inl (V_AZIM_SMALLEST_ELMS h hv hU hP h0 hsub he hls hlsne q hq hvq hqls)

/-- Lane support (LA5 r3): `q`-periodic points stay fixed under multiples
of the period. -/
private theorem la5_period_mul {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (k : ℕ) : f^[k * q] x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]

/-- Lane support (LA5 r3): index reduction modulo a period. -/
theorem la5_period_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hsplit : n / q * q + n % q = n := Nat.div_add_mod' n q
  have hqx' : f^[q] (f^[n % q] x) = f^[n % q] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqx]
  calc f^[n] x = f^[n / q * q + n % q] x := by rw [hsplit]
    _ = f^[n / q * q] (f^[n % q] x) := Function.iterate_add_apply f (n / q * q) (n % q) x
    _ = f^[n % q] x := la5_period_mul f hqx' (n / q)

/-- Lane support (LA5 r3): under the orbit condition, coinciding iterates
of a point force it to be periodic with the index difference (the second
point lies in the orbit of the first). -/
private theorem la5_orbit_key {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p2 f x = V) {x : α} (hx : x ∈ V) {i j : ℕ}
    (hij2 : i ≤ j) (hij : f^[i] x = f^[j] x) : f^[j - i] x = x := by
  have hEq : j - i + i = j := by omega
  have hy : f^[j] x = f^[j - i] (f^[i] x) := by
    have h := Function.iterate_add_apply f (j - i) i x
    rwa [hEq] at h
  have hmem : ∀ n : ℕ, f^[n] x ∈ V := by
    intro n
    rw [← horb x hx]
    exact ⟨n, rfl⟩
  have hyV : f^[i] x ∈ V := hmem i
  have hxO : x ∈ orbitF_p2 f (f^[i] x) := by rw [horb (f^[i] x) hyV]; exact hx
  obtain ⟨t, hxt⟩ := hxO
  have hfix : f^[j - i] (f^[i] x) = f^[i] x := hy.symm.trans hij.symm
  calc f^[j - i] x = f^[j - i] (f^[t] (f^[i] x)) := by rw [hxt]
    _ = f^[(j - i) + t] (f^[i] x) := (Function.iterate_add_apply f (j - i) t (f^[i] x)).symm
    _ = f^[t + (j - i)] (f^[i] x) := by rw [Nat.add_comm]
    _ = f^[t] (f^[j - i] (f^[i] x)) := Function.iterate_add_apply f t (j - i) (f^[i] x)
    _ = f^[t] (f^[i] x) := by rw [hfix]
    _ = x := hxt

/-- Lane support (LA5 r3): the orbit condition makes `V` a finite cycle;
`p` is a common period with `0 < p`, the first `p` iterates are pairwise
distinct and exhaust `V`, and `V.ncard = p`. -/
theorem la5_orbit_cycle {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ x ∈ V, orbitF_p2 f x = V) {x : α} (hx : x ∈ V) :
    ∃ p : ℕ, 0 < p ∧ f^[p] x = x ∧
      (∀ i j : ℕ, i < j → j < p → f^[i] x ≠ f^[j] x) ∧
      ({f^[n] x | n < p} : Set α) = V ∧ V.ncard = p := by
  have hmem : ∀ n : ℕ, f^[n] x ∈ V := by
    intro n
    rw [← horb x hx]
    exact ⟨n, rfl⟩
  have hper : ∃ p : ℕ, 0 < p ∧ f^[p] x = x := by
    have hfx : f x ∈ V := hmem 1
    have hxO : x ∈ orbitF_p2 f (f x) := by rw [horb (f x) hfx]; exact hx
    obtain ⟨n, hn⟩ := hxO
    exact ⟨n + 1, Nat.succ_pos n, by rw [Function.iterate_succ_apply f n x]; exact hn⟩
  have hex : ∃ n, 0 < n ∧ f^[n] x = x := hper
  have hp0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  have hpx : f^[Nat.find hex] x = x := (Nat.find_spec hex).2
  have hmin : ∀ m : ℕ, 0 < m → m < Nat.find hex → f^[m] x ≠ x :=
    fun m hm0 hmlt hcon => Nat.find_min hex hmlt ⟨hm0, hcon⟩
  have hkey : ∀ i j : ℕ, i ≤ j → f^[i] x = f^[j] x → f^[j - i] x = x :=
    fun i j hle hij' => la5_orbit_key horb hx hle hij'
  have hdis : ∀ i j : ℕ, i < j → j < Nat.find hex → f^[i] x ≠ f^[j] x := by
    intro i j hij hjp hcon
    exact hmin (j - i) (by omega) (by omega) (hkey i j (Nat.le_of_lt hij) hcon)
  have hset : ({f^[n] x | n < Nat.find hex} : Set α) = V := by
    ext y
    constructor
    · rintro ⟨n, -, rfl⟩
      exact hmem n
    · intro hy
      have hYO : y ∈ orbitF_p2 f x := by rw [horb x hx]; exact hy
      obtain ⟨m, hm⟩ := hYO
      refine ⟨m % Nat.find hex, Nat.mod_lt _ hp0, ?_⟩
      rw [← la5_period_mod f hpx m]
      exact hm
  have hcard : V.ncard = Nat.find hex := by
    have himage : ({f^[n] x | n < Nat.find hex} : Set α) =
        (fun n : ℕ => f^[n] x) '' Set.Iio (Nat.find hex) := rfl
    rw [← hset, himage]
    have hInj : Set.InjOn (fun n : ℕ => f^[n] x) (Set.Iio (Nat.find hex)) := by
      intro i hi j hj hcon
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd hcon (hdis i j h (Set.mem_Iio.mp hj))
      · exact h
      · exact absurd hcon.symm (hdis j i h (Set.mem_Iio.mp hi))
    rw [Set.InjOn.ncard_image hInj]
    exact Set.ncard_Iio_nat _
  exact ⟨Nat.find hex, hp0, hpx, hdis, hset, hcard⟩

/-- Lane support (LA5 r3): a positive normalized two-point combination is in
the open segment. -/
theorem la5_seg_member {p v w : V3} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a + b) • p = a • v + b • w) : p ∈ conv0_p2 ({v, w} : Set V3) := by
  have hab : a + b ≠ 0 := by linarith
  by_cases hvw : v = w
  · subst hvw
    have hpa : p = v := by
      rw [← add_smul a b v] at h
      exact smul_right_injective V3 hab h
    have hfin₀ : (((∅ : Set V3) ∪ ({v, v} : Set V3))).Finite := by simp
    have hEq : hfin₀.toFinset = ({v} : Finset V3) := by ext z; simp
    refine ⟨fun _ => 1, hfin₀, ?_, ?_, ?_⟩
    · rw [hpa, hEq, Finset.sum_singleton, one_smul]
    · intro z hz
      norm_num
    · rw [hEq, Finset.sum_singleton]
  · have hp' : p = (a / (a + b)) • v + (b / (a + b)) • w := by
      have e1 : p = (1 / (a + b)) • ((a + b) • p) := by
        rw [smul_smul, show (1:ℝ) / (a + b) * (a + b) = 1 from by field_simp, one_smul]
      rw [e1, h, smul_add, smul_smul, smul_smul,
        show (1:ℝ) / (a + b) * a = a / (a + b) from by ring,
        show (1:ℝ) / (a + b) * b = b / (a + b) from by ring]
    have hfin₀ : (((∅ : Set V3) ∪ ({v, w} : Set V3))).Finite := by simp
    have hEq : hfin₀.toFinset = ({v, w} : Finset V3) := by ext z; simp [hvw]
    have hv0 : (fun z : V3 => if z = v then a / (a + b) else b / (a + b)) v = a / (a + b) :=
      if_pos rfl
    have hw0 : (fun z : V3 => if z = v then a / (a + b) else b / (a + b)) w = b / (a + b) :=
      if_neg (Ne.symm hvw)
    refine ⟨fun z => if z = v then a / (a + b) else b / (a + b), hfin₀, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_insert (show ¬((v:V3) ∈ ({w} : Finset V3)) from by simp [hvw]),
        Finset.sum_singleton, hv0, hw0, hp']
    · intro z hz
      have hz' : z = v ∨ z = w := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        tauto
      rcases hz' with hzv | hzw
      · rw [hzv, hv0]
        exact div_pos ha (by linarith)
      · rw [hzw, hw0]
        exact div_pos hb (by linarith)
    · rw [hEq, Finset.sum_insert (show ¬((v:V3) ∈ ({w} : Finset V3)) from by simp [hvw]),
        Finset.sum_singleton, if_pos rfl, if_neg (Ne.symm hvw)]
      field_simp

/-- Lane support (LA5 r3): the intersection point of the `x u` line with the
open segment, in coefficient form. -/
theorem la5_lineMap_seg_eq {x u v w : V3} {b' b c : ℝ}
    (hcore : b' • (u - x) = b • (v - x) + c • (w - x)) (hbc : 0 < b + c) :
    (b + c) • (AffineMap.lineMap x u (b' / (b + c))) = b • v + c • w := by
  have hb0 : (b:ℝ) + c ≠ 0 := by linarith
  have hsc : ((b:ℝ) + c) * (b' / ((b:ℝ) + c)) = b' := by field_simp
  rw [AffineMap.lineMap_apply_module', smul_add, smul_smul, hsc, hcore]
  module

/-- Lane support (LA5 r3): an affine span is closed under `lineMap`. -/
theorem la5_lineMap_mem_span {S : Set V3} {p q : V3} (s : ℝ)
    (hp : p ∈ (affineSpan ℝ S : Set V3)) (hq : q ∈ (affineSpan ℝ S : Set V3)) :
    AffineMap.lineMap p q s ∈ (affineSpan ℝ S : Set V3) := by
  have h1 : q -ᵥ p ∈ (affineSpan ℝ S).direction :=
    AffineSubspace.vsub_mem_direction hq hp
  have h2 : AffineMap.lineMap p q s -ᵥ p ∈ (affineSpan ℝ S).direction := by
    rw [AffineMap.lineMap_vsub_left]
    exact (affineSpan ℝ S).direction.smul_mem s h1
  have h3 := AffineSubspace.vadd_mem_of_mem_direction h2 hp
  rwa [vsub_vadd] at h3

/-- Lane support (LA5 r3): extraction of the ray form from `affGt {x} {v, w}`
(valid for all coincidence patterns of the three points). -/
theorem la5_affGt_extract {x v w t : V3}
    (ht : t ∈ affGt ({x} : Set V3) ({v, w} : Set V3)) :
    ∃ b c : ℝ, 0 < b ∧ 0 < c ∧ t - x = b • (v - x) + c • (w - x) := by
  obtain ⟨f, hfin, hvec, hpos, hsum⟩ := ht
  have hEqPair : ∀ {a b : V3} (h : ({a} ∪ {b, b} : Set V3).Finite),
      h.toFinset = ({a, b} : Finset V3) := by
    intro a b h
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hEq3 : ∀ {a b : V3} (h : ({a} ∪ {a, b} : Set V3).Finite),
      h.toFinset = ({a, b} : Finset V3) := by
    intro a b h
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  by_cases hvw : v = w
  · subst hvw
    by_cases hxv : x = v
    · subst hxv
      have hEq : hfin.toFinset = ({x} : Finset V3) := by ext z; simp
      rw [hEq] at hvec hsum
      simp only [Finset.sum_singleton] at hvec hsum
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
      rw [hvec, hsum, one_smul]
      module
    · have hEq : hfin.toFinset = ({x, v} : Finset V3) := hEqPair hfin
      rw [hEq] at hvec hsum
      rw [Finset.sum_insert (Finset.mem_singleton.not.mpr hxv),
        Finset.sum_singleton] at hvec hsum
      have hfv : 0 < f v := hpos v (by simp)
      refine ⟨f v / 2, f v / 2, div_pos hfv (by linarith), div_pos hfv (by linarith), ?_⟩
      have hx1 : x = (f x + f v) • x := by rw [hsum, one_smul]
      rw [hvec]
      nth_rewrite 3 [hx1]
      module
  · by_cases hxv : x = v
    · subst hxv
      have hEq : hfin.toFinset = ({x, w} : Finset V3) := hEq3 hfin
      rw [hEq] at hvec hsum
      rw [Finset.sum_insert (Finset.mem_singleton.not.mpr hvw),
        Finset.sum_singleton] at hvec hsum
      refine ⟨f x, f w, hpos x (by simp), hpos w (by simp), ?_⟩
      have hx1 : x = (f x + f w) • x := by rw [hsum, one_smul]
      rw [hvec]
      nth_rewrite 3 [hx1]
      module
    · by_cases hxw : x = w
      · subst hxw
        have hEq : hfin.toFinset = ({x, v} : Finset V3) := by
          ext z
          simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hEq] at hvec hsum
        rw [Finset.sum_insert (Finset.mem_singleton.not.mpr hxv),
          Finset.sum_singleton] at hvec hsum
        refine ⟨f v, f x, hpos v (by simp), hpos x (by simp), ?_⟩
        have hx1 : x = (f x + f v) • x := by rw [hsum, one_smul]
        rw [hvec]
        nth_rewrite 3 [hx1]
        module
      · have hEq : hfin.toFinset = ({x, v, w} : Finset V3) := by
          ext z
          simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        rw [hEq] at hvec hsum
        rw [Finset.sum_insert (show ¬((x:V3) ∈ ({v, w} : Finset V3)) from by simp [hxv, hxw]),
          Finset.sum_insert (Finset.mem_singleton.not.mpr hvw),
          Finset.sum_singleton] at hvec hsum
        refine ⟨f v, f w, hpos v (by simp), hpos w (by simp), ?_⟩
        have hx1 : x = (f x + (f v + f w)) • x := by rw [hsum, one_smul]
        rw [hvec]
        nth_rewrite 3 [hx1]
        module

/-- Lane support (LA5 r3): extraction of the ray form from `affLt {x} {u}`. -/
theorem la5_affLt_extract {x u t : V3}
    (ht : t ∈ affLt ({x} : Set V3) ({u} : Set V3)) :
    ∃ b : ℝ, b < 0 ∧ t - x = b • (u - x) := by
  obtain ⟨f, hfin, hvec, hneg, hsum⟩ := ht
  by_cases hxu : x = u
  · subst hxu
    have hEq : hfin.toFinset = ({x} : Finset V3) := by ext z; simp
    rw [hEq] at hvec hsum
    simp only [Finset.sum_singleton] at hvec hsum
    have h1 : (f x : ℝ) = 1 := hsum
    have h2 : (f x : ℝ) < 0 := hneg x (Set.mem_singleton x)
    exfalso
    linarith
  · have hEq : hfin.toFinset = ({x, u} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [hEq] at hvec hsum
    rw [Finset.sum_insert (Finset.mem_singleton.not.mpr hxu),
      Finset.sum_singleton] at hvec hsum
    refine ⟨f u, hneg u (Set.mem_singleton u), ?_⟩
    have hx1 : x = (f x + f u) • x := by rw [hsum, one_smul]
    rw [hvec]
    nth_rewrite 3 [hx1]
    module

/-- Lane support (LA5 r3): line re-parameterization through two fixed points. -/
theorem la5_lineMap_reparam {a b x y : V3} {r s : ℝ} (hrs : s ≠ r)
    (hx : x = (1 - r) • a + r • b) (hy : y = (1 - s) • a + s • b) (c t : ℝ)
    (hct : r + c * (s - r) = t) :
    AffineMap.lineMap x y c = AffineMap.lineMap a b t := by
  have pfA : ((1:ℝ) - c) * (1 - r) + c * (1 - s) = 1 - t := by
    have h9 : ((1:ℝ) - c) * (1 - r) + c * (1 - s) = 1 - (((1:ℝ) - c) * r + c * s) := by ring
    rw [h9, show ((1:ℝ) - c) * r + c * s = r + c * (s - r) from by ring, hct]
  have pfB : ((1:ℝ) - c) * r + c * s = t := by
    rw [show ((1:ℝ) - c) * r + c * s = r + c * (s - r) from by ring, hct]
  rw [AffineMap.lineMap_apply_module, hx, hy, AffineMap.lineMap_apply_module, smul_add,
    smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← hct]
  module

/-- HOL `LOOP_MAP_IMP_DIFF_FIRST_ELMS` (local_lemmas.hl:1625). -/
theorem LOOP_MAP_IMP_DIFF_FIRST_ELMS {α : Type*} {f : α → α} {V : Set α}
    (horb : ∀ v ∈ V, orbitF_p2 f v = V) {v : α} (hv : v ∈ V) {k l : ℕ}
    (hk : k < V.ncard) (hl : l < k) : f^[k] v ≠ f^[l] v := by
  obtain ⟨p, hp0, hpx, hdis, -, hcard⟩ := la5_orbit_cycle horb hv
  rw [hcard] at hk
  intro hcon
  have hd : f^[k - l] v = v := la5_orbit_key horb hv (Nat.le_of_lt hl) hcon.symm
  exact hdis 0 (k - l) (by omega) (by omega) hd.symm


/-- HOL `CARD_IMAGE_INJ2` (local_lemmas.hl:1656). -/
theorem CARD_IMAGE_INJ2 {α β : Type*} {f : α → β} {A : Set α} {B : Set β}
    (h : Set.InjOn f A) (hfin : A.Finite) : (Set.image f A).ncard = A.ncard :=
  Set.InjOn.ncard_image h

/-- HOL `BIJ_IMP_CARD_EQ` (local_lemmas.hl:1663). -/
theorem BIJ_IMP_CARD_EQ {α β : Type*} {f : α → β} {A : Set α} {B : Set β}
    (h : Set.BijOn f A B) (hfin : A.Finite) : A.ncard = B.ncard := by
  have h2 : Set.image f A = B := h.image_eq
  rw [← h2, Set.InjOn.ncard_image h.injOn]

/-- HOL `LOFA_IMP_DIS_ELMS` (local_lemmas.hl:1669) — filled (orbit wave
2026-10-08): `LOCAL_FAN_ORBIT_MAP_V` makes `V` the rho-cycle of minimal
period `p = V.ncard = FF.ncard` (`la5_orbit_cycle` + `BIJ_IMP_CARD_EQ`
through `WRGCVDR_BIJ`), and the first `p` iterates are pairwise distinct. -/
theorem LOFA_IMP_DIS_ELMS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} (hl : l < FF.ncard) :
    ∀ i : ℕ, i < l → (rhoNode1_p2 FF)^[l] v ≠ (rhoNode1_p2 FF)^[i] v := by
  obtain ⟨p, hp0, hpx, hdis, -, hcard⟩ :=
    la5_orbit_cycle (fun x hx => LOCAL_FAN_ORBIT_MAP_V h hx) hv
  have hfinFF : FF.Finite := by
    obtain ⟨HS, -, -, -, -, -, ⟨x, hx, hFx⟩, -⟩ := h
    refine Set.Finite.subset HS.darts.finite_toSet ?_
    rw [hFx]
    exact HS.face_subset_darts hx
  have hFFV : FF.ncard = V.ncard := BIJ_IMP_CARD_EQ (WRGCVDR_BIJ h) hfinFF
  have hlp : l < p := by rw [hFFV, hcard] at hl; exact hl
  intro i hi
  exact (hdis i l hi hlp).symm

/-- HOL `AZIM_LAST_POINT_IN_RHO_SET2` (local_lemmas.hl:1684). -/
theorem AZIM_LAST_POINT_IN_RHO_SET2 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    {l : ℕ} {U : Set V3} (hU : {(rhoNode1_p2 FF)^[n] v | n ≤ l} = U)
    {P : Set V3} (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P) {e : V3}
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF v : V3) : Fin 3 → ℝ)) : V3) = e) {ls : V3}
    (hls : (rhoNode1_p2 FF)^[l] v = ls) (hcard : l < FF.ncard) :
    azimCycle_p2 U 0 e ls = v := by
  have hlsne : ∀ i : ℕ, i < l → ls ≠ (rhoNode1_p2 FF)^[i] v := by
    intro i hi
    rw [← hls]
    exact LOFA_IMP_DIS_ELMS h hv hcard i hi
  exact AZIM_LAST_POINT_IN_RHO_SET h hv hU hP h0 hsub he hls hlsne

/-- HOL `KOMWBWC` (local_lemmas.hl:1703). -/
theorem KOMWBWC {E_ : Set (Set V3)} {V_ P U : Set V3} {l : ℕ} {FF_ : Set (V3 × V3)}
    {e ls v : V3}
    (h : localFan_p2 V_ E_ FF_) (hv : v ∈ V_)
    (hU : {(rhoNode1_p2 FF_)^[n] v | n ≤ l} = U)
    (hP : plane_p2 P) (h0 : (0:V3) ∈ P) (hsub : U ⊆ P)
    (he : (WithLp.toLp 2 (crossProduct ((v : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF_ v : V3) : Fin 3 → ℝ)) : V3) = e) :
    cyclicSet_p3 U 0 e ∧
      (∀ i : ℕ, i < l →
        0 < ((WithLp.toLp 2 (crossProduct
            (((rhoNode1_p2 FF_)^[i] v : V3) : Fin 3 → ℝ)
            (((rhoNode1_p2 FF_)^[i + 1] v : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (e : V3))) ∧
      (∀ x : V3, ∀ n : ℕ, x = (rhoNode1_p2 FF_)^[n] v → n < l →
        azimCycle_p2 U 0 e x = rhoNode1_p2 FF_ x) ∧
      ((rhoNode1_p2 FF_)^[l] v = ls → l < FF_.ncard → azimCycle_p2 U 0 e ls = v) :=
  ⟨LOCAL_FAN_IMP_CYCLIC_SET h hv hU hP h0 hsub he,
    RHO_NODE_SET_IN_A_PLANE_IMP_POS_DIRECT h hv hU hP h0 hsub he,
    FIRST_AZIM_CYCLE_EQ_RHO_NODE h hv hU hP h0 hsub he,
    fun hls hcard => AZIM_LAST_POINT_IN_RHO_SET2 h hv hU hP h0 hsub he hls hcard⟩


end Kepler.Text
