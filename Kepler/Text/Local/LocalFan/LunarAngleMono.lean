module

public import Kepler.Text.Local.LocalFan.LunarHalfCircle
public import Mathlib.Geometry.Euclidean.Inversion.Basic

@[expose] public section

/-!
# Lunar Interior Angle Equality and Fan Determination (`local_lemmas.hl` Part 7, `HKIRPEP`)

Port of the concluding lunar interior-angle and fan-determination theorems from
Flyspeck `local/local_lemmas.hl`:
* `CONV0_AFF_GT_EQ`, `USEFULL_THHM`, `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100`.
* `HALP_CIRCLE_IS_INTERSECTION`, `CONVEX_LOFA_IMP_INANGLE_LE_PI`, `AZIM_LE_PI_EQ_DIHV`.
* `LUNAR_IMP_INTERIOR_ANGLE_EQQ`, `HKIRPEP`, `ITER_CARD_MINUS1_EQ_IVS_RN1`,
  `FIRST_EQ0_LAST_LT_PI`, and `LOFA_DETERMINE_AZIM_IN_FA`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-- Lane support (LA5): enlarging the free support of an `Affsign` witness by
one point carrying coefficient zero preserves the witness. -/
private theorem la5_affsign_insert {sgn : ℝ → Prop} {s t : Set V3} {p q : V3}
    (h : Affsign sgn s t p) : Affsign sgn (insert q s) t p := by
  obtain ⟨f, hfin, hvec, hpos, hone⟩ := h
  have hfin2 : ((insert q s ∪ t : Set V3)).Finite := by
    rw [Set.insert_union]
    exact hfin.insert q
  have hT2 : hfin2.toFinset = insert q hfin.toFinset := by
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_insert]
    tauto
  by_cases hq : q ∈ s ∪ t
  · refine ⟨f, hfin2, ?_, hpos, ?_⟩
    · rw [hT2, Finset.insert_eq_of_mem (hfin.mem_toFinset.mpr hq)]
      exact hvec
    · rw [hT2, Finset.insert_eq_of_mem (hfin.mem_toFinset.mpr hq)]
      exact hone
  · have hpoint : ∀ w ∈ hfin.toFinset, (if w = q then (0:ℝ) else f w) = f w := by
      intro w hw
      have hwq : w ≠ q := fun he => hq (by rw [← he]; exact hfin.mem_toFinset.mp hw)
      rw [if_neg hwq]
    have hqT : q ∉ hfin.toFinset := hfin.mem_toFinset.not.mpr hq
    refine ⟨fun w => if w = q then (0:ℝ) else f w, hfin2, ?_, ?_, ?_⟩
    · rw [hT2, Finset.sum_insert hqT]
      show p = (if q = q then (0:ℝ) else f q) • q
        + ∑ w ∈ hfin.toFinset, (if w = q then (0:ℝ) else f w) • w
      rw [if_pos (rfl : q = q), zero_smul, zero_add]
      have hcong : ∑ w ∈ hfin.toFinset, (if w = q then (0:ℝ) else f w) • w
          = ∑ w ∈ hfin.toFinset, f w • w :=
        Finset.sum_congr rfl (fun w hw => by
          show (if w = q then (0:ℝ) else f w) • w = f w • w
          rw [hpoint w hw])
      rw [hcong]
      exact hvec
    · intro w hw
      have hwq : w ≠ q := fun he => hq (Or.inr (by rw [← he]; exact hw))
      show sgn (if w = q then (0:ℝ) else f w)
      rw [if_neg hwq]
      exact hpos w hw
    · rw [hT2, Finset.sum_insert hqT]
      show (if q = q then (0:ℝ) else f q)
        + ∑ w ∈ hfin.toFinset, (if w = q then (0:ℝ) else f w) = 1
      rw [if_pos (rfl : q = q), zero_add]
      refine Eq.trans (Finset.sum_congr rfl (fun w hw => ?_)) hone
      show (if w = q then (0:ℝ) else f w) = f w
      rw [hpoint w hw]


/-- HOL `CONV0_AFF_GT_EQ` (local_lemmas.hl:5328). -/
theorem CONV0_AFF_GT_EQ {a b x v : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3))
    (hcol : ¬ Collinear ℝ ({a, x, v} : Set V3)) :
    affGt ({x, a} : Set V3) ({v} : Set V3) =
      affGt ({x, a, b} : Set V3) ({v} : Set V3) := by
  have hset : ({x, a, b} : Set V3) = insert b ({x, a} : Set V3) := by
    ext w; simp; tauto
  rw [hset]
  ext u
  constructor
  · intro hu
    exact la5_affsign_insert hu
  · intro hu
    by_cases hbx : b = x
    · rw [hbx, Set.insert_eq_of_mem (by simp : x ∈ ({x, a} : Set V3))] at hu
      exact hu
    · by_cases hba : b = a
      · rw [hba, Set.insert_eq_of_mem (by simp : a ∈ ({x, a} : Set V3))] at hu
        exact hu
      · -- main case: b is distinct from x and a
        obtain ⟨α, β, hα, hβ, hsum, hxab⟩ := la5_conv02_extract hx
        have hβ0 : β ≠ 0 := hβ.ne'
        have hbdec : b = (1 / β) • x + (-(α / β)) • a := by
          have e1 : (1 / β) • (α • a) = (α / β) • a := by rw [smul_smul]; field_simp
          have e2 : (-(α / β)) • a = -((α / β) • a) := by rw [neg_smul]
          rw [hxab, smul_add, e1, e2, smul_smul, div_mul_cancel₀ _ hβ0, one_smul]
          abel
        have hxa : x ≠ a := fun h => hcol (collinear_triple_iff.mpr (Or.inr h.symm))
        have hxv : x ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl
          (by rw [← h]; exact mem_affineSpan _ (by simp))))
        have hav : a ≠ v := fun h => hcol (collinear_triple_iff.mpr (Or.inl
          (by rw [← h]; exact mem_affineSpan _ (by simp))))
        have hsum2 : -(α / β) + 1 / β = 1 := by
          have e : -(α / β) + 1 / β = (1 - α) / β := by ring
          rw [e]
          have h1f : 1 - α = β := by linarith
          rw [h1f, div_self hβ0]
        have hbv : b ≠ v := by
          intro h
          apply hcol
          refine collinear_triple_iff.mpr (Or.inl ?_)
          have hdec : v = (-(α / β)) • a + (1 / β) • x := by
            rw [← h, hbdec]; abel
          exact la5_affComb_mem_affSpan hsum2 hdec
        obtain ⟨f, hfin, hvec, hpos, hone⟩ := hu
        have hT1 : hfin.toFinset = ({x, a, b, v} : Finset V3) := by
          ext w
          simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_union,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hfin2 : ((({x, a} : Set V3) ∪ {v}) : Set V3).Finite := by simp
        have hT2 : hfin2.toFinset = ({x, a, v} : Finset V3) := by
          ext w
          simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [hT1] at hvec hone
        simp only [Finset.sum_insert (by simp [hxa, Ne.symm hbx, hxv] : ¬(x ∈ ({a, b, v} : Finset V3))),
          Finset.sum_insert (by simp [Ne.symm hba, hav] : ¬(a ∈ ({b, v} : Finset V3))),
          Finset.sum_insert (by simp [hbv] : ¬(b ∈ ({v} : Finset V3))),
          Finset.sum_singleton] at hvec hone
        -- hvec : u = f x • x + f a • a + f b • b + f v • v
        -- hone : f x + f a + f b + f v = 1
        set g : V3 → ℝ := fun w => if w = x then f w + f b / β
          else if w = a then f w + -(f b * α / β) else f w with hgdef
        have gx : g x = f x + f b / β := by
          simp only [hgdef, reduceIte]
        have ga : g a = f a + -(f b * α / β) := by
          simp only [hgdef, if_neg (Ne.symm hxa), reduceIte]
        have gv : g v = f v := by
          simp only [hgdef, if_neg (Ne.symm hxv), if_neg (Ne.symm hav), reduceIte]
        have key : ∀ r : ℝ, r • b = (r / β) • x + (-(r * α / β)) • a := by
          intro r
          rw [hbdec, smul_add, smul_smul, smul_smul]
          have e1 : r * (1 / β) = r / β := by field_simp
          have e2 : r * (-(α / β)) = -(r * α / β) := by field_simp
          rw [e1, e2]
        refine ⟨g, hfin2, ?_, ?_, ?_⟩
        · rw [hT2, Finset.sum_insert (by simp [hxa, hxv] : ¬(x ∈ ({a, v} : Finset V3))),
            Finset.sum_insert (by simp [hav] : ¬(a ∈ ({v} : Finset V3))),
            Finset.sum_singleton, gx, ga, gv, hvec, key (f b)]
          module
        · intro z hz
          simp only [Set.mem_singleton_iff] at hz
          subst hz
          rw [gv]
          exact hpos z (by simp)
        · rw [hT2, Finset.sum_insert (by simp [hxa, hxv] : ¬(x ∈ ({a, v} : Finset V3))),
            Finset.sum_insert (by simp [hav] : ¬(a ∈ ({v} : Finset V3))),
            Finset.sum_singleton, gx, ga, gv]
          have hdiv : f b / β + -(f b * α / β) = f b := by
            have e : f b / β + -(f b * α / β) = f b * (1 - α) / β := by ring
            rw [e]
            have h1f : 1 - α = β := by linarith
            rw [h1f, mul_div_cancel_right₀ _ hβ0]
          linarith


/-- HOL `AFF_GT_SAME_WITH_ENDS` (local_lemmas.hl:5375). -/
theorem AFF_GT_SAME_WITH_ENDS (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) =
      affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) := by
  -- B5 free-cascade wave: HOL route = LUNAR + NOT_COLL_RHONODE_SND_POINT
  -- (both sides of the 0 ∈ conv0 {v,w} coin, closed this wave) +
  -- LOCAL_FAN_CHARACTER_OF_RHO_NODE2 (purified this wave) + the proven
  -- CONV0_AFF_GT_EQ; only set-literal swaps remain.
  have h0c : (0:V3) ∈ conv0_p2 ({v, w} : Set V3) := (LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1
  have h0cwv : (0:V3) ∈ conv0_p2 ({w, v} : Set V3) := by
    rw [show ({w, v} : Set V3) = {v, w} by ext z; simp; tauto]
    exact h0c
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hnc1 : ¬ Collinear ℝ ({v, (0:V3), rhoNode1_p2 FF w} : Set V3) := by
    rw [show ({v, (0:V3), rhoNode1_p2 FF w} : Set V3) = {0, v, rhoNode1_p2 FF w} by
      ext z; simp; tauto]
    exact NOT_COLL_RHONODE_SND_POINT h hl
  obtain ⟨-, hvw, -, -⟩ := hl
  have hwV : w ∈ V := hvw (by simp)
  have hnc2 : ¬ Collinear ℝ ({w, (0:V3), rhoNode1_p2 FF w} : Set V3) := by
    rw [show ({w, (0:V3), rhoNode1_p2 FF w} : Set V3) = {0, w, rhoNode1_p2 FF w} by
      ext z; simp; tauto]
    exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hwV
  have e_a : affGt ({(0:V3), v} : Set V3) ({rhoNode1_p2 FF w} : Set V3)
      = affGt ({(0:V3), v, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) :=
    CONV0_AFF_GT_EQ h0c hnc1
  have e_b : affGt ({(0:V3), w} : Set V3) ({rhoNode1_p2 FF w} : Set V3)
      = affGt ({(0:V3), w, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) :=
    CONV0_AFF_GT_EQ h0cwv hnc2
  have e_mid : affGt ({(0:V3), v, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3)
      = affGt ({(0:V3), w, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) := by
    rw [show ({(0:V3), v, w} : Set V3) = ({0, w, v} : Set V3) by
      ext z; simp; tauto]
  exact e_a.trans (e_mid.trans e_b.symm)

/-- Lane support (LA5): solve for the "carrier" point in a three-point
affine decomposition. -/
private theorem la5_smul_div_solve {b c w z : V3} {gx gy gw : ℝ} (hgw : gw ≠ 0)
    (hvec : z = gx • b + gy • c + gw • w) :
    w = (1 / gw) • z - (gx / gw) • b - (gy / gw) • c := by
  rw [hvec, smul_add, smul_add]
  have e1 : (1 / gw) • (gx • b) = (gx / gw) • b := by rw [smul_smul]; field_simp
  have e2 : (1 / gw) • (gy • c) = (gy / gw) • c := by rw [smul_smul]; field_simp
  rw [e1, e2, smul_smul, div_mul_cancel₀ _ hgw, one_smul]
  abel

/-- Lane support (LA5): extract explicit coefficients from a membership in
`affGt {x, y} {z}`. -/
private theorem la5_affGt212_intro {x y z u : V3} {gx gy gz : ℝ} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hgz : 0 < gz) (hsum : gx + gy + gz = 1)
    (hu : u = gx • x + gy • y + gz • z) :
    u ∈ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have hfin : ((({x, y} ∪ {z}) : Set V3) : Set V3).Finite := by simp
  have hEq : hfin.toFinset = ({x, y, z} : Finset V3) := by
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨fun w => if w = x then gx else if w = y then gy else gz, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_insert (by simp [hxy, hxz] : ¬(x ∈ ({y, z} : Finset V3))),
      Finset.sum_insert (by simp [hyz] : ¬(y ∈ ({z} : Finset V3))), Finset.sum_singleton]
    simp only [if_pos rfl, if_neg hxy, if_neg hxz, if_neg hyz,
      if_neg (Ne.symm hxy), if_neg (Ne.symm hxz), if_neg (Ne.symm hyz), if_true, if_false]
    rw [hu, add_assoc]
  · intro w hw
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    simp only [if_pos rfl, if_neg (Ne.symm hxz), if_neg (Ne.symm hyz)]
    exact hgz
  · rw [hEq, Finset.sum_insert (by simp [hxy, hxz] : ¬(x ∈ ({y, z} : Finset V3))),
      Finset.sum_insert (by simp [hyz] : ¬(y ∈ ({z} : Finset V3))), Finset.sum_singleton]
    simp only [if_pos rfl, if_neg hxy, if_neg hxz, if_neg hyz,
      if_neg (Ne.symm hxy), if_neg (Ne.symm hxz), if_neg (Ne.symm hyz), if_true, if_false]
    rw [← hsum, add_assoc]

/-- HOL `USEFULL_THHM` (local_lemmas.hl:5402). -/
theorem USEFULL_THHM {b c z w : V3} (h1 : z ∈ affineSpan ℝ ({b, c} : Set V3))
    (h2 : z ∈ affGt ({b, c} : Set V3) ({w} : Set V3)) :
    w ∈ affineSpan ℝ ({b, c} : Set V3) := by
  by_cases hw : w = b
  · rw [hw]; exact mem_affineSpan _ (by simp)
  by_cases hw2 : w = c
  · rw [hw2]; exact mem_affineSpan _ (by simp)
  obtain ⟨gx, gy, gw, hgw, hsum, hvec⟩ := la5_affGt212_extract h2
  have hgw0 : gw ≠ 0 := hgw.ne'
  have hw'' : w = (1 / gw) • z + (-(gx / gw)) • b + (-(gy / gw)) • c := by
    have e1 : (1 / gw) • (gx • b) = (gx / gw) • b := by rw [smul_smul]; field_simp
    have e2 : (1 / gw) • (gy • c) = (gy / gw) • c := by rw [smul_smul]; field_simp
    have e3 : (-(gx / gw)) • b = -((gx / gw) • b) := by rw [neg_smul]
    have e4 : (-(gy / gw)) • c = -((gy / gw) • c) := by rw [neg_smul]
    rw [hvec, smul_add, smul_add, e1, e2, e3, e4, smul_smul, div_mul_cancel₀ _ hgw0,
      one_smul]
    abel
  refine la5_affComb3_in_span ?_ hw'' h1 (mem_affineSpan _ (by simp))
    (mem_affineSpan _ (by simp))
  field_simp
  linarith

/-- HOL `COLL_IN_AFF_GT_TOO` (local_lemmas.hl:5427). -/
theorem COLL_IN_AFF_GT_TOO {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    ¬ Collinear ℝ ({x, y, a} : Set V3) := by
  intro hcol2
  obtain ⟨fx, fy, fz, hfz, hf, hfa⟩ := la5_affGt212_extract ha
  rcases collinear_triple_iff.mp hcol2 with hmem | hxy
  · have hfz0 : fz ≠ 0 := hfz.ne'
    have hz'' : z = (1 / fz) • a + (-(fx / fz)) • x + (-(fy / fz)) • y := by
      have e1 : (1 / fz) • (fx • x) = (fx / fz) • x := by rw [smul_smul]; field_simp
      have e2 : (1 / fz) • (fy • y) = (fy / fz) • y := by rw [smul_smul]; field_simp
      have e3 : (-(fx / fz)) • x = -((fx / fz) • x) := by rw [neg_smul]
      have e4 : (-(fy / fz)) • y = -((fy / fz) • y) := by rw [neg_smul]
      rw [hfa, smul_add, smul_add, e1, e2, e3, e4, smul_smul, div_mul_cancel₀ _ hfz0,
        one_smul]
      abel
    have hzmem : z ∈ (affineSpan ℝ ({x, y} : Set V3) : Set V3) :=
      la5_affComb3_in_span (by field_simp; linarith) hz'' hmem
        (mem_affineSpan _ (by simp)) (mem_affineSpan _ (by simp))
    exact hcol (collinear_triple_iff.mpr (Or.inl hzmem))
  · exact hcol (collinear_triple_iff.mpr (Or.inr hxy))

/-- HOL `AFF_GT_IN_IMP_SUBSET` (local_lemmas.hl:5435). -/
theorem AFF_GT_IN_IMP_SUBSET {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    affGt ({x, y} : Set V3) ({a} : Set V3) ⊆ affGt ({x, y} : Set V3) ({z} : Set V3) := by
  have hxy : x ≠ y := fun h => hcol (collinear_triple_iff.mpr (Or.inr h))
  have hxz : x ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl
    (by rw [← h]; exact mem_affineSpan _ (by simp))))
  have hyz : y ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl
    (by rw [← h]; exact mem_affineSpan _ (by simp))))
  intro u hu
  obtain ⟨fx, fy, fz, hfz, hf, hfa⟩ := la5_affGt212_extract ha
  obtain ⟨gx, gy, ga, hga, hg, hua⟩ := la5_affGt212_extract hu
  have hd : ga * fx + (ga * fy + ga * fz) = ga := by
    rw [← mul_add, ← mul_add, ← add_assoc, hf, mul_one]
  have hsum' : gx + ga * fx + (gy + ga * fy) + ga * fz = 1 := by linarith
  have hu' : u = (gx + ga * fx) • x + (gy + ga * fy) • y + (ga * fz) • z := by
    rw [hua, hfa]
    module
  exact la5_affGt212_intro hxy hxz hyz (mul_pos hga hfz) hsum' hu'

/-- HOL `FOR_AFF_GT_NOT_INTERSECTION2` (local_lemmas.hl:5459): the Specl
0/0/1 instance of `FOR_AFF_GT_NOT_INTERSECTION`. -/
theorem FOR_AFF_GT_NOT_INTERSECTION2 {x y u v : V3} {a1 b1 t : ℝ}
    (h : a1 • x + b1 • y + t • u = v) (ht : 0 < t) (hs : a1 + b1 + t = 1) :
    u = ((0 - a1) / t) • x + ((0 - b1) / t) • y + (1 / t) • v ∧
      (0 - a1) / t + (0 - b1) / t + 1 / t = 1 ∧ 0 < 1 / t := by
  exact FOR_AFF_GT_NOT_INTERSECTION (x := x) (y := y) (u := u)
    (a1 := a1) (b1 := b1) (a2 := 0) (b2 := 0) (t := t) (tt := 1)
    (by simpa [mul_zero, zero_add] using h) ht (by norm_num) hs (by norm_num)

/-- HOL `INVS_IN_AFF_GT` (local_lemmas.hl:5467). -/
theorem INVS_IN_AFF_GT {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    z ∈ affGt ({x, y} : Set V3) ({a} : Set V3) := by
  have hxy : x ≠ y := fun h => hcol (collinear_triple_iff.mpr (Or.inr h))
  have hxz : x ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl
    (by rw [← h]; exact mem_affineSpan _ (by simp))))
  have hyz : y ≠ z := fun h => hcol (collinear_triple_iff.mpr (Or.inl
    (by rw [← h]; exact mem_affineSpan _ (by simp))))
  obtain ⟨fx, fy, fz, hfz, hf, hfa⟩ := la5_affGt212_extract ha
  have hfz0 : fz ≠ 0 := hfz.ne'
  have hz'' : z = (1 / fz) • a + (-(fx / fz)) • x + (-(fy / fz)) • y := by
    have e1 : (1 / fz) • (fx • x) = (fx / fz) • x := by rw [smul_smul]; field_simp
    have e2 : (1 / fz) • (fy • y) = (fy / fz) • y := by rw [smul_smul]; field_simp
    have e3 : (-(fx / fz)) • x = -((fx / fz) • x) := by rw [neg_smul]
    have e4 : (-(fy / fz)) • y = -((fy / fz) • y) := by rw [neg_smul]
    rw [hfa, smul_add, smul_add, e1, e2, e3, e4, smul_smul, div_mul_cancel₀ _ hfz0,
      one_smul]
    abel
  have hcol2 : ¬ Collinear ℝ ({x, y, a} : Set V3) := COLL_IN_AFF_GT_TOO hcol ha
  have hxa : x ≠ a := fun h => hcol2 (collinear_triple_iff.mpr (Or.inl
    (by rw [← h]; exact mem_affineSpan _ (by simp))))
  have hya : y ≠ a := fun h => hcol2 (collinear_triple_iff.mpr (Or.inl
    (by rw [← h]; exact mem_affineSpan _ (by simp))))
  have hzr : z = -(fx / fz) • x + -(fy / fz) • y + (1 / fz) • a := by
    rw [hz'']; abel
  exact la5_affGt212_intro hxy hxa hya (gx := -(fx / fz)) (gy := -(fy / fz))
    (gz := 1 / fz) (by positivity)
    (by
      have h2 : (1:ℝ) - fx - fy = fz := by linarith
      have e0 : -(fx / fz) + -(fy / fz) + 1 / fz = (1 - fx - fy) / fz := by
        ring
      rw [e0, h2, div_self hfz0]) hzr

/-- HOL `COLL_IN_AFF_GT_AFF_GT_EQ` (local_lemmas.hl:5488). -/
theorem COLL_IN_AFF_GT_AFF_GT_EQ {x y z a : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (ha : a ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) :
    affGt ({x, y} : Set V3) ({z} : Set V3) = affGt ({x, y} : Set V3) ({a} : Set V3) :=
  subset_antisymm
    (AFF_GT_IN_IMP_SUBSET (x := x) (y := y) (z := a) (a := z)
      (COLL_IN_AFF_GT_TOO hcol ha) (INVS_IN_AFF_GT hcol ha))
    (AFF_GT_IN_IMP_SUBSET hcol ha)

/-- HOL `NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2` (local_lemmas.hl:5502).
NEEDS (orbit wave 2026-10-08): same orbit-side chain as
`NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT` (`LOFA_IMP_ITER_RHO_NODE_ID` now real;
`LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT` now real) plus `i ≠ 1`
(ITER12-style). -/
theorem NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT2 (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, w = (rhoNode1_p2 FF)^[i] v ∧ i + 1 < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧
      ¬((rhoNode1_p2 FF)^[i + 1] v ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3)) := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12): HOL 5502 route —
  -- i ≠ 0 forces w = v against lunar v ≠ w; i ≠ 1 forces w = ρ v, turning the
  -- lunar collinearity {0, v, w} into the forbidden {0, v, ρ v}.
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlun : lunar_p2 v w V E := hl
  obtain ⟨-, hvw, hvw2, hcol⟩ := hl
  have hvV : v ∈ V := hvw (Set.mem_insert v ({w} : Set V3))
  obtain ⟨i, hiV, hi1, hnmem⟩ := NEXT_OPOSITE_POINT_IS_NOT_IN_AFF_GT h hlun
  refine ⟨i, hiV, hi1, ?_, ?_, hnmem⟩
  · intro hi0
    apply hvw2
    rw [hi0] at hiV
    simpa using hiV.symm
  · intro hi1'
    apply (LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV).2.2
    have hwe : w = rhoNode1_p2 FF v := by
      rw [hi1'] at hiV
      simpa using hiV
    rw [← hwe]
    exact hcol

/-- HOL `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100` (local_lemmas.hl:5534).
NEEDS (B5 audit 2026-10-10): `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT` (orbit
side) + the `i ≠ 1` refinement (HOL: ITER12 +
`LOCAL_FAN_CHARACTER_OF_RHO_NODE2`, purified by the B5 wave). -/
theorem LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) ⊆
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12): HALF_CIRCLE plus the
  -- same i ≠ 0 / i ≠ 1 refinement as NEXT_OPOSITE...2 (HOL 5534).
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlun : lunar_p2 v w V E := hl
  obtain ⟨-, hvw, hvw2, hcol⟩ := hl
  have hvV : v ∈ V := hvw (Set.mem_insert v ({w} : Set V3))
  obtain ⟨i, hiV, hiw, harc⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT h hlun
  refine ⟨i, hiV, ?_, ?_, hiw, harc⟩
  · intro hi0
    apply hvw2
    rw [hi0] at hiw
    simpa using hiw.symm
  · intro hi1'
    apply (LOCAL_FAN_CHARACTER_OF_RHO_NODE hlo hvV).2.2
    have hwe : w = rhoNode1_p2 FF v := by
      rw [hi1'] at hiw
      simpa using hiw
    rw [← hwe]
    exact hcol

/-- HOL `IVS_RHO_IDD` (local_lemmas.hl:5568) — filled (orbit wave
2026-10-08): `(v, rho v)` is the unique dart with second component
`rho v` (uniqueness via `LOFA_IMP_BIJ_VV` InjOn), so `RHO_NODE_INVERSE_POINT`
picks it. -/
theorem IVS_RHO_IDD (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ivsRhoNode1_p2 FF (rhoNode1_p2 FF v) = v := by
  have hw : (v, rhoNode1_p2 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS h).1 v hv
  have hbij := LOFA_IMP_BIJ_VV h
  have hun : ∀ ww : V3, (ww, rhoNode1_p2 FF v) ∈ FF → ww = v := by
    intro ww hww
    have hwv := LOCAL_FAN_IMP_IN_V h hww hww
    have hdet := (LOCAL_FAN_RHO_NODE_PROS h).2 (ww, rhoNode1_p2 FF v) hww
    have hsnd : (ww, rhoNode1_p2 FF v).2 = (ww, rhoNode1_p2 FF ww).2 :=
      congrArg Prod.snd hdet
    have hrho : rhoNode1_p2 FF ww = rhoNode1_p2 FF v := hsnd.symm
    exact hbij.2.1 hwv.1 hv hrho
  exact RHO_NODE_INVERSE_POINT hw hun

/-- HOL `AFF_IVS_RHO_NODE_EQQ` (local_lemmas.hl:5578) — filled (LA5
mechanical wave 2026-10-12): `LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100` on the
swapped lunar `(w, v)` gives `v = ρ^[i] w` with `i ≥ 2`, so the orbit point
`ρ^[i-1] w` lies in the image arc ⊆ `affGt {0,w} {ρ w}` and `IVS_RHO_IDD`
identifies it as `ivs v`; `AFF_GT_SAME_WITH_ENDS` swaps the `{0,w}/{0,v}`
ends and `COLL_IN_AFF_GT_AFF_GT_EQ` swaps the GT point `ρ w ↔ ivs v`
(non-collinearity from `NOT_COLL_RHONODE_SND_POINT`). -/
theorem AFF_IVS_RHO_NODE_EQQ (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) =
      affGt ({0, v} : Set V3) ({ivsRhoNode1_p2 FF v} : Set V3) := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlkeep := hl
  obtain ⟨-, hvw, -, -⟩ := hl
  have hwV : w ∈ V := hvw (Set.mem_insert_of_mem v (Set.mem_singleton w))
  obtain ⟨i, -, hi0, hi1, hiw, harc⟩ :=
    LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h (LUNAR_COMM v w V E |>.mp hlkeep)
  have hyV : (rhoNode1_p2 FF)^[i - 1] w ∈ V := LOCAL_FAN_ORBIT_MAP_VITER hlo hwV (i - 1)
  have hshift : (rhoNode1_p2 FF)^[i - 1 + 1] w
      = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[i - 1] w) :=
    Function.iterate_succ_apply' _ _ _
  have hi1' : i - 1 + 1 = i := by omega
  have hrho : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[i - 1] w) = v := by
    rw [← hshift, hi1']
    exact hiw.symm
  have hivs : ivsRhoNode1_p2 FF v = (rhoNode1_p2 FF)^[i - 1] w := by
    have h4 := IVS_RHO_IDD hlo hyV
    rwa [hrho] at h4
  have hmem : ivsRhoNode1_p2 FF v ∈ affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) := by
    rw [hivs]
    have hS : i - 1 ∈ ({l : ℕ | 0 < l ∧ l < i} : Set ℕ) := by
      rw [Set.mem_setOf_eq]
      omega
    exact harc (Set.mem_image_of_mem _ hS)
  rw [← AFF_GT_SAME_WITH_ENDS h hlkeep]
  exact COLL_IN_AFF_GT_AFF_GT_EQ (NOT_COLL_RHONODE_SND_POINT h hlkeep)
    (by rw [AFF_GT_SAME_WITH_ENDS h hlkeep]; exact hmem)

/-- HOL `LOFA_IMP_LT_CARD_SET_V` (local_lemmas.hl:5627; cf. the
`LOFA_IMP_LT_CARD_SET_V_ALT` re-render in LocalAuto2) — filled (LA5
downstream wave 2026-10-08): `LOOP_SET_DETER_FIRTS_ELMS` (real) on the
orbit half. -/
theorem LOFA_IMP_LT_CARD_SET_V (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    {(rhoNode1_p2 FF)^[n] v | n < V.ncard} = V :=
  LOOP_SET_DETER_FIRTS_ELMS (fun _u hu => LOCAL_FAN_ORBIT_MAP_V h hu) v hv

/-- HOL `NOT_COLL_IMP_NOT_AFF_SUB` (local_lemmas.hl:5640). -/
theorem NOT_COLL_IMP_NOT_AFF_SUB {x y z v : V3} (hcol : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (hv : v ∈ affineSpan ℝ ({x, y} : Set V3)) :
    ¬(v ∈ affGt ({x, y} : Set V3) ({z} : Set V3)) := by
  intro hmem
  obtain ⟨gx, gy, gz, hgz, hsum, huq⟩ := la5_affGt212_extract hmem
  have hgz0 : gz ≠ 0 := by
    intro hcon
    linarith
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hv
  have hrl : v - x = r • (y - x) := by
    have h2 := hr
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at h2
    rw [← h2]; module
  rw [show gx = 1 - gy - gz from by linarith] at huq
  have hvx2 : v - x = gy • (y - x) + gz • (z - x) := by rw [huq]; module
  have hz : z - x = ((r - gy) / gz) • (y - x) := by
    refine smul_right_injective _ hgz0 ?_
    have h1 : gz • (z - x) = (v - x) - gy • (y - x) := by rw [hvx2]; module
    show gz • (z - x) = gz • (((r - gy) / gz) • (y - x))
    rw [h1, hrl, smul_smul, mul_comm gz ((r - gy) / gz), div_mul_cancel₀ (r - gy) hgz0]
    module
  refine hcol ((collinear_triple_iff (x := x) (v := y) (u := z)).mpr (Or.inl ?_))
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(r - gy) / gz, ?_⟩
  have hz2 : z = x + ((r - gy) / gz) • (y - x) := by
    rw [← sub_add_cancel (a := z) (b := x), hz]
    module
  rw [AffineMap.lineMap_apply, hz2]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

/-- HOL `HALP_CIRCLE_IS_INTERSECTION` (local_lemmas.hl:5653). -/
theorem HALP_CIRCLE_IS_INTERSECTION (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) :
    ∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
      ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) =
        affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) ∩ V := by
  -- Filled (W4 lunar lane 2026-10-23) on the HOL 5653 route: witness `i'`
  -- from LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100; the orbit arc is inside the
  -- cone (half-circle) and inside V (LOCAL_FAN_ORBIT_MAP_VITER); conversely a
  -- point of the cone in V is read off the orbit decomposition
  -- (LOFA_IMP_LT_CARD_SET_V) and splits on n = 0 (v is on the line {0, v}),
  -- n = i' (x = w is excluded by NOT_COLL_RHONODE_SND_POINT +
  -- AFF_GT_SAME_WITH_ENDS on the swapped lunar), i' < n (shift through
  -- w = ρ^[i'] v: the w-arc lands in the disjoint cone
  -- NOT_INTERSECTION_BWT_AFF_GTS, and a too-long shift closes the cycle early
  -- against LOFA_IMP_DIS_ELMS23), and finally 0 < n < i' (done directly).
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hlswap : lunar_p2 w v V E := (LUNAR_COMM v w V E).mp hl
  have hvV : v ∈ V := hl.2.1 (Set.mem_insert v ({w} : Set V3))
  obtain ⟨i', hiV', hi0', hi1', hiw', harc'⟩ := LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h hl
  obtain ⟨i, hiV, hi0, hi1, hiw, harc⟩ :=
    LUNAR_IMP_HALF_CIRCLE_SUBSET_AFF_GT100 h hlswap
  refine ⟨i', hiV', hi0', hi1', hiw', ?_⟩
  refine Set.eq_of_subset_of_subset ?_ ?_
  · -- the orbit arc sits in the cone and in V
    rintro x ⟨l, ⟨h0l, hli'⟩, hlx⟩
    have hxinV : x ∈ V := by
      rw [← hlx]
      exact LOCAL_FAN_ORBIT_MAP_VITER hlo hvV l
    exact ⟨harc' ⟨l, ⟨h0l, hli'⟩, hlx⟩, hxinV⟩
  · -- conversely: a point of the cone in V is an arc point
    intro x hx
    have hxgt : x ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) := hx.1
    have hxV : x ∈ V := hx.2
    have hset := LOFA_IMP_LT_CARD_SET_V hlo hvV
    have hxmem : x ∈ ({(rhoNode1_p2 FF)^[n] v | n < V.ncard} : Set V3) := by
      rw [hset]; exact hxV
    obtain ⟨n, hnV, hnx⟩ := hxmem
    by_cases hn0 : n = 0
    · -- n = 0 forces x = v against v outside the open cone
      exfalso
      have hvx : v = x := by rw [hn0] at hnx; simpa using hnx
      rw [← hvx] at hxgt
      exact (NOT_COLL_IMP_NOT_AFF_SUB (LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hvV)
        (mem_affineSpan _ (by simp))) hxgt
    · by_cases hni : n = i'
      · -- n = i' forces x = w against w outside affGt {0, w} {ρ v}
        exfalso
        have hxw : x = w := by
          rw [hni] at hnx
          exact hnx.symm.trans hiw'.symm
        rw [hxw] at hxgt
        have hnc : ¬ Collinear ℝ ({0, w, rhoNode1_p2 FF v} : Set V3) :=
          NOT_COLL_RHONODE_SND_POINT h hlswap
        have hnot : ¬ (w ∈ affGt ({0, w} : Set V3) ({rhoNode1_p2 FF v} : Set V3)) :=
          NOT_COLL_IMP_NOT_AFF_SUB hnc (mem_affineSpan _ (by simp))
        rw [← AFF_GT_SAME_WITH_ENDS h hlswap] at hxgt
        exact hnot hxgt
      · by_cases hbig : i' < n
        · -- i' < n: split the remaining orbit point through w
          exfalso
          have hni' : i' < n := hbig
          have hstep : (rhoNode1_p2 FF)^[n] v = (rhoNode1_p2 FF)^[n - i'] w := by
            conv_lhs => rw [show n = n - i' + i' from by omega]
            rw [Function.iterate_add_apply, ← hiw']
          rw [hstep] at hnx
          by_cases hlt : n - i' < i
          · -- x lies on the w-arc, i.e. in both disjoint cones
            have hmemarc : (n - i') ∈ ({l : ℕ | 0 < l ∧ l < i} : Set ℕ) := by
              simp only [Set.mem_setOf_eq]; omega
            have hxarc : x ∈ affGt ({0, w} : Set V3) ({rhoNode1_p2 FF w} : Set V3) :=
              harc ⟨n - i', hmemarc, hnx⟩
            have hcap : x ∈ (affGt ({0, v} : Set V3) ({rhoNode1_p2 FF w} : Set V3) ∩
                affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3)) := by
              refine ⟨?_, hxgt⟩
              rw [AFF_GT_SAME_WITH_ENDS h hl]
              exact hxarc
            rw [NOT_INTERSECTION_BWT_AFF_GTS h hl] at hcap
            exact Set.notMem_empty x hcap
          · -- i ≤ n - i': the cycle closes too early against DIS_ELMS23
            have hdis := LOFA_IMP_DIS_ELMS23 hlo hvV 0 (i + i') (by omega) (by omega)
            have hiter : (rhoNode1_p2 FF)^[i + i'] v = v := by
              rw [Function.iterate_add_apply, ← hiw']
              exact hiw.symm
            exact hdis hiter
        · -- 0 < n < i': x is already an arc point
          have hmemarc : n ∈ ({l : ℕ | 0 < l ∧ l < i'} : Set ℕ) := by
            simp only [Set.mem_setOf_eq]; omega
          exact ⟨n, hmemarc, hnx⟩

/-- HOL `CONVEX_LOFA_IMP_INANGLE_LE_PI` (local_lemmas.hl:5818). -/
theorem CONVEX_LOFA_IMP_INANGLE_LE_PI (h : convexLocalFan_p2 V E FF) {v : V3}
    (hv : v ∈ V) : interiorAngle1_p2 0 FF v ≤ Real.pi := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12): the convex-fan
  -- hypothesis at the dart (v, ρ v) is azimInFan_p2 (v, ρ v) E ≤ π; the
  -- two-neighbor card (LOFA_CARD_EE_V_1) forces the 1 < ncard branch (else
  -- 2π ≤ π), LOFA_IMP_EE_TWO_ELMS + PRE_IVS_RHO_NODE1_DETE write the EE-set
  -- as {ρ v, ivs v}, and AZIM_CYCLE_TWO_POINT_SET identifies the cycle point
  -- as ivs v; interiorAngle1_p2 is the same azim by definition.
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hconv := h.2
  have hdart : (v, rhoNode1_p2 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS hlo).1 v hv
  have haf := (hconv _ hdart).1
  have hcard := LOFA_CARD_EE_V_1 hlo hv
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V hlo hv
  have hivs : ivsRhoNode1_p2 FF v = vv :=
    PRE_IVS_RHO_NODE1_DETE hlo
      (by rw [← hrv]; exact (LOCAL_FAN_RHO_NODE_PROS hlo).1 vv hvv)
  have hE : EE_p2 v E = {rhoNode1_p2 FF v, ivsRhoNode1_p2 FF v} := by
    rw [LOFA_IMP_EE_TWO_ELMS hlo hvv hrv, hivs]
  rw [azimInFan_p2, if_pos (show (1:ℕ) < (EE_p2 v E).ncard by omega)] at haf
  rw [hE, AZIM_CYCLE_TWO_POINT_SET] at haf
  exact haf

/-- HOL `X_IN_AFF_GT_X` (local_lemmas.hl:5860). Deviation note: `hS` is
required by the Lean `Affsign` encoding. -/
theorem X_IN_AFF_GT_X {S : Set V3} (hS : S.Finite) (x : V3) :
    x ∈ affGt S ({x} : Set V3) := by
  have hfin : (((S ∪ {x}) : Set V3) : Set V3).Finite := by simp [hS]
  have hmem : x ∈ hfin.toFinset := by simp [Set.Finite.mem_toFinset]
  unfold affGt
  refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_single_of_mem x hmem (fun u _ hu => by simp [hu])]
    simp
  · intro w hw
    have hw2 : w = x := by simpa using hw
    rw [hw2]
    simp
  · rw [Finset.sum_eq_single_of_mem x hmem (fun u _ hu => by simp [hu])]
    simp

/-- HOL `IVS_RNODE_IN_AFF_V` (local_lemmas.hl:5868). -/
theorem IVS_RNODE_IN_AFF_V (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    ivsRhoNode1_p2 FF w ∈ affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12): the HOL 5868
  -- one-liner — X_IN_AFF_GT_X gives ivs w ∈ affGt {0,w} {ivs w}, identified
  -- with affGt {0,v} {ρ v} by the AFF_IVS_RHO_NODE_EQQ instance on lunar
  -- (w, v) (via LUNAR_COMM). NOTE: the instance still carries AFF_IVS's own
  -- placeholder-axiom dependency (GT100-orbit chain), inherited per the
  -- LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI precedent; genuine closure lands
  -- together with AFF_IVS_RHO_NODE_EQQ.
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hfin : ({(0:V3), w} : Set V3).Finite := by simp
  have h1 := X_IN_AFF_GT_X hfin (ivsRhoNode1_p2 FF w)
  have hswap := AFF_IVS_RHO_NODE_EQQ h (LUNAR_COMM v w V E |>.mp hl)
  rw [← hswap] at h1
  exact h1

/-- HOL `AZIM_LE_PI_EQ_DIHV` (local_lemmas.hl:5880) — filled (LA5 downstream
wave 2026-10-08): `azim < π` case is LuneVolume `azim_dihv_same`; the
`azim = π` case rides `azim_dihv_compl` (public, Kepler.Geom) which gives
`azim = 2π - dihV`, hence `dihV = π` by linear arithmetic. -/
theorem AZIM_LE_PI_EQ_DIHV {a b x y : V3} (h1 : ¬ Collinear ℝ ({a, b, x} : Set V3))
    (h2 : ¬ Collinear ℝ ({a, b, y} : Set V3)) (h : azim a b x y ≤ Real.pi) :
    azim a b x y = dihV a b x y := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact azim_dihv_same h1 h2 hlt
  · have hcompl := azim_dihv_compl h1 h2 (by rw [heq])
    rw [heq]
    linarith

/-- HOL `LOFA_IMP_NOT_COLL_IVS` (local_lemmas.hl:5890) — filled (LA5
downstream wave 2026-10-08): the cycle predecessor `rho^[V.ncard - 1] v`
inverts `v` under `rho` (`LOFA_IMP_ITER_RHO_NODE_ID`, orbit wave), so
`ivs v` collapses to it via `IVS_RHO_IDD`, and the claim becomes the
B5-real `LOCAL_FAN_CHARACTER_OF_RHO_NODE2` modulo a set permutation. -/
theorem LOFA_IMP_NOT_COLL_IVS (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ¬ Collinear ℝ ({0, v, ivsRhoNode1_p2 FF v} : Set V3) := by
  have h1 : 0 < V.ncard := by
    by_contra hc
    have h0 : V.ncard = 0 := by omega
    have hV0 : V = ∅ :=
      (Set.ncard_eq_zero
        (hs := (la5_FAN_of_localFan h).2.2.1.1)).mp h0
    apply absurd hv
    rw [hV0]
    exact Set.notMem_empty v
  have hvv : (rhoNode1_p2 FF)^[V.ncard - 1] v ∈ V :=
    LOCAL_FAN_ORBIT_MAP_VITER h hv (V.ncard - 1)
  have hstep : (rhoNode1_p2 FF)^[V.ncard - 1 + 1] v = v := by
    have hID := LOFA_IMP_ITER_RHO_NODE_ID h hv
    have heq : V.ncard - 1 + 1 = V.ncard := by omega
    rw [heq]
    exact hID
  have h2 : (rhoNode1_p2 FF)^[V.ncard - 1 + 1] v
      = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) :=
    Function.iterate_succ_apply' _ _ _
  have hrv : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) = v := by
    rw [← h2]
    exact hstep
  have hivs : ivsRhoNode1_p2 FF v = (rhoNode1_p2 FF)^[V.ncard - 1] v := by
    have h3 := IVS_RHO_IDD h hvv
    rw [hrv] at h3
    exact h3
  intro hcol
  refine LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h hvv ?_
  rw [hrv]
  rw [hivs] at hcol
  have hperm : ({(0:V3), (rhoNode1_p2 FF)^[V.ncard - 1] v, v} : Set V3)
      = ({(0:V3), v, (rhoNode1_p2 FF)^[V.ncard - 1] v} : Set V3) := by
    ext z; simp; tauto
  rw [hperm]
  exact hcol

/-- HOL `DIHV_NOT_CHANGE` (local_lemmas.hl:5903). -/
theorem DIHV_NOT_CHANGE {x y v w : V3} {a b c : ℝ} (hc : 0 < c) (hsum : a + b + c = 1) :
    dihV x y (a • x + b • y + c • v) w = dihV x y v w := by
  have hsumv : (a + b + c) • x = (1:ℝ) • x := by rw [hsum, one_smul]
  -- Pi-level dot transport (LuneVolume idiom; V3-dot is Pi-dotProduct up to coe)
  have dot_smul_l : ∀ (t : ℝ) (u v : V3), (t • u) ⬝ᵥ v = t * (u ⬝ᵥ v) :=
    fun t u v => smul_dotProduct t (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)
  have dot_add_l : ∀ (u v w : V3), (u + v) ⬝ᵥ w = u ⬝ᵥ w + v ⬝ᵥ w :=
    fun u v w => add_dotProduct (u : Fin 3 → ℝ) (v : Fin 3 → ℝ) (w : Fin 3 → ℝ)
  have dot_smul_r : ∀ (u : V3) (t : ℝ) (v : V3), (u ⬝ᵥ (t • v)) = t * (u ⬝ᵥ v) :=
    fun u t v => dotProduct_smul t (u : Fin 3 → ℝ) (v : Fin 3 → ℝ)
  set w2 : V3 := (a • x + b • y + c • v : V3) with hw2def
  set VA : V3 := ((y - x : V3) ⬝ᵥ (y - x)) • (v - x)
      - ((v - x : V3) ⬝ᵥ (y - x)) • (y - x) with hVAdef
  set VBP : V3 := ((y - x : V3) ⬝ᵥ (y - x)) • (w - x)
      - ((w - x : V3) ⬝ᵥ (y - x)) • (y - x) with hVBPdef
  have hva : (w2 - x : V3) = b • (y - x) + c • (v - x) := by
    rw [hw2def]
    linear_combination (norm := module) hsumv
  -- the new projection vector is c • VA (the b-part lies along the axis and cancels)
  have hvap : ((y - x : V3) ⬝ᵥ (y - x)) • (w2 - x)
      - ((w2 - x : V3) ⬝ᵥ (y - x)) • (y - x) = c • VA := by
    rw [hva, hVAdef, smul_add, dot_add_l, dot_smul_l, dot_smul_l, smul_smul, smul_smul]
    module
  -- arcV is invariant under a common positive rescaling of both arguments
  have hscale : arcV 0 (c • VA) VBP = arcV 0 VA VBP := by
    rw [arcV, arcV]
    have coez : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl
    simp only [coez, sub_zero, dist_eq_norm, sub_zero, dot_smul_l, norm_smul,
      Real.norm_eq_abs, abs_of_pos hc]
    field_simp
  show arcV 0 (((y - x : V3) ⬝ᵥ (y - x)) • (w2 - x)
      - ((w2 - x : V3) ⬝ᵥ (y - x)) • (y - x)) VBP
    = arcV 0 VA VBP
  rw [hvap, hscale]

/-- Lane support (LA5): `dihV` is symmetric in its last two arguments
(HOL `Trigonometry2.DIHV_SYM`, trig2.hl:482; same proof as LocalAuto38's
private `dihV_swap23_p38`). -/
private theorem la5_dihv_swap23 (w0 w1 w2 w3 : V3) :
    dihV w0 w1 w2 w3 = dihV w0 w1 w3 w2 := by
  have hflip : ∀ u w : V3, arcV 0 u w = arcV 0 w u := by
    intro u w
    simp only [arcV, dist_zero_right]
    congr 1
    simp [dotProduct_comm, mul_comm]
  simp only [dihV, hflip]

/-- Lane support (LA5): `arcV` at the origin ignores a common positive
scaling of both arguments (pair form of HOL `WHEN_K_POS_ARCV_STABLE`). -/
private theorem la5_arcV_scale2 {v u : V3} {c : ℝ} (hc : 0 < c) :
    arcV 0 (c • v) (c • u) = arcV 0 v u := by
  have dot_smul_l : ∀ (t : ℝ) (a b : V3), (t • a).ofLp ⬝ᵥ b.ofLp = t * (a.ofLp ⬝ᵥ b.ofLp) :=
    fun t a b => smul_dotProduct t (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)
  have dot_smul_r : ∀ (a : V3) (t : ℝ) (b : V3),
      a.ofLp ⬝ᵥ (t • b).ofLp = t * (a.ofLp ⬝ᵥ b.ofLp) := by
    intro a t b
    rw [show (t • b).ofLp = t • (b : Fin 3 → ℝ) from rfl, dotProduct_smul, smul_eq_mul]
  rw [arcV, arcV]
  have coez : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl
  simp only [coez, sub_zero, dist_eq_norm, dot_smul_l, dot_smul_r, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc]
  field_simp

/-- HOL `DIHV_SPECIAL_SCALE` (flyspeck_multivariate.ml:3035): with the first
vertex at the origin, rescaling the edge direction does not move the dihedral
angle — both Gram-Schmidt projections pick up the same `t * t > 0`. -/
private theorem la5_dihv_special_scale {x z w : V3} {t : ℝ} (ht : t ≠ 0) :
    dihV 0 (t • x) z w = dihV 0 x z w := by
  have dsmull : ∀ (tt : ℝ) (a b : Fin 3 → ℝ), (tt • a) ⬝ᵥ b = tt * (a ⬝ᵥ b) :=
    smul_dotProduct
  have dsmulr : ∀ (a : Fin 3 → ℝ) (tt : ℝ) (b : Fin 3 → ℝ), a ⬝ᵥ (tt • b) = tt * (a ⬝ᵥ b) := by
    intro a tt b
    rw [dotProduct_smul, smul_eq_mul]
  have dot_smul_l : ∀ (tt : ℝ) (a b : V3), (tt • a).ofLp ⬝ᵥ b.ofLp = tt * (a.ofLp ⬝ᵥ b.ofLp) :=
    fun tt a b => smul_dotProduct tt (a : Fin 3 → ℝ) (b : Fin 3 → ℝ)
  have hsq : 0 < t * t := by
    have h1 : 0 < |t| := abs_pos.mpr ht
    have h2 : |t| * |t| = t * t := abs_mul_abs_self t
    rw [← h2]
    exact mul_pos h1 h1
  have key : ∀ u : V3,
      (((t • x - (0:V3) : V3) ⬝ᵥ (t • x - (0:V3))) • (u - (0:V3))
        - ((u - (0:V3)) ⬝ᵥ (t • x - (0:V3))) • (t • x - (0:V3)))
      = (t * t) • (((x - (0:V3) : V3) ⬝ᵥ (x - (0:V3))) • (u - (0:V3))
        - ((u - (0:V3)) ⬝ᵥ (x - (0:V3))) • (x - (0:V3))) := by
    intro u
    have coez : WithLp.ofLp (0:V3) = (0 : Fin 3 → ℝ) := rfl
    simp only [coez, sub_zero, dot_smul_l, dsmulr, smul_smul, smul_sub]
    module
  show arcV 0
      (((t • x - (0:V3) : V3) ⬝ᵥ (t • x - (0:V3))) • (z - (0:V3))
        - ((z - (0:V3)) ⬝ᵥ (t • x - (0:V3))) • (t • x - (0:V3)))
      (((t • x - (0:V3) : V3) ⬝ᵥ (t • x - (0:V3))) • (w - (0:V3))
        - ((w - (0:V3)) ⬝ᵥ (t • x - (0:V3))) • (t • x - (0:V3)))
    = arcV 0
      (((x - (0:V3) : V3) ⬝ᵥ (x - (0:V3))) • (z - (0:V3))
        - ((z - (0:V3)) ⬝ᵥ (x - (0:V3))) • (x - (0:V3)))
      (((x - (0:V3) : V3) ⬝ᵥ (x - (0:V3))) • (w - (0:V3))
        - ((w - (0:V3)) ⬝ᵥ (x - (0:V3))) • (x - (0:V3)))
  rw [key z, key w]
  exact la5_arcV_scale2 hsq

/-- HOL `LUNAR_IMP_INTERIOR_ANGLE_EQQ` (local_lemmas.hl:5915) — filled
(LA5 wave 2026-10-12): both interior angles are azims (definitional) and
`AZIM_LE_PI_EQ_DIHV` (convex bound `≤ π` + the two noncollinearities per
side) turns them into `dihV` values. The lunar coin
`0 = fv • v + fw • w` with `fv, fw > 0` (`LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI`,
extracted by `la5_conv02_extract`) identifies the two edge lines; the two
affGt memberships `ivs w ∈ affGt {0,v} {ρ v}`, `ivs v ∈ affGt {0,w} {ρ w}`
(`IVS_RNODE_IN_AFF_V`, coefficient form via `la5_affGt212_extract`)
transport each side onto the shared edge `fw • w = (-fv) • v`: swap last
two args (`la5_dihv_swap23`), rescale the edge (`la5_dihv_special_scale`),
then `DIHV_NOT_CHANGE` consumes the affGt expansion of the `ivs` point;
one final rescale + swap closes `dihV 0 v (ρ v) (ρ w) = dihV 0 w (ρ w) (ρ v)`. -/
theorem LUNAR_IMP_INTERIOR_ANGLE_EQQ (h : convexLocalFan_p2 V E FF)
    (hl : lunar_p2 v w V E) : interiorAngle1_p2 0 FF v = interiorAngle1_p2 0 FF w := by
  obtain ⟨hlo, -⟩ := CVLF_LF_F h
  have hvV : v ∈ V := hl.2.1 (Set.mem_insert v ({w} : Set V3))
  have hwV : w ∈ V := hl.2.1 (by simp)
  -- the lunar coin: 0 sits in the open cone over {v, w}
  obtain ⟨fv, fw, hfv, hfw, -, hfzero⟩ :=
    la5_conv02_extract ((LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).1)
  have hfv0 : fv ≠ 0 := ne_of_gt hfv
  have hfw0 : fw ≠ 0 := ne_of_gt hfw
  have hwv : fw • w = (-fv) • v := by
    have h2 : fw • w + fv • v = (0:V3) := by
      rw [hfzero]
      module
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact h2
  have hvw2 : fv • v = (-fw) • w := by
    have h2 : fv • v + fw • w = (0:V3) := by
      rw [hfzero]
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact h2
  -- the two affGt memberships with their gt-coefficients
  obtain ⟨gx, gy, gz, hgz, hsum1, hiw⟩ :=
    la5_affGt212_extract (IVS_RNODE_IN_AFF_V h hl)
  obtain ⟨gx', gy', gz', hgz', hsum2, hiv⟩ :=
    la5_affGt212_extract (IVS_RNODE_IN_AFF_V h (LUNAR_COMM v w V E |>.mp hl))
  -- interior angles are azims; both azims are dihVs (convex bound ≤ π)
  have hπv : azim 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v) ≤ Real.pi :=
    CONVEX_LOFA_IMP_INANGLE_LE_PI h hvV
  have hπw : azim 0 w (rhoNode1_p2 FF w) (ivsRhoNode1_p2 FF w) ≤ Real.pi :=
    CONVEX_LOFA_IMP_INANGLE_LE_PI h hwV
  have heqv : azim 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)
      = dihV 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v) :=
    AZIM_LE_PI_EQ_DIHV (LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hvV)
      (LOFA_IMP_NOT_COLL_IVS hlo hvV) hπv
  have heqw : azim 0 w (rhoNode1_p2 FF w) (ivsRhoNode1_p2 FF w)
      = dihV 0 w (rhoNode1_p2 FF w) (ivsRhoNode1_p2 FF w) :=
    AZIM_LE_PI_EQ_DIHV (LOCAL_FAN_CHARACTER_OF_RHO_NODE2 hlo hwV)
      (LOFA_IMP_NOT_COLL_IVS hlo hwV) hπw
  show azim 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)
      = azim 0 w (rhoNode1_p2 FF w) (ivsRhoNode1_p2 FF w)
  rw [heqv, heqw]
  -- the w-side angle: through the shared edge onto the (0, v) shape
  have hW : dihV 0 w (rhoNode1_p2 FF w) (ivsRhoNode1_p2 FF w)
      = dihV 0 v (rhoNode1_p2 FF v) (rhoNode1_p2 FF w) := by
    rw [la5_dihv_swap23 0 w (rhoNode1_p2 FF w) (ivsRhoNode1_p2 FF w)]
    have hlift : dihV 0 w (ivsRhoNode1_p2 FF w) (rhoNode1_p2 FF w)
        = dihV 0 (fw • w) (ivsRhoNode1_p2 FF w) (rhoNode1_p2 FF w) :=
      (la5_dihv_special_scale (x := w) (z := ivsRhoNode1_p2 FF w)
        (w := rhoNode1_p2 FF w) (t := fw) hfw0).symm
    rw [hlift, hwv, la5_dihv_special_scale (x := v) (z := ivsRhoNode1_p2 FF w)
      (w := rhoNode1_p2 FF w) (t := -fv) (neg_ne_zero.mpr hfv0), hiw]
    exact DIHV_NOT_CHANGE (x := (0:V3)) (y := v) (v := rhoNode1_p2 FF v)
      (w := rhoNode1_p2 FF w) hgz hsum1
  -- the v-side angle: likewise onto the (0, w) shape
  have hV : dihV 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)
      = dihV 0 w (rhoNode1_p2 FF w) (rhoNode1_p2 FF v) := by
    rw [la5_dihv_swap23 0 v (rhoNode1_p2 FF v) (ivsRhoNode1_p2 FF v)]
    have hlift : dihV 0 v (ivsRhoNode1_p2 FF v) (rhoNode1_p2 FF v)
        = dihV 0 (fv • v) (ivsRhoNode1_p2 FF v) (rhoNode1_p2 FF v) :=
      (la5_dihv_special_scale (x := v) (z := ivsRhoNode1_p2 FF v)
        (w := rhoNode1_p2 FF v) (t := fv) hfv0).symm
    rw [hlift, hvw2, la5_dihv_special_scale (x := w) (z := ivsRhoNode1_p2 FF v)
      (w := rhoNode1_p2 FF v) (t := -fw) (neg_ne_zero.mpr hfw0), hiv]
    exact DIHV_NOT_CHANGE (x := (0:V3)) (y := w) (v := rhoNode1_p2 FF w)
      (w := rhoNode1_p2 FF v) hgz' hsum2
  -- both sides read dihV 0 v (ρ v) (ρ w) / dihV 0 w (ρ w) (ρ v);
  -- rescale v onto the w-line (coin) and swap the last two arguments
  have hclose : dihV 0 v (rhoNode1_p2 FF v) (rhoNode1_p2 FF w)
      = dihV 0 w (rhoNode1_p2 FF w) (rhoNode1_p2 FF v) := by
    have hv1 : v = ((1:ℝ) / fv) • (fv • v) := by
      rw [smul_smul, show (1:ℝ) / fv * fv = 1 from by field_simp, one_smul]
    nth_rewrite 1 [hv1]
    rw [hvw2, smul_smul, la5_dihv_special_scale (x := w)
      (z := rhoNode1_p2 FF v) (w := rhoNode1_p2 FF w)
      (t := (1:ℝ) / fv * -fw)
      (mul_ne_zero (div_ne_zero one_ne_zero hfv0) (neg_ne_zero.mpr hfw0)),
      la5_dihv_swap23 0 w (rhoNode1_p2 FF v) (rhoNode1_p2 FF w)]
  rw [hW, hV, hclose]

/-- HOL `HKIRPEP` (local_lemmas.hl:6027): the master lunar-fan inventory. -/
theorem HKIRPEP (h : convexLocalFan_p2 V E FF) (hl : lunar_p2 v w V E) :
    (∀ u ∈ V \ {v, w}, interiorAngle1_p2 0 FF u = Real.pi) ∧
      0 < interiorAngle1_p2 0 FF v ∧
      interiorAngle1_p2 0 FF v ≤ Real.pi ∧
      interiorAngle1_p2 0 FF v = interiorAngle1_p2 0 FF w ∧
      (∃ i : ℕ, i < V.ncard ∧ ¬(i = 0) ∧ ¬(i = 1) ∧ w = (rhoNode1_p2 FF)^[i] v ∧
        ((fun l => (rhoNode1_p2 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < i}) =
          affGt ({0, v} : Set V3) ({rhoNode1_p2 FF v} : Set V3) ∩ V) ∧
      (∃ j : ℕ, j < V.ncard ∧ ¬(j = 0) ∧ ¬(j = 1) ∧ v = (rhoNode1_p2 FF)^[j] w ∧
        ((fun l => (rhoNode1_p2 FF)^[l] w) '' {l : ℕ | 0 < l ∧ l < j}) =
          affGt ({0, v} : Set V3) ({ivsRhoNode1_p2 FF v} : Set V3) ∩ V) := by
  -- Filled (W4 lunar lane 2026-10-23): the HOL 6027 MESON assembly over the
  -- real lunar kit — LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI for the flat remaining
  -- vertices, INTERIOR_ANGLE1_POS + CONVEX_LOFA_IMP_INANGLE_LE_PI for the
  -- angle bounds, LUNAR_IMP_INTERIOR_ANGLE_EQQ for the v/w angle equality,
  -- HALP_CIRCLE_IS_INTERSECTION on both lunar orientations for the two arc
  -- descriptions, and AFF_IVS_RHO_NODE_EQQ re-expressing the w-arc cone as
  -- affGt {0, v} {ivs v}.
  have hvV : v ∈ V := hl.2.1 (Set.mem_insert v ({w} : Set V3))
  have hlswap : lunar_p2 w v V E := (LUNAR_COMM v w V E).mp hl
  refine ⟨fun u hu => ((LUNAR_IMP_INTERIOR_ANGLE1_EQ_PI h hl).2 u hu).1,
    INTERIOR_ANGLE1_POS (CVLF_LF_F h).1 hvV,
    CONVEX_LOFA_IMP_INANGLE_LE_PI h hvV,
    LUNAR_IMP_INTERIOR_ANGLE_EQQ h hl,
    HALP_CIRCLE_IS_INTERSECTION h hl, ?_⟩
  obtain ⟨j, hjV, hj0, hj1, hjw, hjarc⟩ := HALP_CIRCLE_IS_INTERSECTION h hlswap
  refine ⟨j, hjV, hj0, hj1, hjw, ?_⟩
  rw [← AFF_IVS_RHO_NODE_EQQ h hl]
  exact hjarc

/-- HOL `FINITE_CARD1_IMP_SINGLETON` (local_lemmas.hl:6072). -/
theorem FINITE_CARD1_IMP_SINGLETON {α : Type*} {S : Set α} (hS : S.Finite)
    (h1 : S.ncard = 1) : ∃ x, S = {x} := by
  rw [← Set.encard_eq_one]
  rw [Set.ncard_eq_toFinset_card S hS] at h1
  rw [hS.encard_eq_coe_toFinset_card]
  exact_mod_cast h1

/-- HOL `SURJ_IMP_FINITE` (local_lemmas.hl:6080). -/
theorem SURJ_IMP_FINITE {α β : Type*} (f : α → β) {A : Set α} {B : Set β}
    (hsurj : ∀ b ∈ B, ∃ a ∈ A, f a = b) (hA : A.Finite) : B.Finite := by
  refine Set.Finite.subset (hA.image f) ?_
  intro b hb
  obtain ⟨a, ha, hab⟩ := hsurj b hb
  exact ⟨a, ha, hab⟩

/-- HOL `LOFA_V_NOT_EMP` (local_lemmas.hl:6090). -/
theorem LOFA_V_NOT_EMP (h : localFan_p2 V E FF) : V ≠ ∅ :=
  (la5_FAN_of_localFan h).2.2.1.2

/-- HOL `LOCAL_FAN_FINITE_V` (local_lemmas.hl:6096). -/
theorem LOCAL_FAN_FINITE_V (h : localFan_p2 V E FF) : V.Finite :=
  (la5_FAN_of_localFan h).2.2.1.1

/-- HOL `ITER_CARD_MINUS1_EQ_IVS_RN1` (local_lemmas.hl:6106) — filled (LA5
downstream wave 2026-10-08): the cycle predecessor inverts `v` (orbit
wave `LOFA_IMP_ITER_RHO_NODE_ID`), and `IVS_RHO_IDD` then identifies it
as the inverse-point. -/
theorem ITER_CARD_MINUS1_EQ_IVS_RN1 (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard - 1] v = ivsRhoNode1_p2 FF v := by
  have h1 : 0 < V.ncard := by
    by_contra hc
    have h0 : V.ncard = 0 := by omega
    have hV0 : V = ∅ :=
      (Set.ncard_eq_zero
        (hs := (la5_FAN_of_localFan h).2.2.1.1)).mp h0
    apply absurd hv
    rw [hV0]
    exact Set.notMem_empty v
  have hvv : (rhoNode1_p2 FF)^[V.ncard - 1] v ∈ V :=
    LOCAL_FAN_ORBIT_MAP_VITER h hv (V.ncard - 1)
  have hstep : (rhoNode1_p2 FF)^[V.ncard - 1 + 1] v = v := by
    have hID := LOFA_IMP_ITER_RHO_NODE_ID h hv
    have heq : V.ncard - 1 + 1 = V.ncard := by omega
    rw [heq]
    exact hID
  have h2 : (rhoNode1_p2 FF)^[V.ncard - 1 + 1] v
      = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) :=
    Function.iterate_succ_apply' _ _ _
  have hrv : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] v) = v := by
    rw [← h2]
    exact hstep
  have h3 := IVS_RHO_IDD h hvv
  rw [hrv] at h3
  exact h3.symm

/-- HOL `FIRST_EQ0_LAST_LT_PI` (local_lemmas.hl:6145). -/
theorem FIRST_EQ0_LAST_LT_PI (h : convexLocalFan_p2 V E FF) {v0 : V3} (hv0 : v0 ∈ V)
    {k : ℕ} (hk : V.ncard = k) {vv : ℕ → V3} (hvv : ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v0 = vv i)
    {bta : ℕ → ℝ} (hbta : ∀ i : ℕ, azim 0 v0 (vv 1) (vv i) = bta i) :
    bta 1 = 0 ∧ bta (k - 1) ≤ Real.pi := by
  -- Filled (LA5 SUCCESEOR-downstream wave 2026-10-12): bta 1 is the
  -- self-azimuth (azim_self); bta (k-1) = azim 0 v0 (ρ v0) (ivs v0) since
  -- vv (k-1) = ρ^[k-1] v0 = ivs v0 (ITER_CARD_MINUS1_EQ_IVS_RN1 + hk), and
  -- that is interiorAngle1_p2 0 FF v0 ≤ π by CONVEX_LOFA_IMP_INANGLE_LE_PI.
  constructor
  · exact (hbta 1).symm.trans (azim_self 0 v0 (vv 1))
  · have h1 : vv (k - 1) = ivsRhoNode1_p2 FF v0 := by
      rw [← hvv (k - 1), show k - 1 = V.ncard - 1 from by omega]
      exact ITER_CARD_MINUS1_EQ_IVS_RN1 (CVX_LO_IMP_LO h) hv0
    have h2 : vv 1 = rhoNode1_p2 FF v0 := by rw [← hvv 1]; simp
    have h3 := hbta (k - 1)
    rw [h1, h2] at h3
    rw [← h3]
    exact CONVEX_LOFA_IMP_INANGLE_LE_PI h hv0

/-- HOL `DETERMINE_WEDGE_IN_FAN` (local_lemmas.hl:6173). -/
theorem DETERMINE_WEDGE_IN_FAN (h : localFan_p2 V E FF) {x : V3 × V3} (hx : x ∈ FF) :
    wedgeInFanGe_p2 x E = wedgeGe_p2 0 x.1 x.2
      (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2) := by
  have hvx : x.1 ∈ V := (LOCAL_FAN_IMP_IN_V h hx hx).1
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h hvx
  have h2 : (EE_p2 x.1 E).ncard = 2 := LOFA_CARD_EE_V_2 h hvv hrv
  rw [wedgeInFanGe_p2, if_pos (by omega)]

/-- HOL `LOCAL_FAN_IMP_IN_V2` (local_lemmas.hl:6186). -/
theorem LOCAL_FAN_IMP_IN_V2 (h : localFan_p2 V E FF) {d : V3 × V3} (hd : d ∈ FF) :
    d.1 ∈ V ∧ d.2 ∈ V := by
  have h1 := la5_FF_subset_darts h hd
  obtain ⟨-, -, -, -, -, hfan, -, -⟩ := h
  exact la5_dart_mem_V hfan h1

/-- HOL `LOFA_DETERMINE_AZIM_IN_FA` (local_lemmas.hl:6199). -/
theorem LOFA_DETERMINE_AZIM_IN_FA (h : localFan_p2 V E FF) {x : V3 × V3} (hx : x ∈ FF) :
    azimInFan_p2 x E = azim 0 x.1 x.2 (azimCycle_p2 (EE_p2 x.1 E) 0 x.1 x.2) := by
  have hvx : x.1 ∈ V := (LOCAL_FAN_IMP_IN_V h hx hx).1
  obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h hvx
  have h2 : (EE_p2 x.1 E).ncard = 2 := LOFA_CARD_EE_V_2 h hvv hrv
  rw [azimInFan_p2, if_pos (by omega)]


end Kepler.Text
