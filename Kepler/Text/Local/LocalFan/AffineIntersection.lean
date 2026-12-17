module

public import Kepler.Text.Local.LocalFan.InteriorAngle

@[expose] public section

/-!
# Affine Cone Intersections for Local Fans (`local_lemmas.hl` Part 4)

Port of the affine-hull, open-segment, and cone-intersection lemmas from
Flyspeck `local/local_lemmas.hl`:
* `INTERSECTION_LEMMA`, `AFF2_DET_BY_TWO_POINTS`, `IN_CONV0_IMP_AFF_EQ`.
* `AFF_XX_CASES`, `AFF_GT_AFF_LT_INTERPRET`, `EXISTS_INTERSECTION_PROPERPLY`,
  and `LOFA_V_SUBSET_AFF_HULL`.
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Classical

variable {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}

/-! ## Lane support (la5-bank-w1): shared core for INTERSECTION_LEMMA /
EXISTS_INTERSECTION_PROPERPLY (local_lemmas.hl:2261/:2897). -/

/-- barycentric extraction from the affine span of a triple. -/
theorem la5_span3_extract {x v w z : V3}
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)) :
    ∃ β γ : ℝ, z - x = β • (v - x) + γ • (w - x) := by
  rw [mem_affineSpan_iff_exists] at hz
  obtain ⟨p₁, hp₁, uu, hu, hpe⟩ := hz
  have hv1mem : x ∈ ({x, v, w} : Set V3) := Set.mem_insert x _
  have hvspeq : vectorSpan ℝ ({x, v, w} : Set V3)
      = Submodule.span ℝ ((fun y : V3 => x -ᵥ y) '' ({x, v, w} : Set V3)) :=
    vectorSpan_eq_span_vsub_set_left ℝ hv1mem
  rw [hvspeq] at hu
  have himg_le : (fun y : V3 => x -ᵥ y) '' ({x, v, w} : Set V3) ⊆
      Submodule.span ℝ ({v - x, w - x} : Set V3) := by
    intro u2 hu2
    rw [Set.mem_image] at hu2
    obtain ⟨y, hy, hyu⟩ := hu2
    rw [← hyu]
    show x -ᵥ y ∈ Submodule.span ℝ ({v - x, w - x} : Set V3)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy0 | hyv | hyw
    · rw [hy0, vsub_self]
      exact Submodule.zero_mem _
    · rw [hyv, vsub_eq_sub, show (x:V3) - v = -(v - x) from (neg_sub v x).symm]
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
    · rw [hyw, vsub_eq_sub, show (x:V3) - w = -(w - x) from (neg_sub w x).symm]
      exact Submodule.neg_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hu' : uu ∈ Submodule.span ℝ ({v - x, w - x} : Set V3) :=
    Submodule.span_le.mpr himg_le hu
  obtain ⟨β, γ, hcoef⟩ := Submodule.mem_span_pair.mp hu'
  have key : z - x = (p₁ - x) + uu := by
    rw [hpe, vadd_eq_add]
    abel
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁
  rcases hp₁ with hp0 | hpv | hpw
  · rw [hp0, sub_self, zero_add, ← hcoef] at key
    exact ⟨β, γ, key⟩
  · rw [hpv, ← hcoef] at key
    refine ⟨1 + β, γ, ?_⟩
    rw [key]
    module
  · rw [hpw, ← hcoef] at key
    refine ⟨β, 1 + γ, ?_⟩
    rw [key]
    module

/-- line membership from a scalar multiple of the direction. -/
private theorem la5_line_intro {x z p : V3} {r : ℝ} (hp : p - x = r • (z - x)) :
    p ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨r, ?_⟩
  rw [AffineMap.lineMap_apply_module, sub_eq_iff_eq_add.mp hp]
  module

/-- scalar-multiple extraction from line membership. -/
private theorem la5_line_extract {x z p : V3}
    (hp : p ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3)) :
    ∃ r : ℝ, p - x = r • (z - x) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  obtain ⟨r, hr⟩ := hp
  refine ⟨r, ?_⟩
  rw [← hr, AffineMap.lineMap_apply_module]
  module


/-- splitting a normalized two-point combination minus the base point. -/
private theorem la5_seg_split {x u v : V3} {A B : ℝ} (h : A + B = 1) :
    (A • u + B • v) - x = A • (u - x) + B • (v - x) := by
  rw [smul_sub, smul_sub]
  have hx : x = (A + B) • x := by rw [h, one_smul]
  nth_rewrite 1 [hx]
  rw [add_smul]
  abel


private theorem la5_int_core {x z u v w : V3} (hxz : z ≠ x)
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : x ≠ u)
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩
      affLt ({x} : Set V3) ({u} : Set V3) = ∅))
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)) :
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧
      t ∈ ((affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩ conv0_p2 ({a, b} : Set V3)) ∧
      (¬ Collinear ℝ ({x, v, w} : Set V3) →
        ¬(a ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3))) := by
  obtain ⟨tt, htt⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨d1, d2, hd1, hd2, hray⟩ := la5_affGt_extract htt.1
  obtain ⟨s, hs, hsu⟩ := la5_affLt_extract htt.2
  have hkey : s • (u - x) = d1 • (v - x) + d2 • (w - x) := by rw [← hray, hsu]
  obtain ⟨β, γ, hzdec⟩ := la5_span3_extract hz
  have hs0 : s ≠ 0 := ne_of_lt hs
  have hucoe : u - x = (d1 / s) • (v - x) + (d2 / s) • (w - x) := by
    apply smul_right_injective V3 hs0
    show s • (u - x) = s • ((d1 / s) • (v - x) + (d2 / s) • (w - x))
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ d1 hs0, mul_div_cancel₀ d2 hs0]
    exact hkey
  have hxv : x ≠ v := by
    intro hcon
    have hmem : x ∈ ({v, w} : Set V3) := by
      rw [hcon]
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    exact Set.disjoint_left.mp hdis (Set.mem_singleton x) hmem
  have hxw : x ≠ w := by
    intro hcon
    have hmem : x ∈ ({v, w} : Set V3) := by
      rw [hcon]
      exact Set.mem_insert_of_mem v (Set.mem_singleton w)
    exact Set.disjoint_left.mp hdis (Set.mem_singleton x) hmem
  -- non-collinearity as non-multiplicity, both directions
  have hinde : ¬ Collinear ℝ ({x, v, w} : Set V3) → ∀ μ : ℝ, v - x ≠ μ • (w - x) := by
    intro hcol μ hcon
    rcases eq_or_ne μ 0 with h0 | h0
    · rw [h0, zero_smul] at hcon
      exact hxv (sub_eq_zero.mp hcon).symm
    · refine hcol (collinear_triple_iff.mpr (Or.inl ?_))
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨1 / μ, ?_⟩
      rw [AffineMap.lineMap_apply_module]
      have hw' : w - x = (1 / μ) • (v - x) := by
        apply smul_right_injective V3 h0
        show μ • (w - x) = μ • ((1 / μ) • (v - x))
        rw [smul_smul, show μ * (1 / μ) = 1 from by field_simp, one_smul]
        exact hcon.symm
      rw [sub_eq_iff_eq_add.mp hw']
      module
  have hinde2 : ¬ Collinear ℝ ({x, v, w} : Set V3) → ∀ μ : ℝ, w - x ≠ μ • (v - x) := by
    intro hcol μ hcon
    rcases eq_or_ne μ 0 with h0 | h0
    · rw [h0, zero_smul] at hcon
      exact hxw (sub_eq_zero.mp hcon).symm
    · refine hcol (collinear_triple_iff.mpr (Or.inl ?_))
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨μ, ?_⟩
      rw [AffineMap.lineMap_apply_module]
      rw [sub_eq_iff_eq_add.mp hcon]
      module
  -- when the crossing has mixed sign w.r.t. (d1γ, d2β), u is off the line {x, z}
  have hoppo : ¬ Collinear ℝ ({x, v, w} : Set V3) → (d1: ℝ) * γ * (d2 * β) < 0 →
      ¬(u ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3)) := by
    intro hcol hsign huin
    obtain ⟨r2, hr2⟩ := la5_line_extract huin
    rw [hzdec, smul_add, smul_smul, smul_smul] at hr2
    rcases eq_or_ne (d1 / s) (r2 * β) with he12 | he12
    · rcases eq_or_ne (d2 / s) (r2 * γ) with he13 | he13
      · have key : (d1: ℝ) * γ = d2 * β := by
          have m1 : (d1: ℝ) / s * γ = (d2: ℝ) / s * β := by rw [he12, he13]; ring
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at m1
          rw [div_eq_div_iff hs0 hs0] at m1
          exact mul_right_cancel₀ hs0 m1
        rw [← key] at hsign
        exact absurd hsign (not_lt.mpr (mul_self_nonneg (d1 * γ)))
      · have hucoe' := hucoe
        rw [he12] at hucoe'
        have step1 : (r2 * γ) • (w - x) = (u:V3) - x - (r2 * β) • (v - x) := by
          rw [hr2]
          abel
        have step2 : (u:V3) - x - (r2 * β) • (v - x) = (d2 / s) • (w - x) := by
          rw [hucoe']
          abel
        have hd : (r2 * γ - d2 / s) • (w - x) = (0:V3) := by
          rw [sub_smul, step1, step2, sub_self]
        rcases smul_eq_zero.mp hd with h5 | h5
        · exact he13 (by linarith)
        · exact hxw (sub_eq_zero.mp h5).symm
    · have hd : (d1 / s - r2 * β) • (v - x) = (r2 * γ - d2 / s) • (w - x) := by
        have t1 : (d1 / s) • (v - x) = (u:V3) - x - (d2 / s) • (w - x) := by
          rw [hucoe]
          abel
        have t2 : (r2 * β) • (v - x) = (u:V3) - x - (r2 * γ) • (w - x) := by
          rw [hr2]
          abel
        rw [sub_smul, t1, t2]
        module
      refine hinde hcol ((r2 * γ - d2 / s) / (d1 / s - r2 * β)) ?_
      apply smul_right_injective V3 (sub_ne_zero.mpr he12)
      show (d1 / s - r2 * β) • (v - x)
          = (d1 / s - r2 * β) • (((r2 * γ - d2 / s) / (d1 / s - r2 * β)) • (w - x))
      rw [smul_smul, show (d1 / s - r2 * β) * ((r2 * γ - d2 / s) / (d1 / s - r2 * β))
          = r2 * γ - d2 / s from by
            rw [mul_div_assoc']
            exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr he12)]
      exact hd
  -- when β and γ are both nonzero, v cannot be on the line {x, z}
  have hvsameline : β ≠ 0 → γ ≠ 0 → ¬ Collinear ℝ ({x, v, w} : Set V3) →
      ¬(v ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3)) := by
    intro hβ0 hγ0 hcol hvlin
    obtain ⟨r, hr⟩ := la5_line_extract hvlin
    have h2 : v - x = (r * β) • (v - x) + (r * γ) • (w - x) := by
      nth_rewrite 1 [hr]
      rw [hzdec, smul_add, smul_smul, smul_smul]
    have h1 : (1 - r * β) • (v - x) = (r * γ) • (w - x) := by
      rw [show (1 - r * β) • (v - x) = v - x - (r * β) • (v - x) from by
        rw [sub_smul, one_smul]]
      nth_rewrite 1 [h2]
      abel
    rcases eq_or_ne (1 - r * β) 0 with h0 | h0
    · have hzero : (r * γ) • (w - x) = (0:V3) := by
        rw [← h1, h0, zero_smul]
      rcases smul_eq_zero.mp hzero with h' | h'
      · have hr0 : r = 0 := by
          rcases mul_eq_zero.mp h' with h'' | h''
          · exact h''
          · exact absurd h'' hγ0
        have hrb : r * β = 0 := by rw [hr0, zero_mul]
        rw [hrb] at h0
        exact absurd h0 (by norm_num)
      · exact absurd (sub_eq_zero.mp h') (Ne.symm hxw)
    · have hvx : v - x = ((r * γ) / (1 - r * β)) • (w - x) := by
        apply smul_right_injective V3 h0
        show (1 - r * β) • (v - x)
            = (1 - r * β) • (((r * γ) / (1 - r * β)) • (w - x))
        rw [smul_smul, mul_div_assoc', mul_div_cancel_left₀ _ h0]
        exact h1
      exact hinde hcol _ hvx
  -- basic memberships in the line {x, z}
  have hxmem : (x:V3) ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3) := by
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨0, ?_⟩
    simp
  have hzmem : (z:V3) ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3) := by
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨1, ?_⟩
    simp
  -- dispatch on the barycentric coordinates of z
  rcases eq_or_ne β 0 with hβ0 | hβne
  · rcases eq_or_ne γ 0 with hγ0 | hγne
    · rw [hβ0, hγ0] at hzdec
      simp only [zero_smul, zero_add] at hzdec
      exact absurd (sub_eq_zero.mp hzdec) hxz
    · -- case B: z on the line {x, w}; pair (u, v)
      rw [hβ0, zero_smul, zero_add] at hzdec
      have hsd1 : s - d1 ≠ 0 := by linarith
      refine ⟨u, v, (s / (s - d1)) • u + (-d1 / (s - d1)) • v, ?_, ?_, ?_⟩
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with h1 | h1
        · rw [h1]; exact Set.mem_insert u ({v, w} : Set V3)
        · rw [h1]; exact Set.mem_insert_of_mem u (Set.mem_insert v ({w} : Set V3))
      · refine ⟨?_, ?_⟩
        · apply la5_line_intro
          apply smul_right_injective V3 hsd1
          show (s - d1) • (((s / (s - d1)) • u + (-d1 / (s - d1)) • v) - x)
              = (s - d1) • ((d2 / (γ * (s - d1))) • (z - x))
          rw [smul_smul, show (s - d1) * (d2 / (γ * (s - d1))) = d2 / γ
            from by field_simp [hγne, hsd1],
            show (d2 / γ) • (z - x) = (d2 / γ) • (γ • (w - x)) from by rw [hzdec],
            smul_smul, show (d2 / γ) * γ = d2 from by field_simp [hγne]]
          have htx : ((s / (s - d1)) • u + (-d1 / (s - d1)) • v) - x
              = (s / (s - d1)) • (u - x) + (-d1 / (s - d1)) • (v - x) := by
            apply smul_right_injective V3 hsd1
            show (s - d1) • (((s / (s - d1)) • u + (-d1 / (s - d1)) • v) - x)
                = (s - d1) • ((s / (s - d1)) • (u - x) + (-d1 / (s - d1)) • (v - x))
            simp only [smul_sub, smul_add, smul_smul]
            rw [show (s - d1) * (s / (s - d1)) = s from by field_simp [hsd1],
              show (s - d1) * (-d1 / (s - d1)) = -d1 from by field_simp [hsd1]]
            module
          rw [htx, smul_add, smul_smul, show (s - d1) * (s / (s - d1)) = s
            from by field_simp [hsd1],
            smul_smul, show (s - d1) * (-d1 / (s - d1)) = -d1
            from by field_simp [hsd1], hkey]
          module
        · refine la5_seg_member (a := (s:ℝ) / (s - d1))
              (b := -d1 / (s - d1)) ?_ ?_ ?_
          · exact div_pos_of_neg_of_neg hs (by linarith)
          · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hd1) (by linarith)
          · show ((s: ℝ) / (s - d1) + -d1 / (s - d1))
                • ((s / (s - d1)) • u + (-d1 / (s - d1)) • v)
              = (s / (s - d1)) • u + (-d1 / (s - d1)) • v
            rw [show (s: ℝ) / (s - d1) + -d1 / (s - d1) = 1
              from by
                rw [← add_div]
                have h9 : (s:ℝ) + -d1 = s - d1 := by ring
                rw [h9, div_self hsd1], one_smul]
      · intro hcol huin
        obtain ⟨r, hr⟩ := la5_line_extract huin
        have hsr : s • (u - x) = (s * (r * γ)) • (w - x) := by
          rw [hr, hzdec, smul_smul, smul_smul, mul_assoc]
        have h2 : (s * (r * γ) - d2) • (w - x) = d1 • (v - x) := by
          have h3 : d1 • (v - x) + d2 • (w - x) = (s * (r * γ)) • (w - x) := by
            rw [← hkey]; exact hsr
          have h4 : (s * (r * γ)) • (w - x) - d2 • (w - x) = d1 • (v - x) := by
            rw [← h3]
            abel
          rw [← sub_smul] at h4
          exact h4
        have hvx : v - x = ((s * (r * γ) - d2) / d1) • (w - x) := by
          apply smul_right_injective V3 (ne_of_gt hd1)
          show d1 • (v - x) = d1 • (((s * (r * γ) - d2) / d1) • (w - x))
          rw [smul_smul, mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hd1)]
          exact h2.symm
        exact hinde hcol _ hvx
  · rcases eq_or_ne γ 0 with hγ0 | hγne
    · -- case C: z on the line {x, v}; pair (u, w)
      rw [hγ0, zero_smul, add_zero] at hzdec
      have hsd2 : s - d2 ≠ 0 := by linarith
      refine ⟨u, w, (s / (s - d2)) • u + (-d2 / (s - d2)) • w, ?_, ?_, ?_⟩
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with h1 | h1
        · rw [h1]; exact Set.mem_insert u ({v, w} : Set V3)
        · rw [h1]; exact Set.mem_insert_of_mem u
            (Set.mem_insert_of_mem v (Set.mem_singleton w))
      · refine ⟨?_, ?_⟩
        · apply la5_line_intro
          apply smul_right_injective V3 hsd2
          show (s - d2) • (((s / (s - d2)) • u + (-d2 / (s - d2)) • w) - x)
              = (s - d2) • ((d1 / (β * (s - d2))) • (z - x))
          rw [smul_smul, show (s - d2) * (d1 / (β * (s - d2))) = d1 / β
            from by field_simp [hβne, hsd2],
            show (d1 / β) • (z - x) = (d1 / β) • (β • (v - x)) from by rw [hzdec],
            smul_smul, show (d1 / β) * β = d1 from by field_simp [hβne]]
          have htx : ((s / (s - d2)) • u + (-d2 / (s - d2)) • w) - x
              = (s / (s - d2)) • (u - x) + (-d2 / (s - d2)) • (w - x) := by
            apply smul_right_injective V3 hsd2
            show (s - d2) • (((s / (s - d2)) • u + (-d2 / (s - d2)) • w) - x)
                = (s - d2) • ((s / (s - d2)) • (u - x) + (-d2 / (s - d2)) • (w - x))
            simp only [smul_sub, smul_add, smul_smul]
            rw [show (s - d2) * (s / (s - d2)) = s from by field_simp [hsd2],
              show (s - d2) * (-d2 / (s - d2)) = -d2 from by field_simp [hsd2]]
            module
          rw [htx, smul_add, smul_smul, show (s - d2) * (s / (s - d2)) = s
            from by field_simp [hsd2],
            smul_smul, show (s - d2) * (-d2 / (s - d2)) = -d2
            from by field_simp [hsd2], hkey]
          module
        · refine la5_seg_member (a := (s:ℝ) / (s - d2))
              (b := -d2 / (s - d2)) ?_ ?_ ?_
          · exact div_pos_of_neg_of_neg hs (by linarith)
          · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hd2) (by linarith)
          · show ((s: ℝ) / (s - d2) + -d2 / (s - d2))
                • ((s / (s - d2)) • u + (-d2 / (s - d2)) • w)
              = (s / (s - d2)) • u + (-d2 / (s - d2)) • w
            rw [show (s: ℝ) / (s - d2) + -d2 / (s - d2) = 1
              from by
                rw [← add_div]
                have h9 : (s:ℝ) + -d2 = s - d2 := by ring
                rw [h9, div_self hsd2], one_smul]
      · intro hcol huin
        obtain ⟨r, hr⟩ := la5_line_extract huin
        have hsr : s • (u - x) = (s * (r * β)) • (v - x) := by
          rw [hr, hzdec, smul_smul, smul_smul, mul_assoc]
        have h2 : (s * (r * β) - d1) • (v - x) = d2 • (w - x) := by
          have h3 : d1 • (v - x) + d2 • (w - x) = (s * (r * β)) • (v - x) := by
            rw [← hkey]; exact hsr
          have h4 : (s * (r * β)) • (v - x) - d1 • (v - x) = d2 • (w - x) := by
            rw [← h3]
            abel
          rw [← sub_smul] at h4
          exact h4
        have hwx : w - x = ((s * (r * β) - d1) / d2) • (v - x) := by
          apply smul_right_injective V3 (ne_of_gt hd2)
          show d2 • (w - x) = d2 • (((s * (r * β) - d1) / d2) • (v - x))
          rw [smul_smul, mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hd2)]
          exact h2.symm
        exact hinde2 hcol _ hwx
    · -- mixed signs: β and γ nonzero with opposite signs
      rcases lt_or_ge 0 β with hβp | hβn
      · rcases lt_or_ge 0 γ with hγp | hγn
        · -- same-sign (both positive): pair (v, w)
          have hbpos : 0 < β / (β + γ) := div_pos hβp (by linarith)
          have hcpos : 0 < γ / (β + γ) := div_pos hγp (by linarith)
          have hbγ : (β:ℝ) + γ ≠ 0 := by linarith
          have hsum1 : (β:ℝ) / (β + γ) + γ / (β + γ) = 1 := by
            rw [← add_div]
            exact div_self hbγ
          have hscal1 : ((β:ℝ) + γ) * (β / (β + γ)) = β := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hbγ]
          have hscal2 : ((β:ℝ) + γ) * (γ / (β + γ)) = γ := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hbγ]
          have hscal3 : ((β:ℝ) + γ) * (1 / (β + γ)) = 1 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hbγ]
          refine ⟨v, w, (β / (β + γ)) • v + (γ / (β + γ)) • w, ?_, ?_, ?_⟩
          · intro q hq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with h1 | h1
            · rw [h1]; exact Set.mem_insert_of_mem u (Set.mem_insert v ({w} : Set V3))
            · rw [h1]; exact Set.mem_insert_of_mem u
                (Set.mem_insert_of_mem v (Set.mem_singleton w))
          · refine ⟨?_, ?_⟩
            · apply la5_line_intro
              apply smul_right_injective V3 hbγ
              show (β + γ) • (((β / (β + γ)) • v + (γ / (β + γ)) • w) - x)
                  = (β + γ) • ((1 / (β + γ)) • (z - x))
              rw [smul_sub, smul_add, smul_smul, hscal1, smul_smul, hscal2, add_smul,
                smul_smul, hscal3, one_smul, hzdec, smul_sub, smul_sub]
              abel
            · refine la5_seg_member hbpos hcpos ?_
              rw [hsum1, one_smul]
          · exact hvsameline (ne_of_gt hβp) hγne
        · -- β > 0, γ < 0: pair (u, v)
          have hγnn : γ < 0 := lt_of_le_of_ne hγn hγne
          have htu : 0 < γ * s / d2 := by
            have h9 : (-γ) * (-s) = γ * s := by ring
            rw [← h9]
            exact div_pos (mul_pos (neg_pos.mpr hγnn) (neg_pos.mpr hs)) hd2
          have hcn : (γ:ℝ) * d1 / d2 < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hγnn hd1) hd2
          have htw : 0 < β - γ * d1 / d2 := by linarith
          have hS : 0 < γ * s / d2 + (β - γ * d1 / d2) := by linarith [htu, htw]
          have hSnz : (γ:ℝ) * s / d2 + (β - γ * d1 / d2) ≠ 0 := ne_of_gt hS
          have hcore : ((γ:ℝ) * s / d2) • (u - x)
                + (β - γ * d1 / d2) • (v - x) = z - x := by
            apply smul_right_injective V3 (ne_of_gt hd2)
            show (d2:ℝ) • ((γ * s / d2) • (u - x) + (β - γ * d1 / d2) • (v - x))
                = (d2:ℝ) • (z - x)
            rw [smul_add, smul_smul, smul_smul, mul_div_assoc',
              mul_div_cancel_left₀ _ (ne_of_gt hd2), mul_sub, mul_div_assoc',
              mul_div_cancel_left₀ _ (ne_of_gt hd2), ← smul_smul, hkey, smul_add,
              smul_smul, smul_smul, hzdec, smul_add, smul_smul, smul_smul]
            module
          have hsum1 : (γ:ℝ) * s / d2 / (γ * s / d2 + (β - γ * d1 / d2))
                + (β - γ * d1 / d2) / (γ * s / d2 + (β - γ * d1 / d2)) = 1 := by
            rw [← add_div]
            exact div_self hSnz
          have hS2 : ((γ:ℝ) * s / d2 + (β - γ * d1 / d2))
                * (γ * s / d2 / (γ * s / d2 + (β - γ * d1 / d2))) = γ * s / d2 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hSnz]
          have hS3 : ((γ:ℝ) * s / d2 + (β - γ * d1 / d2))
                * ((β - γ * d1 / d2) / (γ * s / d2 + (β - γ * d1 / d2)))
              = β - γ * d1 / d2 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hSnz]
          have hS4 : ((γ:ℝ) * s / d2 + (β - γ * d1 / d2))
                * (1 / (γ * s / d2 + (β - γ * d1 / d2))) = 1 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hSnz]
          refine ⟨u, v, (γ * s / d2 / (γ * s / d2 + (β - γ * d1 / d2))) • u
              + ((β - γ * d1 / d2) / (γ * s / d2 + (β - γ * d1 / d2))) • v, ?_, ?_, ?_⟩
          · intro q hq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with h1 | h1
            · rw [h1]; exact Set.mem_insert u ({v, w} : Set V3)
            · rw [h1]; exact Set.mem_insert_of_mem u (Set.mem_insert v ({w} : Set V3))
          · refine ⟨?_, ?_⟩
            · apply la5_line_intro
              apply smul_right_injective V3 hSnz
              show (γ * s / d2 + (β - γ * d1 / d2))
                    • (((γ * s / d2 / (γ * s / d2 + (β - γ * d1 / d2))) • u
                      + ((β - γ * d1 / d2) / (γ * s / d2 + (β - γ * d1 / d2))) • v) - x)
                  = (γ * s / d2 + (β - γ * d1 / d2))
                    • ((1 / (γ * s / d2 + (β - γ * d1 / d2))) • (z - x))
              rw [smul_smul, hS4, one_smul, la5_seg_split hsum1, smul_add, smul_smul,
                smul_smul, hS2, hS3, hcore]
            · refine la5_seg_member htu htw ?_
              rw [smul_add, smul_smul, smul_smul, hS2, hS3]
          · intro hcol2
            refine hoppo hcol2 ?_
            have hq : (γ:ℝ) * d1 * (d2 * β) < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hγnn hd1) (mul_pos hd2 hβp)
            rw [mul_comm (γ:ℝ) d1] at hq
            exact hq
      · have hβnn : β < 0 := lt_of_le_of_ne hβn hβne
        rcases lt_or_ge 0 γ with hγp | hγn
        · -- β < 0, γ > 0: pair (u, w)
          have htu : 0 < β * s / d1 := by
            have h9 : (-β) * (-s) = β * s := by ring
            rw [← h9]
            exact div_pos (mul_pos (neg_pos.mpr hβnn) (neg_pos.mpr hs)) hd1
          have hcn : (β:ℝ) * d2 / d1 < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβnn hd2) hd1
          have htw : 0 < γ - β * d2 / d1 := by linarith
          have hS : 0 < β * s / d1 + (γ - β * d2 / d1) := by linarith [htu, htw]
          have hSnz : (β:ℝ) * s / d1 + (γ - β * d2 / d1) ≠ 0 := ne_of_gt hS
          have hcore : ((β:ℝ) * s / d1) • (u - x)
                + (γ - β * d2 / d1) • (w - x) = z - x := by
            apply smul_right_injective V3 (ne_of_gt hd1)
            show (d1:ℝ) • ((β * s / d1) • (u - x) + (γ - β * d2 / d1) • (w - x))
                = (d1:ℝ) • (z - x)
            rw [smul_add, smul_smul, smul_smul, mul_div_assoc',
              mul_div_cancel_left₀ _ (ne_of_gt hd1), mul_sub, mul_div_assoc',
              mul_div_cancel_left₀ _ (ne_of_gt hd1), ← smul_smul, hkey, smul_add,
              smul_smul, smul_smul, hzdec, smul_add, smul_smul, smul_smul]
            module
          have hsum1 : (β:ℝ) * s / d1 / (β * s / d1 + (γ - β * d2 / d1))
                + (γ - β * d2 / d1) / (β * s / d1 + (γ - β * d2 / d1)) = 1 := by
            rw [← add_div]
            exact div_self hSnz
          have hS2 : ((β:ℝ) * s / d1 + (γ - β * d2 / d1))
                * (β * s / d1 / (β * s / d1 + (γ - β * d2 / d1))) = β * s / d1 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hSnz]
          have hS3 : ((β:ℝ) * s / d1 + (γ - β * d2 / d1))
                * ((γ - β * d2 / d1) / (β * s / d1 + (γ - β * d2 / d1)))
              = γ - β * d2 / d1 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hSnz]
          have hS4 : ((β:ℝ) * s / d1 + (γ - β * d2 / d1))
                * (1 / (β * s / d1 + (γ - β * d2 / d1))) = 1 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hSnz]
          refine ⟨u, w, (β * s / d1 / (β * s / d1 + (γ - β * d2 / d1))) • u
              + ((γ - β * d2 / d1) / (β * s / d1 + (γ - β * d2 / d1))) • w, ?_, ?_, ?_⟩
          · intro q hq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with h1 | h1
            · rw [h1]; exact Set.mem_insert u ({v, w} : Set V3)
            · rw [h1]; exact Set.mem_insert_of_mem u
                (Set.mem_insert_of_mem v (Set.mem_singleton w))
          · refine ⟨?_, ?_⟩
            · apply la5_line_intro
              apply smul_right_injective V3 hSnz
              show (β * s / d1 + (γ - β * d2 / d1))
                    • (((β * s / d1 / (β * s / d1 + (γ - β * d2 / d1))) • u
                      + ((γ - β * d2 / d1) / (β * s / d1 + (γ - β * d2 / d1))) • w) - x)
                  = (β * s / d1 + (γ - β * d2 / d1))
                    • ((1 / (β * s / d1 + (γ - β * d2 / d1))) • (z - x))
              rw [smul_smul, hS4, one_smul, la5_seg_split hsum1, smul_add, smul_smul,
                smul_smul, hS2, hS3, hcore]
            · refine la5_seg_member htu htw ?_
              rw [smul_add, smul_smul, smul_smul, hS2, hS3]
          · exact fun hcol2 => hoppo hcol2
              (mul_neg_of_pos_of_neg (mul_pos hd1 hγp)
                (mul_neg_of_pos_of_neg hd2 hβnn))
        · -- same sign, both negative: pair (v, w)
          have hγnn : γ < 0 := lt_of_le_of_ne hγn hγne
          have hbpos : 0 < β / (β + γ) := by
            rw [← neg_div_neg_eq]
            exact div_pos (neg_pos.mpr hβnn) (neg_pos.mpr (by linarith))
          have hcpos : 0 < γ / (β + γ) := by
            rw [← neg_div_neg_eq]
            exact div_pos (neg_pos.mpr hγnn) (neg_pos.mpr (by linarith))
          have hbγ : (β:ℝ) + γ ≠ 0 := by linarith
          have hsum1 : (β:ℝ) / (β + γ) + γ / (β + γ) = 1 := by
            rw [← add_div]
            exact div_self hbγ
          have hscal1 : ((β:ℝ) + γ) * (β / (β + γ)) = β := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hbγ]
          have hscal2 : ((β:ℝ) + γ) * (γ / (β + γ)) = γ := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hbγ]
          have hscal3 : ((β:ℝ) + γ) * (1 / (β + γ)) = 1 := by
            rw [mul_div_assoc', mul_div_cancel_left₀ _ hbγ]
          refine ⟨v, w, (β / (β + γ)) • v + (γ / (β + γ)) • w, ?_, ?_, ?_⟩
          · intro q hq
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with h1 | h1
            · rw [h1]; exact Set.mem_insert_of_mem u (Set.mem_insert v ({w} : Set V3))
            · rw [h1]; exact Set.mem_insert_of_mem u
                (Set.mem_insert_of_mem v (Set.mem_singleton w))
          · refine ⟨?_, ?_⟩
            · apply la5_line_intro
              apply smul_right_injective V3 hbγ
              show (β + γ) • (((β / (β + γ)) • v + (γ / (β + γ)) • w) - x)
                  = (β + γ) • ((1 / (β + γ)) • (z - x))
              rw [smul_sub, smul_add, smul_smul, hscal1, smul_smul, hscal2, add_smul,
                smul_smul, hscal3, one_smul, hzdec, smul_sub, smul_sub]
              abel
            · refine la5_seg_member hbpos hcpos ?_
              rw [hsum1, one_smul]
          · exact hvsameline (ne_of_lt hβnn) hγne

/-- HOL `INTERSECTION_LEMMA` (local_lemmas.hl:2261). -/
theorem INTERSECTION_LEMMA {x z u v w : V3} (hxz : z ≠ x)
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : x ≠ u)
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩
      affLt ({x} : Set V3) ({u} : Set V3) = ∅))
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3)) :
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧
      t ∈ ((affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩
        conv0_p2 ({a, b} : Set V3)) := by
  obtain ⟨a, b, t, hsub, hmem, -⟩ := la5_int_core hxz hdis hxu hne hz
  exact ⟨a, b, t, hsub, hmem⟩
  -- DISCHARGED (la5-bank-w1 2026-10-27): via the private core `la5_int_core`
  -- (six-case witness tree on the barycentric coordinates β γ of z w.r.t.
  -- (x, v, w); construction map preserved in the lane delivery notes).

/-- HOL `CVX_LO_IMP_LO` (local_lemmas.hl:2531). -/
theorem CVX_LO_IMP_LO (h : convexLocalFan_p2 V E FF) : localFan_p2 V E FF := h.1

/-- HOL `S_SUBSET_IMP_AFF_S_TOO` (local_lemmas.hl:2536). -/
theorem S_SUBSET_IMP_AFF_S_TOO {S SS : Set V3} (h : S ⊆ (affineSpan ℝ SS : Set V3)) :
    (affineSpan ℝ S : Set V3) ⊆ (affineSpan ℝ SS : Set V3) := by
  intro z hmem
  have hz := affineSpan_mono ℝ h hmem
  rwa [AffineSubspace.affineSpan_coe] at hz


/-- HOL `AFF2_DET_BY_TWO_POINTS` (local_lemmas.hl:2542). -/
theorem AFF2_DET_BY_TWO_POINTS {a b x y : V3} (hsub : ({x, y} : Set V3) ⊆
    ((affineSpan ℝ ({a, b} : Set V3) : Set V3))) (hxy : x ≠ y) :
    (affineSpan ℝ ({a, b} : Set V3) : Set V3) = (affineSpan ℝ ({x, y} : Set V3) : Set V3) := by
  have hx : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) := hsub (Set.mem_insert x _)
  have hy : y ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) :=
    hsub (Set.mem_insert_of_mem x (Set.mem_singleton y))
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
  have hrs : r ≠ s := by
    intro hcon
    rw [hcon] at hr
    exact hxy (hr.symm.trans hs)
  have hrs' : (r:ℝ) - s ≠ 0 := sub_ne_zero.mpr hrs
  have hrs2 : (s:ℝ) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
  have hxn : x = (1 - r) • a + r • b := by rw [← hr, AffineMap.lineMap_apply_module]
  have hyn : y = (1 - s) • a + s • b := by rw [← hs, AffineMap.lineMap_apply_module]
  refine Set.eq_of_subset_of_subset ?_ ?_
  · have hax : a ∈ (affineSpan ℝ ({x, y} : Set V3) : Set V3) := by
      rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨r / (r - s), ?_⟩
      have hct : r + r / (r - s) * (s - r) = 0 := by
        rw [show (s:ℝ) - r = -(r - s) from by ring, mul_neg, div_mul_eq_mul_div,
          show (r:ℝ) + -(r * (r - s) / (r - s)) = r - r * (r - s) / (r - s) from by ring,
          show (r:ℝ) * (r - s) / (r - s) = r from by field_simp]
        ring
      rw [la5_lineMap_reparam (Ne.symm hrs) hxn hyn (r / (r - s)) 0 hct,
        AffineMap.lineMap_apply_module]
      simp
    have hbx : b ∈ (affineSpan ℝ ({x, y} : Set V3) : Set V3) := by
      rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - r) / (s - r), ?_⟩
      have hct : r + (1 - r) / (s - r) * (s - r) = 1 := by
        rw [div_mul_eq_mul_div]
        field_simp
        ring
      rw [la5_lineMap_reparam (Ne.symm hrs) hxn hyn ((1 - r) / (s - r)) 1 hct,
        AffineMap.lineMap_apply_module]
      simp
    exact affineSpan_le.mpr (by
      intro z hz
      have hz' : z = a ∨ z = b := Set.mem_insert_iff.mp hz
      rcases hz' with hz' | hz'
      · rw [hz']; exact hax
      · rw [hz']; exact hbx)
  · exact affineSpan_le.mpr (by
      intro z hz
      have hz' : z = x ∨ z = y := Set.mem_insert_iff.mp hz
      rcases hz' with hz' | hz'
      · rw [hz']; exact hx
      · rw [hz']; exact hy)


/-- Lane support (LA5 r2): extract positive affine coefficients from a
two-point `conv0_p2` membership. -/
theorem la5_conv02_extract {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β = 1 ∧ x = α • a + β • b := by
  obtain ⟨f, hfin, hvec, hpos, hsum⟩ := hx
  by_cases hab : a = b
  · subst hab
    have hEq : hfin.toFinset = ({a} : Finset V3) := by ext w; simp
    rw [hEq] at hvec hsum
    simp only [Finset.sum_singleton] at hvec hsum
    have hfa : f a = 1 := hsum
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [hvec, hfa]
    module
  · have hEq : hfin.toFinset = ({a, b} : Finset V3) := by ext w; simp [hab]
    rw [hEq] at hvec hsum
    simp only [Finset.sum_insert (by simp [hab] : ¬(a ∈ ({b} : Finset V3))),
      Finset.sum_singleton] at hvec hsum
    exact ⟨f a, f b, hpos a (by simp [hab]), hpos b (by simp [hab]), by linarith, hvec⟩

/-- Lane support (LA5 r2): an affine combination of two points lies in their
affine span. -/
theorem la5_affComb_mem_affSpan {a b x : V3} {α β : ℝ} (hsum : α + β = 1)
    (hx : x = α • a + β • b) : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3) := by
  rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨β, ?_⟩
  rw [AffineMap.lineMap_apply_module, hx, show (1:ℝ) - β = α from by linarith]

/-- Lane support (LA5 r2): from `t = α•x + β•y` (`α+β=1`, `β≠0`) the partner
point `y` sits on the ray from `x` through `t` at parameter `1/β`. -/
theorem la5_conv02_partner {x y t : V3} {α β : ℝ} (hsum : α + β = 1)
    (hβ : β ≠ 0) (htxy : t = α • x + β • y) :
    y = AffineMap.lineMap x t (1 / β) := by
  rw [AffineMap.lineMap_apply_module, htxy, smul_add, smul_smul, smul_smul,
    show (1:ℝ) / β * β = 1 from by field_simp, one_smul,
    show (1:ℝ) / β * α = α / β from by ring]
  rw [← add_assoc, ← add_smul, show (1:ℝ) - 1 / β + α / β = 0 by field_simp; linarith,
    zero_smul, zero_add]

/-- HOL `IN_CONV0_EQ_EQ` (local_lemmas.hl:2560). -/
theorem IN_CONV0_EQ_EQ {a b x : V3} (hx : x ∈ conv0_p2 ({a, b} : Set V3)) :
    x = a ↔ a = b := by
  obtain ⟨α, β, hα, hβ, hsum, hxa⟩ := la5_conv02_extract hx
  constructor
  · intro hxa2
    rw [hxa2] at hxa
    -- hxa : a = α • a + β • b
    have h3 : a - α • a = β • b := by
      nth_rewrite 1 [hxa]
      rw [add_sub_cancel_left]
    have s1 : (1:ℝ) - α = β := by linarith
    have e4 : β • a = a - α • a := by
      rw [show β = (1:ℝ) - α from s1.symm, sub_smul, one_smul]
    have h3' : β • a = β • b := e4.trans h3
    have h5 : β • (a - b) = (0:V3) := by rw [smul_sub, h3', sub_self]
    rcases smul_eq_zero.mp h5 with h | h
    · linarith
    · exact sub_eq_zero.mp h
  · intro hab
    subst hab
    rw [hxa, ← add_smul, hsum, one_smul]

/-- HOL `IN_CONV0_IMP_AFF_EQ` (local_lemmas.hl:2580). -/
theorem IN_CONV0_IMP_AFF_EQ {x y a : V3} (ha : a ∈ conv0_p2 ({x, y} : Set V3)) :
    (affineSpan ℝ ({x, y} : Set V3) : Set V3) = (affineSpan ℝ ({x, a} : Set V3) : Set V3) := by
  obtain ⟨α, β, hα, hβ, hsum, hab⟩ := la5_conv02_extract ha
  have hβ0 : β ≠ 0 := hβ.ne'
  refine le_antisymm ?_ ?_
  · refine S_SUBSET_IMP_AFF_S_TOO ?_
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | rfl
    · exact left_mem_affineSpan_pair _ _ _
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨1 / β, (la5_conv02_partner hsum hβ0 hab).symm⟩
  · refine S_SUBSET_IMP_AFF_S_TOO ?_
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | rfl
    · exact left_mem_affineSpan_pair _ _ _
    · exact la5_affComb_mem_affSpan hsum hab

/-- HOL `IN_CONV0_AFF_SUBSET` (local_lemmas.hl:2600). -/
theorem IN_CONV0_AFF_SUBSET {a b x y t : V3} (ht : t ∈ ((affineSpan ℝ ({a, b} : Set V3) :
    Set V3) ∩ conv0_p2 ({x, y} : Set V3))) (hx : x ∈ (affineSpan ℝ ({a, b} : Set V3) : Set V3)) :
    (affineSpan ℝ ({x, y} : Set V3) : Set V3) ⊆ (affineSpan ℝ ({a, b} : Set V3) : Set V3) := by
  obtain ⟨α, β, hα, hβ, hsum, htxy⟩ := la5_conv02_extract ht.2
  have hβ0 : β ≠ 0 := hβ.ne'
  refine S_SUBSET_IMP_AFF_S_TOO ?_
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | rfl
  · exact hx
  · rw [SetLike.mem_coe, la5_conv02_partner hsum hβ0 htxy]
    have ht1 : t ∈ (affineSpan ℝ ({a, b} : Set V3)) := ht.1
    have hx1 : x ∈ (affineSpan ℝ ({a, b} : Set V3)) := hx
    exact AffineMap.lineMap_mem (1 / β) hx1 ht1

/-- HOL `CONDS_FOR_INTER_AFF_CONV0` (local_lemmas.hl:2611). -/
theorem CONDS_FOR_INTER_AFF_CONV0 {x v w u t : V3} {t1 t2 t3 t1' t2' ss : ℝ}
    (ht2 : 0 < t2) (ht3 : 0 < t3) (h1 : t1 + t2 + t3 = ss)
    (h2 : t = t1 • x + t2 • v + t3 • w) (h3 : t1' + t2' = ss)
    (h4 : t = t1' • x + t2' • u) :
    ∃ tt : V3, tt ∈ (affineSpan ℝ ({x, u} : Set V3) : Set V3) ∩ conv0_p2 ({v, w} : Set V3) := by
  have hcore : t2' • (u - x) = t2 • (v - x) + t3 • (w - x) := by
    have e1 : t2' • (u - x) = t - ss • x := by
      rw [smul_sub, h4, ← h3]
      module
    rw [e1, h2, ← h1]
    module
  by_cases ht2' : t2' = 0
  · refine ⟨x, left_mem_affineSpan_pair _ _ _, ?_⟩
    rw [ht2', zero_smul] at hcore
    refine la5_seg_member ht2 ht3 ?_
    linear_combination (norm := module) hcore
  · refine ⟨AffineMap.lineMap x u (t2' / (t2 + t3)), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      exact ⟨_, rfl⟩
    · exact la5_seg_member ht2 ht3 (la5_lineMap_seg_eq hcore (by linarith))


/-- HOL `INTER_AFF_GT_LT_IMP_INTER_AFF_CONV0` (local_lemmas.hl:2644). -/
theorem INTER_AFF_GT_LT_IMP_INTER_AFF_CONV0 {x v w u t : V3}
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : u ≠ x)
    (ht : t ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)) :
    ∃ tt : V3, tt ∈ (affineSpan ℝ ({x, u} : Set V3) : Set V3) ∩ conv0_p2 ({v, w} : Set V3) := by
  obtain ⟨b, c, hb, hc, hgt⟩ := la5_affGt_extract ht.1
  obtain ⟨b', hb', hlt⟩ := la5_affLt_extract ht.2
  have hcore : b' • (u - x) = b • (v - x) + c • (w - x) := by rw [← hgt, hlt]
  refine ⟨AffineMap.lineMap x u (b' / (b + c)), ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    exact ⟨_, rfl⟩
  · exact la5_seg_member hb hc (la5_lineMap_seg_eq hcore (by linarith))


/-- HOL `SUBSET_AFF2_IMP_COLL` (local_lemmas.hl:2657). -/
theorem SUBSET_AFF2_IMP_COLL {S : Set V3} {a b : V3}
    (h : S ⊆ (affineSpan ℝ ({a, b} : Set V3) : Set V3)) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun z hz => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (h hz)
  refine ⟨t, ?_⟩
  rw [← ht]
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]

/-- HOL `CONDS_IN_HAFL_LINE` (local_lemmas.hl:2670). -/
theorem CONDS_IN_HAFL_LINE {x a b : V3} {t : ℝ} (ht : 0 ≤ t)
    (heq : a - x = t • (b - x)) : a ∈ affGe ({x} : Set V3) ({b} : Set V3) := by
  have hfin : (({x} ∪ {b} : Set V3) : Set V3).Finite := by simp
  have hsplit : x + t • (b - x) = (1 - t) • x + t • b := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  by_cases hxb : x = b
  · subst hxb
    have hEq : hfin.toFinset = ({x} : Finset V3) := by
      ext w
      simp [Set.Finite.mem_toFinset]
    have ha : a = x := by
      have h2 : a - x = (0:V3) := by rw [heq]; simp
      exact sub_eq_zero.mp h2
    refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_singleton]
      simp
      exact ha
    · intro w hw
      have hw2 : w = x := by simpa using hw
      rw [hw2]
      simp
    · rw [hEq, Finset.sum_singleton]
      simp
  · have hEq : hfin.toFinset = ({x, b} : Finset V3) := by
      ext w
      simp [Set.Finite.mem_toFinset, hxb]
      tauto
    have hx' : x ∉ ({b} : Finset V3) := by simp [hxb]
    have hav : a = (1 - t) • x + t • b := by
      rw [sub_eq_iff_eq_add] at heq
      rw [heq, add_comm (t • (b - x)) x]
      rw [← hsplit]
    refine ⟨fun w => if w = b then t else if w = x then 1 - t else 0, hfin, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_insert hx', Finset.sum_singleton]
      simp [hxb]
      rw [hav]
    · intro w hw
      have hw2 : w = b := by simpa using hw
      rw [hw2]
      simp
      exact ht
    · rw [hEq, Finset.sum_insert hx', Finset.sum_singleton]
      simp [hxb]

/-- Lane support (LA5 r2): ray extraction from `affGe {x} {v}` membership
(valid also in the degenerate `x = v` case). -/
private theorem la5_affGe2_extract {x v y : V3}
    (hy : y ∈ affGe ({x} : Set V3) ({v} : Set V3)) :
    ∃ t : ℝ, 0 ≤ t ∧ y - x = t • (v - x) := by
  obtain ⟨f, hfin, hvec, hsgn, hsum⟩ := hy
  by_cases hxv : x = v
  · refine ⟨0, le_refl 0, ?_⟩
    subst hxv
    have hEq : hfin.toFinset = ({x} : Finset V3) := by ext w; simp
    rw [hEq] at hvec hsum
    simp only [Finset.sum_singleton] at hvec hsum
    rw [hvec, hsum, one_smul, sub_self, zero_smul]
  · refine ⟨f v, hsgn v (by simp), ?_⟩
    rw [sum_insert_single_v hfin hxv] at hvec
    rw [sum_insert_single_s hfin hxv] at hsum
    have hfx : f x = 1 - f v := by linarith
    rw [hvec, hfx]
    module

/-- HOL `PRESERABLE_AFF_GE_SUBSET` (local_lemmas.hl:2676). -/
theorem PRESERABLE_AFF_GE_SUBSET {x a b : V3} (ha : a ∈ affGe ({x} : Set V3) ({b} : Set V3)) :
    affGe ({x} : Set V3) ({a} : Set V3) ⊆ affGe ({x} : Set V3) ({b} : Set V3) := by
  obtain ⟨t, ht0, hta⟩ := la5_affGe2_extract ha
  intro z hz
  obtain ⟨s, hs0, hsz⟩ := la5_affGe2_extract hz
  exact CONDS_IN_HAFL_LINE (mul_nonneg hs0 ht0) (by rw [hsz, hta, smul_smul])

/-- HOL `AFF_GE_EQ` (local_lemmas.hl:2686). -/
theorem AFF_GE_EQ {x a b : V3} {t : ℝ} (ht : 0 < t) (heq : a - x = t • (b - x)) :
    affGe ({x} : Set V3) ({a} : Set V3) = affGe ({x} : Set V3) ({b} : Set V3) := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · intro z hz
    obtain ⟨s, hs0, hsz⟩ := la5_affGe2_extract hz
    exact CONDS_IN_HAFL_LINE (mul_nonneg hs0 ht.le) (by rw [hsz, heq, smul_smul])
  · intro z hz
    obtain ⟨s, hs0, hsz⟩ := la5_affGe2_extract hz
    have hbx : b - x = t⁻¹ • (a - x) := by
      rw [heq, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    exact CONDS_IN_HAFL_LINE (mul_nonneg hs0 (inv_nonneg.2 ht.le)) (by rw [hsz, hbx, smul_smul])

/-- HOL `AFF2_ITR_CONV0_IMP_SAME_ENDS` (local_lemmas.hl:2709). -/
theorem AFF2_ITR_CONV0_IMP_SAME_ENDS {x y a b t : V3}
    (ht : t ∈ ((affineSpan ℝ ({x, y} : Set V3) : Set V3) ∩
      conv0_p2 ({a, b} : Set V3))) :
    (a ∈ affineSpan ℝ ({x, y} : Set V3) ↔ b ∈ affineSpan ℝ ({x, y} : Set V3)) := by
  have key : ∀ u v : V3, t ∈ conv0_p2 ({u, v} : Set V3) →
      v ∈ (affineSpan ℝ ({x, y} : Set V3) : Set V3) →
      u ∈ (affineSpan ℝ ({x, y} : Set V3) : Set V3) := by
    intro u v hconv hv
    obtain ⟨α, β, hα, hβ, hsum, htuv⟩ := la5_conv02_extract hconv
    have h1 : t = β • v + α • u := by rw [htuv, add_comm]
    rw [SetLike.mem_coe, la5_conv02_partner (by linarith) hα.ne' h1]
    have ht1 : t ∈ (affineSpan ℝ ({x, y} : Set V3)) := ht.1
    exact AffineMap.lineMap_mem (1 / α) hv ht1
  constructor
  · intro ha
    have hsym : t ∈ conv0_p2 ({b, a} : Set V3) := by
      have hca : conv0_p2 ({b, a} : Set V3) = conv0_p2 ({a, b} : Set V3) := by
        rw [Set.pair_comm (a := b) (b := a)]
      rw [hca]
      exact ht.2
    exact key b a hsym ha
  · intro hb
    exact key a b ht.2 hb

/-- HOL `AFF_XX_CASES` (local_lemmas.hl:2725). -/
theorem AFF_XX_CASES (x : V3) :
    affLt ({x} : Set V3) ({x} : Set V3) = (∅ : Set V3) ∧
      affLe ({x} : Set V3) ({x} : Set V3) = ∅ ∧
      affGt ({x} : Set V3) ({x} : Set V3) = ({x} : Set V3) := by
  constructor
  · ext v
    simp only [affLt, Set.mem_setOf_eq, Set.mem_empty_iff_false]
    constructor
    · intro h
      obtain ⟨f, hf, hv2, hsgn, hsum⟩ := h
      have hEq : hf.toFinset = ({x} : Finset V3) := by
        ext w
        simp [Set.Finite.mem_toFinset]
      rw [hEq] at hv2 hsum
      simp at hv2 hsum
      have h1 := hsgn x (by simp)
      linarith
    · intro h
      exact absurd h (by simp)
  · refine ⟨?_, ?_⟩
    · ext v
      simp only [affLe, Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · intro h
        obtain ⟨f, hf, hv2, hsgn, hsum⟩ := h
        have hEq : hf.toFinset = ({x} : Finset V3) := by
          ext w
          simp [Set.Finite.mem_toFinset]
        rw [hEq] at hv2 hsum
        simp at hv2 hsum
        have h1 := hsgn x (by simp)
        linarith
      · intro h
        exact absurd h (by simp)
    · ext v
      simp only [affGt, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        obtain ⟨f, hf, hv2, hsgn, hsum⟩ := h
        have hEq : hf.toFinset = ({x} : Finset V3) := by
          ext w
          simp [Set.Finite.mem_toFinset]
        rw [hEq] at hv2 hsum
        simp at hv2 hsum
        rw [hv2, hsum, one_smul]
      · intro h
        have hfin : (({x} ∪ {x} : Set V3) : Set V3).Finite := by simp
        have hEq : hfin.toFinset = ({x} : Finset V3) := by
          ext w
          simp [Set.Finite.mem_toFinset]
        refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, ?_, ?_⟩
        · rw [hEq, Finset.sum_singleton]
          simp
          exact h
        · intro w hw
          have hw2 : w = x := by simpa using hw
          rw [hw2]
          simp
        · rw [hEq]
          simp

/-- HOL `NOT_X_IN_AFF_X_A` (local_lemmas.hl:2750). -/
theorem NOT_X_IN_AFF_X_A (x a : V3) : x ∉ affLt ({x} : Set V3) ({a} : Set V3) := by
  by_cases hxa : a = x
  · intro hx
    rw [hxa, (AFF_XX_CASES x).1] at hx
    exact hx
  · intro hx
    obtain ⟨f, hf, hv2, hsgn, hsum⟩ := hx
    have hfa : f a < 0 := hsgn a (by simp)
    have hxa' : x ≠ a := Ne.symm hxa
    have hEq : hf.toFinset = ({x, a} : Finset V3) := by
      ext w
      simp [Set.Finite.mem_toFinset, hxa]
      tauto
    rw [hEq] at hv2 hsum
    have hv3 : x = f x • x + f a • a := by
      have h2 : x ∉ ({a} : Finset V3) := by simpa using hxa'
      rw [Finset.sum_insert h2, Finset.sum_singleton] at hv2
      simpa using hv2
    have hs3 : f x + f a = 1 := by
      have h2 : x ∉ ({a} : Finset V3) := by simpa using hxa'
      rw [Finset.sum_insert h2, Finset.sum_singleton] at hsum
      simpa using hsum
    have h5 : f a • x - f a • a = 0 := by
      have hfx : f x = 1 - f a := by linarith
      rw [hfx] at hv3
      rw [sub_smul, one_smul] at hv3
      have h8 : x - (x - f a • x + f a • a) = 0 := by
        rw [← hv3, sub_self]
      abel_nf at h8 ⊢
      exact h8
    rw [sub_eq_zero] at h5
    have h6 : f a • (x - a) = 0 := by
      rw [smul_sub, h5, sub_self]
    rw [smul_eq_zero] at h6
    rcases h6 with h6 | h6
    · exact absurd (by linarith) (by norm_num : ¬((0:ℝ) < 0))
    · exact hxa (sub_eq_zero.mp h6).symm

/-- HOL `INTER_EQ_EM_EXPAND` (local_lemmas.hl:2766). -/
theorem INTER_EQ_EM_EXPAND {α : Type*} (A B : Set α) :
    A ∩ B = ∅ ↔ ¬ ∃ x, x ∈ A ∧ x ∈ B := by
  constructor
  · intro h hex
    obtain ⟨x, hx1, hx2⟩ := hex
    have hmem : x ∈ A ∩ B := ⟨hx1, hx2⟩
    rw [h] at hmem
    exact hmem
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    exact h ⟨x, hx.1, hx.2⟩


/-- HOL `NOT_INTER_EQ_EM_IMP_AFF_SUBSET` (local_lemmas.hl:2772). -/
theorem NOT_INTER_EQ_EM_IMP_AFF_SUBSET {x u v w x' : V3}
    (hx' : x' ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)) :
    (affineSpan ℝ ({x, u} : Set V3) : Set V3) ⊆ affineSpan ℝ ({x, v, w} : Set V3) := by
  obtain ⟨b, c, hb, hc, hgt⟩ := la5_affGt_extract hx'.1
  obtain ⟨b', hb', hlt⟩ := la5_affLt_extract hx'.2
  have hcore : b' • (u - x) = b • (v - x) + c • (w - x) := by rw [← hgt, hlt]
  have hb'0 : (b':ℝ) ≠ 0 := ne_of_lt hb'
  have hA : (b:ℝ) + c ≠ 0 := by linarith
  have key : ({x, u} : Set V3) ⊆ (affineSpan ℝ ({x, v, w} : Set V3) : Set V3) := by
    intro z hz
    have hz' : z = x ∨ z = u := Set.mem_insert_iff.mp hz
    rcases hz' with hz' | hz'
    · rw [hz']
      exact mem_affineSpan ℝ (Set.mem_insert x {v, w})
    · rw [hz']
      have hz1 : AffineMap.lineMap v w (c / (b + c)) - x =
          (1 / (b + c)) • (b • (v - x) + c • (w - x)) := by
        have e1 : (b + c) • (AffineMap.lineMap v w (c / (b + c)) - x) =
            b • (v - x) + c • (w - x) := by
          rw [AffineMap.lineMap_apply_module', smul_sub, smul_add, smul_smul,
            show ((b:ℝ) + c) * (c / ((b:ℝ) + c)) = c from by field_simp,
            smul_sub, smul_sub]
          module
        have e2 : AffineMap.lineMap v w (c / (b + c)) - x =
            (1 / (b + c)) • ((b + c) • (AffineMap.lineMap v w (c / (b + c)) - x)) := by
          rw [smul_smul, show ((1:ℝ) / (b + c) * (b + c)) = 1 from by field_simp, one_smul]
        rw [e2, e1]
      have hux : AffineMap.lineMap x (AffineMap.lineMap v w (c / (b + c))) ((b + c) / b') - x =
          (1 / b') • (b • (v - x) + c • (w - x)) := by
        rw [AffineMap.lineMap_apply_module', hz1, smul_smul,
          show ((b:ℝ) + c) / b' * (1 / (b + c)) = 1 / b' from by field_simp,
          add_sub_cancel_right]
      have hu0 : u - x = (1 / b') • (b • (v - x) + c • (w - x)) := by
        have h1 : b' • (u - x) = b' • ((1 / b') • (b • (v - x) + c • (w - x))) := by
          rw [smul_smul, show ((b':ℝ) * (1 / b')) = 1 from by field_simp, one_smul]
          exact hcore
        exact smul_right_injective V3 hb'0 h1
      have hzspan : AffineMap.lineMap v w (c / (b + c)) ∈
          (affineSpan ℝ ({x, v, w} : Set V3) : Set V3) := by
        have hp : AffineMap.lineMap v w (c / (b + c)) ∈
            (affineSpan ℝ ({v, w} : Set V3) : Set V3) :=
          AffineMap.lineMap_mem_affineSpan_pair _ _ _
        exact affineSpan_mono ℝ (Set.subset_insert x {v, w}) (SetLike.mem_coe.mp hp)
      have hueq : u = AffineMap.lineMap x (AffineMap.lineMap v w (c / (b + c)))
          ((b + c) / b') := by
        rw [← sub_add_cancel (a := u) (b := x), hu0, ← hux, sub_add_cancel]
      rw [hueq]
      exact la5_lineMap_mem_span ((b + c) / b')
        (mem_affineSpan ℝ (Set.mem_insert x {v, w})) hzspan
  exact affineSpan_le.mpr key


/-- Lane support (LA5 SUCCESEOR wave): barycentric extraction from the affine
span of `{x, v, w}` via the origin-in-set span characterization. -/
private theorem la5_affSpan3_mem_of_span {x v w z : V3}
    (hspan : z - x ∈ Submodule.span ℝ ({v - x, w - x} : Set V3)) :
    z ∈ affineSpan ℝ ({x, v, w} : Set V3) := by
  rw [mem_affineSpan_iff_exists]
  refine ⟨x, Set.mem_insert x ({v, w} : Set V3), z - x, ?_, ?_⟩
  · have hvs : vectorSpan ℝ ({x, v, w} : Set V3) = Submodule.span ℝ
        ((fun y : V3 => x -ᵥ y) '' ({x, v, w} : Set V3)) :=
      vectorSpan_eq_span_vsub_set_left ℝ (Set.mem_insert x ({v, w} : Set V3))
    have hle : Submodule.span ℝ ({v - x, w - x} : Set V3) ≤ Submodule.span ℝ
        ((fun y : V3 => x -ᵥ y) '' ({x, v, w} : Set V3)) := by
      rw [Submodule.span_le]
      intro u2 hu2
      rcases Set.mem_insert_iff.mp hu2 with hu2r | hu2r
      · rw [hu2r, ← neg_sub x v]
        exact Submodule.neg_mem _ (Submodule.subset_span
          ⟨v, Set.mem_insert_of_mem x (Set.mem_insert v ({w} : Set V3)), rfl⟩)
      · rw [hu2r, ← neg_sub x w]
        exact Submodule.neg_mem _ (Submodule.subset_span
          ⟨w, Set.mem_insert_of_mem x (Set.mem_insert_of_mem v (Set.mem_singleton w)), rfl⟩)
    rw [hvs]
    exact hle hspan
  · rw [vadd_eq_add, sub_add_cancel]

/-- HOL `IN_AFF_HULL_3` (local_lemmas.hl:2796). -/
theorem IN_AFF_HULL_3 {x u v w x' : V3}
    (hx' : x' ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩ affLt ({x} : Set V3) ({u} : Set V3)) :
    u ∈ affineSpan ℝ ({x, v, w} : Set V3) := by
  obtain ⟨b, c, hb, hc, hvw⟩ := la5_affGt_extract hx'.1
  obtain ⟨t, ht, hux⟩ := la5_affLt_extract hx'.2
  have htnz : t ≠ 0 := ne_of_lt ht
  have hu_eq : t • (u - x) = t • ((b / t) • (v - x) + (c / t) • (w - x)) := by
    rw [smul_add, smul_smul, smul_smul, mul_comm t (b / t), div_mul_cancel₀ b htnz,
      mul_comm t (c / t), div_mul_cancel₀ c htnz, ← hvw, ← hux]
  have hu' : u - x ∈ Submodule.span ℝ ({v - x, w - x} : Set V3) := by
    have huEq' : u - x = (b / t) • (v - x) + (c / t) • (w - x) :=
      smul_right_injective _ htnz hu_eq
    rw [huEq']
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert (v - x) ({w - x} : Set V3))))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem (v - x) (Set.mem_singleton (w - x)))))
  exact la5_affSpan3_mem_of_span hu'

/-- HOL `LOCAL_FAN_ORBIT_MAP_VITER` (local_lemmas.hl:2806): all iterates of
the rho-node stay in `V`. -/
theorem LOCAL_FAN_ORBIT_MAP_VITER (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V)
    (n : ℕ) : (rhoNode1_p2 FF)^[n] v ∈ V :=
  LOCAL_FAN_ITER_RHO_NODE_IN_V h hv n

/-- Lane support (LA5 mechanical wave 2026-10-12): GT witness constructor for
the 1+2 form `affGt {x} {v, w}` (`x` off the GT set; `v = w` handled by a
merged coefficient). Mirror of `la5_affGt212_intro`. -/
private theorem la5_affGt_intro12 {x v w y : V3} {b c : ℝ} (hxv : x ≠ v) (hxw : x ≠ w)
    (hb : 0 < b) (hc : 0 < c) (hy : y - x = b • (v - x) + c • (w - x)) :
    y ∈ affGt ({x} : Set V3) ({v, w} : Set V3) := by
  have hy2 : y = (1 - b - c) • x + (b • v + c • w) := by
    have hy3 : y = x + (y - x) := by module
    rw [hy3, hy]
    module
  have hfin : ({x} ∪ {v, w} : Set V3).Finite := by simp
  by_cases hvw : v = w
  · have hEq : hfin.toFinset = ({x, v} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
      subst hvw
      tauto
    refine ⟨fun z => if z = v then b + c else 1 - b - c, hfin, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_insert (by simp [hxv] : ¬(x ∈ ({v} : Finset V3))),
        Finset.sum_singleton]
      simp only [if_neg hxv, if_pos (rfl : v = v), reduceIte]
      rw [hy2, hvw]
      module
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · simp only [hz, reduceIte]
        exact add_pos hb hc
      · simp only [hz, hvw, reduceIte]
        exact add_pos hb hc
    · rw [hEq, Finset.sum_insert (by simp [hxv] : ¬(x ∈ ({v} : Finset V3))),
        Finset.sum_singleton]
      simp only [if_neg hxv, if_pos (rfl : v = v), reduceIte]
      linarith
  · have hEq : hfin.toFinset = ({x, v, w} : Finset V3) := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun z => if z = v then b else if z = w then c else 1 - b - c, hfin, ?_, ?_, ?_⟩
    · rw [hEq, Finset.sum_insert (by simp [hxv, hxw] : ¬(x ∈ ({v, w} : Finset V3))),
        Finset.sum_insert (by simp [hvw] : ¬(v ∈ ({w} : Finset V3))), Finset.sum_singleton]
      simp only [if_neg hxv, if_neg hxw, if_pos (rfl : v = v),
        if_neg (Ne.symm hvw), if_pos (rfl : w = w), reduceIte]
      exact hy2
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with hz | hz
      · simp only [hz, reduceIte]
        exact hb
      · simp only [hz, Ne.symm hvw, reduceIte]
        exact hc
    · rw [hEq, Finset.sum_insert (by simp [hxv, hxw] : ¬(x ∈ ({v, w} : Finset V3))),
        Finset.sum_insert (by simp [hvw] : ¬(v ∈ ({w} : Finset V3))), Finset.sum_singleton]
      simp only [if_neg hxv, if_neg hxw, if_pos (rfl : v = v),
        if_neg (Ne.symm hvw), if_pos (rfl : w = w), reduceIte]
      linarith

/-- Lane support (LA5 mechanical wave 2026-10-12): LT witness constructor for
the 1+1 form `affLt {x} {u}` (`x ≠ u` necessary). Mirror of
`la5_affLt2_intro`. -/
private theorem la5_affLt_intro11 {x u y : V3} {b : ℝ} (hxu : x ≠ u) (hb : b < 0)
    (hy : y - x = b • (u - x)) : y ∈ affLt ({x} : Set V3) ({u} : Set V3) := by
  have hy2 : y = (1 - b) • x + b • u := by
    have hy3 : y = x + (y - x) := by module
    rw [hy3, hy]
    module
  have hfin : ({x} ∪ {u} : Set V3).Finite := by simp
  have hEq : hfin.toFinset = ({x, u} : Finset V3) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun z => if z = u then b else 1 - b, hfin, ?_, ?_, ?_⟩
  · rw [hEq, Finset.sum_insert (by simp [hxu] : ¬(x ∈ ({u} : Finset V3))),
      Finset.sum_singleton]
    simp only [if_neg hxu, if_pos (rfl : u = u), reduceIte]
    exact hy2
  · intro z hz
    simp only [Set.mem_singleton_iff] at hz
    simp only [hz, reduceIte]
    exact hb
  · rw [hEq, Finset.sum_insert (by simp [hxu] : ¬(x ∈ ({u} : Finset V3))),
      Finset.sum_singleton]
    simp only [if_neg hxu, if_pos (rfl : u = u), reduceIte]
    linarith

/-- HOL `AFF_GT_AFF_LT_INTERPRET` (local_lemmas.hl:2821) — filled (LA5
mechanical wave 2026-10-12): the coefficients read off
`la5_affGt_extract`/`la5_affLt_extract` are exactly the witness; conversely
`x + aa•(u−x)` is placed by the intro pair `la5_affGt_intro12`/
`la5_affLt_intro11` (the disjointness keeps the base off the signed sets). -/
theorem AFF_GT_AFF_LT_INTERPRET {x u v w : V3} (hdis1 : Disjoint ({x} : Set V3) ({v, w} : Set V3))
    (hdis2 : Disjoint ({x} : Set V3) ({u} : Set V3)) :
    (∃ aa bb c : ℝ, aa < 0 ∧ 0 < bb ∧ 0 < c ∧
      aa • (u - x) = bb • (v - x) + c • (w - x)) ↔
      ∃ tt : V3, tt ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩
        affLt ({x} : Set V3) ({u} : Set V3) := by
  have hx1 : x ∉ ({v, w} : Set V3) := fun hmem =>
    Set.disjoint_left.mp hdis1 (Set.mem_singleton x) hmem
  have hx2 : x ∉ ({u} : Set V3) := fun hmem =>
    Set.disjoint_left.mp hdis2 (Set.mem_singleton x) hmem
  have hxv : x ≠ v := fun h => hx1 (by simp [h])
  have hxw : x ≠ w := fun h => hx1 (by simp [h])
  have hxu : x ≠ u := fun h => hx2 (by simp [h])
  constructor
  · rintro ⟨aa, bb, c, haa, hbb, hc, heq⟩
    refine ⟨x + aa • (u - x), la5_affGt_intro12 hxv hxw hbb hc ?_,
      la5_affLt_intro11 hxu haa ?_⟩
    · show x + aa • (u - x) - x = bb • (v - x) + c • (w - x)
      rw [add_sub_cancel_left, heq]
    · show x + aa • (u - x) - x = aa • (u - x)
      rw [add_sub_cancel_left]
  · rintro ⟨tt, hgt, hlt⟩
    obtain ⟨b, c, hb, hc, hvw⟩ := la5_affGt_extract hgt
    obtain ⟨t, ht, hux⟩ := la5_affLt_extract hlt
    exact ⟨t, b, c, ht, hb, hc, by rw [← hvw, ← hux]⟩

/-- HOL `AFF_GT_AFF_LT_INTERPRET2` (local_lemmas.hl:2872): the
DISJOINT-union re-render of `AFF_GT_AFF_LT_INTERPRET`. -/
theorem AFF_GT_AFF_LT_INTERPRET2 {x u v w : V3}
    (hdis : Disjoint ({x} : Set V3) ({u, v, w} : Set V3)) :
    (∃ aa bb c : ℝ, aa < 0 ∧ 0 < bb ∧ 0 < c ∧
      aa • (u - x) = bb • (v - x) + c • (w - x)) ↔
      ∃ tt : V3, tt ∈ affGt ({x} : Set V3) ({v, w} : Set V3) ∩
        affLt ({x} : Set V3) ({u} : Set V3) := by
  have h1 : Disjoint ({x} : Set V3) ({v, w} : Set V3) := by
    rw [Set.disjoint_left]
    intro t ht hmem
    exact (Set.disjoint_left.mp hdis) ht (Set.mem_insert_of_mem u hmem)
  have h2 : Disjoint ({x} : Set V3) ({u} : Set V3) := by
    rw [Set.disjoint_left]
    intro t ht hmem
    have htu : t = u := by simpa using hmem
    exact Set.disjoint_left.mp hdis ht (by rw [htu]; exact Set.mem_insert u ({v, w} : Set V3))
  exact AFF_GT_AFF_LT_INTERPRET h1 h2

/-- HOL `EXISTS_IN` (local_lemmas.hl:2874). -/
theorem EXISTS_IN {α : Type*} (a : Set α) : a ≠ ∅ ↔ ∃ x, x ∈ a :=
  Set.nonempty_iff_ne_empty.symm

/-- HOL `AFF_GT_LT_INTER_SYM` (local_lemmas.hl:2877) — filled (LA5 mechanical
wave 2026-10-12): from a point `tt = x + b•(v−x) + c•(w−x) = x + t•(u−x)`
(`b, c > 0`, `t < 0`) the reflected witness `x − (w − x)` lands in
`affGt {x} {u, v} ∩ affLt {x} {w}` with coefficients `−t/c, b/c > 0`. -/
theorem AFF_GT_LT_INTER_SYM {x u v w : V3}
    (hdis : Disjoint ({x} : Set V3) ({u, v, w} : Set V3))
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩
      affLt ({x} : Set V3) ({u} : Set V3) = ∅)) :
    ¬ (affGt ({x} : Set V3) ({u, v} : Set V3) ∩
      affLt ({x} : Set V3) ({w} : Set V3) = ∅) := by
  have hx1 : x ∉ ({u, v, w} : Set V3) := fun hmem =>
    Set.disjoint_left.mp hdis (Set.mem_singleton x) hmem
  have hxu : x ≠ u := fun h => hx1 (by simp [h])
  have hxv : x ≠ v := fun h => hx1 (by simp [h])
  have hxw : x ≠ w := fun h => hx1 (by simp [h])
  intro hcon
  obtain ⟨tt, hgt, hlt⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨b, c, hb, hc, hvw⟩ := la5_affGt_extract hgt
  obtain ⟨t, ht, hux⟩ := la5_affLt_extract hlt
  have hkey : t • (u - x) = b • (v - x) + c • (w - x) := by rw [← hvw, ← hux]
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hwx : -(w - x) = ((-t) / c) • (u - x) + (b / c) • (v - x) := by
    apply smul_right_injective V3 hc0
    show c • (-(w - x))
        = c • (((-t) / c) • (u - x) + (b / c) • (v - x))
    have h1 : c • ((b / c) • (v - x)) = b • (v - x) := by
      rw [smul_smul, mul_comm c (b / c), div_mul_cancel₀ b hc0]
    have h2 : c • (((-t) / c) • (u - x)) = -t • (u - x) := by
      rw [smul_smul, mul_comm c ((-t) / c), div_mul_cancel₀ (-t) hc0]
    rw [smul_add, h2, h1, smul_neg]
    linear_combination (norm := module) hkey
  have hsimp : x - (w - x) - x = -(w - x) := by abel
  have hb' : 0 < (-t) / c := div_pos (by linarith) hc
  have hc' : 0 < b / c := div_pos hb hc
  refine absurd hcon (Set.nonempty_iff_ne_empty.mp ⟨x - (w - x), ?_, ?_⟩)
  · refine la5_affGt_intro12 (b := -t / c) (c := b / c) hxu hxv hb' hc' ?_
    rw [hsimp, hwx]
  · refine la5_affLt_intro11 (b := -1) hxw (neg_lt_zero.mpr zero_lt_one) ?_
    rw [hsimp, neg_one_smul ℝ (w - x)]

/-- HOL `EXISTS_INTERSECTION_PROPERPLY` (local_lemmas.hl:2897). -/
theorem EXISTS_INTERSECTION_PROPERPLY {x z u v w : V3} (hxz : z ≠ x)
    (hdis : Disjoint ({x} : Set V3) ({v, w} : Set V3)) (hxu : x ≠ u)
    (hne : ¬ (affGt ({x} : Set V3) ({v, w} : Set V3) ∩
      affLt ({x} : Set V3) ({u} : Set V3) = ∅))
    (hz : z ∈ affineSpan ℝ ({x, v, w} : Set V3))
    (hcol : ¬ Collinear ℝ ({x, v, w} : Set V3)) :
    ∃ a b t : V3, ({a, b} : Set V3) ⊆ ({u, v, w} : Set V3) ∧
      t ∈ ((affineSpan ℝ ({x, z} : Set V3) : Set V3) ∩ conv0_p2 ({a, b} : Set V3)) ∧
      ¬(a ∈ (affineSpan ℝ ({x, z} : Set V3) : Set V3)) := by
  obtain ⟨a, b, t, hsub, hmem, hoff⟩ := la5_int_core hxz hdis hxu hne hz
  exact ⟨a, b, t, hsub, hmem, hoff hcol⟩
  -- DISCHARGED (la5-bank-w1 2026-10-27): same private core `la5_int_core`;
  -- the third output is exactly the `a ∉ aff{x,z}` conclusion under hcol.

/-- HOL `LOFA_V_SUBSET_AFF_HULL` (local_lemmas.hl:2990). -/
theorem LOFA_V_SUBSET_AFF_HULL {v w u : V3} (hFF : (v, w) ∈ FF)
    (h : convexLocalFan_p2 V E FF) (hu : u ∈ V)
    (hne : ¬ (affGt ({0} : Set V3) ({v, w} : Set V3) ∩
      affLt ({0} : Set V3) ({u} : Set V3) = ∅)) :
    V ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) ∧
      ¬ Collinear ℝ ({0, v, w} : Set V3) := by
  have hkeep := h
  obtain ⟨hlo, -⟩ := h
  have hnc := LOCAL_FAN_IN_FF_NOT_COLLINEAR hlo hFF
  refine ⟨?_, hnc⟩
  -- basic fan facts
  have hbij : Set.BijOn Prod.fst FF V := WRGCVDR_BIJ hlo
  have hv : v ∈ V := hbij.1 hFF
  have hrw : rhoNode1_p2 FF v = w := by
    have huniq : ∀ y : V3, (v, y) ∈ FF → y = w := fun y hy =>
      (congrArg Prod.snd ((WRGCVDR_BIJ hlo).2.1 hFF hy rfl)).symm
    exact epsilonFixed hFF huniq
  have hw : w ∈ V := by
    rw [← hrw]
    exact LOCAL_FAN_ORBIT_MAP_VITER hlo hv 1
  have horb : orbitF_p2 (rhoNode1_p2 FF) v = V := LOCAL_FAN_ORBIT_MAP_V hlo hv
  have hlokeep := hlo
  obtain ⟨H, hdart, -, -, -, hfan, -, -⟩ := hlo
  have h0V : (0:V3) ∉ V := hfan.2.2.2.1
  -- the target plane
  have hset3 : ({0, v, w} : Set V3) = ({v, w, 0} : Set V3) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hP : plane_p2 (affineSpan ℝ ({v, w, 0} : Set V3)) := by
    refine ⟨0, v, w, hnc, ?_⟩
    rw [hset3]
  have h0mem : (0:V3) ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have hvmem : v ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have hwmem : w ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) :=
    subset_affineSpan ℝ _ (by simp)
  have huP : u ∈ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    obtain ⟨x', hx'⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hu3 := IN_AFF_HULL_3 (x := (0:V3)) hx'
    rw [← hset3]
    exact hu3
  have hsub3 : ({u, v, w} : Set V3) ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h1 | h1
    · rw [h1]; exact huP
    · rcases h1 with h2 | h2
      · rw [h2]; exact hvmem
      · rw [h2]; exact hwmem
  have hsubV : ({u, v, w} : Set V3) ⊆ V := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with h1 | h1
    · rw [h1]; exact hu
    · rcases h1 with h2 | h2
      · rw [h2]; exact hv
      · rw [h2]; exact hw
  -- the orbit induction
  intro y hy
  rw [← horb] at hy
  obtain ⟨n, hn⟩ := hy
  subst hn
  induction n with
  | zero => exact hvmem
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hxV : (rhoNode1_p2 FF)^[n] v ∈ V := LOCAL_FAN_ORBIT_MAP_VITER hlokeep hv n
      have hx0 : (rhoNode1_p2 FF)^[n] v ≠ 0 := fun hcon => h0V (hcon ▸ hxV)
      have hdis0 : Disjoint ({0} : Set V3) ({v, w} : Set V3) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        simp only [Set.mem_singleton_iff] at ht1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2
        rcases ht2 with h2 | h2
        · rw [h2] at ht1
          exact h0V (ht1 ▸ hv)
        · rw [h2] at ht1
          exact h0V (ht1 ▸ hw)
      have hxu0 : (0:V3) ≠ u := by
        intro hcon
        rw [hcon] at h0V
        exact h0V hu
      have hzh : (rhoNode1_p2 FF)^[n] v ∈
          (affineSpan ℝ ({0, v, w} : Set V3) : Set V3) := by
        rw [hset3]
        exact ih
      obtain ⟨a, b, t, hsubab, htmem, haint⟩ :=
        EXISTS_INTERSECTION_PROPERPLY (x := (0:V3)) (z := (rhoNode1_p2 FF)^[n] v)
          hx0 hdis0 hxu0 hne hzh hnc
      have haV : a ∈ V :=
        hsubV (hsubab (Set.mem_insert a _))
      have hbV : b ∈ V :=
        hsubV (hsubab (Set.mem_insert_of_mem a (Set.mem_singleton b)))
      have hnotline : ¬(b ∈ (affineSpan ℝ ({0, (rhoNode1_p2 FF)^[n] v} : Set V3) : Set V3)) := by
        intro hbm
        refine haint ?_
        exact (AFF2_ITR_CONV0_IMP_SAME_ENDS
          (x := (0:V3)) (y := (rhoNode1_p2 FF)^[n] v) htmem).2 hbm
      have hdisOZ : (({a, b} : Set V3) ∩
          (affineSpan ℝ ({0, (rhoNode1_p2 FF)^[n] v} : Set V3) : Set V3)) = ∅ := by
        ext t
        simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false]
        refine ⟨fun hpair => ?_, fun hcon => hcon.elim⟩
        obtain ⟨hza | hzb, hline⟩ := hpair
        · rw [hza] at hline
          exact haint hline
        · rw [hzb] at hline
          exact hnotline hline
      have ht1 : t ∈ (affineSpan ℝ ({(rhoNode1_p2 FF)^[n] v, 0} : Set V3) : Set V3) := by
        rw [Set.pair_comm]
        exact htmem.1
      have ht2 : t ∈ conv0_p2 ({b, a} : Set V3) := by
        have h2 : conv0_p2 ({b, a} : Set V3) = conv0_p2 ({a, b} : Set V3) := by
          rw [Set.pair_comm b a]
        rw [h2]
        exact htmem.2
      have hneOZ : ¬ (((affineSpan ℝ ({(rhoNode1_p2 FF)^[n] v, 0} : Set V3) : Set V3) ∩
          conv0_p2 ({b, a} : Set V3)) = ∅) :=
        Set.nonempty_iff_ne_empty.mp ⟨t, ht1, ht2⟩
      have hsubax : ({a, (rhoNode1_p2 FF)^[n] v, b} : Set V3) ⊆ V := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with h1 | h1
        · rw [h1]; exact haV
        · rcases h1 with h2 | h2
          · rw [h2]; exact hxV
          · rw [h2]; exact hbV
      have hsub2 : ({0, a, (rhoNode1_p2 FF)^[n] v, b} : Set V3)
          ⊆ (affineSpan ℝ ({v, w, 0} : Set V3) : Set V3) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with h1 | h1
        · rw [h1]; exact h0mem
        · rcases h1 with h2 | h2
          · rw [h2]; exact hsub3 (hsubab (Set.mem_insert a ({b} : Set V3)))
          · rcases h2 with h3 | h3
            · rw [h3]; exact ih
            · rw [h3]
              exact hsub3 (hsubab (Set.mem_insert_of_mem a (Set.mem_singleton b)))
      exact (OZQVSFF (u := a) (v := (rhoNode1_p2 FF)^[n] v) (w := b)
        (P := affineSpan ℝ ({v, w, 0} : Set V3)) hkeep hsubax hP hsub2 hdisOZ
        hneOZ).2.1
  -- DISCHARGED (la5-bank-w1 2026-10-27): HOL 2990 orbit induction — the
  -- rho-orbit covers V (LOCAL_FAN_ORBIT_MAP_V); each step instantiates
  -- EXISTS_INTERSECTION_PROPERPLY with x := 0, z := ρ^[n] v (nonzero since
  -- 0 ∉ V) and folds OZQVSFF with P := aff {v, w, 0}; the second conjunct is
  -- LOCAL_FAN_IN_FF_NOT_COLLINEAR.


end Kepler.Text
