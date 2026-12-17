/-
Kepler.Text.Packing.CountSpheres.FaceWedge — Spherical triangulation, radial
angle sum, tangent vertex-wedge equality, wedge split, and non-coplanarity for
each polar polytope face `face v`.
-/
module

public import Kepler.Text.Packing.CountSpheres.FacePolygon

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet Set Classical
open scoped BigOperators

namespace CapConfig

/-- Complete cyclic polygon + triangulation + vertex-wedge structure for face `v`. -/
structure FacePoly (C : CapConfig) (v : V3) where
  k : ℕ
  hk : 3 ≤ k
  hk_eq : k = (C.faceVerts v).ncard
  p : ℕ → V3
  hper : ∀ i, p (i + k) = p i
  hmem : ∀ i, p i ∈ C.faceVerts v
  hinj : ∀ i < k, ∀ j < k, p i = p j → i = j
  hsurj : ∀ q ∈ C.faceVerts v, ∃ i < k, p i = q
  hdet : ∀ i, 0 < dotV (crossV (C.u v) (p i)) (p (i + 1))
  hsupp : ∀ i, ∃ w ∈ C.V, w ≠ v ∧ dotV (C.a w) (p i) = 1 ∧ dotV (C.a w) (p (i + 1)) = 1
  htri_sub : ∀ i, affGt ({0} : Set V3) {C.u v, p i, p (i + 1)} ⊆ C.openCone v
  htri_disj : ∀ i < k, ∀ j < k, i ≠ j →
    Disjoint (affGt ({0} : Set V3) {C.u v, p i, p (i + 1)})
      (affGt ({0} : Set V3) {C.u v, p j, p (j + 1)})
  hcover : ∀ x ∈ C.openCone v,
    (∀ i < k, dotV (crossV (C.u v) (p i)) x ≠ 0) →
    ∃ i < k, x ∈ affGt ({0} : Set V3) {C.u v, p i, p (i + 1)}
  hangle_sum : ∑ i ∈ Finset.range k, dihV 0 (C.u v) (p i) (p (i + 1)) = 2 * Real.pi
  hwedge_eq : ∀ i,
    {y : V3 | ∀ w ∈ C.active (p i), w ≠ v → dotV (C.a w) y < dotV (C.a v) y} =
      affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)}
  hwedge_split : ∀ i,
    Disjoint (affGt ({0, p i} : Set V3) {p (i + k - 1), C.u v})
      (affGt ({0, p i} : Set V3) {C.u v, p (i + 1)}) ∧
    affGt ({0, p i} : Set V3) {p (i + k - 1), C.u v} ⊆
      affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)} ∧
    affGt ({0, p i} : Set V3) {C.u v, p (i + 1)} ⊆
      affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)} ∧
    (∀ y ∈ affGt ({0, p i} : Set V3) {p (i + k - 1), p (i + 1)},
      dotV (crossV (p i) (C.u v)) y ≠ 0 →
      y ∈ affGt ({0, p i} : Set V3) {p (i + k - 1), C.u v} ∨
      y ∈ affGt ({0, p i} : Set V3) {C.u v, p (i + 1)})
  hnotcop_prev : ∀ i, ¬ Coplanar ({0, p i, p (i + k - 1), C.u v} : Set V3)
  hnotcop_next : ∀ i, ¬ Coplanar ({0, p i, C.u v, p (i + 1)} : Set V3)
  hnotcop_full : ∀ i, ¬ Coplanar ({0, p i, p (i + k - 1), p (i + 1)} : Set V3)

namespace FaceSetup

variable {C : CapConfig} {v : V3} (S : C.FaceSetup v)

private lemma mono_Φ (i : ℕ) (hi : i < S.k) (j : ℕ) (hj : j < S.k) (hij : i ≤ j) :
    ang (S.Φ (S.p i)) ≤ ang (S.Φ (S.p j)) := S.hmono i hi j hj hij

private lemma step_Φ (i : ℕ) (hi : i < S.k) :
    let β := if i + 1 < S.k then ang (S.Φ (S.p (i + 1))) - ang (S.Φ (S.p i))
      else 2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i))
    0 < β ∧ β < Real.pi := S.hstep i hi

private lemma Φ_ne_zero {q : V3} (hq : q ∈ C.faceVerts v) : S.Φ q ≠ 0 := S.hΦ_ne q hq

/-! ## Section 1: Open-Triangle Decomposition & Radial Angle Sum -/

lemma tri_iff (i : ℕ) (x : V3) :
    x ∈ affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)} ↔
      0 < dotV (crossV (C.u v) (S.p i)) x ∧
      0 < dotV (crossV (S.p (i + 1)) (C.u v)) x ∧
      0 < dotV (crossV (S.p i) (S.p (i + 1))) x := by
  have hmem := mem_affGt_zero_triple_iff (S.hdet i) (y := x)
  rw [hmem]; tauto

lemma tri_sub (i : ℕ) : affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)} ⊆ C.openCone v := by
  intro x hx
  have hcr3 := cramer_3d (C.u v) (S.p i) (S.p (i + 1)) x
  have hdeti := S.hdet i
  have hmem := (S.tri_iff i x).mp hx
  set D := dotV (crossV (C.u v) (S.p i)) (S.p (i + 1))
  set c1 := dotV (crossV (S.p i) (S.p (i + 1))) x / D
  set c2 := dotV (crossV (S.p (i + 1)) (C.u v)) x / D
  set c3 := dotV (crossV (C.u v) (S.p i)) x / D
  have hx_eq : x = c1 • C.u v + c2 • S.p i + c3 • S.p (i + 1) := by
    have h := congrArg (fun z => D⁻¹ • z) hcr3
    simp only [smul_smul, inv_mul_cancel₀ hdeti.ne', one_smul, smul_add] at h
    simpa only [c1, c2, c3, div_eq_inv_mul] using h
  have hc1 : 0 < c1 := div_pos hmem.2.2 hdeti
  have hc2 : 0 < c2 := div_pos hmem.2.1 hdeti
  have hc3 : 0 < c3 := div_pos hmem.1 hdeti
  intro w hw hne
  rw [hx_eq]
  have hcu : C.u v = (Real.cos (C.theta v))⁻¹ • C.center v := by
    simp only [center, smul_smul, inv_mul_cancel₀ (C.cos_pos S.hv).ne', one_smul]
  rw [hcu, smul_smul]
  simp only [dotV_add_right, dotV_smul_right, (C.center_mem_face S.hv).2,
    (S.hmem i).1.2, (S.hmem (i + 1)).1.2]
  have hcw : dotV (C.a w) (C.center v) < 1 := C.center_strict S.hv hw hne.symm
  have hp1w : dotV (C.a w) (S.p i) ≤ 1 := (S.hmem i).1.1 w hw
  have hp2w : dotV (C.a w) (S.p (i + 1)) ≤ 1 := (S.hmem (i + 1)).1.1 w hw
  have hc1' : 0 < c1 * (Real.cos (C.theta v))⁻¹ := mul_pos hc1 (inv_pos.mpr (C.cos_pos S.hv))
  nlinarith

lemma tri_disj (i : ℕ) (hi : i < S.k) (j : ℕ) (hj : j < S.k) (hij : i ≠ j) :
    Disjoint (affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)})
      (affGt ({0} : Set V3) {C.u v, S.p j, S.p (j + 1)}) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hx_open : x ∈ C.openCone v := S.tri_sub i hxi
  have hav_pos : 0 < dotV (C.a v) x := by
    have hx_ne : x ≠ 0 := fun h => by
      have := ((S.tri_iff i x).mp hxi).1; rw [h, dotV_zero_right] at this; exact lt_irrefl 0 this
    obtain ⟨w0, hw0V, hw0pos⟩ := C.pos_support hx_ne
    by_cases hwv : w0 = v
    · rwa [← hwv]
    · exact lt_trans hw0pos (hx_open w0 hw0V hwv)
  set q := (dotV (C.a v) x)⁻¹ • x
  have hqv : dotV (C.a v) q = 1 := by rw [dotV_smul_right, inv_mul_cancel₀ hav_pos.ne']
  have hsign_i := (S.tri_iff i x).mp hxi
  have hsign_j := (S.tri_iff j x).mp hxj
  have hscale : ∀ a b : V3, dotV (crossV a b) q = (dotV (C.a v) x)⁻¹ * dotV (crossV a b) x :=
    fun a b => dotV_smul_right _ _ _
  have hci1 : 0 < cross2 (S.Φ (S.p i)) (S.Φ q) := by
    rw [← S.det_eq (S.hmem i).1.2 hqv, hscale]; exact mul_pos (inv_pos.mpr hav_pos) hsign_i.1
  have hci2 : 0 < cross2 (S.Φ q) (S.Φ (S.p (i + 1))) := by
    rw [← S.det_eq hqv (S.hmem (i + 1)).1.2,
      crossV_dot_cycle (C.u v) q (S.p (i + 1)), crossV_dot_cycle q (S.p (i + 1)) (C.u v), hscale]
    exact mul_pos (inv_pos.mpr hav_pos) hsign_i.2.1
  have hcj1 : 0 < cross2 (S.Φ (S.p j)) (S.Φ q) := by
    rw [← S.det_eq (S.hmem j).1.2 hqv, hscale]; exact mul_pos (inv_pos.mpr hav_pos) hsign_j.1
  have hcj2 : 0 < cross2 (S.Φ q) (S.Φ (S.p (j + 1))) := by
    rw [← S.det_eq hqv (S.hmem (j + 1)).1.2,
      crossV_dot_cycle (C.u v) q (S.p (j + 1)), crossV_dot_cycle q (S.p (j + 1)) (C.u v), hscale]
    exact mul_pos (inv_pos.mpr hav_pos) hsign_j.2.1
  have hq_ne : S.Φ q ≠ 0 := fun h => by rw [h, cross2] at hci1; simp at hci1
  have hsector : ∀ m < S.k, 0 < cross2 (S.Φ (S.p m)) (S.Φ q) → 0 < cross2 (S.Φ q) (S.Φ (S.p (m + 1))) →
      (if m + 1 < S.k then ang (S.Φ (S.p m)) < ang (S.Φ q) ∧ ang (S.Φ q) < ang (S.Φ (S.p (m + 1)))
       else ang (S.Φ (S.p m)) < ang (S.Φ q) ∨ ang (S.Φ q) < ang (S.Φ (S.p 0))) := by
    intro m hm h1 h2
    have hm_ne : S.Φ (S.p m) ≠ 0 := S.Φ_ne_zero (S.hmem m)
    have hm1_ne : S.Φ (S.p (m + 1)) ≠ 0 := S.Φ_ne_zero (S.hmem (m + 1))
    have hs1 : 0 < Real.sin (ang (S.Φ q) - ang (S.Φ (S.p m))) :=
      pos_of_mul_pos_right ((cross2_eq_mul_sin_sub hm_ne hq_ne) ▸ h1)
        (mul_pos (norm_pos_iff.mpr hm_ne) (norm_pos_iff.mpr hq_ne)).le
    have hs2 : 0 < Real.sin (ang (S.Φ (S.p (m + 1))) - ang (S.Φ q)) :=
      pos_of_mul_pos_right ((cross2_eq_mul_sin_sub hq_ne hm1_ne) ▸ h2)
        (mul_pos (norm_pos_iff.mpr hq_ne) (norm_pos_iff.mpr hm1_ne)).le
    have hst := S.step_Φ m hm
    split
    · next hlt =>
      rw [if_pos hlt] at hst
      refine ⟨?_, ?_⟩
      · by_contra hle; push Not at hle
        have hgt : Real.pi < ang (S.Φ (S.p m)) - ang (S.Φ q) := by
          by_contra hle2; push Not at hle2
          have hsn := Real.sin_nonneg_of_mem_Icc (show ang (S.Φ (S.p m)) - ang (S.Φ q) ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
          rw [show ang (S.Φ q) - ang (S.Φ (S.p m)) = -(ang (S.Φ (S.p m)) - ang (S.Φ q)) by ring, Real.sin_neg] at hs1; linarith
        have hsn := Real.sin_nonneg_of_mem_Icc (show ang (S.Φ (S.p (m + 1))) - ang (S.Φ q) - Real.pi ∈ Set.Icc 0 Real.pi from
          ⟨by linarith [hst.1], by linarith [ang_lt_two_pi (S.Φ (S.p (m + 1))), ang_nonneg (S.Φ q)]⟩)
        rw [Real.sin_sub_pi] at hsn; linarith
      · by_contra hle; push Not at hle
        have hgt : Real.pi < ang (S.Φ q) - ang (S.Φ (S.p (m + 1))) := by
          by_contra hle2; push Not at hle2
          have hsn := Real.sin_nonneg_of_mem_Icc (show ang (S.Φ q) - ang (S.Φ (S.p (m + 1))) ∈ Set.Icc 0 Real.pi from ⟨by linarith, hle2⟩)
          rw [show ang (S.Φ (S.p (m + 1))) - ang (S.Φ q) = -(ang (S.Φ q) - ang (S.Φ (S.p (m + 1)))) by ring, Real.sin_neg] at hs2; linarith
        have hsn := Real.sin_nonneg_of_mem_Icc (show ang (S.Φ q) - ang (S.Φ (S.p m)) - Real.pi ∈ Set.Icc 0 Real.pi from
          ⟨by linarith [hst.1], by linarith [ang_lt_two_pi (S.Φ q), ang_nonneg (S.Φ (S.p m))]⟩)
        rw [Real.sin_sub_pi] at hsn; linarith
    · next hge =>
      have hmk : m + 1 = S.k := by omega
      have hp0 : S.p (m + 1) = S.p 0 := by rw [hmk]; simpa using S.hper 0
      rw [hp0] at hs2
      by_contra hno; push Not at hno
      have h1gt : Real.pi < ang (S.Φ (S.p m)) - ang (S.Φ q) := by
        by_contra hle2; push Not at hle2
        have hsn := Real.sin_nonneg_of_mem_Icc (show ang (S.Φ (S.p m)) - ang (S.Φ q) ∈ Set.Icc 0 Real.pi from ⟨by linarith [hno.1], hle2⟩)
        rw [show ang (S.Φ q) - ang (S.Φ (S.p m)) = -(ang (S.Φ (S.p m)) - ang (S.Φ q)) by ring, Real.sin_neg] at hs1; linarith
      have h2gt : Real.pi < ang (S.Φ q) - ang (S.Φ (S.p 0)) := by
        by_contra hle2; push Not at hle2
        have hsn := Real.sin_nonneg_of_mem_Icc (show ang (S.Φ q) - ang (S.Φ (S.p 0)) ∈ Set.Icc 0 Real.pi from ⟨by linarith [hno.2], hle2⟩)
        rw [show ang (S.Φ (S.p 0)) - ang (S.Φ q) = -(ang (S.Φ q) - ang (S.Φ (S.p 0))) by ring, Real.sin_neg] at hs2; linarith
      linarith [ang_lt_two_pi (S.Φ (S.p m)), ang_nonneg (S.Φ (S.p 0))]
  have hsi := hsector i hi hci1 hci2
  have hsj := hsector j hj hcj1 hcj2
  by_cases hi1 : i + 1 < S.k <;> by_cases hj1 : j + 1 < S.k
  · rw [if_pos hi1] at hsi; rw [if_pos hj1] at hsj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [S.mono_Φ (i + 1) hi1 j hj (by omega)]
    · linarith [S.mono_Φ (j + 1) hj1 i hi (by omega)]
  · rw [if_pos hi1] at hsi; rw [if_neg hj1] at hsj
    rcases hsj with h1 | h2
    · linarith [S.mono_Φ (i + 1) hi1 j hj (by omega)]
    · linarith [S.mono_Φ 0 S.hk_pos i hi (Nat.zero_le i)]
  · rw [if_neg hi1] at hsi; rw [if_pos hj1] at hsj
    rcases hsi with h1 | h2
    · linarith [S.mono_Φ (j + 1) hj1 i hi (by omega)]
    · linarith [S.mono_Φ 0 S.hk_pos j hj (Nat.zero_le j)]
  · omega

lemma tri_cover (x : V3) (hx : x ∈ C.openCone v)
    (hno : ∀ i < S.k, dotV (crossV (C.u v) (S.p i)) x ≠ 0) :
    ∃ i < S.k, x ∈ affGt ({0} : Set V3) {C.u v, S.p i, S.p (i + 1)} := by
  have hx_ne : x ≠ 0 := fun h => by
    have := hno 0 S.hk_pos; rw [h, dotV_zero_right] at this; exact this rfl
  have hav_pos : 0 < dotV (C.a v) x := by
    obtain ⟨w0, hw0V, hw0pos⟩ := C.pos_support hx_ne
    by_cases hwv : w0 = v
    · rwa [← hwv]
    · exact lt_trans hw0pos (hx w0 hw0V hwv)
  set q := (dotV (C.a v) x)⁻¹ • x
  have hqv : dotV (C.a v) q = 1 := by rw [dotV_smul_right, inv_mul_cancel₀ hav_pos.ne']
  have hq_face : q ∈ C.face v := ⟨fun w hw => by
    by_cases hwv : w = v
    · subst hwv; exact hqv.le
    · rw [dotV_smul_right, ← div_eq_inv_mul, div_le_one hav_pos]; exact (hx w hw hwv).le, hqv⟩
  have hq_ne : S.Φ q ≠ 0 := fun h => by
    have h0 : dotV (crossV (C.u v) (S.p 0)) x = 0 := by
      have h1 : dotV (crossV (C.u v) (S.p 0)) q = 0 := by
        rw [S.det_eq (S.hmem 0).1.2 hqv, h, cross2]; simp
      rw [dotV_smul_right] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_pos.mpr hav_pos).ne'
    exact hno 0 S.hk_pos h0
  have hnot_eq : ∀ i < S.k, ang (S.Φ q) ≠ ang (S.Φ (S.p i)) := fun i hi heq => by
    have h0 : dotV (crossV (C.u v) (S.p i)) q = 0 := by
      rw [S.det_eq (S.hmem i).1.2 hqv,
        cross2_eq_mul_sin_sub (S.Φ_ne_zero (S.hmem i)) hq_ne, heq, sub_self, Real.sin_zero, mul_zero]
    rw [dotV_smul_right] at h0
    exact hno i hi ((mul_eq_zero.mp h0).resolve_left (inv_pos.mpr hav_pos).ne')
  have hex_sec : ∃ i < S.k, 0 < cross2 (S.Φ (S.p i)) (S.Φ q) ∧ 0 < cross2 (S.Φ q) (S.Φ (S.p (i + 1))) := by
    have hk_pos := S.hk_pos
    by_cases hwrap : ang (S.Φ q) < ang (S.Φ (S.p 0)) ∨ ang (S.Φ (S.p (S.k - 1))) < ang (S.Φ q)
    · refine ⟨S.k - 1, by omega, ?_, ?_⟩
      · have hst := S.step_Φ (S.k - 1) (by omega)
        rw [if_neg (by omega)] at hst
        rw [cross2_eq_mul_sin_sub (S.Φ_ne_zero (S.hmem (S.k - 1))) hq_ne]
        refine mul_pos (mul_pos (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem (S.k - 1))))
          (norm_pos_iff.mpr hq_ne)) ?_
        rcases hwrap with h1 | h2
        · rw [show ang (S.Φ q) - ang (S.Φ (S.p (S.k - 1))) =
              (2 * Real.pi + ang (S.Φ q) - ang (S.Φ (S.p (S.k - 1)))) - 2 * Real.pi by ring,
            Real.sin_sub_two_pi]
          exact Real.sin_pos_of_pos_of_lt_pi
            (by linarith [ang_nonneg (S.Φ q), ang_lt_two_pi (S.Φ (S.p (S.k - 1)))]) (by linarith [hst.2])
        · exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [ang_lt_two_pi (S.Φ q), ang_nonneg (S.Φ (S.p 0)), hst.2])
      · have hst := S.step_Φ (S.k - 1) (by omega)
        rw [if_neg (by omega)] at hst
        have hp0 : S.p (S.k - 1 + 1) = S.p 0 := by
          rw [show S.k - 1 + 1 = S.k by omega]; simpa using S.hper 0
        rw [hp0, cross2_eq_mul_sin_sub hq_ne (S.Φ_ne_zero (S.hmem 0))]
        refine mul_pos (mul_pos (norm_pos_iff.mpr hq_ne)
          (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem 0)))) ?_
        rcases hwrap with h1 | h2
        · exact Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [ang_nonneg (S.Φ q), ang_lt_two_pi (S.Φ (S.p (S.k - 1))), hst.2])
        · rw [show ang (S.Φ (S.p 0)) - ang (S.Φ q) =
              (2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ q)) - 2 * Real.pi by ring,
            Real.sin_sub_two_pi]
          exact Real.sin_pos_of_pos_of_lt_pi
            (by linarith [ang_lt_two_pi (S.Φ q), ang_nonneg (S.Φ (S.p 0))]) (by linarith [hst.2])
    · push Not at hwrap
      let S_le := (Finset.range S.k).filter (fun i => ang (S.Φ (S.p i)) ≤ ang (S.Φ q))
      have h0_mem : 0 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_pos, hwrap.1⟩
      let i := S_le.max' ⟨0, h0_mem⟩
      have hi_mem := Finset.max'_mem S_le ⟨0, h0_mem⟩
      have hi_lt : i < S.k := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
      have hi_le : ang (S.Φ (S.p i)) ≤ ang (S.Φ q) := (Finset.mem_filter.mp hi_mem).2
      have hi_lt1 : i + 1 < S.k := by
        by_contra hge
        have hik : i = S.k - 1 := by omega
        rw [hik] at hi_le
        exact hnot_eq (S.k - 1) (by omega) (le_antisymm hwrap.2 hi_le)
      have hlt_next : ang (S.Φ q) < ang (S.Φ (S.p (i + 1))) := by
        by_contra hle; push Not at hle
        have hmem1 : i + 1 ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt1, hle⟩
        have hmax := Finset.le_max' S_le (i + 1) hmem1
        omega
      have hlt_prev : ang (S.Φ (S.p i)) < ang (S.Φ q) :=
        lt_of_le_of_ne hi_le (hnot_eq i hi_lt).symm
      have hst := S.step_Φ i hi_lt
      rw [if_pos hi_lt1] at hst
      refine ⟨i, hi_lt, ?_, ?_⟩
      · rw [cross2_eq_mul_sin_sub (S.Φ_ne_zero (S.hmem i)) hq_ne]
        exact mul_pos (mul_pos (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem i))) (norm_pos_iff.mpr hq_ne))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hst.2]))
      · rw [cross2_eq_mul_sin_sub hq_ne (S.Φ_ne_zero (S.hmem (i + 1)))]
        exact mul_pos (mul_pos (norm_pos_iff.mpr hq_ne) (norm_pos_iff.mpr (S.Φ_ne_zero (S.hmem (i + 1)))))
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hst.2]))
  obtain ⟨i, hi, hc1, hc2⟩ := hex_sec
  refine ⟨i, hi, (S.tri_iff i x).mpr ⟨?_, ?_, ?_⟩⟩
  · have h1 : dotV (crossV (C.u v) (S.p i)) q = cross2 (S.Φ (S.p i)) (S.Φ q) :=
      S.det_eq (S.hmem i).1.2 hqv
    rw [dotV_smul_right] at h1
    exact pos_of_mul_pos_right (h1.symm ▸ hc1) (inv_pos.mpr hav_pos).le
  · have h2 : dotV (crossV (S.p (i + 1)) (C.u v)) q = cross2 (S.Φ q) (S.Φ (S.p (i + 1))) := by
      rw [crossV_dot_cycle (S.p (i + 1)) (C.u v) q]
      exact S.det_eq hqv (S.hmem (i + 1)).1.2
    rw [dotV_smul_right] at h2
    exact pos_of_mul_pos_right (h2.symm ▸ hc2) (inv_pos.mpr hav_pos).le
  · have h3 : dotV (crossV (S.p i) (S.p (i + 1))) q =
        Real.cos (C.theta v) * cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) (S.Φ q - S.Φ (S.p i)) :=
      S.triple_eq (S.hmem i).1.2 (S.hmem (i + 1)).1.2 hqv
    have hstrict_edge : 0 < cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) (S.Φ q - S.Φ (S.p i)) := by
      have hge := S.hedge_nonneg i q hq_face
      refine lt_of_le_of_ne hge fun heq0 => ?_
      obtain ⟨wi, hwiV, hwine, hwi1, hwi2⟩ := S.hsupp i
      have hd_ne : S.Φ (S.p (i + 1)) - S.Φ (S.p i) ≠ 0 := fun h => by
        have := S.hcross_pos i
        change 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) at this
        rw [sub_eq_zero.mp h, cross2] at this; ring_nf at this; exact lt_irrefl 0 this
      obtain ⟨t, ht⟩ := exists_real_smul_of_cross2_eq_zero hd_ne heq0.symm
      have hq_aff : q = (1 - t) • S.p i + t • S.p (i + 1) := by
        rw [← S.Ψ_Φ hqv, ← S.Ψ_Φ (q := (1 - t) • S.p i + t • S.p (i + 1))
          (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
            (S.hmem i).1.2, (S.hmem (i + 1)).1.2]; ring)]
        congr 1
        rw [S.Φ_lin (1 - t) t (S.p i) (S.p (i + 1)) (by ring)]
        have : S.Φ q = S.Φ (S.p i) + (t : ℂ) * (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) := by
          rw [← ht]; ring
        rw [this]; push_cast; ring
      have hq_wi : dotV (C.a wi) q = 1 := by
        rw [hq_aff, dotV_add_right, dotV_smul_right, dotV_smul_right, hwi1, hwi2]; ring
      have hlt_wi : dotV (C.a wi) q < 1 := by
        rw [dotV_smul_right, ← div_eq_inv_mul, div_lt_one hav_pos]; exact hx wi hwiV hwine
      linarith
    rw [dotV_smul_right] at h3
    exact pos_of_mul_pos_right (h3.symm ▸ mul_pos (C.cos_pos S.hv) hstrict_edge) (inv_pos.mpr hav_pos).le

lemma angle_sum : ∑ i ∈ Finset.range S.k, dihV 0 (C.u v) (S.p i) (S.p (i + 1)) = 2 * Real.pi := by
  have hproj : ∀ q : V3, dotV (C.a v) q = 1 →
      q - dotV q (C.u v) • C.u v = (S.Φ q).re • S.e1 + (S.Φ q).im • S.e2 := by
    intro q hq
    have hqu : dotV q (C.u v) = Real.cos (C.theta v) := by
      rw [dotV_comm]
      rw [C.dotV_a_eq, ← div_eq_inv_mul, div_eq_one_iff_eq (C.cos_pos S.hv).ne'] at hq
      exact hq
    rw [hqu]
    conv_lhs => rw [← S.Ψ_Φ hq]
    simp only [Ψ, center]; abel
  have hdot_proj : ∀ q1 q2 : V3, dotV (C.a v) q1 = 1 → dotV (C.a v) q2 = 1 →
      dotV (q1 - dotV q1 (C.u v) • C.u v) (q2 - dotV q2 (C.u v) • C.u v) =
        (S.Φ q1).re * (S.Φ q2).re + (S.Φ q1).im * (S.Φ q2).im := by
    intro q1 q2 h1 h2
    rw [hproj q1 h1, hproj q2 h2]
    simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
      S.h11, S.h22, S.h12, dotV_comm S.e2 S.e1]; ring
  have hnorm_proj : ∀ q : V3, dotV (C.a v) q = 1 → ‖q - dotV q (C.u v) • C.u v‖ = ‖S.Φ q‖ := by
    intro q hq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← dotV_self_eq_norm_sq, hdot_proj q q hq hq, Complex.sq_norm, Complex.normSq_apply]
  have hdih_step : ∀ i < S.k, dihV 0 (C.u v) (S.p i) (S.p (i + 1)) =
      if i + 1 < S.k then ang (S.Φ (S.p (i + 1))) - ang (S.Φ (S.p i))
      else 2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i)) := by
    intro i hi
    have hst := S.step_Φ i hi
    rw [dihV_zero_unit S.h33,
      hdot_proj (S.p i) (S.p (i + 1)) (S.hmem i).1.2 (S.hmem (i + 1)).1.2,
      hnorm_proj (S.p i) (S.hmem i).1.2, hnorm_proj (S.p (i + 1)) (S.hmem (i + 1)).1.2,
      dot2_div_norm_eq_cos_sub (S.Φ_ne_zero (S.hmem i)) (S.Φ_ne_zero (S.hmem (i + 1)))]
    split
    · next hlt =>
      rw [if_pos hlt] at hst; exact Real.arccos_cos hst.1.le hst.2.le
    · next hge =>
      have hik : i + 1 = S.k := by omega
      have hp0 : S.p (i + 1) = S.p 0 := by rw [hik]; simpa using S.hper 0
      rw [hp0]; rw [if_neg hge] at hst
      rw [show ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i)) =
          (2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i))) - 2 * Real.pi by ring,
        Real.cos_sub_two_pi]
      exact Real.arccos_cos hst.1.le hst.2.le
  rw [Finset.sum_congr rfl fun i hi => hdih_step i (Finset.mem_range.mp hi)]
  have h1 : ∀ m : ℕ, 0 < m → m ≤ S.k →
      ∑ i ∈ Finset.range m, (if i + 1 < S.k then ang (S.Φ (S.p (i + 1))) - ang (S.Φ (S.p i))
        else 2 * Real.pi + ang (S.Φ (S.p 0)) - ang (S.Φ (S.p i))) =
        if m < S.k then ang (S.Φ (S.p m)) - ang (S.Φ (S.p 0)) else 2 * Real.pi := by
    intro m; induction m with
    | zero => intro h; omega
    | succ n ih =>
      intro _ hn; rw [Finset.sum_range_succ]
      by_cases hn0 : n = 0
      · subst hn0; simp only [Finset.range_zero, Finset.sum_empty, zero_add]; split <;> simp_all
      · rw [ih (by omega) (by omega), if_pos (by omega)]; split <;> ring
  simpa using h1 S.k S.hk_pos le_rfl

/-! ## Section 2: Vertex Tangent Wedge, Wedge Split & Non-Coplanarity -/

lemma corner_pos (i : ℕ) :
    0 < cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i)) (S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i)) := by
  have hge := S.hedge_nonneg i (S.p (i + S.k - 1)) (S.hmem (i + S.k - 1)).1
  refine lt_of_le_of_ne hge fun heq0 => ?_
  set z0 := S.Φ (S.p (i + S.k - 1)); set z1 := S.Φ (S.p i); set z2 := S.Φ (S.p (i + 1))
  have h01 : 0 < cross2 z0 z1 := by
    have h := S.hcross_pos (i + S.k - 1)
    change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at h
    rw [S.p_prev_succ i] at h; exact h
  have h12 : 0 < cross2 z1 z2 := S.hcross_pos i
  have hid : cross2 (z2 - z1) (z0 - z1) = cross2 z1 z2 + cross2 z0 z1 - cross2 z0 z2 := by
    simp only [cross2, Complex.sub_re, Complex.sub_im]; ring
  have h02 : cross2 z0 z2 = cross2 z0 z1 + cross2 z1 z2 := by linarith [hid, heq0]
  have h02_pos : 0 < cross2 z0 z2 := by linarith
  have hfrac : cross2 z1 z2 / cross2 z0 z2 + cross2 z0 z1 / cross2 z0 z2 = 1 := by
    rw [← add_div, add_comm, ← h02, div_self h02_pos.ne']
  have hcram := cross2_cramer z0 z2 z1
  have hp1_eq : S.p i = (cross2 z1 z2 / cross2 z0 z2) • S.p (i + S.k - 1) +
      (cross2 z0 z1 / cross2 z0 z2) • S.p (i + 1) := by
    rw [← S.Ψ_Φ (S.hmem i).1.2,
      ← S.Ψ_Φ (q := (cross2 z1 z2 / cross2 z0 z2) • S.p (i + S.k - 1) +
        (cross2 z0 z1 / cross2 z0 z2) • S.p (i + 1))
        (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
          (S.hmem (i + S.k - 1)).1.2, (S.hmem (i + 1)).1.2]; linarith [hfrac])]
    congr 1
    rw [S.Φ_lin _ _ _ _ hfrac]
    have hdiv := congrArg (fun x : ℂ => ((cross2 z0 z2 : ℝ)⁻¹ : ℂ) * x) hcram
    simp only [Complex.real_smul] at hdiv
    have h_lhs : ((cross2 z0 z2 : ℝ)⁻¹ : ℂ) * (↑(cross2 z0 z2) * z1) = z1 := by
      rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ h02_pos.ne', Complex.ofReal_one, one_mul]
    change ((cross2 z0 z2 : ℝ)⁻¹ : ℂ) * (↑(cross2 z0 z2) * z1) = _ at hdiv
    rw [h_lhs] at hdiv
    change z1 = ((cross2 z1 z2 / cross2 z0 z2 : ℝ) : ℂ) * z0 +
      ((cross2 z0 z1 / cross2 z0 z2 : ℝ) : ℂ) * z2
    conv_lhs => rw [hdiv]
    simp only [cross2]; push_cast; ring
  have hmem_seg : S.p i ∈ openSegment ℝ (S.p (i + S.k - 1)) (S.p (i + 1)) :=
    ⟨cross2 z1 z2 / cross2 z0 z2, cross2 z0 z1 / cross2 z0 z2,
      div_pos h12 h02_pos, div_pos h01 h02_pos, hfrac, hp1_eq.symm⟩
  have heq : S.p (i + S.k - 1) = S.p i := (S.hmem i).2 (S.hmem (i + S.k - 1)).1 (S.hmem (i + 1)).1 hmem_seg
  exact S.p_ne_prev i heq

lemma affGt_char (i : ℕ) {q1 q2 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq2 : dotV (C.a v) q2 = 1)
    (hq1p : q1 ≠ S.p i) (hq2p : q2 ≠ S.p i) (y : V3) :
    y ∈ affGt ({0, S.p i} : Set V3) {q1, q2} ↔
      ∃ s1 s2 : ℝ, 0 < s1 ∧ 0 < s2 ∧
        y - dotV (C.a v) y • S.p i = s1 • (q1 - S.p i) + s2 • (q2 - S.p i) := by
  have hdis : Disjoint ({0, S.p i} : Set V3) {q1, q2} := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · rw [← h, dotV_zero_right] at hq1; norm_num at hq1
    · rw [← h, dotV_zero_right] at hq2; norm_num at hq2
    · exact hq1p h.symm
    · exact hq2p h.symm
  rw [affGt2_2 hdis]; simp only [Set.mem_setOf_eq, smul_zero, zero_add]
  constructor
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, -, rfl⟩
    have hdot : dotV (C.a v) (t2 • S.p i + t3 • q1 + t4 • q2) = t2 + t3 + t4 := by
      simp only [dotV_add_right, dotV_smul_right, (S.hmem i).1.2, hq1, hq2]; ring
    refine ⟨t3, t4, ht3, ht4, ?_⟩
    rw [hdot]; module
  · rintro ⟨s1, s2, hs1, hs2, heq⟩
    set c := dotV (C.a v) y
    refine ⟨1 - c, c - s1 - s2, s1, s2, hs1, hs2, by ring, ?_⟩
    have h1 : y = c • S.p i + (s1 • (q1 - S.p i) + s2 • (q2 - S.p i)) := by
      rw [← heq]; abel
    rw [h1]; module

lemma affGt_u_eq_center_r (i : ℕ) {q1 : V3} (hq1 : dotV (C.a v) q1 = 1) (hq1p : q1 ≠ S.p i) :
    affGt ({0, S.p i} : Set V3) {q1, C.u v} = affGt ({0, S.p i} : Set V3) {q1, C.center v} := by
  have hu_ne_0 : C.u v ≠ 0 := fun h => by
    have := C.norm_u S.hv; rw [h, norm_zero] at this; norm_num at this
  have hu_ne_pi : C.u v ≠ S.p i := fun h => by
    have h1 : dotV (C.a v) (C.u v) = 1 := h ▸ (S.hmem i).1.2
    rw [C.dotV_a_eq, S.h33, mul_one, inv_eq_one] at h1
    have hlt : Real.cos (C.theta v) < 1 := by
      calc Real.cos (C.theta v) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
              ⟨(C.htpos v S.hv).1.le, by linarith [(C.htpos v S.hv).2, Real.pi_pos]⟩ (C.htpos v S.hv).1
        _ = 1 := Real.cos_zero
    linarith
  have hc_ne_0 : C.center v ≠ 0 := fun h => by
    have := (C.center_mem_face S.hv).2; rw [h, dotV_zero_right] at this; norm_num at this
  have hdis1 : Disjoint ({0, S.p i} : Set V3) {q1, C.u v} := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · rw [← h, dotV_zero_right] at hq1; norm_num at hq1
    · exact hu_ne_0 h.symm
    · exact hq1p h.symm
    · exact hu_ne_pi h.symm
  have hdis2 : Disjoint ({0, S.p i} : Set V3) {q1, C.center v} := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
    · rw [← h, dotV_zero_right] at hq1; norm_num at hq1
    · exact hc_ne_0 h.symm
    · exact hq1p h.symm
    · exact S.center_ne_p i h.symm
  rw [affGt2_2 hdis1, affGt2_2 hdis2]
  ext y; simp only [Set.mem_setOf_eq, smul_zero, zero_add]
  have hcos_pos := C.cos_pos S.hv
  constructor
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, -, rfl⟩
    refine ⟨1 - t2 - t3 - t4 / Real.cos (C.theta v), t2, t3, t4 / Real.cos (C.theta v),
      ht3, div_pos ht4 hcos_pos, by ring, ?_⟩
    simp only [center, smul_smul, div_mul_cancel₀ _ hcos_pos.ne']
  · rintro ⟨t1, t2, t3, t4, ht3, ht4, -, rfl⟩
    refine ⟨1 - t2 - t3 - t4 * Real.cos (C.theta v), t2, t3, t4 * Real.cos (C.theta v),
      ht3, mul_pos ht4 hcos_pos, by ring, ?_⟩
    simp only [center, smul_smul]

lemma affGt_u_eq_center_l (i : ℕ) {q2 : V3} (hq2 : dotV (C.a v) q2 = 1) (hq2p : q2 ≠ S.p i) :
    affGt ({0, S.p i} : Set V3) {C.u v, q2} = affGt ({0, S.p i} : Set V3) {C.center v, q2} := by
  rw [Set.pair_comm (C.u v) q2, Set.pair_comm (C.center v) q2]
  exact S.affGt_u_eq_center_r i hq2 hq2p

lemma wedge_eq (i : ℕ) :
    {y : V3 | ∀ w ∈ C.active (S.p i), w ≠ v → dotV (C.a w) y < dotV (C.a v) y} =
      affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)} := by
  ext y
  rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2 (S.p_ne_prev i) (S.p_ne_next i)]
  set z := y - dotV (C.a v) y • S.p i
  have hzv : dotV (C.a v) z = 0 := by
    simp only [z, dotV_sub_right, dotV_smul_right, (S.hmem i).1.2]; ring
  have hzw_eq : ∀ w ∈ C.active (S.p i), dotV (C.a w) z = dotV (C.a w) y - dotV (C.a v) y := by
    intro w hw; simp only [z, dotV_sub_right, dotV_smul_right, (Finset.mem_filter.mp hw).2]; ring
  have hzp_eq : dotV (C.a v) (S.p i + z) = 1 := by
    rw [dotV_add_right, (S.hmem i).1.2, hzv, add_zero]
  set dz : ℂ := S.Φ (S.p i + z) - S.Φ (S.p i)
  set dprev : ℂ := S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i)
  set dnext : ℂ := S.Φ (S.p (i + 1)) - S.Φ (S.p i)
  have hcnr : 0 < cross2 dnext dprev := S.corner_pos i
  have hdz_iff : ∀ s1 s2 : ℝ, z = s1 • (S.p (i + S.k - 1) - S.p i) + s2 • (S.p (i + 1) - S.p i) ↔
      dz = (s1 : ℂ) * dprev + (s2 : ℂ) * dnext := by
    intro s1 s2
    have hz_vec : z = dz.re • S.e1 + dz.im • S.e2 := by
      have h := S.diff_eq_Φ hzp_eq (S.hmem i).1.2; simpa [dz] using h
    have hpv_vec : S.p (i + S.k - 1) - S.p i = dprev.re • S.e1 + dprev.im • S.e2 :=
      S.diff_eq_Φ (S.hmem (i + S.k - 1)).1.2 (S.hmem i).1.2
    have hnx_vec : S.p (i + 1) - S.p i = dnext.re • S.e1 + dnext.im • S.e2 :=
      S.diff_eq_Φ (S.hmem (i + 1)).1.2 (S.hmem i).1.2
    constructor
    · intro heq
      have h1 : dz.re • S.e1 + dz.im • S.e2 =
          (s1 * dprev.re + s2 * dnext.re) • S.e1 + (s1 * dprev.im + s2 * dnext.im) • S.e2 := by
        rw [← hz_vec, heq, hpv_vec, hnx_vec]; module
      have hr1 := congrArg (fun x => dotV x S.e1) h1
      have hr2 := congrArg (fun x => dotV x S.e2) h1
      simp only [dotV_add_left, dotV_smul_left, S.h11, S.h22, S.h12, dotV_comm S.e2 S.e1] at hr1 hr2
      apply Complex.ext <;> simp <;> linarith
    · intro heq
      rw [hz_vec, hpv_vec, hnx_vec, heq]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; module
  have hcone_iff : (∃ s1 s2 : ℝ, 0 < s1 ∧ 0 < s2 ∧ dz = (s1 : ℂ) * dprev + (s2 : ℂ) * dnext) ↔
      0 < cross2 dnext dz ∧ 0 < cross2 dz dprev := by
    constructor
    · rintro ⟨s1, s2, hs1, hs2, hdz⟩
      rw [hdz]
      have h1 : cross2 dnext ((s1 : ℂ) * dprev + (s2 : ℂ) * dnext) = s1 * cross2 dnext dprev := by
        simp only [cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have h2 : cross2 ((s1 : ℂ) * dprev + (s2 : ℂ) * dnext) dprev = s2 * cross2 dnext dprev := by
        simp only [cross2, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [h1, h2]; exact ⟨mul_pos hs1 hcnr, mul_pos hs2 hcnr⟩
    · rintro ⟨hc1, hc2⟩
      have hcram := cross2_cramer dnext dprev dz
      refine ⟨cross2 dnext dz / cross2 dnext dprev, cross2 dz dprev / cross2 dnext dprev,
        div_pos hc1 hcnr, div_pos hc2 hcnr, ?_⟩
      have hdiv := congrArg (fun x : ℂ => ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * x) hcram
      simp only [Complex.real_smul] at hdiv
      have h_lhs : ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * (↑(cross2 dnext dprev) * dz) = dz := by
        rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hcnr.ne', Complex.ofReal_one, one_mul]
      change ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * (↑(cross2 dnext dprev) * dz) = _ at hdiv
      rw [h_lhs] at hdiv
      conv_lhs => rw [hdiv]
      simp only [cross2]; push_cast; ring
  constructor
  · intro hy
    have hneg_act : ∀ w ∈ C.active (S.p i), w ≠ v → dotV (C.a w) z < 0 := fun w hw hne => by
      rw [hzw_eq w hw]; linarith [hy w hw hne]
    let R := C.V.filter (fun w => dotV (C.a w) (S.p i) ≠ 1)
    have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ C.V, w ≠ v → dotV (C.a w) (S.p i + ε • z) < 1 := by
      by_cases hR : R.Nonempty
      · let δ := R.inf' hR (fun w => 1 - dotV (C.a w) (S.p i))
        let M := R.sup' hR (fun w => |dotV (C.a w) z|) + 1
        have hδ : 0 < δ := (Finset.lt_inf'_iff hR).mpr fun w hw =>
          sub_pos.mpr (lt_of_le_of_ne ((S.hmem i).1.1 w (Finset.mem_filter.mp hw).1)
            (Finset.mem_filter.mp hw).2)
        have hM : 0 < M := by
          have ⟨w0, hw0⟩ := hR
          linarith [le_trans (abs_nonneg _) (Finset.le_sup' (f := fun w => |dotV (C.a w) z|) hw0)]
        refine ⟨δ / (2 * M), by positivity, fun w hw hne => ?_⟩
        rw [dotV_add_right, dotV_smul_right]
        by_cases hact : dotV (C.a w) (S.p i) = 1
        · rw [hact]; nlinarith [hneg_act w (Finset.mem_filter.mpr ⟨hw, hact⟩) hne,
            show (0 : ℝ) < δ / (2 * M) by positivity]
        · have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hw, hact⟩
          have h1 : δ ≤ 1 - dotV (C.a w) (S.p i) := Finset.inf'_le _ hwR
          have h2 : |dotV (C.a w) z| ≤ M := by
            linarith [Finset.le_sup' (f := fun w => |dotV (C.a w) z|) hwR]
          have h3 : (δ / (2 * M)) * dotV (C.a w) z ≤ δ / 2 := by
            calc (δ / (2 * M)) * dotV (C.a w) z ≤ (δ / (2 * M)) * |dotV (C.a w) z| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
              _ ≤ (δ / (2 * M)) * M := mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = δ / 2 := by field_simp [hM.ne']
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        refine ⟨1, zero_lt_one, fun w hw hne => ?_⟩
        have hact : dotV (C.a w) (S.p i) = 1 := by
          by_contra hna
          have : w ∈ R := Finset.mem_filter.mpr ⟨hw, hna⟩
          rw [hR] at this; exact Finset.notMem_empty w this
        rw [dotV_add_right, one_smul, hact]; linarith [hneg_act w (Finset.mem_filter.mpr ⟨hw, hact⟩) hne]
    obtain ⟨ε, hε, hε_strict⟩ := hex_ε
    have hmem_face : S.p i + ε • z ∈ C.face v := ⟨fun w hw => by
      by_cases hvw : w = v
      · subst hvw; rw [dotV_add_right, dotV_smul_right, (S.hmem i).1.2, hzv, mul_zero, add_zero]
      · exact (hε_strict w hw hvw).le,
      by rw [dotV_add_right, dotV_smul_right, (S.hmem i).1.2, hzv, mul_zero, add_zero]⟩
    have hΦ_eps : S.Φ (S.p i + ε • z) - S.Φ (S.p i) = (ε : ℂ) * dz := by
      apply Complex.ext <;>
        simp only [Φ, dz, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im,
          show S.p i + ε • z - C.center v = (S.p i - C.center v) + ε • z by abel,
          show S.p i + z - C.center v = (S.p i - C.center v) + z by abel,
          dotV_add_left, dotV_smul_left] <;> ring
    have hc1 : 0 < cross2 dnext dz := by
      have hge := S.hedge_nonneg i (S.p i + ε • z) hmem_face
      change 0 ≤ cross2 dnext (S.Φ (S.p i + ε • z) - S.Φ (S.p i)) at hge
      rw [hΦ_eps, show cross2 dnext ((ε : ℂ) * dz) = ε * cross2 dnext dz by simp [cross2]; ring] at hge
      have hne0 : cross2 dnext dz ≠ 0 := by
        intro h0
        obtain ⟨wi, hwiV, hwine, hwi1, hwi2⟩ := S.hsupp i
        have hd_ne : dnext ≠ 0 := fun hd => S.p_ne_next i (by
          rw [← S.Ψ_Φ (S.hmem (i + 1)).1.2, ← S.Ψ_Φ (S.hmem i).1.2, sub_eq_zero.mp hd])
        obtain ⟨t, ht⟩ := exists_real_smul_of_cross2_eq_zero hd_ne
          (by rw [show cross2 dnext ((ε : ℂ) * dz) = ε * cross2 dnext dz by simp [cross2]; ring, h0, mul_zero])
        have haff : S.p i + ε • z = (1 - t) • S.p i + t • S.p (i + 1) := by
          rw [← S.Ψ_Φ hmem_face.2, ← S.Ψ_Φ (q := (1 - t) • S.p i + t • S.p (i + 1))
            (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
              (S.hmem i).1.2, (S.hmem (i + 1)).1.2]; ring)]
          congr 1; rw [S.Φ_lin (1 - t) t (S.p i) (S.p (i + 1)) (by ring)]
          have : S.Φ (S.p i + ε • z) = S.Φ (S.p i) + (t : ℂ) * dnext := by
            rw [← ht, ← hΦ_eps]; ring
          rw [this]; simp only [dnext]; push_cast; ring
        have h1 := hε_strict wi hwiV hwine
        rw [haff, dotV_add_right, dotV_smul_right, dotV_smul_right, hwi1, hwi2] at h1; linarith
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hge hε) hne0.symm
    have hc2 : 0 < cross2 dz dprev := by
      have hp_eq := S.p_prev_succ i
      have hge := S.hedge_nonneg (i + S.k - 1) (S.p i + ε • z) hmem_face
      change 0 ≤ cross2 (S.Φ (S.p (i + S.k - 1 + 1)) - S.Φ (S.p (i + S.k - 1)))
        (S.Φ (S.p i + ε • z) - S.Φ (S.p (i + S.k - 1))) at hge
      rw [hp_eq] at hge
      have hrew : cross2 (S.Φ (S.p i) - S.Φ (S.p (i + S.k - 1)))
          (S.Φ (S.p i + ε • z) - S.Φ (S.p (i + S.k - 1))) = ε * cross2 dz dprev := by
        have h1 : S.Φ (S.p i + ε • z) - S.Φ (S.p (i + S.k - 1)) = (ε : ℂ) * dz - dprev := by
          rw [← hΦ_eps]; simp only [dprev]; ring
        have h2 : S.Φ (S.p i) - S.Φ (S.p (i + S.k - 1)) = -dprev := by simp only [dprev]; ring
        rw [h1, h2]; simp only [cross2, Complex.sub_re, Complex.sub_im, Complex.neg_re,
          Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hrew] at hge
      have hne0 : cross2 dz dprev ≠ 0 := by
        intro h0
        obtain ⟨wi, hwiV, hwine, hwi1, hwi2⟩ := S.hsupp (i + S.k - 1)
        rw [hp_eq] at hwi2
        have hd_ne : dprev ≠ 0 := fun hd => S.p_ne_prev i (by
          rw [← S.Ψ_Φ (S.hmem (i + S.k - 1)).1.2, ← S.Ψ_Φ (S.hmem i).1.2, sub_eq_zero.mp hd])
        obtain ⟨t, ht⟩ := exists_real_smul_of_cross2_eq_zero hd_ne
          (by have : cross2 dprev ((ε : ℂ) * dz) = -(ε * cross2 dz dprev) := by simp [cross2]; ring
              rw [this, h0]; ring)
        have haff : S.p i + ε • z = (1 - t) • S.p i + t • S.p (i + S.k - 1) := by
          rw [← S.Ψ_Φ hmem_face.2, ← S.Ψ_Φ (q := (1 - t) • S.p i + t • S.p (i + S.k - 1))
            (by rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
              (S.hmem i).1.2, (S.hmem (i + S.k - 1)).1.2]; ring)]
          congr 1; rw [S.Φ_lin (1 - t) t (S.p i) (S.p (i + S.k - 1)) (by ring)]
          have : S.Φ (S.p i + ε • z) = S.Φ (S.p i) + (t : ℂ) * dprev := by
            rw [← ht, ← hΦ_eps]; ring
          rw [this]; simp only [dprev]; push_cast; ring
        have h1 := hε_strict wi hwiV hwine
        rw [haff, dotV_add_right, dotV_smul_right, dotV_smul_right, hwi1, hwi2] at h1; linarith
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right hge hε) hne0.symm
    obtain ⟨s1, s2, hs1, hs2, hdz_eq⟩ := hcone_iff.mpr ⟨hc1, hc2⟩
    exact ⟨s1, s2, hs1, hs2, (hdz_iff s1 s2).mpr hdz_eq⟩
  · rintro ⟨s1, s2, hs1, hs2, hz_eq⟩ w hw hne
    have hwV : w ∈ C.V := (Finset.mem_filter.mp hw).1
    have hw1 : dotV (C.a w) (S.p i) = 1 := (Finset.mem_filter.mp hw).2
    have h1 : dotV (C.a w) (S.p (i + S.k - 1) - S.p i) ≤ 0 := by
      rw [dotV_sub_right, hw1]; linarith [(S.hmem (i + S.k - 1)).1.1 w hwV]
    have h2 : dotV (C.a w) (S.p (i + 1) - S.p i) ≤ 0 := by
      rw [dotV_sub_right, hw1]; linarith [(S.hmem (i + 1)).1.1 w hwV]
    have hlt0 : dotV (C.a w) z < 0 := by
      rw [hz_eq, dotV_add_right, dotV_smul_right, dotV_smul_right]
      have hle0 : s1 * dotV (C.a w) (S.p (i + S.k - 1) - S.p i) +
          s2 * dotV (C.a w) (S.p (i + 1) - S.p i) ≤ 0 := by nlinarith
      refine lt_of_le_of_ne hle0 fun heq0 => ?_
      have hb1 : dotV (C.a w) (S.p (i + S.k - 1) - S.p i) = 0 := by nlinarith
      have hb2 : dotV (C.a w) (S.p (i + 1) - S.p i) = 0 := by nlinarith
      have hcw_lt : dotV (C.a w) (C.center v) < 1 := C.center_strict S.hv hwV hne.symm
      have hcram := cross2_cramer dnext dprev (-S.Φ (S.p i))
      set t1 := cross2 dnext (-S.Φ (S.p i)) / cross2 dnext dprev
      set t2 := cross2 (-S.Φ (S.p i)) dprev / cross2 dnext dprev
      have hce : C.center v - S.p i = t1 • (S.p (i + S.k - 1) - S.p i) + t2 • (S.p (i + 1) - S.p i) := by
        have hdiv := congrArg (fun x : ℂ => ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * x) hcram
        simp only [Complex.real_smul] at hdiv
        have h_lhs : ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * (↑(cross2 dnext dprev) * (-S.Φ (S.p i))) = -S.Φ (S.p i) := by
          rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hcnr.ne', Complex.ofReal_one, one_mul]
        change ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * (↑(cross2 dnext dprev) * (-S.Φ (S.p i))) = _ at hdiv
        rw [h_lhs] at hdiv
        have hφ : S.Φ (C.center v) - S.Φ (S.p i) = (t1 : ℂ) * dprev + (t2 : ℂ) * dnext := by
          rw [S.Φ_center, zero_sub, hdiv]
          simp only [t1, t2, cross2]; push_cast; ring
        rw [S.diff_eq_Φ (C.center_mem_face S.hv).2 (S.hmem i).1.2,
          S.diff_eq_Φ (S.hmem (i + S.k - 1)).1.2 (S.hmem i).1.2,
          S.diff_eq_Φ (S.hmem (i + 1)).1.2 (S.hmem i).1.2, hφ]
        simp only [dprev, dnext, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; module
      have hdot0 : dotV (C.a w) (C.center v - S.p i) = 0 := by
        rw [hce, dotV_add_right, dotV_smul_right, dotV_smul_right, hb1, hb2]; ring
      rw [dotV_sub_right, hw1] at hdot0; linarith
    rw [hzw_eq w hw] at hlt0; linarith

lemma wedge_split (i : ℕ) :
    Disjoint (affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), C.u v})
      (affGt ({0, S.p i} : Set V3) {C.u v, S.p (i + 1)}) ∧
    affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), C.u v} ⊆
      affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)} ∧
    affGt ({0, S.p i} : Set V3) {C.u v, S.p (i + 1)} ⊆
      affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)} ∧
    (∀ y ∈ affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), S.p (i + 1)},
      dotV (crossV (S.p i) (C.u v)) y ≠ 0 →
      y ∈ affGt ({0, S.p i} : Set V3) {S.p (i + S.k - 1), C.u v} ∨
      y ∈ affGt ({0, S.p i} : Set V3) {C.u v, S.p (i + 1)}) := by
  rw [S.affGt_u_eq_center_r i (S.hmem (i + S.k - 1)).1.2 (S.p_ne_prev i),
    S.affGt_u_eq_center_l i (S.hmem (i + 1)).1.2 (S.p_ne_next i)]
  set dprev := S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i)
  set dnext := S.Φ (S.p (i + 1)) - S.Φ (S.p i)
  set dcen := S.Φ (C.center v) - S.Φ (S.p i)
  have hcnr : 0 < cross2 dnext dprev := S.corner_pos i
  have h01 : 0 < cross2 dcen dprev := by
    have h := S.hcross_pos (i + S.k - 1)
    change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at h
    rw [S.p_prev_succ i] at h
    have heq : cross2 dcen dprev = cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p i)) := by
      simp only [dcen, dprev, S.Φ_center, cross2, Complex.sub_re, Complex.sub_im,
        Complex.zero_re, Complex.zero_im]; ring
    linarith
  have h12 : 0 < cross2 dnext dcen := by
    have h : 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) := S.hcross_pos i
    have heq : cross2 dnext dcen = cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) := by
      simp only [dcen, dnext, S.Φ_center, cross2, Complex.sub_re, Complex.sub_im,
        Complex.zero_re, Complex.zero_im]; ring
    linarith
  have hcen_comb : ∃ a1 a2 : ℝ, 0 < a1 ∧ 0 < a2 ∧
      C.center v - S.p i = a1 • (S.p (i + S.k - 1) - S.p i) + a2 • (S.p (i + 1) - S.p i) := by
    have hcram := cross2_cramer dnext dprev dcen
    set a1 := cross2 dnext dcen / cross2 dnext dprev
    set a2 := cross2 dcen dprev / cross2 dnext dprev
    refine ⟨a1, a2, div_pos h12 hcnr, div_pos h01 hcnr, ?_⟩
    have hdiv := congrArg (fun x : ℂ => ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * x) hcram
    simp only [Complex.real_smul] at hdiv
    have h_lhs : ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * (↑(cross2 dnext dprev) * dcen) = dcen := by
      rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hcnr.ne', Complex.ofReal_one, one_mul]
    change ((cross2 dnext dprev : ℝ)⁻¹ : ℂ) * (↑(cross2 dnext dprev) * dcen) = _ at hdiv
    rw [h_lhs] at hdiv
    have hφ : dcen = (a1 : ℂ) * dprev + (a2 : ℂ) * dnext := by
      rw [hdiv]; simp only [a1, a2, cross2]; push_cast; ring
    rw [S.diff_eq_Φ (C.center_mem_face S.hv).2 (S.hmem i).1.2,
      S.diff_eq_Φ (S.hmem (i + S.k - 1)).1.2 (S.hmem i).1.2,
      S.diff_eq_Φ (S.hmem (i + 1)).1.2 (S.hmem i).1.2]
    change dcen.re • S.e1 + dcen.im • S.e2 =
      a1 • (dprev.re • S.e1 + dprev.im • S.e2) + a2 • (dnext.re • S.e1 + dnext.im • S.e2)
    rw [hφ]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]; module
  obtain ⟨a1, a2, ha1, ha2, hcen_eq⟩ := hcen_comb
  have hsign_prev : 0 < dotV (crossV (S.p i) (C.u v)) (S.p (i + S.k - 1) - S.p i) := by
    rw [dotV_sub_right, crossV_dot_self_left, sub_zero,
      crossV_anticomm (S.p i) (C.u v), dotV_neg_left,
      S.det_eq (S.hmem i).1.2 (S.hmem (i + S.k - 1)).1.2]
    have h := S.hcross_pos (i + S.k - 1)
    change 0 < cross2 (S.Φ (S.p (i + S.k - 1))) (S.Φ (S.p (i + S.k - 1 + 1))) at h
    rw [S.p_prev_succ i] at h
    simp only [cross2] at h ⊢; linarith
  have hsign_next : dotV (crossV (S.p i) (C.u v)) (S.p (i + 1) - S.p i) < 0 := by
    rw [dotV_sub_right, crossV_dot_self_left, sub_zero,
      crossV_anticomm (S.p i) (C.u v), dotV_neg_left,
      S.det_eq (S.hmem i).1.2 (S.hmem (i + 1)).1.2]
    have h : 0 < cross2 (S.Φ (S.p i)) (S.Φ (S.p (i + 1))) := S.hcross_pos i
    linarith
  have hsign_cen : dotV (crossV (S.p i) (C.u v)) (C.center v - S.p i) = 0 := by
    rw [dotV_sub_right, crossV_dot_self_left, sub_zero, center, dotV_smul_right,
      crossV_dot_self_right, mul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro y hy1 hy2
    obtain ⟨s1, s2, hs1, -, heq1⟩ := (S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (C.center_mem_face S.hv).2
      (S.p_ne_prev i) (S.center_ne_p i) y).mp hy1
    obtain ⟨t1, t2, -, ht2, heq2⟩ := (S.affGt_char i (C.center_mem_face S.hv).2 (S.hmem (i + 1)).1.2
      (S.center_ne_p i) (S.p_ne_next i) y).mp hy2
    have hv1 : 0 < dotV (crossV (S.p i) (C.u v)) (y - dotV (C.a v) y • S.p i) := by
      rw [heq1, dotV_add_right, dotV_smul_right, dotV_smul_right, hsign_cen, mul_zero, add_zero]
      exact mul_pos hs1 hsign_prev
    have hv2 : dotV (crossV (S.p i) (C.u v)) (y - dotV (C.a v) y • S.p i) < 0 := by
      rw [heq2, dotV_add_right, dotV_smul_right, dotV_smul_right, hsign_cen, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg ht2 hsign_next
    linarith
  · intro y hy
    obtain ⟨s1, s2, hs1, hs2, heq⟩ := (S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (C.center_mem_face S.hv).2
      (S.p_ne_prev i) (S.center_ne_p i) y).mp hy
    rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2 (S.p_ne_prev i) (S.p_ne_next i)]
    refine ⟨s1 + s2 * a1, s2 * a2, by nlinarith, mul_pos hs2 ha2, ?_⟩
    rw [heq, hcen_eq]; module
  · intro y hy
    obtain ⟨s1, s2, hs1, hs2, heq⟩ := (S.affGt_char i (C.center_mem_face S.hv).2 (S.hmem (i + 1)).1.2
      (S.center_ne_p i) (S.p_ne_next i) y).mp hy
    rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2 (S.p_ne_prev i) (S.p_ne_next i)]
    refine ⟨s1 * a1, s1 * a2 + s2, mul_pos hs1 ha1, by nlinarith, ?_⟩
    rw [heq, hcen_eq]; module
  · intro y hy hne0
    obtain ⟨s1, s2, hs1, hs2, heq⟩ := (S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2
      (S.p_ne_prev i) (S.p_ne_next i) y).mp hy
    have hdot_y : dotV (crossV (S.p i) (C.u v)) y =
        s1 * dotV (crossV (S.p i) (C.u v)) (S.p (i + S.k - 1) - S.p i) +
        s2 * dotV (crossV (S.p i) (C.u v)) (S.p (i + 1) - S.p i) := by
      have h := congrArg (fun x => dotV (crossV (S.p i) (C.u v)) x) heq
      conv_lhs at h => rw [dotV_sub_right, dotV_smul_right, crossV_dot_self_left, mul_zero, sub_zero]
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right] at h
      exact h
    have hratio : a1 * dotV (crossV (S.p i) (C.u v)) (S.p (i + S.k - 1) - S.p i) +
        a2 * dotV (crossV (S.p i) (C.u v)) (S.p (i + 1) - S.p i) = 0 := by
      have h := congrArg (fun x => dotV (crossV (S.p i) (C.u v)) x) hcen_eq
      rw [hsign_cen, dotV_add_right, dotV_smul_right, dotV_smul_right] at h
      exact h.symm
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · right
      rw [S.affGt_char i (C.center_mem_face S.hv).2 (S.hmem (i + 1)).1.2 (S.center_ne_p i) (S.p_ne_next i)]
      refine ⟨s1 / a1, s2 - s1 * a2 / a1, div_pos hs1 ha1, ?_, ?_⟩
      · have hkey : s1 * a2 < s2 * a1 := by nlinarith [hdot_y, hratio, hsign_prev, hsign_next]
        rw [sub_pos, div_lt_iff₀ ha1]; exact hkey
      · rw [heq, hcen_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha1.ne']
        have hmul : (s1 / a1) * a2 = s1 * a2 / a1 := by ring
        rw [hmul]; module
    · left
      rw [S.affGt_char i (S.hmem (i + S.k - 1)).1.2 (C.center_mem_face S.hv).2 (S.p_ne_prev i) (S.center_ne_p i)]
      refine ⟨s1 - s2 * a1 / a2, s2 / a2, ?_, div_pos hs2 ha2, ?_⟩
      · have hkey : s2 * a1 < s1 * a2 := by nlinarith [hdot_y, hratio, hsign_prev, hsign_next]
        rw [sub_pos, div_lt_iff₀ ha2]; exact hkey
      · rw [heq, hcen_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ ha2.ne']
        have hmul : (s2 / a2) * a1 = s2 * a1 / a2 := by ring
        rw [hmul]; module

lemma notcop_prev (i : ℕ) : ¬ Coplanar ({0, S.p i, S.p (i + S.k - 1), C.u v} : Set V3) := by
  have hdet1 : 0 < dotV (crossV (C.u v) (S.p (i + S.k - 1))) (S.p i) := by
    have h := S.hdet (i + S.k - 1); rwa [S.p_prev_succ i] at h
  have hdet2 : dotV (crossV (S.p i) (S.p (i + S.k - 1))) (C.u v) ≠ 0 := by
    rw [crossV_anticomm, dotV_neg_left, crossV_dot_cycle (S.p (i + S.k - 1)) (S.p i) (C.u v),
      crossV_dot_cycle (S.p i) (C.u v) (S.p (i + S.k - 1))]; linarith
  exact not_coplanar_of_triple_ne_zero hdet2

lemma notcop_next (i : ℕ) : ¬ Coplanar ({0, S.p i, C.u v, S.p (i + 1)} : Set V3) := by
  have hdet2 : dotV (crossV (S.p i) (C.u v)) (S.p (i + 1)) ≠ 0 := by
    rw [crossV_anticomm, dotV_neg_left]; linarith [S.hdet i]
  exact not_coplanar_of_triple_ne_zero hdet2

lemma notcop_full (i : ℕ) : ¬ Coplanar ({0, S.p i, S.p (i + S.k - 1), S.p (i + 1)} : Set V3) := by
  have htri : dotV (crossV (S.p i) (S.p (i + S.k - 1))) (S.p (i + 1)) =
      -(Real.cos (C.theta v) * cross2 (S.Φ (S.p (i + 1)) - S.Φ (S.p i))
        (S.Φ (S.p (i + S.k - 1)) - S.Φ (S.p i))) := by
    rw [S.triple_eq (S.hmem i).1.2 (S.hmem (i + S.k - 1)).1.2 (S.hmem (i + 1)).1.2]
    simp only [cross2]; ring
  exact not_coplanar_of_triple_ne_zero (by rw [htri]; linarith [mul_pos (C.cos_pos S.hv) (S.corner_pos i)])

end FaceSetup

/-- Complete `FacePoly C v` structure for every `v ∈ C.V`. -/
theorem exists_facePoly (C : CapConfig) (v : V3) (hv : v ∈ C.V) : Nonempty (C.FacePoly v) := by
  obtain ⟨S⟩ := C.exists_faceSetup v hv
  exact ⟨{
    k := S.k, hk := S.hk, hk_eq := S.hk_eq, p := S.p, hper := S.hper, hmem := S.hmem,
    hinj := S.hinj, hsurj := S.hsurj, hdet := S.hdet, hsupp := S.hsupp,
    htri_sub := S.tri_sub, htri_disj := S.tri_disj, hcover := S.tri_cover,
    hangle_sum := S.angle_sum, hwedge_eq := S.wedge_eq, hwedge_split := S.wedge_split,
    hnotcop_prev := S.notcop_prev, hnotcop_next := S.notcop_next, hnotcop_full := S.notcop_full
  }⟩

end CapConfig
end Kepler.Text.CountSpheres
