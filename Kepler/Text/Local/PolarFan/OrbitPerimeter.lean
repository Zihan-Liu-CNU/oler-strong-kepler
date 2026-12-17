/-
Kepler.Text.Local.PolarFan.OrbitPerimeter — Local-fan orbit & `fanPerimeter`
infrastructure extracted during `LocalAuto7.lean` retirement (B4b-Phase1).

HOL provenance: `scripts/local/polar_fan.hl` (orbit cycle, `fan_perimeter`,
`FAN_PERIMETER_INVARIANT`, `FAN_PERIMETER`, `CARD V ≤ 2` bound, plus
`ANGLES_ADD_AFF_GE`, `SIN_AZIM_MUTUAL_CROSS`, `RHO_NODE1_INJECTIVE`,
`GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Geom.Aff
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Local.Scs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Fan.AzimBridge
public import Kepler.Text.Local.LocalFan.LunarAngleMono
public import Kepler.Text.Local.AzimDihBridge
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Kepler.Text.Local.PolarFan.OrbitPerimeter

Local-fan orbit cycle, `fanPerimeter` invariance, azimuth-angle collinearity
lemmas, and `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`.

HOL provenance: `local/polar_fan.hl`.
-/

@[expose] public section

set_option maxHeartbeats 5000000
attribute [local instance 2000] instDecidableEqProd

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

theorem coe_cross3P (a b : V3) :
    ((cross3 a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) :=
  rfl

/-- Canonical dot on `V3` (both arguments coerced whole to the
`Fin 3 → ℝ` identification); module-internal carrier keeping coercion
forms stable under `rw` (HOL `x dot y`). -/
@[reducible] private def dotV (x y : V3) : ℝ := ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((y : V3) : Fin 3 → ℝ)

theorem coe_smulP (t : ℝ) (a : V3) : ((t • a : V3) : Fin 3 → ℝ) = t • ((a : V3) : Fin 3 → ℝ) := rfl

theorem coe_subP (a b : V3) : ((a - b : V3) : Fin 3 → ℝ) = ((a : V3) : Fin 3 → ℝ) - ((b : V3) : Fin 3 → ℝ) := rfl

theorem coe_zeroV : ((0 : V3) : Fin 3 → ℝ) = 0 := rfl

theorem smul_dotP (t : ℝ) (a b : Fin 3 → ℝ) :
    (t • a) ⬝ᵥ b = t * (a ⬝ᵥ b) := smul_dotProduct t a b

private theorem dot_smulP (a : Fin 3 → ℝ) (t : ℝ) (b : Fin 3 → ℝ) :
    a ⬝ᵥ (t • b) = t * (a ⬝ᵥ b) := dotProduct_smul t a b

theorem p7w_dot_coe {x y : V3} :
    x ⬝ᵥ y = ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((y : V3) : Fin 3 → ℝ) := by
  have h1 : x = WithLp.toLp 2 ((x : V3) : Fin 3 → ℝ) := (WithLp.toLp_ofLp 2 x).symm
  rw [h1, dot_toLp]

theorem p7w_v3_eq {x y : V3}
    (h : ((x : V3) : Fin 3 → ℝ) = ((y : V3) : Fin 3 → ℝ)) : x = y := by
  calc x = WithLp.toLp 2 ((x : V3) : Fin 3 → ℝ) := (WithLp.toLp_ofLp 2 x).symm
    _ = WithLp.toLp 2 ((y : V3) : Fin 3 → ℝ) := by rw [h]
    _ = y := WithLp.toLp_ofLp 2 y

private theorem p7w_col_122 (x y : V3) : Collinear3 x y y := by
  by_cases h : y = x
  · exact collinear3_of_eq h
  · exact (collinear3_iff_smul h).mpr ⟨1, by simp⟩

theorem p7w_col_131 (x y : V3) : Collinear3 x y x := by
  by_cases h : y = x
  · exact collinear3_of_eq h
  · exact (collinear3_iff_smul h).mpr ⟨0, by simp⟩

private theorem p7w_ncol_ne12 {a b c : V3} (h : ¬ Collinear3 a b c) : a ≠ b :=
  fun he => h (by rw [he]; exact collinear3_of_eq rfl)

private theorem p7w_ncol_ne13 {a b c : V3} (h : ¬ Collinear3 a b c) : a ≠ c :=
  fun he => h (by rw [he]; exact p7w_col_131 c b)

private theorem p7w_ncol_ne23 {a b c : V3} (h : ¬ Collinear3 a b c) : b ≠ c :=
  fun he => h (by rw [he]; exact p7w_col_122 a c)

private theorem p7w_vadd_eq_add (v p : V3) : v +ᵥ p = v + p := rfl

private theorem p7w_collinear_translate (t : V3) (s : Set V3) :
    Collinear ℝ ((fun z : V3 => z + t) '' s) ↔ Collinear ℝ s := by
  constructor
  · intro hcol
    obtain ⟨p₀, vec, hall⟩ :=
      (collinear_iff_exists_forall_eq_smul_vadd ((fun z : V3 => z + t) '' s)).mp hcol
    refine (collinear_iff_exists_forall_eq_smul_vadd s).mpr ⟨p₀ - t, vec, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := hall (p + t) (Set.mem_image_of_mem _ hp)
    rw [p7w_vadd_eq_add] at hr
    refine ⟨r, ?_⟩
    show p = r • vec + (p₀ - t)
    have hp2 : p = (p + t) - t := by abel
    rw [hp2, hr]
    abel
  · intro hcol
    obtain ⟨p₀, vec, hall⟩ := (collinear_iff_exists_forall_eq_smul_vadd s).mp hcol
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p₀ + t, vec, fun p' hp' => ?_⟩
    obtain ⟨p, hp, hp'eq⟩ := hp'
    obtain ⟨r, hr⟩ := hall p hp
    rw [p7w_vadd_eq_add] at hr
    have hp't : p' = p + t := hp'eq.symm
    refine ⟨r, ?_⟩
    show p' = r • vec + (p₀ + t)
    rw [hp't, hr]
    abel

private theorem p7w_collinear3_translate (t : V3) (v w w1 : V3) :
    Collinear3 (v + t) (w + t) (w1 + t) ↔ Collinear3 v w w1 := by
  unfold Collinear3
  have himg : ({v + t, w + t, w1 + t} : Set V3)
      = (fun z : V3 => z + t) '' ({v, w, w1} : Set V3) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro h
      obtain h | h | h := h
      · exact ⟨v, Or.inl rfl, h.symm⟩
      · exact ⟨w, Or.inr (Or.inl rfl), h.symm⟩
      · exact ⟨w1, Or.inr (Or.inr rfl), h.symm⟩
    · rintro ⟨x, hx, hx'⟩
      have hzx : z = x + t := by rw [← hx']
      rcases hx with rfl | rfl | rfl
      · exact Or.inl hzx
      · exact Or.inr (Or.inl hzx)
      · exact Or.inr (Or.inr hzx)
  rw [himg]
  exact p7w_collinear_translate t _

private theorem p7w_azimSpec_translate (t : V3) (v w w1 w2 : V3) (θ : ℝ) :
    AzimSpec (v + t) (w + t) (w1 + t) (w2 + t) θ ↔ AzimSpec v w w1 w2 θ := by
  have hab : ((w + t) - (v + t) : V3) = w - v := by abel
  have he1 : ((w1 + t) - (v + t) : V3) = w1 - v := by abel
  have he2 : ((w2 + t) - (v + t) : V3) = w2 - v := by abel
  have hdist : dist (w + t) (v + t) = dist w v := by
    rw [dist_eq_norm, dist_eq_norm, hab]
  constructor
  · rintro ⟨h0, h2π, hk1, hk2, hframe⟩
    refine ⟨h0, h2π, hk1, hk2, fun e1 e2 e3 he hax hwv => ?_⟩
    obtain ⟨psi, r1, r2, hre1, hre2, hr1, hr2⟩ :=
      hframe e1 e2 e3 he (by rw [hab, hdist]; exact hax)
        (fun hne => hwv (add_right_cancel hne))
    rw [he1, hab] at hre1
    rw [he2, hab] at hre2
    exact ⟨psi, r1, r2, hre1, hre2, hr1, hr2⟩
  · rintro ⟨h0, h2π, hk1, hk2, hframe⟩
    refine ⟨h0, h2π, hk1, hk2, fun e1 e2 e3 he hax hwv => ?_⟩
    have hax' : (w - v : V3) = dist w v • e3 := by rw [← hab, ← hdist]; exact hax
    have hwv' : w ≠ v := fun he => hwv (by rw [he])
    obtain ⟨psi, r1, r2, hre1, hre2, hr1, hr2⟩ := hframe e1 e2 e3 he hax' hwv'
    rw [← he1, ← hab] at hre1
    rw [← he2, ← hab] at hre2
    exact ⟨psi, r1, r2, hre1, hre2, hr1, hr2⟩

private theorem p7w_azim_translate (t : V3) (v w w1 w2 : V3) :
    azim (v + t) (w + t) (w1 + t) (w2 + t) = azim v w w1 w2 := by
  unfold azim
  by_cases hcol : Collinear3 (v + t) (w + t) (w1 + t) ∨ Collinear3 (v + t) (w + t) (w2 + t)
  · have h1 : Collinear3 v w w1 ∨ Collinear3 v w w2 := by
      rcases hcol with h | h
      · exact Or.inl ((p7w_collinear3_translate t v w w1).mp h)
      · exact Or.inr ((p7w_collinear3_translate t v w w2).mp h)
    rw [if_pos h1, if_pos hcol]
  · have h1 : ¬ (Collinear3 v w w1 ∨ Collinear3 v w w2) := by
      intro hc
      apply hcol
      rcases hc with h | h
      · exact Or.inl ((p7w_collinear3_translate t v w w1).mpr h)
      · exact Or.inr ((p7w_collinear3_translate t v w w2).mpr h)
    rw [if_neg h1, if_neg hcol]
    have hpredeq : AzimSpec (v + t) (w + t) (w1 + t) (w2 + t) = AzimSpec v w w1 w2 :=
      funext fun θ => propext (p7w_azimSpec_translate t v w w1 w2 θ)
    rw [hpredeq]

private theorem p7w_azim_sin_zero {v w w1 w2 : V3}
    (h : Real.sin (azim v w w1 w2) = 0) : azim v w w1 w2 = 0 ∨ azim v w w1 w2 = Real.pi := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hm0 : (0:ℤ) ≤ m := by
    by_contra hcon
    push_neg at hcon
    have hmle : ((m:ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : (m : ℤ) ≤ -1)
    have hθ : azim v w w1 w2 < 0 := by rw [← hm]; nlinarith [hmle, hpi]
    exact absurd (azim_nonneg v w w1 w2) (not_le.mpr hθ)
  have hm2 : m < 2 := by
    by_contra hcon
    push_neg at hcon
    have hmge : (2:ℝ) ≤ ((m:ℤ) : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) ≤ m)
    have hθ : 2 * Real.pi ≤ azim v w w1 w2 := by rw [← hm]; nlinarith [hmge, hpi]
    exact absurd hθ (not_le.mpr (azim_lt_two_pi v w w1 w2))
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact Or.inl (by rw [← hm]; push_cast; norm_num)
  · exact Or.inr (by rw [← hm]; push_cast; norm_num)

private theorem p7w_cross3_zero_left (v : V3) : cross3 (0:V3) v = 0 := by
  refine p7w_v3_eq ?_
  rw [coe_cross3P, coe_zeroV]
  ext i
  fin_cases i <;> simp [cross_apply]

private theorem p7w_cross3_smul_right_self (u : V3) (c : ℝ) : cross3 u (c • u) = 0 := by
  refine p7w_v3_eq ?_
  rw [coe_cross3P, coe_smulP, coe_zeroV]
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

theorem DIHV_ARCV {e u v w : V3} (h1 : (e - u) ⬝ᵥ (v - u) = 0)
    (h2 : (e - u) ⬝ᵥ (w - u) = 0) (he : e ≠ u) : dihV u e v w = arcV u v w := by
  have hcn : 0 < ‖(e - u : V3)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hc : 0 < dotV (e - u) (e - u) := by
    rw [show dotV (e - u) (e - u)
          = ‖(e - u : V3)‖ ^ 2 from (norm_sq_eq_dot (e - u : V3)).symm]
    exact pow_pos hcn 2
  have h1' : dotV (v - u) (e - u) = 0 := by
    show ((v - u : V3) : Fin 3 → ℝ) ⬝ᵥ ((e - u : V3) : Fin 3 → ℝ) = 0
    rw [dotProduct_comm]
    exact h1
  have h2' : dotV (w - u) (e - u) = 0 := by
    show ((w - u : V3) : Fin 3 → ℝ) ⬝ᵥ ((e - u : V3) : Fin 3 → ℝ) = 0
    rw [dotProduct_comm]
    exact h2
  unfold dihV
  dsimp only
  show arcV 0 (dotV (e - u) (e - u) • (v - u) - dotV (v - u) (e - u) • (e - u))
           (dotV (e - u) (e - u) • (w - u) - dotV (w - u) (e - u) • (e - u))
      = arcV u v w
  rw [h1', h2', zero_smul, sub_zero]
  simp only [arcV, coe_zeroV, coe_smulP, coe_subP, sub_zero, dist_eq_norm, norm_smul,
    Real.norm_eq_abs, abs_of_pos hc, smul_dotP, dot_smulP]
  by_cases ha : v - u = 0
  · rw [ha]; simp
  by_cases hb : w - u = 0
  · rw [hb]; simp
  · have hna : ‖(v - u : V3)‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hnb : ‖(w - u : V3)‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have hcne : dotV (e - u) (e - u) ≠ 0 := ne_of_gt hc
    refine congrArg Real.arccos ?_
    field_simp

theorem AZIM_ARCV {e u v w : V3} (h1 : (e - u) ⬝ᵥ (v - u) = 0)
    (h2 : (e - u) ⬝ᵥ (w - u) = 0) (h3 : ¬ Collinear3 u e v) (h4 : ¬ Collinear3 u e w)
    (hπ : azim u e v w ≤ Real.pi) : azim u e v w = arcV u v w := by
  have hne : e ≠ u := fun h => h3 (collinear3_of_eq h)
  rw [← DIHV_ARCV h1 h2 hne]
  exact AZIM_DIHV_SAME_STRONG h3 h4 hπ

/-- HOL `COLLINEAR_AZIM_0_OR_PI`: if `{u, v, w}` is collinear, then `azim u e v w` is either `0` or `π`. -/
theorem COLLINEAR_AZIM_0_OR_PI (u e v w : V3) (hcol : Collinear ℝ ({u, v, w} : Set V3)) :
    azim u e v w = 0 ∨ azim u e v w = Real.pi := by
  by_cases h1 : Collinear3 u e v
  · left; unfold azim; rw [if_pos (Or.inl h1)]
  by_cases h2 : Collinear3 u e w
  · left; unfold azim; rw [if_pos (Or.inr h2)]
  have hae : u ≠ e := p7w_ncol_ne12 h1
  have huv : u ≠ v := p7w_ncol_ne13 h1
  have hwu : w ≠ u := Ne.symm (p7w_ncol_ne13 h2)
  have hwe : w ≠ e := Ne.symm (p7w_ncol_ne23 h2)
  obtain ⟨c, hwc⟩ := (collinear3_iff_smul (Ne.symm huv)).mp hcol
  have hne0 : c ≠ 0 := by
    intro h0
    apply h2
    rw [h0, zero_smul] at hwc
    rw [sub_eq_zero.mp hwc]
    exact p7w_col_131 u e
  rcases lt_trichotomy c 0 with hcn | hcz | hcp
  · -- c < 0：azim = π
    right
    have htr : azim (0:V3) (e - u) (v - u) (w - u) = azim u e v w := by
      have h := p7w_azim_translate (-u) u e v w
      rw [show u + -u = (0:V3) from by abel, show e + -u = e - u from by abel,
        show v + -u = v - u from by abel, show w + -u = w - u from by abel] at h
      exact h
    have hnc1 : ¬ Collinear3 (0:V3) (e - u) (v - u) := by
      intro hcc
      obtain ⟨κ, hκ⟩ :=
        (collinear3_iff_smul (sub_ne_zero.mpr (Ne.symm hae))).mp hcc
      rw [sub_zero, sub_zero] at hκ
      exact h1 ((collinear3_iff_smul (Ne.symm hae)).mpr ⟨κ, hκ⟩)
    have hnc2 : ¬ Collinear3 (0:V3) (e - u) (w - u) := by
      intro hcc
      obtain ⟨κ, hκ⟩ :=
        (collinear3_iff_smul (sub_ne_zero.mpr (Ne.symm hae))).mp hcc
      rw [sub_zero, sub_zero] at hκ
      exact h2 ((collinear3_iff_smul (Ne.symm hae)).mpr ⟨κ, hκ⟩)
    have hzsin : Real.sin (azim (0:V3) (e - u) (v - u) (w - u)) = 0 := by
      obtain ⟨t, ht, hJ⟩ := JBDNJJB hnc1 hnc2
      have hdot : (crossProduct ((e - u : V3) : Fin 3 → ℝ) ((v - u : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((w - u : V3) : Fin 3 → ℝ) = 0 := by
        rw [hwc, coe_smulP, dotProduct_smul, smul_eq_mul, dotProduct_comm, dot_cross_self,
          mul_zero]
      rw [hJ, hdot, mul_zero]
    rcases p7w_azim_sin_zero hzsin with h0 | hpi
    · exfalso
      have hvg : v ∈ affGt {u, e} {w} :=
        (azim_eq_zero_iff h1 h2).mp (by rw [← htr]; exact h0)
      obtain ⟨c', hc'pos, h, heq⟩ := (affGt_pair_iff hae hwu hwe).mp hvg
      rw [hwc, smul_smul] at heq
      have hcomb : (1 - c' * c) • (v - u) = h • (e - u) := by
        rw [sub_smul, one_smul]
        nth_rewrite 1 [heq]
        abel
      rcases eq_or_ne h 0 with hh0 | hhne
      · rw [hh0, zero_smul] at hcomb
        rcases smul_eq_zero.mp hcomb with h2' | h2'
        · have hc'c : c' * c = 1 := by linarith
          nlinarith [hc'pos, hcn]
        · exact huv (sub_eq_zero.mp h2').symm
      · rcases eq_or_ne (1 - c' * c) 0 with hk0 | hkne
        · rw [hk0, zero_smul] at hcomb
          rcases smul_eq_zero.mp hcomb.symm with h2' | h2'
          · exact hhne h2'
          · exact hae (sub_eq_zero.mp h2').symm
        · have hpar : v - u = ((1 - c' * c)⁻¹ * h) • (e - u) := by
            refine (smul_right_injective V3 hkne) ?_
            show (1 - c' * c) • (v - u)
                = (1 - c' * c) • (((1 - c' * c)⁻¹ * h) • (e - u))
            rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hkne, one_mul, hcomb]
          exact h1 ((collinear3_iff_smul (Ne.symm hae)).mpr ⟨_, hpar⟩)
    · -- hpi : azim 0 (e-u) (v-u) (w-u) = π
      rw [← htr]
      exact hpi
  · exact absurd hcz hne0
  · -- 0 < c：azim = 0
    left
    have hvg : v ∈ affGt {u, e} {w} :=
      (affGt_pair_iff hae hwu hwe).mpr ⟨1 / c, by positivity, 0, by
        rw [hwc, smul_smul, div_eq_mul_inv, one_mul, inv_mul_cancel₀ hne0,
          one_smul, zero_smul, add_zero]⟩
    exact (azim_eq_zero_iff h1 h2).mpr hvg

theorem ANGLES_ADD_AFF_GE {u v w x : V3} (hv : v ≠ u) (hw : w ≠ u) (hx : x ≠ u)
    (hmem : x ∈ affGt {u} {v, w}) :
    EuclideanGeometry.angle v u x + EuclideanGeometry.angle x u w
      = EuclideanGeometry.angle v u w := by
  by_cases hvw : v = w
  · -- degenerate: w = v, so x lies on the open ray u → v
    subst w
    have hmem1 : x ∈ affGt {u} {v} := by simpa using hmem
    obtain ⟨f, hfin, hxsum, hpos, hone⟩ := hmem1
    have hsum : ∑ z ∈ hfin.toFinset, f z = f u + f v := sum_insert_single_s hfin hv.symm
    have hsumv : ∑ z ∈ hfin.toFinset, f z • z = f u • u + f v • v :=
      sum_insert_single_v hfin hv.symm
    rw [hsum] at hone
    have hfv : 0 < f v := hpos v (by simp)
    have hxu : x - u = f v • (v - u) := by
      rw [hxsum, hsumv]
      have hfu : f u = 1 - f v := by linarith
      rw [hfu, sub_smul]
      module
    have h1 : EuclideanGeometry.angle v u x = EuclideanGeometry.angle v u v :=
      EuclideanGeometry.angle_smul_right_of_pos v hfv (by simpa [vsub_eq_sub] using hxu.symm)
    have h2 : EuclideanGeometry.angle x u v = EuclideanGeometry.angle v u v :=
      EuclideanGeometry.angle_smul_left_of_pos v hfv (by simpa [vsub_eq_sub] using hxu.symm)
    rw [h1, h2, EuclideanGeometry.angle_self_of_ne hv]
    ring
  · -- v ≠ w: extract x = u + f v • (v-u) + f w • (w-u) with positive coefficients
    obtain ⟨f, hfin, hxsum, hpos, hone⟩ := hmem
    have hsums : ∑ z ∈ hfin.toFinset, f z = f u + f v + f w :=
      sum_insert_pair_s hfin hv.symm hw.symm hvw
    have hsumv : ∑ z ∈ hfin.toFinset, f z • z = f u • u + f v • v + f w • w :=
      sum_insert_pair_v hfin hv.symm hw.symm hvw
    rw [hsums] at hone
    have hrv : 0 < f v := hpos v (by simp)
    have hsw : 0 < f w := hpos w (by simp)
    have hrs : 0 < f v + f w := add_pos hrv hsw
    have hrsne : f v + f w ≠ 0 := hrs.ne'
    have hxu : x - u = f v • (v - u) + f w • (w - u) := by
      rw [hxsum, hsumv]
      have hfu : f u = 1 - f v - f w := by linarith
      rw [hfu, sub_smul]
      module
    -- x' := u + (fv+fw)⁻¹ • (x-u) lies strictly inside the segment [v,w]
    let x' : V3 := u + (f v + f w)⁻¹ • (x - u)
    have hx'u : (f v + f w) • (x' - u) = x - u := by
      show (f v + f w) • (u + (f v + f w)⁻¹ • (x - u) - u) = x - u
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hrsne, one_smul]
    have hx'sub : x' - u =
        (f v / (f v + f w)) • (v - u) + (f w / (f v + f w)) • (w - u) := by
      show u + (f v + f w)⁻¹ • (x - u) - u = _
      rw [add_sub_cancel_left, hxu, smul_add, smul_smul, smul_smul, div_eq_inv_mul,
        div_eq_inv_mul]
    have hx'line : x' = AffineMap.lineMap v w (f w / (f v + f w)) := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      have hx' : x' = u + (x' - u) := by abel
      rw [hx', hx'sub]
      have hab : f v / (f v + f w) + f w / (f v + f w) = 1 := by
        rw [← add_div, div_self hrsne]
      have ha : f v / (f v + f w) = 1 - f w / (f v + f w) := by linarith
      rw [ha]
      module
    have hW : Wbtw ℝ v x' w := by
      rw [Wbtw, affineSegment, Set.mem_image]
      refine ⟨f w / (f v + f w), ⟨div_pos hsw hrs |>.le, ?_⟩, hx'line.symm⟩
      rw [div_le_one hrs]
      linarith
    have h1 : EuclideanGeometry.angle v u x = EuclideanGeometry.angle v u x' :=
      EuclideanGeometry.angle_smul_right_of_pos v hrs (by simpa [vsub_eq_sub] using hx'u)
    have h2 : EuclideanGeometry.angle x u w = EuclideanGeometry.angle x' u w :=
      EuclideanGeometry.angle_smul_left_of_pos w hrs (by simpa [vsub_eq_sub] using hx'u)
    calc EuclideanGeometry.angle v u x + EuclideanGeometry.angle x u w
        = EuclideanGeometry.angle v u x' + EuclideanGeometry.angle x' u w := by rw [h1, h2]
      _ = EuclideanGeometry.angle v u w :=
        EuclideanGeometry.angle_add_of_ne_of_ne hv.symm hw.symm hW

private theorem p12a_affsign_single {x u y : V3} (hxu : x ≠ u) {t1 t2 : ℝ}
    (hy : y = t1 • x + t2 • u) (hsum : t1 + t2 = 1) {sgn : ℝ → Prop} (h2 : sgn t2) :
    Affsign sgn ({x} : Set V3) ({u} : Set V3) y := by
  have hfin : (({x} : Set V3) ∪ {u}).Finite :=
    (Set.finite_singleton x).union (Set.finite_singleton u)
  have hT : hfin.toFinset = ({x, u} : Finset V3) := by
    ext w
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun w => if w = u then t2 else t1, hfin, ?_, ?_, ?_⟩
  · rw [hT, Finset.sum_insert (by simp [hxu]), Finset.sum_singleton]
    simp only [if_pos rfl, if_neg hxu, smul_zero, zero_add]
    exact hy
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    simpa using h2
  · rw [hT, Finset.sum_insert (by simp [hxu]), Finset.sum_singleton]
    simp only [if_pos rfl, if_neg hxu]
    exact hsum

private theorem p12a_smul_mem_affLt {u : V3} (hu : u ≠ 0) {t : ℝ} (ht : t < 0) :
    t • u ∈ affLt ({0} : Set V3) ({u} : Set V3) :=
  p12a_affsign_single (x := 0) (u := u) (y := t • u) (sgn := fun x => x < 0)
    (by simpa using hu.symm) (t1 := 1 - t) (t2 := t) (by simp) (by ring)
    (by simpa using ht)

private theorem p12a_affLt_coeffs {u v w : V3} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (hw : w ∈ affLt ({0, u} : Set V3) ({v} : Set V3)) :
    ∃ t1 t2 t3 : ℝ, t3 < 0 ∧ t1 + t2 + t3 = 1 ∧ w = t1 • (0 : V3) + t2 • u + t3 • v := by
  obtain ⟨f, hfin, hsum, hneg, hone⟩ := hw
  have htf : hfin.toFinset = ({0, u, v} : Finset V3) := by
    apply Finset.ext
    intro q
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨f 0, f u, f v, hneg v (by simp), ?_, ?_⟩
  · rw [htf, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton] at hone
    linarith
  · rw [htf, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton] at hsum
    rw [hsum]
    abel

private theorem p12a_affLt_of_coeffs {u v w : V3} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    {t1 t2 t3 : ℝ} (ht3 : t3 < 0) (hsum : t1 + t2 + t3 = 1)
    (hrep : w = t1 • (0 : V3) + t2 • u + t3 • v) :
    w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) := by
  have hfin : (({0, u} : Set V3) ∪ {v} : Set V3).Finite :=
    ((Set.finite_singleton u).insert 0).union (Set.finite_singleton v)
  have htf : hfin.toFinset = ({0, u, v} : Finset V3) := by
    apply Finset.ext
    intro q
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  refine ⟨fun q => if q = v then t3 else if q = u then t2 else t1, hfin, ?_, ?_, ?_⟩
  · rw [htf, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
    simp [hu0.symm, hv0.symm, huv]
    simpa using hrep
  · intro q hq
    simp only [Set.mem_singleton_iff] at hq
    subst hq
    simp [hu0.symm, hv0.symm, huv]
    exact ht3
  · rw [htf, Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
      Finset.sum_insert (by simp [huv]), Finset.sum_singleton]
    simp [hu0.symm, hv0.symm, huv]
    linarith

private theorem p12a_azim_pi_alt {u v w : V3}
    (huv : ¬ Collinear3 0 u v) (huw : ¬ Collinear3 0 u w) :
    azim 0 u v w = Real.pi ↔ w ∈ affLt ({0, u} : Set V3) ({v} : Set V3) := by
  have hu0 : u ≠ 0 := fun he => huv (by
    rw [he]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) v)
  have hv0 : v ≠ 0 := fun he => huv (by
    rw [he]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) u)
  have huvne : u ≠ v := fun he => huv (by
    rw [he]; simpa [Collinear3, Set.pair_comm] using collinear_pair ℝ (0:V3) v)
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (u - 0) (sub_ne_zero.mpr hu0)
  have hax : (u - 0 : V3) = dist u 0 • e3 := by rw [dist_eq_norm]; exact halign
  constructor
  · intro hpi
    have hvw : v ≠ w := by
      intro he
      rw [he, azim_self] at hpi
      exact Real.pi_pos.ne' hpi.symm
    obtain ⟨h1, h2, hframes⟩ := (azim_master (0 : V3) u v w).2.2
    obtain ⟨ψ, r1, r2, repv, repw, hr1, hr2⟩ := hframes e1 e2 e3 hon hax hu0
    have hr1' : 0 < r1 := hr1 huv
    have hr2' : 0 < r2 := hr2 huw
    rw [hpi, Real.cos_add_pi, Real.sin_add_pi] at repw
    have hkey : w - 0 = (-(r2 / r1)) • (v - 0) + (h2 + (r2 / r1) * h1) • (u - 0) := by
      rw [repv, repw]
      simp only [smul_add, smul_smul]
      have hc1 : (-(r2 / r1)) * (r1 * Real.cos ψ) = -(r2 * Real.cos ψ) := by
        field_simp
      have hc2 : (-(r2 / r1)) * (r1 * Real.sin ψ) = -(r2 * Real.sin ψ) := by
        field_simp
      have hc3 : (-(r2 / r1)) * h1 + (h2 + (r2 / r1) * h1) = h2 := by ring
      rw [hc1, hc2, ← hc3]
      module
    have hwrep : w = (-(r2 / r1)) • v + (h2 + (r2 / r1) * h1) • u := by
      simpa using hkey
    refine p12a_affLt_of_coeffs (u := u) (v := v) (w := w) hu0 hv0 huvne
      (t1 := 1 - (h2 + (r2 / r1) * h1) - (-(r2 / r1)))
      (t2 := h2 + (r2 / r1) * h1) (t3 := -(r2 / r1)) ?_ ?_ ?_
    · have : 0 < r2 / r1 := div_pos hr2' hr1'
      linarith
    · ring
    · rw [hwrep]; simp only [smul_zero, zero_add]; exact add_comm _ _
  · intro hmem
    obtain ⟨t1, t2, t3, ht3, hsum, hrep⟩ := p12a_affLt_coeffs hu0 hv0 huvne hmem
    obtain ⟨ψ, r1, r2, hr1', hr2', hzv, hzw⟩ :=
      azim_frame_spec (v := (0 : V3)) (w := u) (w1 := v) (w2 := w) huv huw hon hax hu0
    have hzu : zOf e1 e2 u = 0 := by
      simpa using zOf_axis (v := (0 : V3)) (w := u) hax hon
    have hz0 : zOf e1 e2 (0 : V3) = 0 := by simp [zOf]
    have hzlin : zOf e1 e2 (w - 0) = ((t3 : ℝ) : ℂ) * zOf e1 e2 (v - 0) := by
      have hw0 : w - 0 = t1 • (0 : V3) + t2 • u + t3 • v := by rw [sub_zero, hrep]
      rw [hw0]
      simp only [zOf_add, zOf_smul, hzu, hz0, mul_zero, add_zero, sub_zero]
      ring
    rw [hzv, hzw] at hzlin
    have hexp : Complex.exp (((ψ + azim 0 u v w : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
          * Complex.exp (((azim 0 u v w : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp] at hzlin
    have h2 : (((r2 : ℝ) : ℂ) * Complex.exp (((azim 0 u v w : ℝ) : ℂ) * Complex.I))
        * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I)
        = (((t3 * r1 : ℝ) : ℂ)) * Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := by
      push_cast
      linear_combination hzlin
    have hkey := mul_right_cancel₀ (Complex.exp_ne_zero _) h2
    have hsin : Real.sin (azim 0 u v w) = 0 := by
      have hi := congrArg Complex.im hkey
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_mul_I,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, mul_add, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re] at hi
      have h0 : r2 * Real.sin (azim 0 u v w) = 0 := by linarith [hi]
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (ne_of_gt hr2')
      · exact h
    have hcos : Real.cos (azim 0 u v w) < 0 := by
      have hr := congrArg Complex.re hkey
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_mul_I,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, mul_add, Complex.cos_ofReal_re,
        Complex.sin_ofReal_im] at hr
      have h1 : r2 * Real.cos (azim 0 u v w) = t3 * r1 := by linarith [hr]
      have : t3 * r1 < 0 := mul_neg_of_neg_of_pos ht3 hr1'
      nlinarith [hr1', hr2', h1]
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hpi0 : (0:ℝ) < Real.pi := Real.pi_pos
    have hθ0 := azim_nonneg 0 u v w
    have hθπ := azim_lt_two_pi 0 u v w
    have hn0 : 0 ≤ n := by
      by_contra hcon
      push Not at hcon
      have hnle : ((n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega)
      nlinarith
    have hn1 : n ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have hnge : (2 : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    interval_cases n
    · rw [← hn] at hcos
      norm_num at hcos
    · rw [← hn]
      push_cast
      ring

private theorem p12a_ne_zero_of_ncol {x y : V3} (h : ¬ Collinear3 (0:V3) x y) :
    x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro he
    rw [he] at h
    exact h (collinear3_of_eq rfl)
  · intro he
    apply h
    have hset : ({0, x, y} : Set V3) = ({0, x} : Set V3) := by
      rw [he]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    show Collinear ℝ ({0, x, y} : Set V3)
    rw [hset]
    exact collinear_pair ℝ (0:V3) x

private theorem affGe_1_2_0_mem {v w y : V3} (hv : v ≠ (0:V3)) (hw : w ≠ (0:V3))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : y = a • v + b • w) :
    y ∈ affGe ({0} : Set V3) {v, w} := by
  by_cases hvw : v = w
  · have hset_eq : ({v, w} : Set V3) = {v} := by rw [hvw]; simp
    rw [hset_eq]
    have hnotv : (0:V3) ∉ ({v} : Finset V3) := by simp [Ne.symm hv]
    have hfin0 : (({0} : Set V3) ∪ {v} : Set V3).Finite := Set.Finite.union (by simp) (by simp)
    have htf : hfin0.toFinset = ({0, v} : Finset V3) := by
      ext u; simp [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    refine ⟨fun u => if u = v then a + b else 1 - (a + b), hfin0, ?_, ?_, ?_⟩
    · rw [htf, Finset.sum_insert hnotv, Finset.sum_singleton]
      simp [Ne.symm hv, hy, hvw, add_smul]
    · intro u hu; simp only [Set.mem_singleton_iff] at hu; subst hu; simp; linarith
    · rw [htf, Finset.sum_insert hnotv, Finset.sum_singleton]
      simp [Ne.symm hv]
  · have hnot0 : (0:V3) ∉ insert v ({w} : Finset V3) := by simp [Ne.symm hv, Ne.symm hw]
    have hnotv : v ∉ ({w} : Finset V3) := by simp [hvw]
    have hfin0 : (({0} : Set V3) ∪ {v, w} : Set V3).Finite := Set.Finite.union (by simp) (by simp)
    have htf : hfin0.toFinset = ({0, v, w} : Finset V3) := by
      ext u; simp [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    refine ⟨fun u => if u = v then a else if u = w then b else 1 - a - b, hfin0, ?_, ?_, ?_⟩
    · rw [htf, Finset.sum_insert hnot0, Finset.sum_insert hnotv, Finset.sum_singleton]
      simp [Ne.symm hv, Ne.symm hw, Ne.symm hvw, hy]
    · intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · simp [ha]
      · simp [Ne.symm hvw, hb]
    · rw [htf, Finset.sum_insert hnot0, Finset.sum_insert hnotv, Finset.sum_singleton]
      simp [Ne.symm hv, Ne.symm hw, Ne.symm hvw]

/-- HOL `GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE`: straight azimuth `azim 0 v w u = π` and ray disjointness imply `v ∈ affGe {0} {u, w}`. -/
theorem GENERIC_LOCAL_FAN_STRAIGHT_AFF_GE (u v w : V3)
    (h1 : ¬ Collinear3 (0 : V3) v u) (h2 : ¬ Collinear3 (0 : V3) v w)
    (hπ : azim (0 : V3) v w u = Real.pi)
    (hdis : affGe ({0} : Set V3) {v, w} ∩ affLt ({0} : Set V3) {u} = ∅) :
    v ∈ affGe ({0} : Set V3) {u, w} := by
  obtain ⟨hv0, hu0⟩ := p12a_ne_zero_of_ncol h1
  obtain ⟨-, hw0⟩ := p12a_ne_zero_of_ncol h2
  have hvw : v ≠ w := by
    intro he
    apply h2
    have hset : ({0, v, w} : Set V3) = ({0, v} : Set V3) := by
      rw [he]
      ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    show Collinear ℝ ({0, v, w} : Set V3)
    rw [hset]
    exact collinear_pair ℝ (0:V3) v
  -- `AZIM_EQ_PI_ALT`（`(u,v,w) := (v,w,u)`）给出 `u ∈ affLt {0,v} {w}`
  have hmem : u ∈ affLt ({0, v} : Set V3) ({w} : Set V3) :=
    (p12a_azim_pi_alt (u := v) (v := w) (w := u) h2 h1).mp hπ
  obtain ⟨t1, t2, t3, ht3, hsum, hrep⟩ :=
    p12a_affLt_coeffs (u := v) (v := w) (w := u) hv0 hw0 hvw hmem
  have hrep' : u = t2 • v + t3 • w := by
    have h := hrep
    rw [h]
    simp only [smul_zero, zero_add]
  by_cases ht2 : 0 < t2
  · -- 好支：`v = (1/t2) • u + (−t3/t2) • w`，两系数为正
    refine affGe_1_2_0_mem hu0 hw0 (a := 1 / t2) (b := -(t3 / t2)) (by positivity) ?_ ?_
    · have : t3 / t2 < 0 := div_neg_of_neg_of_pos ht3 ht2
      linarith
    · rw [hrep', smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
        show (1 / t2) * t2 = 1 by field_simp,
        show (1 / t2) * t3 + -(t3 / t2) = 0 by field_simp; ring]
      simp
  · -- 坏支：`y = t3 • u` 落在 `affGe {0}{v,w} ∩ affLt {0}{u}`
    exfalso
    have ht2le : t2 ≤ 0 := le_of_not_gt ht2
    have hy_lt : t3 • u ∈ affLt ({0} : Set V3) ({u} : Set V3) :=
      p12a_smul_mem_affLt hu0 ht3
    have hy_ge : t3 • u ∈ affGe ({0} : Set V3) ({v, w} : Set V3) := by
      refine affGe_1_2_0_mem hv0 hw0 (a := t3 * t2) (b := t3 * t3) ?_ ?_ ?_
      · exact mul_nonneg_of_nonpos_of_nonpos ht3.le ht2le
      · exact mul_self_nonneg t3
      · rw [hrep', smul_add, smul_smul, smul_smul]
    have hbot : t3 • u ∈ affGe ({0} : Set V3) ({v, w} : Set V3) ∩
        affLt ({0} : Set V3) ({u} : Set V3) := ⟨hy_ge, hy_lt⟩
    rw [hdis] at hbot
    exact hbot

theorem p7w2_coe_darts {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E) :
    ((hypermapOfFan x V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E := by
  show ((finite_dart1_fan hfan).toFinset : Set (V3 × V3)) = dart1OfFan V E
  exact (finite_dart1_fan hfan).coe_toFinset

private theorem p7w2_apply_faceMap {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    (hypermapOfFan x V E hfan).faceMap d =
      if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
  unfold hypermapOfFan extendPerm
  simp only [Equiv.ofBijective_apply]
  unfold Kepler.Text.Fan.res
  rw [(finite_dart1_fan hfan).coe_toFinset]

private theorem p7w2_mem_dart1 {x : V3} {V : Set V3} {E : Set (Set V3)} (hfan : FAN x V E)
    {d : V3 × V3} (hd : d ∈ (hypermapOfFan x V E hfan).darts) : d ∈ dart1OfFan V E := by
  have h : d ∈ ((hypermapOfFan x V E hfan).darts : Set (V3 × V3)) := Finset.mem_coe.mpr hd
  rwa [p7w2_coe_darts hfan] at h

theorem w6a_to_p2 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : localFan_p2 V E FF :=
  localFan_p2.of_LocalFan_noIso h hedge

private theorem w6a_epsilon_fixed {α : Type*} [Nonempty α] {p : α → Prop} {a : α} (hpa : p a)
    (huniq : ∀ y, p y → y = a) : Classical.epsilon p = a := by
  by_contra hne
  exact hne (huniq _ (Classical.epsilon_spec ⟨a, hpa⟩))

private theorem w6a_period_mul {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (k : ℕ) : f^[k * q] x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hqx, ih]

theorem w6a_period_mod {α : Type*} (f : α → α) {x : α} {q : ℕ}
    (hqx : f^[q] x = x) (n : ℕ) : f^[n] x = f^[n % q] x := by
  have hsplit : n / q * q + n % q = n := Nat.div_add_mod' n q
  have hqx' : f^[q] (f^[n % q] x) = f^[n % q] x := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hqx]
  calc f^[n] x = f^[n / q * q + n % q] x := by rw [hsplit]
    _ = f^[n / q * q] (f^[n % q] x) := Function.iterate_add_apply f (n / q * q) (n % q) x
    _ = f^[n % q] x := w6a_period_mul f hqx' (n / q)

private theorem w6a_orbit_key {α : Type*} {f : α → α} {V : Set α}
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

theorem w6a_orbit_cycle {α : Type*} {f : α → α} {V : Set α}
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
    fun i j hle hij' => w6a_orbit_key horb hx hle hij'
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
      rw [← w6a_period_mod f hpx m]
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

private theorem w6a_deter {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v w : V3} (hw : (v, w) ∈ FF) : rhoNode1_p2 FF v = w := by
  have huniq : ∀ y : V3, (v, y) ∈ FF → y = w := fun y hy =>
    (congrArg Prod.snd ((WRGCVDR_BIJ h).2.1 hw hy rfl)).symm
  exact w6a_epsilon_fixed hw huniq

private theorem w6a_rho_pros_left {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {x : V3} (hx : x ∈ V) : (x, rhoNode1_p2 FF x) ∈ FF := by
  obtain ⟨-, -, hsurj⟩ := WRGCVDR_BIJ h
  obtain ⟨d, hd, hfd⟩ := hsurj hx
  have hdeq : (x, d.2) = d := Prod.ext hfd.symm rfl
  have hmemFF : (x, d.2) ∈ FF := by
    rw [hdeq]
    exact hd
  exact Classical.epsilon_spec (p := fun w => (x, w) ∈ FF) ⟨d.2, hmemFF⟩

theorem w6a_iter_rho_mem {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ i : ℕ, (rhoNode1_p2 FF)^[i] v ∈ V := by
  intro i
  have h1 : (rhoNode1_p2 FF)^[i] v ∈ orbitF_p2 (rhoNode1_p2 FF) v := ⟨i, rfl⟩
  rwa [WRGCVDR_ORBIT h v hv] at h1

theorem w6a_iter_rho_card {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    (rhoNode1_p2 FF)^[V.ncard] v = v := by
  obtain ⟨p, hp0, hpx, -, -, hcard⟩ := w6a_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) hv
  rw [hcard]
  exact hpx

private theorem w6a_vcard_pos {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) : 0 < V.ncard := by
  obtain ⟨p, hp0, -, -, -, hcard⟩ := w6a_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) hv
  rwa [hcard]

private theorem w6a_injOn_rho {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {a b : V3} (ha : a ∈ V) (hb : b ∈ V)
    (hab : rhoNode1_p2 FF a = rhoNode1_p2 FF b) : a = b := by
  have horb : ∀ x ∈ V, orbitF_p2 (rhoNode1_p2 FF) x = V :=
    fun x hx => WRGCVDR_ORBIT h x hx
  obtain ⟨p, hp0, hpx, hdis, hcover, -⟩ := w6a_orbit_cycle horb ha
  rw [← hcover] at hb
  obtain ⟨ib, hiblt, hib⟩ := hb
  by_cases hib0 : ib = 0
  · rw [hib0, Function.iterate_zero_apply] at hib
    exact hib
  · have hp1 : 1 ≤ ib := by omega
    have hap : (rhoNode1_p2 FF)^[ib + 1] a
        = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[ib] a) :=
      Function.iterate_succ_apply' _ _ _
    have hstep : rhoNode1_p2 FF a = (rhoNode1_p2 FF)^[ib + 1] a := by
      rw [hap]
      rw [← hib] at hab
      exact hab
    by_cases hlt : ib + 1 < p
    · exact absurd hstep (hdis 1 (ib + 1) (by omega) hlt)
    · have heqp : ib + 1 = p := by omega
      rw [heqp, hpx] at hstep
      have hq1 : (rhoNode1_p2 FF)^[1] a = a := hstep
      have h9 : (rhoNode1_p2 FF)^[ib] a
          = (rhoNode1_p2 FF)^[ib % 1] a := w6a_period_mod _ hq1 ib
      rw [← hib, h9, Nat.mod_one, Function.iterate_zero_apply]

private theorem w6a_ivs_eq_rho_pred {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {u : V3} (hu : u ∈ V) :
    ivsRhoNode1_p2 FF u = (rhoNode1_p2 FF)^[V.ncard - 1] u := by
  have hp0 := w6a_vcard_pos h hu
  have hzV : (rhoNode1_p2 FF)^[V.ncard - 1] u ∈ V := w6a_iter_rho_mem h hu (V.ncard - 1)
  have hru : rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] u) = u := by
    have hiter : (rhoNode1_p2 FF)^[(V.ncard - 1) + 1] u
        = rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] u) :=
      Function.iterate_succ_apply' _ _ _
    have hsum : (V.ncard - 1) + 1 = V.ncard := by omega
    rw [hsum, w6a_iter_rho_card h hu] at hiter
    exact hiter.symm
  have hpro : ((rhoNode1_p2 FF)^[V.ncard - 1] u,
      rhoNode1_p2 FF ((rhoNode1_p2 FF)^[V.ncard - 1] u)) ∈ FF :=
    w6a_rho_pros_left h hzV
  rw [hru] at hpro
  have huniq : ∀ ww : V3, (ww, u) ∈ FF → ww = (rhoNode1_p2 FF)^[V.ncard - 1] u := by
    intro ww hww
    have hwv : ww ∈ V := (WRGCVDR_BIJ h).1 hww
    have hd1 : rhoNode1_p2 FF ww = u := w6a_deter h hww
    exact w6a_injOn_rho h hwv hzV (hd1.trans hru.symm)
  exact w6a_epsilon_fixed hpro huniq

private theorem w6a_ivs_idd {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ivsRhoNode1_p2 FF (rhoNode1_p2 FF v) = v := by
  have hrV : rhoNode1_p2 FF v ∈ V := w6a_iter_rho_mem h hv 1
  have h1 := w6a_ivs_eq_rho_pred h hrV
  have hsplit := Function.iterate_add_apply (rhoNode1_p2 FF) (V.ncard - 1) 1 v
  have hone : (rhoNode1_p2 FF)^[1] v = rhoNode1_p2 FF v := rfl
  have hp0 := w6a_vcard_pos h hv
  have hsum : (V.ncard - 1) + 1 = V.ncard := by omega
  rw [hone, hsum] at hsplit
  rw [h1, ← hsplit]
  exact w6a_iter_rho_card h hv

private theorem w6a_ivs_mem {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) : ivsRhoNode1_p2 FF v ∈ V := by
  rw [w6a_ivs_eq_rho_pred h hv]
  exact w6a_iter_rho_mem h hv (V.ncard - 1)

private theorem w6a_iter_ivs_eq {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {u : V3} (hu : u ∈ V) (n : ℕ) :
    (ivsRhoNode1_p2 FF)^[n] u = (rhoNode1_p2 FF)^[n * (V.ncard - 1)] u := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hcur : (ivsRhoNode1_p2 FF)^[k] u ∈ V := by
      rw [ih]
      exact w6a_iter_rho_mem h hu (k * (V.ncard - 1))
    have hstep : (ivsRhoNode1_p2 FF)^[k + 1] u
        = ivsRhoNode1_p2 FF ((ivsRhoNode1_p2 FF)^[k] u) :=
      Function.iterate_succ_apply' _ _ _
    rw [hstep, w6a_ivs_eq_rho_pred h hcur, ih]
    rw [← Function.iterate_add_apply (rhoNode1_p2 FF) (V.ncard - 1) (k * (V.ncard - 1)) u]
    have hexp : (V.ncard - 1) + k * (V.ncard - 1) = (k + 1) * (V.ncard - 1) := by ring
    rw [hexp]

private theorem w6a_iter_ivs_rho {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ n : ℕ, (ivsRhoNode1_p2 FF)^[n] ((rhoNode1_p2 FF)^[n] v) = v := by
  intro n
  have hrnV : (rhoNode1_p2 FF)^[n] v ∈ V := w6a_iter_rho_mem h hv n
  have hshift := w6a_iter_ivs_eq h hrnV n
  rw [hshift]
  rw [← Function.iterate_add_apply (rhoNode1_p2 FF) (n * (V.ncard - 1)) n v]
  have hp0 := w6a_vcard_pos h hv
  have hp1 : (V.ncard - 1) + 1 = V.ncard := by omega
  have h2 : n * ((V.ncard - 1) + 1) = n * (V.ncard - 1) + n := by
    rw [Nat.mul_add, Nat.mul_one]
  have hmul : n * (V.ncard - 1) + n = n * V.ncard := by
    rw [← h2, hp1]
  rw [hmul]
  exact w6a_period_mul _ (w6a_iter_rho_card h hv) n

private theorem w6a_iter_rho_ivs {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) :
    ∀ n : ℕ, (rhoNode1_p2 FF)^[n] ((ivsRhoNode1_p2 FF)^[n] v) = v := by
  intro n
  have hshift := w6a_iter_ivs_eq h hv n
  rw [hshift]
  rw [← Function.iterate_add_apply (rhoNode1_p2 FF) n (n * (V.ncard - 1)) v]
  have hp0 := w6a_vcard_pos h hv
  have hp1 : (V.ncard - 1) + 1 = V.ncard := by omega
  have h2 : n * ((V.ncard - 1) + 1) = n * (V.ncard - 1) + n := by
    rw [Nat.mul_add, Nat.mul_one]
  have hmul : n + n * (V.ncard - 1) = n * V.ncard := by
    rw [Nat.add_comm, ← h2, hp1]
  rw [hmul]
  exact w6a_period_mul _ (w6a_iter_rho_card h hv) n

private theorem w6a_rho_inj {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v w : V3} (hv : v ∈ V) (hw : w ∈ V)
    (hcon : rhoNode1_p2 FF v = rhoNode1_p2 FF w) : v = w := by
  have h1 : ivsRhoNode1_p2 FF (rhoNode1_p2 FF v) = ivsRhoNode1_p2 FF (rhoNode1_p2 FF w) := by
    rw [hcon]
  rwa [w6a_ivs_idd h hv, w6a_ivs_idd h hw] at h1

private theorem w6a_orbit_index {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) {w : V3} (hw : w ∈ V) :
    ∃ i : ℕ, i < V.ncard ∧ w = (rhoNode1_p2 FF)^[i] v := by
  obtain ⟨p, hp0, hpx, -, hset, hcard⟩ :=
    w6a_orbit_cycle (fun x hx => WRGCVDR_ORBIT h x hx) hv
  have hmem : w ∈ ({(rhoNode1_p2 FF)^[n] v | n < p} : Set V3) := by rw [hset]; exact hw
  obtain ⟨n, hn, hn'⟩ := hmem
  refine ⟨n, ?_, hn'.symm⟩
  rw [hcard]
  exact hn

theorem RHO_NODE1_INJECTIVE {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    ∀ v ∈ V, ∀ w ∈ V, (rhoNode1 FF v = rhoNode1 FF w ↔ v = w) := by
  intro v hv w hw
  constructor
  · exact w6a_rho_inj (w6a_to_p2 h hedge) hv hw
  · intro he; rw [he]

theorem IVS_RHO_NODE1_IN_V {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) : ∀ v ∈ V, ivsRhoNode1 FF v ∈ V := by
  intro v hv
  exact w6a_ivs_mem (w6a_to_p2 h hedge) hv

theorem LOCAL_FAN_ORBIT_MAP_EXPLICIT_LA7 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v w : V3) (hv : v ∈ V) (hw : w ∈ V) :
    ∃ i, i < V.ncard ∧ w = (rhoNode1 FF)^[i] v := by
  exact w6a_orbit_index (w6a_to_p2 h hedge) hv hw

theorem ITER_RHO_IVS_IDD {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) (n : ℕ) :
    (rhoNode1 FF)^[n] ((ivsRhoNode1 FF)^[n] v) = v := by
  exact w6a_iter_rho_ivs (w6a_to_p2 h hedge) hv n

theorem LOFA_IMP_ITER_IVS_RHO_NODE_ID {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) :
    (ivsRhoNode1 FF)^[V.ncard] v = v := by
  have h1 := w6a_iter_ivs_rho (w6a_to_p2 h hedge) hv V.ncard
  rw [w6a_iter_rho_card (w6a_to_p2 h hedge) hv] at h1
  exact h1

theorem w6a9_clf2 {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    convexLocalFan_p2 V E FF := by
  obtain ⟨hlf, hcvx⟩ := h
  have hcopy := hlf
  obtain ⟨hfan, -, -, -, -, h2reg⟩ := hcopy
  obtain ⟨-, -, -, -, -, hsub, -⟩ := localFan_data hlf
  have hlf2 := localFan_p2.of_LocalFan_noIso hlf hedge
  refine ⟨hlf2, ?_⟩
  intro d hd
  refine ⟨?_, ?_⟩
  · have hb : azimInFan d E = azimInFan_p3 d E := azimInFan_eq_azimInFan_p3 hfan (hsub hd)
    show azimInFan_p2 d E ≤ Real.pi
    rw [show azimInFan_p2 d E = azimInFan_p3 d E from rfl, ← hb]
    exact (hcvx d hd).1
  · show V ⊆ wedgeInFanGe_p2 d E
    rw [show wedgeInFanGe_p2 d E = wedgeInFanGe_p3 d E from rfl,
      ← wedgeInFanGe_eq_wedgeInFanGe_p3 hfan (hsub hd)]
    exact (hcvx d hd).2

theorem ORDER_AZIM_SUM2Pi_0 {x y z : V3} {n : ℕ} {g : ℕ → V3}
    (h1 : ¬ Collinear ℝ ({x, y, z} : Set V3))
    (h2 : ∀ i ∈ Finset.Ico 0 (n + 1), ¬ Collinear ℝ ({x, y, g i} : Set V3))
    (h3 : g (n + 1) = g 0) (h4 : 0 < n)
    (h5 : ∀ j ∈ Finset.Ico 0 (n + 1), ∀ k ∈ Finset.Ico 0 (n + 1), j < k →
      azim x y z (g j) < azim x y z (g k)) :
    (∑ i ∈ Finset.Ico 0 (n + 1), azim x y (g i) (g (i + 1))) = 2 * Real.pi := by
  have h1' : ¬ Collinear3 x y z := h1
  have hcol : ∀ i, i < n + 1 → ¬ Collinear3 x y (g i) := by
    intro i hi
    exact h2 i (Finset.mem_Ico.mpr ⟨by omega, hi⟩)
  have key : ∀ p q, p < q → q < n + 1 →
      azim x y (g p) (g q) = azim x y z (g q) - azim x y z (g p) := by
    intro p q hpq hqn
    have hchain : azim x y z (g p) < azim x y z (g q) :=
      h5 p (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) q (Finset.mem_Ico.mpr ⟨by omega, hqn⟩) hpq
    have h := AZIM_BASE_SHIFT_LE x y z (g p) (g p) (g q)
      h1' (hcol p (by omega)) (hcol p (by omega)) (hcol q (by omega)) (le_refl _) hchain.le
    rw [azim_self] at h
    linarith
  have comp : ∀ p q, p < q → q < n + 1 →
      azim x y (g q) (g p) = 2 * Real.pi - (azim x y z (g q) - azim x y z (g p)) := by
    intro p q hpq hqn
    have hchain : azim x y z (g p) < azim x y z (g q) :=
      h5 p (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) q (Finset.mem_Ico.mpr ⟨by omega, hqn⟩) hpq
    have hpos : (0:ℝ) < azim x y (g p) (g q) := by rw [key p q hpq hqn]; linarith
    have hc := azim_compl (hcol p (by omega)) (hcol q (by omega))
    rw [key p q hpq hqn,
      if_neg (by rw [← key p q hpq hqn]; exact ne_of_gt hpos)] at hc
    exact hc
  have tel : ∀ m, 1 ≤ m → m ≤ n →
      ∑ i ∈ Finset.range m, azim x y (g i) (g (i + 1))
        = azim x y z (g m) - azim x y z (g 0) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos k with hk0 | hk1
      · subst hk0
        simp only [Finset.sum_range_zero, Finset.sum_empty, zero_add]
        have hstep := key 0 1 (by omega) (by omega)
        linarith
      · have hkm : k ≤ n := by omega
        have hstep := key k (k + 1) (by omega) (by omega)
        linarith [ih hk1 hkm]
  have hIco : Finset.Ico 0 (n + 1) = Finset.range (n + 1) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_range]
    omega
  rw [hIco]
  have hsplit : ∑ i ∈ Finset.range (n + 1), azim x y (g i) (g (i + 1))
      = (∑ i ∈ Finset.range n, azim x y (g i) (g (i + 1)))
        + azim x y (g n) (g (n + 1)) :=
    Finset.sum_range_succ (fun i => azim x y (g i) (g (i + 1))) n
  rw [hsplit]
  have hwrap : azim x y (g n) (g (n + 1)) = 2 * Real.pi
      - (azim x y z (g n) - azim x y z (g 0)) := by
    rw [h3]
    exact comp 0 n (by omega) (by omega)
  linarith [tel n h4 (Nat.le_refl _)]

theorem LOCAL_FAN_NOT_EMPTY_FF {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : FF ≠ ∅ := by
  obtain ⟨hfan, x, hx, hFF, -, -⟩ := h
  intro h0
  have hx' : x ∈ FF := by rw [hFF]; exact mem_orbitMap_self _ x
  rw [h0] at hx'
  exact absurd hx' (by simp)

theorem LOCAL_FAN_NOT_CARD_FF_GE_2 {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) : 2 ≤ FF.ncard := by
  obtain ⟨hfan, x, hx, hFF, hD, -⟩ := h
  have hxFF : x ∈ FF := by rw [hFF]; exact mem_orbitMap_self _ x
  have hsub : FF ⊆ dart1OfFan V E := by
    rw [hFF]
    exact (orbitMap_subset_of_permutesOn (hypermapOfFan 0 V E hfan).faceMap_permutes hx).trans
      (p7w2_coe_darts hfan).subset
  have hfin : FF.Finite := (finite_dart1_fan hfan).subset hsub
  have hcard : (dart1OfFan V E).ncard = 2 * FF.ncard := by
    rw [← p7w2_coe_darts hfan, Set.ncard_coe_finset]
    exact hD.1
  have h1le : 0 < FF.ncard := (Set.ncard_pos hfin).mpr ⟨x, hxFF⟩
  by_contra hlt
  push_neg at hlt
  have h1 : FF.ncard = 1 := by omega
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp h1
  have hxy : x = y := by
    rw [hy] at hxFF
    exact Set.mem_singleton_iff.mp hxFF
  have hfix : (hypermapOfFan 0 V E hfan).faceMap x = x := by
    have hmem := pow_apply_mem_orbitMap (hypermapOfFan 0 V E hfan).faceMap 1 x
    rw [← hFF, hy, ← hxy] at hmem
    simpa using hmem
  rw [p7w2_apply_faceMap hfan x, if_pos (p7w2_mem_dart1 hfan hx)] at hfix
  exact f_fan_no_fix hfan x (p7w2_mem_dart1 hfan hx) hfix

theorem SIN_AZIM_MUTUAL_CROSS (u v w : V3) :
    (Real.sin (azim (0 : V3) u v w) < 0 ↔ (cross3 u v) ⬝ᵥ w < 0) ∧
    (0 < Real.sin (azim (0 : V3) u v w) ↔ 0 < (cross3 u v) ⬝ᵥ w) ∧
    (Real.sin (azim (0 : V3) u v w) ≤ 0 ↔ (cross3 u v) ⬝ᵥ w ≤ 0) ∧
    (0 ≤ Real.sin (azim (0 : V3) u v w) ↔ 0 ≤ (cross3 u v) ⬝ᵥ w) ∧
    (Real.sin (azim (0 : V3) u v w) = 0 ↔ (cross3 u v) ⬝ᵥ w = 0) := by
  set C := ((cross3 u v) ⬝ᵥ w : ℝ) with hCdef
  have hsin : ∃ t : ℝ, 0 < t ∧ Real.sin (azim (0 : V3) u v w) = t * C := by
    rcases Classical.em (Collinear3 (0:V3) u v ∨ Collinear3 (0:V3) u w) with hcol | hnd
    · have haz : azim (0:V3) u v w = 0 := by
        unfold azim
        rw [if_pos hcol]
      have hc : C = 0 := by
        rcases hcol with h | h
        · by_cases hu : (u:V3) = 0
          · rw [hCdef, hu, p7w_cross3_zero_left, dotProduct_comm, coe_zeroV, dotProduct_zero]
          · obtain ⟨c, hc⟩ := (collinear3_iff_smul hu).mp h
            rw [sub_zero, sub_zero] at hc
            have hv' : v = c • u := hc
            rw [hCdef, hv', p7w_cross3_smul_right_self, dotProduct_comm, coe_zeroV, dotProduct_zero]
        · by_cases hu : (u:V3) = 0
          · rw [hCdef, hu, p7w_cross3_zero_left, dotProduct_comm, coe_zeroV, dotProduct_zero]
          · obtain ⟨c, hc⟩ := (collinear3_iff_smul hu).mp h
            rw [sub_zero, sub_zero] at hc
            have hw' : w = c • u := hc
            have hcu : ((cross3 u v : V3) : Fin 3 → ℝ) ⬝ᵥ ((u : V3) : Fin 3 → ℝ) = 0 := by
              rw [coe_cross3P, dotProduct_comm]
              exact dot_self_cross _ _
            rw [hCdef, hw', coe_smulP, dotProduct_smul, hcu, smul_eq_mul, mul_zero]
      exact ⟨1, one_pos, by rw [haz, hc]; norm_num⟩
    · obtain ⟨hn1, hn2⟩ := not_or.mp hnd
      obtain ⟨t, ht, hJ⟩ := JBDNJJB hn1 hn2
      refine ⟨t, ht, ?_⟩
      have hC' : C = (crossProduct ((u : V3) : Fin 3 → ℝ) ((v : V3) : Fin 3 → ℝ))
          ⬝ᵥ ((w : V3) : Fin 3 → ℝ) := by
        rw [hCdef, p7w_dot_coe, coe_cross3P]
      rw [hJ, hC']
  obtain ⟨t, ht, hs⟩ := hsin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      rw [hs, mul_neg_iff] at h
      rcases h with ⟨-, hC⟩ | ⟨hlt, -⟩
      · exact hC
      · linarith
    · intro h
      rw [hs, mul_neg_iff]
      exact Or.inl ⟨ht, h⟩
  · constructor
    · intro h
      rw [hs] at h
      rcases mul_pos_iff.mp h with ⟨-, hC⟩ | ⟨hlt, -⟩
      · exact hC
      · linarith
    · intro h
      rw [hs, mul_pos_iff]
      exact Or.inl ⟨ht, h⟩
  · constructor
    · intro h
      rw [hs] at h
      by_contra hcon
      push_neg at hcon
      exact absurd (mul_pos ht hcon) (not_lt.mpr h)
    · intro h
      rw [hs]
      have hle : t * C ≤ t * 0 := mul_le_mul_of_nonneg_left h ht.le
      simpa using hle
  · constructor
    · intro h
      rw [hs] at h
      by_contra hcon
      push_neg at hcon
      exact absurd (mul_neg_iff.mpr (Or.inl ⟨ht, hcon⟩)) (not_lt.mpr h)
    · intro h
      rw [hs]
      exact mul_nonneg ht.le h
  · constructor
    · intro h
      rw [hs, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h ht.ne'
      · exact h
    · intro h
      rw [hs, h, mul_zero]

theorem CROSS_POSITIVE_MULTIPLE_AZIM_AXIS {x y z : V3} (hx : x ≠ 0)
    (h1 : x ⬝ᵥ y = 0) (h2 : x ⬝ᵥ z = 0)
    (h3 : 0 < azim (0 : V3) x y z) (h4 : azim (0 : V3) x y z < Real.pi) :
    ∃ a : ℝ, 0 < a ∧ cross3 y z = a • x := by
  have hBAC : cross3 x (cross3 y z) = 0 := by
    refine p7w_v3_eq ?_
    rw [coe_cross3P, coe_cross3P, coe_zeroV, cross_cross_eq_smul_sub_smul']
    have h1' : ((y : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm, ← p7w_dot_coe]
      exact h1
    have h2' : ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((z : V3) : Fin 3 → ℝ) = 0 := by
      rw [← p7w_dot_coe]
      exact h2
    rw [h2', h1', zero_smul, zero_smul, sub_zero]
  have hx' : ((x : V3) : Fin 3 → ℝ) ≠ ((0 : V3) : Fin 3 → ℝ) := fun h0 => hx (p7w_v3_eq h0)
  have hdep : ¬ LinearIndependent ℝ ![((x : V3) : Fin 3 → ℝ),
      ((cross3 y z : V3) : Fin 3 → ℝ)] := by
    intro hli
    have hne : crossProduct ((x : V3) : Fin 3 → ℝ) ((cross3 y z : V3) : Fin 3 → ℝ) ≠ 0 :=
      (crossProduct_ne_zero_iff_linearIndependent (v := ((x : V3) : Fin 3 → ℝ))
        (w := ((cross3 y z : V3) : Fin 3 → ℝ))).mpr hli
    apply hne
    exact congrArg (fun v : V3 => ((v : V3) : Fin 3 → ℝ)) hBAC
  rw [LinearIndependent.pair_iff' hx'] at hdep
  push_neg at hdep
  obtain ⟨c, hc⟩ := hdep
  have hcz : cross3 y z = c • x := p7w_v3_eq (by rw [coe_smulP]; exact hc.symm)
  have hnc1 : ¬ Collinear3 (0:V3) x y := fun hcc =>
    h3.ne' (by unfold azim; rw [if_pos (Or.inl hcc)])
  have hnc2 : ¬ Collinear3 (0:V3) x z := fun hcc =>
    h3.ne' (by unfold azim; rw [if_pos (Or.inr hcc)])
  obtain ⟨tJ, htJ, hJ⟩ := JBDNJJB hnc1 hnc2
  have hpos1 : (0:ℝ) < (crossProduct ((x:V3):Fin 3 → ℝ) ((y:V3):Fin 3 → ℝ))
      ⬝ᵥ ((z:V3):Fin 3 → ℝ) := by
    have hsp : (0:ℝ) < Real.sin (azim (0:V3) x y z) :=
      Real.sin_pos_of_pos_of_lt_pi h3 h4
    rw [hJ] at hsp
    rcases mul_pos_iff.mp hsp with ⟨-, hP⟩ | ⟨hlt, -⟩
    · exact hP
    · linarith
  have hcyc : (crossProduct ((x:V3):Fin 3 → ℝ) ((y:V3):Fin 3 → ℝ)) ⬝ᵥ ((z:V3):Fin 3 → ℝ)
      = (crossProduct ((y:V3):Fin 3 → ℝ) ((z:V3):Fin 3 → ℝ)) ⬝ᵥ ((x:V3):Fin 3 → ℝ) := by
    rw [dotProduct_comm, triple_product_permutation, dotProduct_comm]
  have hxx : (0:ℝ) < ((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) := by
    rw [← p7w_dot_coe]
    have hn : (0:ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    have hq := norm_sq_eq_dot x
    linarith [pow_pos hn 2]
  have hcpos : (0:ℝ) < c := by
    have hd1 : (crossProduct ((y:V3):Fin 3 → ℝ) ((z:V3):Fin 3 → ℝ)) ⬝ᵥ ((x:V3):Fin 3 → ℝ)
        = c * (((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ)) := by
      have hcPi : crossProduct ((y:V3):Fin 3 → ℝ) ((z:V3):Fin 3 → ℝ)
          = c • ((x : V3) : Fin 3 → ℝ) := by
        rw [← coe_cross3P, ← coe_smulP]
        exact congrArg (fun v : V3 => ((v : V3) : Fin 3 → ℝ)) hcz
      rw [hcPi, smul_dotProduct, smul_eq_mul]
    have hkey : (0:ℝ) < c * (((x : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ)) := by
      rw [← hd1, ← hcyc]
      exact hpos1
    rcases mul_pos_iff.mp hkey with ⟨hcpos', -⟩ | ⟨hlt, hxxneg⟩
    · exact hcpos'
    · linarith
  refine ⟨c, hcpos, hcz⟩

noncomputable def fanPerimeter (V : Set V3) (_E : Set (Set V3)) (FF : Set (V3 × V3)) : ℝ :=
  let v := Classical.epsilon (fun v : V3 => v ∈ V)
  ∑ i ∈ Finset.range ((FF.ncard - 1 : ℕ) + 1),
    arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v)

theorem p7w3_period_all {α : Type*} (f : α → α) {x : α} {k : ℕ}
    (hx : f^[k] x = x) (j : ℕ) : f^[k] (f^[j] x) = f^[j] x := by
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hx]

private theorem p7w3_period_add {k : ℕ} (f : ℕ → ℝ) (hper : ∀ j, f (j + k) = f j)
    (q x : ℕ) : f (x + k * q) = f x := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : x + k * (q + 1) = (x + k * q) + k := by ring
    rw [hsplit, hper, ih]

private theorem p7w3_mod_twok {k n : ℕ} (h1 : k ≤ n) (h2 : n < k + k) :
    n % k = n - k := by
  have h : (n - k + 1 * k) % k = (n - k) % k :=
    Nat.add_mul_mod_self_right (x := n - k) (y := 1) (z := k)
  have heq : (n - k + k) % k = (n - k) % k := by
    have h2' : n - k + k = n - k + 1 * k := by ring_nf
    rw [h2', h]
  rw [show n % k = (n - k + k) % k from by congr 1; omega, heq,
    Nat.mod_eq_of_lt (by omega)]

private theorem p7w3_sum_mod_shift {k m : ℕ} (hk : 0 < k) (hmk : m < k) (f : ℕ → ℝ)
    (hper : ∀ j, f (j + k) = f j) :
    ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f i := by
  have step1 : ∑ i ∈ Finset.range k, f (i + m)
      = ∑ i ∈ Finset.range k, f ((i + m) % k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Nat.mod_add_div (i + m) k]
    rw [p7w3_period_add f hper ((i + m) / k) ((i + m) % k)]
  have step2 : ∑ i ∈ Finset.range k, f ((i + m) % k)
      = ∑ i ∈ Finset.range k, f i := by
    refine Finset.sum_nbij' (fun i => (i + m) % k) (fun j => (j + k - m) % k)
      ?_ ?_ ?_ ?_ (fun i _ => rfl)
    · intro i hi
      simp only [Finset.mem_range] at *
      exact Nat.mod_lt _ hk
    · intro j hj
      simp only [Finset.mem_range] at *
      exact Nat.mod_lt _ hk
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      rcases Nat.lt_or_ge (i + m) k with hlt | hge
      · have hs : (i + m) % k = i + m := Nat.mod_eq_of_lt hlt
        have hik : (i + m) % k + k - m = i + k := by rw [hs]; omega
        have hml : (i + 1 * k) % k = i % k :=
          Nat.add_mul_mod_self_right (x := i) (y := 1) (z := k)
        rw [hik, show i + k = i + 1 * k from by ring, hml, Nat.mod_eq_of_lt hi]
      · have hs : (i + m) % k = i + m - k := p7w3_mod_twok hge (by omega)
        have hik : (i + m) % k + k - m = i := by rw [hs]; omega
        rw [hik, Nat.mod_eq_of_lt hi]
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      rcases Nat.lt_or_ge j m with hlt | hge
      · have ht : (j + k - m) % k = j + k - m := Nat.mod_eq_of_lt (by omega)
        have hjk : (j + k - m) % k + m = j + k := by rw [ht]; omega
        have hml : (j + 1 * k) % k = j % k :=
          Nat.add_mul_mod_self_right (x := j) (y := 1) (z := k)
        rw [hjk, show j + k = j + 1 * k from by ring, hml, Nat.mod_eq_of_lt hj]
      · have ht : (j + k - m) % k = j - m := by
          have h1 : j + k - m = (j - m) + 1 * k := by omega
          have h2 : j - m < k := by omega
          have hml : ((j - m) + 1 * k) % k = (j - m) % k :=
            Nat.add_mul_mod_self_right (x := j - m) (y := 1) (z := k)
          rw [h1, hml, Nat.mod_eq_of_lt h2]
        have hjk : (j + k - m) % k + m = j := by rw [ht]; omega
        rw [hjk, Nat.mod_eq_of_lt hj]
  rw [step1, step2]

private theorem p7w3_orbit_surj {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : localFan_p2 V E FF) {v : V3} (hv : v ∈ V) {p : ℕ}
    (hcover : ({(rhoNode1_p2 FF)^[n] v | n < p} : Set V3) = V) :
    ∀ b ∈ V, ∃ n, n < p ∧ (rhoNode1_p2 FF)^[n] v = b := by
  intro b hb
  rw [← hcover] at hb
  obtain ⟨n, hn, hnb⟩ := hb
  exact ⟨n, Set.mem_Iio.mp hn, hnb⟩

theorem FAN_PERIMETER_INVARIANT {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) :
    fanPerimeter V E FF =
      ∑ i ∈ Finset.range ((FF.ncard - 1 : ℕ) + 1),
        arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) := by
  have h2 : localFan_p2 V E FF := w6a_to_p2 h hedge
  have hcard : FF.ncard = V.ncard := LOFA_IMP_CARD_FF_V_EQ h2
  have hv0 : 0 < V.ncard := w6a_vcard_pos h2 hv
  -- unfold the perimeter definition; the epsilon point lands on the orbit of `v`
  have h0 : fanPerimeter V E FF =
      ∑ i ∈ Finset.range ((FF.ncard - 1 : ℕ) + 1),
        arcV (0 : V3) ((rhoNode1 FF)^[i] (Classical.epsilon (fun z : V3 => z ∈ V)))
          ((rhoNode1 FF)^[i + 1] (Classical.epsilon (fun z : V3 => z ∈ V))) := rfl
  rw [h0]
  have hwV : (Classical.epsilon (fun z : V3 => z ∈ V)) ∈ V :=
    Classical.epsilon_spec (p := fun z : V3 => z ∈ V) ⟨v, hv⟩
  obtain ⟨m, hmk, hmwe⟩ := LOCAL_FAN_ORBIT_MAP_EXPLICIT_LA7 h hedge v _ hv hwV
  rw [hmwe, show ((FF.ncard - 1 : ℕ) + 1) = V.ncard from by rw [hcard]; omega]
  simp only [← Function.iterate_add_apply, Nat.add_right_comm]
  -- the orbit-indexed summand is `V.ncard`-periodic
  have hK : ∀ n : ℕ, (rhoNode1 FF)^[n + V.ncard] v = (rhoNode1 FF)^[n] v := by
    intro n
    rw [Nat.add_comm, Function.iterate_add_apply, p7w3_period_all (rhoNode1 FF)
      (w6a_iter_rho_card h2 hv) n]
  have hper : ∀ j : ℕ,
      (fun i => arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v))
          (j + V.ncard)
        = (fun i => arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v)) j := by
    intro j
    simp only
    rw [hK j, show j + V.ncard + 1 = (j + 1) + V.ncard from by ring, hK (j + 1)]
  exact p7w3_sum_mod_shift hv0 hmk
    (fun i => arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v)) hper

theorem FAN_PERIMETER_INVARIANT_CARD_V {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (v : V3) (hv : v ∈ V) :
    fanPerimeter V E FF =
      ∑ i ∈ Finset.range ((V.ncard - 1 : ℕ) + 1),
        arcV (0 : V3) ((rhoNode1 FF)^[i] v) ((rhoNode1 FF)^[i + 1] v) := by
  rw [FAN_PERIMETER_INVARIANT h hedge v hv, LOFA_IMP_CARD_FF_V_EQ (w6a_to_p2 h hedge)]

theorem FAN_PERIMETER {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    fanPerimeter V E FF = setSum V (fun v : V3 => arcV (0 : V3) v (rhoNode1 FF v)) := by
  have h2 : localFan_p2 V E FF := w6a_to_p2 h hedge
  obtain ⟨d, hdFF⟩ : FF.Nonempty := Set.nonempty_iff_ne_empty.mpr (LOCAL_FAN_NOT_EMPTY_FF h)
  have hv : d.1 ∈ V := (WRGCVDR_BIJ h2).1 hdFF
  obtain ⟨p, hp0, hpx, hdis, hcover, hcard⟩ :=
    w6a_orbit_cycle (fun z hz => WRGCVDR_ORBIT h2 z hz) hv
  have hVfin : V.Finite := by
    have himg : ((fun n : ℕ => (rhoNode1_p2 FF)^[n] d.1) '' Set.Iio p : Set V3)
        = V := rfl.trans hcover
    rw [← himg]
    exact (Set.finite_Iio p).image (fun n : ℕ => (rhoNode1_p2 FF)^[n] d.1)
  rw [FAN_PERIMETER_INVARIANT_CARD_V h hedge d.1 hv, hcard,
    show p - 1 + 1 = p from by omega]
  rw [setSum, dif_pos hVfin]
  refine Finset.sum_nbij (fun i => (rhoNode1_p2 FF)^[i] d.1) ?_ ?_ ?_ ?_
  · intro i _
    exact (Set.Finite.mem_toFinset hVfin).mpr (w6a_iter_rho_mem h2 hv i)
  · intro i hi j hj hcon
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hcon (hdis i j hlt hj)
    · exact heq
    · exact absurd hcon.symm (hdis j i hgt hi)
  · intro b hb
    have hbV : b ∈ V := (Set.Finite.mem_toFinset hVfin).mp hb
    obtain ⟨n, hn, hnb⟩ := p7w3_orbit_surj h2 hv hcover b hbV
    exact ⟨n, Finset.mem_range.mpr hn, hnb⟩
  · intro i _
    rw [Function.iterate_succ_apply']
    rfl

theorem LOCAL_FAN_IMP_HEDGE {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h : LocalFan V E FF) : ∀ v ∈ V, ∃ w, {v, w} ∈ E := by
  obtain ⟨hfan, x, hxd, hFF, hD, hee⟩ := h
  intro v hv
  have h2 : (ee v E).ncard = 2 := hee v hv
  rcases Set.eq_empty_or_nonempty (ee v E) with h0 | hne
  · rw [h0] at h2
    simp at h2
  · obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw⟩

private theorem p8w_arcV_le_pi (u v w : V3) : arcV u v w ≤ Real.pi :=
  Real.arccos_le_pi _

theorem FAN_PERIMETER_LE_2PI_OF_CARD_LE {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (h : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hcard : V.ncard ≤ 2) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  have h2 : localFan_p2 V E FF := w6a_to_p2 h.1 hed
  obtain ⟨d0, hd0⟩ : FF.Nonempty := Set.nonempty_iff_ne_empty.mpr (LOCAL_FAN_NOT_EMPTY_FF h.1)
  have hv : d0.1 ∈ V := (WRGCVDR_BIJ h2).1 hd0
  rw [FAN_PERIMETER_INVARIANT h.1 hed d0.1 hv, LOFA_IMP_CARD_FF_V_EQ h2]
  refine le_trans (Finset.sum_le_sum fun i _ => p8w_arcV_le_pi _ _ _) ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (t := Finset.range 2) ?_ ?_) ?_
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i _ _
    exact Real.pi_pos.le
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    linarith
end Kepler.Text
