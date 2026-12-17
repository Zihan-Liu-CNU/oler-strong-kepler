module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Packing.Rogers.VoronoiAffDim
public import Kepler.Text.Fan.Polytope
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.BooleanAlgebra.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# Rogers Simplices: Projection Angles and Nearest-Neighbor Gap (`Rogers.hl`, Part 1)

Port of Flyspeck `packing/Rogers.hl` (angle bounds through `XYOFCGX`):
* Dihedral/azimuth angle bounds and obtuse-angle projection inequalities
  (`DIHV_GT_PI2`, `ANGLE_SUM_lemma`, `ANGLE_SUM_BOUND`, `DIHV_LE_AZIM`,
  `ANGLE_EQ_DIHV`, `PYTHAGORAS_PROJECTION`, `OBTUSE_ANGLE_PROJECTION`).
* Nearest-neighbor distance gaps (`XYOFCGX_3_0`, `XYOFCGX_4_0`, `XYOFCGX`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical

/-! ## Private helpers (π/2–cosine bridge; HL proves these inline) -/

/-- For `a ∈ [0,π]`: `π/2 < a ↔ cos a < 0` (used by `ANGLE_GT_PI2`,
`ARCV_GT_PI2`, `DIHV_GT_PI2`, `OBTUSE_ANGLE_PROJECTION`). -/
private theorem p7_pi2_cos (a : ℝ) (h0 : 0 ≤ a) (hp : a ≤ Real.pi) :
    Real.pi / 2 < a ↔ Real.cos a < 0 := by
  constructor
  · intro h
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 2) (y := a)
      (by linarith [Real.pi_pos]) hp h
    rwa [Real.cos_pi_div_two] at h2
  · intro h
    by_contra hc
    have h2 : Real.cos (Real.pi / 2) ≤ Real.cos a :=
      Real.strictAntiOn_cos.antitoneOn (a := a) (b := Real.pi / 2) ⟨h0, hp⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.cos_pi_div_two] at h2
    exact absurd h (not_lt.mpr h2)

/-- Junk-safe `arcV`/`dihV` bridge: `π/2 < arcV u v w ↔ cos (arcV u v w) < 0`
(`arcV` is an `arccos`, hence valued in `[0,π]`, junk cases included). -/
private theorem p7_arcV_pi2 (u v w : V3) :
    Real.pi / 2 < arcV u v w ↔ Real.cos (arcV u v w) < 0 := by
  unfold arcV
  exact p7_pi2_cos _ (Real.arccos_nonneg _) (Real.arccos_le_pi _)

/-- Self-dot of a nonzero vector is nonzero. -/
private theorem p7_dot_self_ne_zero (n : V3) (hn : n ≠ 0) : n ⬝ᵥ n ≠ 0 := by
  have hnsq : ‖n‖ ^ 2 = n ⬝ᵥ n := norm_sq_eq_dot n
  intro h0
  have h2 : ‖n‖ ^ (2:ℕ) = 0 := by rw [hnsq]; exact h0
  have h3 : ‖n‖ = 0 := sq_eq_zero_iff.mp h2
  exact hn (norm_eq_zero.mp h3)

/-! ## ANGLE_GT_PI2 (Rogers.hl:5292, thm 56) .. OBTUSE_ANGLE_PROJECTION -/

/-- Vector-level π/2 bridge (inner form; HL proves these inline). -/
private theorem p7_vec_pi2 (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ inner ℝ x y < 0 := by
  have hrange := p7_pi2_cos (InnerProductGeometry.angle x y)
    (InnerProductGeometry.angle_nonneg x y) (InnerProductGeometry.angle_le_pi x y)
  rw [hrange, InnerProductGeometry.cos_angle]
  by_cases hnorm : ‖(x : V3)‖ * ‖(y : V3)‖ = 0
  · rw [hnorm, div_zero]
    have hx0 : inner ℝ x y = 0 := by
      rcases mul_eq_zero.mp hnorm with hx | hy
      · rw [norm_eq_zero.mp hx]; exact inner_zero_left y
      · rw [norm_eq_zero.mp hy]; exact inner_zero_right x
    simp [hx0]
  · have hpos : (0:ℝ) < ‖(x : V3)‖ * ‖(y : V3)‖ :=
      mul_pos (norm_pos_iff.mpr fun hz => hnorm (by simp [hz]))
        (norm_pos_iff.mpr fun hz => hnorm (by simp [hz]))
    constructor
    · intro h
      have h2 := mul_lt_mul_of_pos_right h hpos
      rw [div_mul_cancel₀ _ (ne_of_gt hpos), zero_mul] at h2
      exact h2
    · intro h
      by_contra hc
      have hc' : 0 ≤ inner ℝ x y / (‖(x : V3)‖ * ‖(y : V3)‖) := le_of_not_gt hc
      have h2 := mul_nonneg hc' (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h2
      exact absurd h (not_lt.mpr h2)

/-- Vector-level π/2 bridge (dot form). -/
private theorem p7_vec_pi2_dot (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ x ⬝ᵥ y < 0 := by
  rw [← inner_eq_dot x y]
  exact p7_vec_pi2 x y

/-- HL `ARCV_ANGLE`: `arcV u v w` is the Euclidean angle at `u`. -/
private theorem p7_arcV_eq_angle (u v w : V3) :
    arcV u v w = EuclideanGeometry.angle v u w := by
  rw [arcV, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle,
    inner_eq_dot, ← dist_eq_norm, ← dist_eq_norm]
  simp only [WithLp.ofLp_sub]

/-- HL `DIHV_GT_PI2` (Rogers.hl:6370). -/
theorem DIHV_GT_PI2 (v w x y : V3) :
    Real.pi / 2 < dihV v w x y ↔ Real.cos (dihV v w x y) < 0 := by
  unfold dihV
  exact p7_arcV_pi2 0 _ _

-- (`ANGLE_GT_PI2`, `ARCV_GT_PI2`, `AZIM_COMPL_EXT`, `AZIM_EQ_SYM` live in
-- `PackingAuto6` byte-identically; PA7 no longer duplicates them.)

/-- Nondegenerate azimuth forces both points off the `0p` axis (junk case of
`azim`'s definition: a collinear argument zeroes the azimuth). -/
private theorem p7_ncol_of_azim_pos {p z w : V3} (h : 0 < azim 0 p z w) :
    ¬ Collinear3 0 p z ∧ ¬ Collinear3 0 p w := by
  constructor
  · intro hcol
    unfold azim at h
    rw [if_pos (Or.inl hcol)] at h
    exact lt_irrefl 0 h
  · intro hcol
    unfold azim at h
    rw [if_pos (Or.inr hcol)] at h
    exact lt_irrefl 0 h

/-- Phase composition: azimuths around a common apex/axis add on the unit
circle. With the frame aligned to the axis, `azim_frame_spec` exhibits each
point's polar phase; chaining the three pairwise phase representations and
cancelling the common phases gives `e^{i(θ_ab+θ_bc)} = e^{i θ_ac}` (the
exponential form of the azim additivity behind Rogers.hl:5901). -/
private theorem p7_azim_exp_comp {p a b c : V3} (hp : p ≠ 0)
    (ha : ¬ Collinear3 0 p a) (hb : ¬ Collinear3 0 p b) (hc : ¬ Collinear3 0 p c) :
    Complex.exp (((azim 0 p a b + azim 0 p b c : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (p - 0) (sub_ne_zero.mpr hp)
  have hax : (p - 0 : V3) = dist p 0 • f3 := by rw [dist_eq_norm]; exact halign
  obtain ⟨ψ₁, r₁, s₁, hr₁, hs₁, hz₁, hzz₁⟩ := azim_frame_spec ha hb hon hax hp
  obtain ⟨ψ₂, r₂, s₂, hr₂, hs₂, hz₂, hzz₂⟩ := azim_frame_spec hb hc hon hax hp
  obtain ⟨ψ₃, r₃, s₃, hr₃, hs₃, hz₃, hzz₃⟩ := azim_frame_spec ha hc hon hax hp
  -- the two representations of `a` share the phase
  have hA : Complex.exp (((ψ₁ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ₃ : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hr₁ hr₃ (hz₁.symm.trans hz₃)
  -- the two representations of `b`
  have hB : Complex.exp ((((ψ₁ + azim 0 p a b : ℝ) : ℂ)) * Complex.I)
      = Complex.exp (((ψ₂ : ℝ) : ℂ) * Complex.I) :=
    exp_pos_mul_eq hs₁ hr₂ (hzz₁.symm.trans hz₂)
  -- the two representations of `c`
  have hC : Complex.exp ((((ψ₂ + azim 0 p b c : ℝ) : ℂ)) * Complex.I)
      = Complex.exp ((((ψ₃ + azim 0 p a c : ℝ) : ℂ)) * Complex.I) :=
    exp_pos_mul_eq hs₂ hs₃ (hzz₂.symm.trans hzz₃)
  have h1 : Complex.exp (((ψ₂ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ₁ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim 0 p a b : ℝ) : ℂ) * Complex.I) := by
    rw [← hB]
    exact exp_add_I ψ₁ (azim 0 p a b)
  have h2 : Complex.exp (((ψ₃ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ₂ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim 0 p b c : ℝ) : ℂ) * Complex.I) := by
    rw [← exp_add_I ψ₃ (azim 0 p a c), ← hC]
    exact exp_add_I ψ₂ (azim 0 p b c)
  have hkey : Complex.exp (((ψ₃ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim 0 p a b + azim 0 p b c : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((ψ₃ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I) := by
    calc Complex.exp (((ψ₃ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim 0 p a b + azim 0 p b c : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((ψ₃ : ℝ) : ℂ) * Complex.I)
            * (Complex.exp (((azim 0 p a b : ℝ) : ℂ) * Complex.I)
              * Complex.exp (((azim 0 p b c : ℝ) : ℂ) * Complex.I)) :=
          by rw [exp_add_I]
      _ = Complex.exp (((ψ₁ : ℝ) : ℂ) * Complex.I)
            * Complex.exp (((azim 0 p a b : ℝ) : ℂ) * Complex.I)
            * Complex.exp (((azim 0 p b c : ℝ) : ℂ) * Complex.I) := by
          rw [hA]; ring
      _ = Complex.exp (((ψ₂ : ℝ) : ℂ) * Complex.I)
            * Complex.exp (((azim 0 p b c : ℝ) : ℂ) * Complex.I) := by
          rw [← h1]
      _ = Complex.exp (((ψ₃ : ℝ) : ℂ) * Complex.I)
            * Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I) := h2.symm
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hkey

/-- The resolved form: with `θ z = azim 0 p e₀ z`, every azimuth is the cyclic
θ-difference (values in `[0,2π)`, so the wrap branch adds `2π`). -/
private theorem p7_theta_comp {p e₀ a c : V3} (hp : p ≠ 0)
    (he : ¬ Collinear3 0 p e₀) (ha : ¬ Collinear3 0 p a) (hc : ¬ Collinear3 0 p c) :
    azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a ∨
      azim 0 p a c = azim 0 p e₀ c - azim 0 p e₀ a + 2 * Real.pi := by
  have hcomp := p7_azim_exp_comp hp he ha hc
  have h3 : Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((((azim 0 p e₀ c - azim 0 p e₀ a : ℝ) : ℂ)) * Complex.I) := by
    have harg : ((azim 0 p e₀ a + (azim 0 p e₀ c - azim 0 p e₀ a) : ℝ) : ℂ)
        = ((azim 0 p e₀ c : ℝ) : ℂ) := by
      push_cast; ring
    have he1 : Complex.exp (((azim 0 p e₀ a : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((azim 0 p a c : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((azim 0 p e₀ c : ℝ) : ℂ) * Complex.I) := by
      rw [← exp_add_I]; exact hcomp
    have he2 : Complex.exp (((azim 0 p e₀ a : ℝ) : ℂ) * Complex.I)
        * Complex.exp ((((azim 0 p e₀ c - azim 0 p e₀ a : ℝ) : ℂ)) * Complex.I)
        = Complex.exp (((azim 0 p e₀ c : ℝ) : ℂ) * Complex.I) := by
      rw [← exp_add_I, harg]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (he1.trans he2.symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
  -- lift the complex phase equation to a real equation
  have hkR : (azim 0 p a c : ℝ)
      = azim 0 p e₀ c - azim 0 p e₀ a + (k : ℝ) * (2 * Real.pi) := by
    have h2 : ((azim 0 p a c : ℝ) : ℂ) * Complex.I
        = (((azim 0 p e₀ c - azim 0 p e₀ a + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) * Complex.I := by
      rw [hk]; push_cast; ring
    have := mul_right_cancel₀ Complex.I_ne_zero h2
    exact_mod_cast this
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  have hrng : 0 ≤ azim 0 p a c ∧ azim 0 p a c < 2 * Real.pi :=
    ⟨azim_nonneg 0 p a c, azim_lt_two_pi 0 p a c⟩
  have hδlo : -(2 * Real.pi) < azim 0 p e₀ c - azim 0 p e₀ a := by
    linarith [azim_nonneg 0 p e₀ c, azim_lt_two_pi 0 p e₀ a]
  have hδhi : azim 0 p e₀ c - azim 0 p e₀ a < 2 * Real.pi := by
    linarith [azim_nonneg 0 p e₀ a, azim_lt_two_pi 0 p e₀ c]
  rcases Int.lt_trichotomy k 0 with hk0 | hk1 | hk2
  · exfalso
    have hle : ((k:ℤ) : ℝ) ≤ -1 := by
      have := (by omega : (k:ℤ) ≤ -1); exact_mod_cast this
    have hprod : ((k:ℤ) : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) :=
      by linarith [mul_le_mul_of_nonneg_right hle h2pi.le]
    linarith [hkR, hprod, hδlo, hrng.1]
  · refine Or.inl ?_
    rw [hk1, Int.cast_zero, zero_mul] at hkR
    linarith
  · rcases Int.lt_trichotomy k 1 with hklt | hkeq | hkgt
    · exfalso
      omega
    · refine Or.inr ?_
      rw [hkeq, Int.cast_one, one_mul] at hkR
      linarith
    · exfalso
      have hge : ((k:ℤ) : ℝ) ≥ 2 := by
        have := (by omega : (k:ℤ) ≥ 2); exact_mod_cast this
      have hprod : ((k:ℤ) : ℝ) * (2 * Real.pi) ≥ 2 * (2 * Real.pi) :=
        by linarith [mul_le_mul_of_nonneg_right hge h2pi.le]
      linarith [hkR, hprod, hδlo, hrng.2]

/-- HL `ANGLE_SUM_lemma` (Rogers.hl:5901): the cyclic ordering pairing each
point to its azim-successor realizes the full angle sum `2π`.
Proof (direct θ-cycle, bypassing the HOL FAN/hypermap route): rank the points
by `θ z = azim 0 p e₀ z`, map each point to its θ-successor (θ-max wrapping to
the θ-min), and telescope the gaps around the circle. -/
theorem ANGLE_SUM_lemma (V : Set V3) (p : V3) (hfin : V.Finite)
    (hcard : 2 ≤ Nat.card V)
    (hazim : ∀ v w, v ∈ V → w ∈ V → v ≠ w → 0 < azim 0 p v w) :
    ∃ f : V3 → V3, (∀ x, x ∈ V → f x ∈ V ∧ x ≠ f x) ∧
      setSum V (fun x => azim 0 p x (f x)) = 2 * Real.pi := by
  classical
  -- finiteness bookkeeping
  set S := hfin.toFinset with hSdef
  haveI : Fintype ↥V := hfin.fintype
  have hcardF : Nat.card ↥V = S.card := by
    rw [Nat.card_eq_fintype_card]; exact (Set.Finite.card_toFinset hfin).symm
  have h2le : 2 ≤ S.card := by rw [← hcardF]; exact hcard
  have hne : S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.card_empty] at h2le
    omega
  have hmem : ∀ x ∈ S, x ∈ V := fun x hx => hfin.mem_toFinset.mp hx
  have hmem' : ∀ x ∈ V, x ∈ S := fun x hx => hfin.mem_toFinset.mpr hx
  -- two distinct points, per-point witness
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp h2le
  have hother : ∀ z ∈ S, ∃ w ∈ S, w ≠ z := by
    intro z hz
    by_cases haz : a₀ = z
    · refine ⟨b₀, hb₀, ?_⟩
      intro hcon
      rw [haz] at hab₀
      exact hab₀ hcon.symm
    · exact ⟨a₀, ha₀, haz⟩
  -- every point of V is off the 0p axis, and so is p
  have hncol : ∀ z ∈ S, ¬ Collinear3 0 p z := by
    intro z hz
    obtain ⟨w, hwS, hwz⟩ := hother z hz
    exact (p7_ncol_of_azim_pos (hazim z w (hmem z hz) (hmem w hwS) hwz.symm)).1
  obtain ⟨e₀, he₀S⟩ := hne
  have he₀ : ¬ Collinear3 0 p e₀ := hncol e₀ he₀S
  have hp : p ≠ 0 := by
    intro h0
    rw [h0] at he₀
    exact he₀ (by
      show Collinear ℝ ({(0:V3), 0, e₀} : Set V3)
      have h2 : ({(0:V3), 0, e₀} : Set V3) = {(0:V3), e₀} := by ext q; simp
      rw [h2]
      exact collinear_pair ℝ (0:V3) e₀)
  -- θ-coordinates and their injectivity on V
  set theta : V3 → ℝ := fun z => azim 0 p e₀ z with htheta
  have hthetaeq : ∀ z : V3, theta z = azim 0 p e₀ z := fun _ => rfl
  have hinj : ∀ x ∈ S, ∀ y ∈ S, theta x = theta y → x = y := by
    intro x hx y hy hθ
    rw [hthetaeq] at hθ
    by_contra hne2
    have hpos := hazim x y (hmem x hx) (hmem y hy) hne2
    have hlt := azim_lt_two_pi 0 p x y
    rcases p7_theta_comp hp he₀ (hncol x hx) (hncol y hy) with h | h
    · rw [hθ] at h; linarith
    · rw [hθ] at h; linarith
  -- θ-min and θ-max values and realizing points
  have himgne : (S.image theta).Nonempty := ⟨theta e₀, Finset.mem_image.mpr ⟨e₀, he₀S, rfl⟩⟩
  obtain ⟨tMax, htMaxmem, htMaxle⟩ : ∃ t, t ∈ S.image theta ∧
      ∀ t' ∈ S.image theta, t' ≤ t :=
    ⟨(S.image theta).max' himgne, (S.image theta).max'_mem himgne,
      fun t' ht' => Finset.le_max' (S.image theta) t' ht'⟩
  obtain ⟨tMin, htMinmem, htMinge⟩ : ∃ t, t ∈ S.image theta ∧
      ∀ t' ∈ S.image theta, t ≤ t' :=
    ⟨(S.image theta).min' himgne, (S.image theta).min'_mem himgne,
      fun t' ht' => Finset.min'_le (S.image theta) t' ht'⟩
  obtain ⟨xM, hxMS, hxMθ⟩ := Finset.mem_image.mp htMaxmem
  obtain ⟨yM, hyMS, hyMθ⟩ := Finset.mem_image.mp htMinmem
  have hxMax : ∀ w ∈ S, theta w ≤ tMax := by
    intro w hw; exact htMaxle (theta w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
  have hyMin : ∀ w ∈ S, tMin ≤ theta w := by
    intro w hw; exact htMinge (theta w) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
  have hθne : theta a₀ ≠ theta b₀ := fun hh => hab₀ (hinj a₀ ha₀ b₀ hb₀ hh)
  have hstrict : tMin < tMax := by
    rcases lt_trichotomy (theta a₀) (theta b₀) with h | h | h
    · linarith [hyMin a₀ ha₀, h, hxMax b₀ hb₀]
    · exact absurd h hθne
    · linarith [hyMin b₀ hb₀, h, hxMax a₀ ha₀]
  -- the successor function: θ-successor, with the θ-max wrapping to the θ-min
  set f : V3 → V3 := fun x =>
    if theta x = tMax then yM else
      Classical.epsilon (fun w => w ∈ S ∧ theta x < theta w ∧
        ∀ w₁ ∈ S, theta x < theta w₁ → theta w ≤ theta w₁) with hfdef
  have hfmax : f xM = yM := by simp only [hfdef]; exact if_pos hxMθ
  have hfA : ∀ x ∈ S, theta x ≠ tMax →
      f x ∈ S ∧ theta x < theta (f x) ∧ ∀ w₁ ∈ S, theta x < theta w₁ → theta (f x) ≤ theta w₁ := by
    intro x hx hne
    simp only [hfdef, if_neg hne]
    -- the upper set {w ∈ S | theta x < theta w} is finite nonempty, take its θ-min
    have hUne : ((S.filter (fun w => theta x < theta w)).image theta).Nonempty :=
      ⟨theta xM, Finset.mem_image.mpr ⟨xM, Finset.mem_filter.mpr ⟨hxMS, by
        rw [hxMθ]; exact lt_of_le_of_ne (hxMax x hx) hne⟩, rfl⟩⟩
    obtain ⟨u, huU, huθ⟩ := Finset.mem_image.mp
      (((S.filter (fun w => theta x < theta w)).image theta).min'_mem hUne)
    have humin : ∀ t' ∈ (S.filter (fun w => theta x < theta w)).image theta,
        theta u ≤ t' := by
      intro t' ht'
      rw [huθ]
      exact Finset.min'_le
        ((S.filter (fun w => theta x < theta w)).image theta) t' ht'
    have huF : u ∈ S ∧ theta x < theta u := Finset.mem_filter.mp huU
    have hmin1 : ∀ w₁ ∈ S, theta x < theta w₁ → theta u ≤ theta w₁ := fun w₁ hw₁ hlt =>
      humin (theta w₁) (Finset.mem_image.mpr ⟨w₁, Finset.mem_filter.mpr ⟨hw₁, hlt⟩, rfl⟩)
    exact Classical.epsilon_spec (p := fun w => w ∈ S ∧ theta x < theta w ∧
      ∀ w₁ ∈ S, theta x < theta w₁ → theta w ≤ theta w₁) ⟨u, huF.1, huF.2, hmin1⟩
  have hfmem : ∀ x ∈ S, f x ∈ S := by
    intro x hx
    by_cases hne : theta x = tMax
    · simp only [hfdef, if_pos hne]; exact hyMS
    · exact (hfA x hx hne).1
  have hfne : ∀ x ∈ S, x ≠ f x := by
    intro x hx
    by_cases hxm : x = xM
    · rw [hxm, hfmax]
      intro heq
      exact absurd (by rw [← hyMθ, ← heq, ← hxMθ]) hstrict.ne
    · have hlt : theta x < theta (f x) :=
        (hfA x hx (fun hh => hxm (hinj x hx xM hxMS (hh.trans hxMθ.symm)))).2.1
      intro hcon
      rw [← hcon] at hlt
      exact lt_irrefl _ hlt
  refine ⟨f, fun x hx => ⟨hmem _ (hfmem x (hmem' x hx)), hfne x (hmem' x hx)⟩, ?_⟩
  unfold setSum
  rw [dif_pos hfin]
  -- split off the θ-max point
  have hsplit := Finset.sum_erase_add S (fun x => azim 0 p x (f x)) hxMS
  rw [← hsplit, hfmax]
  -- inner edges: azimuth = forward θ-gap
  have hxne : ∀ x ∈ S.erase xM, theta x ≠ tMax := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    intro hh
    exact (Finset.mem_erase.mp hx).1 (hinj x hxS xM hxMS (hh.trans hxMθ.symm))
  have hxAB : ∀ x ∈ S.erase xM, theta x < theta (f x) := by
    intro x hx; exact (hfA x ((Finset.mem_erase.mp hx).2) (hxne x hx)).2.1
  have hinner : ∀ x ∈ S.erase xM, azim 0 p x (f x) = theta (f x) - theta x := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have h2 := hxAB x hx
    rcases p7_theta_comp hp he₀ (hncol x hxS) (hncol (f x) (hfmem x hxS)) with h | h
    · exact h
    · exfalso
      linarith [h, azim_lt_two_pi 0 p x (f x), h2]
  rw [Finset.sum_congr rfl fun x hx => hinner x hx]
  -- the successor map restricts to a bijection `S.erase xM → S.erase yM`
  have hfB : ∀ x ∈ S.erase xM, f x ∈ S.erase yM := by
    intro x hx
    have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
    have hlt := hxAB x hx
    refine Finset.mem_erase.mpr ⟨fun heq => ?_, hfmem x hxS⟩
    rw [heq, hyMθ] at hlt
    linarith [hyMin x hxS]
  have hinjA : ∀ x₁ ∈ S.erase xM, ∀ x₂ ∈ S.erase xM, f x₁ = f x₂ → x₁ = x₂ := by
    intro x₁ h₁ x₂ h₂ heq
    by_contra hne2
    have hx₁ : x₁ ∈ S := (Finset.mem_erase.mp h₁).2
    have hx₂ : x₂ ∈ S := (Finset.mem_erase.mp h₂).2
    have hmin₁ : ∀ w₁ ∈ S, theta x₁ < theta w₁ → theta (f x₂) ≤ theta w₁ := by
      rw [← heq]; exact (hfA x₁ hx₁ (hxne x₁ h₁)).2.2
    have hmin₂ : ∀ w₁ ∈ S, theta x₂ < theta w₁ → theta (f x₁) ≤ theta w₁ := by
      rw [heq]; exact (hfA x₂ hx₂ (hxne x₂ h₂)).2.2
    rcases lt_trichotomy (theta x₁) (theta x₂) with h | h | h
    · exact absurd (hxAB x₂ h₂) (not_lt.mpr (hmin₁ x₂ hx₂ h))
    · exact hne2 (hinj x₁ hx₁ x₂ hx₂ h)
    · exact absurd (hxAB x₁ h₁) (not_lt.mpr (hmin₂ x₁ hx₁ h))
  have hbij : (S.erase xM).sum (fun x => theta (f x))
      = (S.erase yM).sum theta := by
    refine Finset.sum_bij (fun x _ => f x) hfB hinjA ?_ (fun _ _ => rfl)
    intro y hy
    have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
    have hyNe : y ≠ yM := (Finset.mem_erase.mp hy).1
    have hyθ : theta y ≠ tMin := fun hh =>
      hyNe (hinj y hyS yM hyMS (hh.trans hyMθ.symm))
    -- the θ-predecessor of `y`: θ-max among the points strictly below θ y
    obtain ⟨w₀, hw₀T⟩ : (S.filter (fun w => theta w < theta y)).Nonempty := ⟨yM,
      Finset.mem_filter.mpr ⟨hyMS, by
        rw [hyMθ]
        exact lt_of_le_of_ne (hyMin y hyS) (fun hh => hyθ hh.symm)⟩⟩
    have hTimgne : ((S.filter (fun w => theta w < theta y)).image theta).Nonempty :=
      ⟨theta w₀, Finset.mem_image.mpr ⟨w₀, hw₀T, rfl⟩⟩
    obtain ⟨u, huTimg, huTmax⟩ : ∃ u ∈ (S.filter (fun w => theta w < theta y)).image theta,
        ∀ u' ∈ (S.filter (fun w => theta w < theta y)).image theta, u' ≤ u :=
      ⟨((S.filter (fun w => theta w < theta y)).image theta).max' hTimgne,
        ((S.filter (fun w => theta w < theta y)).image theta).max'_mem hTimgne,
        fun t' ht' => Finset.le_max' ((S.filter (fun w => theta w < theta y)).image theta) t' ht'⟩
    obtain ⟨x, hxT, hxθu⟩ := Finset.mem_image.mp huTimg
    have hxT' : x ∈ S ∧ theta x < theta y := Finset.mem_filter.mp hxT
    have hxMne : x ≠ xM := by
      intro heq
      rw [heq, hxMθ] at hxT'
      exact absurd hxT'.2 (not_lt.2 (hxMax y hyS))
    have hxtMax : theta x ≠ tMax := fun hh =>
      hxMne (hinj x hxT'.1 xM hxMS (hh.trans hxMθ.symm))
    have hxABx : theta x < theta (f x) := (hfA x hxT'.1 hxtMax).2.1
    have hxmin : ∀ w₁ ∈ S, theta x < theta w₁ → theta (f x) ≤ theta w₁ :=
      (hfA x hxT'.1 hxtMax).2.2
    have hle : theta (f x) ≤ theta y := hxmin y hyS hxT'.2
    have heqθ : theta (f x) = theta y := by
      rcases lt_or_eq_of_le hle with h | h
      · exfalso
        have hfT : f x ∈ S.filter (fun w => theta w < theta y) :=
          Finset.mem_filter.mpr ⟨hfmem x hxT'.1, h⟩
        have hmax := huTmax (theta (f x)) (Finset.mem_image.mpr ⟨f x, hfT, rfl⟩)
        rw [← hxθu] at hmax
        linarith [hmax, hxABx]
      · exact h
    refine ⟨x, Finset.mem_erase.mpr ⟨hxMne, hxT'.1⟩,
      hinj (f x) (hfmem x hxT'.1) y hyS heqθ⟩
  -- telescoping around the circle
  have hAsplit := Finset.sum_erase_add S theta hxMS
  have hBsplit := Finset.sum_erase_add S theta hyMS
  have hA2 : (S.erase xM).sum theta = S.sum theta - theta xM := by
    rw [← hAsplit]; ring
  have hB2 : (S.erase yM).sum theta = S.sum theta - theta yM := by
    rw [← hBsplit]; ring
  have hsub : (S.erase xM).sum (fun x => theta (f x) - theta x)
      + (S.erase xM).sum theta
      = (S.erase xM).sum (fun x => theta (f x)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => sub_add_cancel _ _
  have hsub2 : (S.erase xM).sum (fun x => theta (f x) - theta x)
      = (S.erase xM).sum (fun x => theta (f x)) - (S.erase xM).sum theta := by
    linarith [hsub]
  rw [hsub2, hbij, hB2, hA2]
  -- the wrap edge: azimuth from the θ-max to the θ-min
  have hxMθa : azim 0 p e₀ xM = tMax := hthetaeq xM ▸ hxMθ
  have hyMθa : azim 0 p e₀ yM = tMin := hthetaeq yM ▸ hyMθ
  have hwrap : azim 0 p xM yM = theta yM - theta xM + 2 * Real.pi := by
    rcases p7_theta_comp hp he₀ (hncol xM hxMS) (hncol yM hyMS) with h | h
    · exfalso
      have h1 : azim 0 p e₀ yM - azim 0 p e₀ xM < 0 := by
        rw [hyMθa, hxMθa]; linarith
      linarith [h, h1, azim_nonneg 0 p xM yM]
    · exact h
  rw [hwrap, hyMθ, hxMθ]
  linarith


/-- HL `ANGLE_SUM_BOUND` (Rogers.hl:5992). -/
theorem ANGLE_SUM_BOUND (V : Set V3) (p : V3) (a : ℝ) (ha : 0 ≤ a)
    (hfin : V.Finite) (hcard : 2 ≤ Nat.card V)
    (hazim : ∀ v w, v ∈ V → w ∈ V → v ≠ w → a < azim 0 p v w) :
    a * (Nat.card V) < 2 * Real.pi := by
  have hazim' : ∀ v w : V3, v ∈ V → w ∈ V → v ≠ w → 0 < azim 0 p v w :=
    fun v w hv hw hne => lt_of_le_of_lt ha (hazim v w hv hw hne)
  obtain ⟨f, hf, hsum⟩ := ANGLE_SUM_lemma V p hfin hcard hazim'
  haveI : Fintype (↑V : Set V3) := Set.Finite.fintype hfin
  have hcardF : Nat.card V = hfin.toFinset.card := by
    rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset hfin]
  have hsum2 : ∑ w ∈ hfin.toFinset, azim 0 p w (f w) = 2 * Real.pi := by
    unfold setSum at hsum
    rw [dif_pos hfin] at hsum
    exact hsum
  rw [← hsum2, hcardF]
  have hFne : hfin.toFinset.Nonempty := by
    have h2 : 0 < hfin.toFinset.card := by
      rw [← hcardF]
      exact lt_of_lt_of_le (by norm_num : (0:ℕ) < 2) hcard
    exact Finset.card_pos.mp h2
  have hmem : ∀ w ∈ hfin.toFinset, a < azim 0 p w (f w) := by
    intro w hw
    have hwV : w ∈ V := by simpa using hw
    exact hazim w (f w) hwV ((hf w hwV).1) (hf w hwV).2
  show a * hfin.toFinset.card < ∑ w ∈ hfin.toFinset, azim 0 p w (f w)
  calc a * hfin.toFinset.card = ∑ w ∈ hfin.toFinset, a := by
        simp; ring
    _ < ∑ w ∈ hfin.toFinset, azim 0 p w (f w) :=
        Finset.sum_lt_sum_of_nonempty hFne hmem

/-- HL `DIHV_LE_AZIM` (Rogers.hl:6037). -/
theorem DIHV_LE_AZIM (v w x y : V3) (h1 : ¬ Collinear3 v w x)
    (h2 : ¬ Collinear3 v w y) : dihV v w x y ≤ azim v w x y := by
  by_cases hge : Real.pi ≤ azim v w x y
  · have hdih : dihV v w x y ≤ Real.pi := by
      rw [dihV, arcV]
      exact Real.arccos_le_pi _
    rw [azim_dihv_compl h1 h2 hge]
    linarith [hdih, Real.pi_pos]
  · exact (azim_dihv_same h1 h2 (lt_of_not_ge hge)).symm.le

/-- HL `IN_PLANE_NOT_COLLINEAR` (Rogers.hl:6049). -/
theorem IN_PLANE_NOT_COLLINEAR (v n : V3) (hv : v ≠ 0) (hn : n ≠ 0)
    (horth : n ⬝ᵥ v = 0) : ¬ Collinear3 0 n v := by
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := n) (w1 := v) hn).mp hcol
  have hv' : v = c • n := by simpa using hc
  have h1 : n ⬝ᵥ v = c * (n ⬝ᵥ n) := by
    rw [hv', ← inner_eq_dot n (c • n), real_inner_smul_right, ← inner_eq_dot n n]
  rw [horth] at h1
  have hnn : (0:ℝ) < n ⬝ᵥ n := by
    have hnsq : ‖(n : V3)‖ ^ 2 = n ⬝ᵥ n := norm_sq_eq_dot n
    rw [← hnsq]
    positivity
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp h1.symm with h' | h'
    · exact h'
    · exact absurd h' (ne_of_gt hnn)
  rw [hc0] at hv'
  simp at hv'
  exact hv hv'

/-- HL `ANGLE_EQ_DIHV` (Rogers.hl:6059). -/
theorem ANGLE_EQ_DIHV (v w n : V3) (hv : v ≠ 0) (hw : w ≠ 0) (hn : n ≠ 0)
    (h1 : n ⬝ᵥ v = 0) (h2 : n ⬝ᵥ w = 0) :
    EuclideanGeometry.angle v 0 w = dihV 0 n v w := by
  have hnn : (0:ℝ) < n ⬝ᵥ n := by
    have hnsq : ‖(n:V3)‖ ^ 2 = n ⬝ᵥ n := norm_sq_eq_dot n
    rw [← hnsq]; positivity
  have hivn : inner ℝ v n = 0 := by
    rw [real_inner_comm, inner_eq_dot]
    exact h1
  have hiwn : inner ℝ w n = 0 := by
    rw [real_inner_comm, inner_eq_dot]
    exact h2
  have hcomm : (v ⬝ᵥ n) = (n ⬝ᵥ v) := dotProduct_comm v.ofLp n.ofLp
  have hcomm' : (w ⬝ᵥ n) = (n ⬝ᵥ w) := dotProduct_comm w.ofLp n.ofLp
  -- the orthogonal projections of `v` and `w` onto the plane perpendicular to `n`
  have hvap : ((n ⬝ᵥ n : ℝ) • v - (v ⬝ᵥ n) • n : V3) = (n ⬝ᵥ n) • v := by
    rw [hcomm, h1, zero_smul, sub_zero]
  have hvbp : ((n ⬝ᵥ n : ℝ) • w - (w ⬝ᵥ n) • n : V3) = (n ⬝ᵥ n) • w := by
    rw [hcomm', h2, zero_smul, sub_zero]
  have hvapne : ((n ⬝ᵥ n : ℝ) • v : V3) ≠ 0 := by
    simp only [smul_eq_zero, ne_eq, hnn.ne', hv, or_false, false_and, not_false_iff]
  have hvbpne : ((n ⬝ᵥ n : ℝ) • w : V3) ≠ 0 := by
    simp only [smul_eq_zero, ne_eq, hnn.ne', hw, or_false, false_and, not_false_iff]
  have h2' : dihV 0 n v w = Real.arccos (inner ℝ v w / (dist v 0 * dist w 0)) := by
    rw [dihV]
    simp only [sub_zero]
    rw [hvap, hvbp, p7_arcV_eq_angle, EuclideanGeometry.angle, vsub_eq_sub,
      vsub_eq_sub, sub_zero, sub_zero, InnerProductGeometry.angle,
      real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul]
    simp only [Real.norm_eq_abs, abs_of_pos hnn, ← dist_zero_right]
    congr 1
    field_simp [hnn.ne', (dist_pos.mpr hv).ne', (dist_pos.mpr hw).ne']
    have hdd : dist (n ⬝ᵥ n) 0 = (n ⬝ᵥ n : ℝ) := by
      rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hnn]
    rw [hdd]
    ring
  have h1' : EuclideanGeometry.angle v 0 w =
      Real.arccos (inner ℝ v w / (dist v 0 * dist w 0)) := by
    rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
      InnerProductGeometry.angle, ← dist_zero_right, ← dist_zero_right]
  rw [h1', h2']

/-- HL `PYTHAGORAS_PROJECTION` (Rogers.hl:6079): with `x` in the hyperplane
orthogonal to `n`, the segment to any `y` splits at the projection foot. -/
theorem PYTHAGORAS_PROJECTION (x y n : V3) (h : x ⬝ᵥ n = 0) :
    dist x y ^ 2 = dist x (projection y n) ^ 2 + dist (projection y n) y ^ 2 := by
  rcases eq_or_ne n 0 with h0 | hn
  · subst h0
    simp [projection]
  have hnn := p7_dot_self_ne_zero n hn
  have hproj : projection y n = y - ((y ⬝ᵥ n) / (n ⬝ᵥ n)) • n := rfl
  set c := (y ⬝ᵥ n) / (n ⬝ᵥ n) with hcd
  have hcn : c * (n ⬝ᵥ n) = y ⬝ᵥ n := by
    rw [hcd]; field_simp
  have hinn : inner ℝ x n = 0 := by rw [inner_eq_dot]; exact h
  have d2i : ∀ z t : V3, dist z t ^ 2 = inner ℝ (z - t) (z - t) := by
    intro z t
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  have v1 : inner ℝ (x - y) n = -inner ℝ y n := by
    rw [inner_sub_left, hinn]; ring
  have v2 : inner ℝ n (x - y) = -inner ℝ y n := by
    rw [real_inner_comm]; exact v1
  have v3 : c * inner ℝ n n = inner ℝ y n := by
    rw [inner_eq_dot n n, inner_eq_dot y n]; exact hcn
  have e4 : x - (y - c • n) = (x - y) + c • n := by abel
  have e5 : (y - c • n) - y = ((-1 : ℝ) • (c • n) : V3) := by module
  rw [hproj, d2i, d2i, d2i, e4, e5, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, v1, v2, v3,
    inner_eq_dot (x - y) (x - y), inner_eq_dot y n]
  ring

/-- HL `OBTUSE_ANGLE_PROJECTION` (Rogers.hl:6113). -/
theorem OBTUSE_ANGLE_PROJECTION (a w n : V3)
    (h : Real.pi / 2 < EuclideanGeometry.angle a 0 w) (ha : a ⬝ᵥ n = 0) :
    Real.pi / 2 < EuclideanGeometry.angle a 0 (projection w n) := by
  have h1 := (ANGLE_GT_PI2 a 0 w).mp h
  have hia : inner ℝ a n = 0 := by rw [inner_eq_dot]; exact ha
  have hi : inner ℝ a (projection w n) = inner ℝ a w := by
    simp only [projection]
    rw [inner_sub_right, real_inner_smul_right, hia]
    ring
  have hsub : inner ℝ (a - 0) (projection w n - 0) = inner ℝ (a - 0) (w - 0) := by
    rw [inner_sub_right, inner_sub_right, inner_zero_right, sub_zero, sub_zero, hi,
      sub_zero]
  have hP : inner ℝ (a - 0) (projection w n - 0) < 0 := by
    rw [hsub, inner_eq_dot (a - 0) (w - 0)]
    exact (p7_vec_pi2_dot (a - 0) (w - 0)).mp h
  change Real.pi / 2 < InnerProductGeometry.angle (a - 0) (projection w n - 0)
  exact (p7_vec_pi2 (a - 0) (projection w n - 0)).mpr hP

/-! ## XYOFCGX support kit (bridges; HL proves these inline) -/

/-- Cosine of `arcV u x y` (junk-free form, needs the two distances nonzero). -/
private theorem p7_cos_arcV (u x y : V3) (hxu : x ≠ u) (hyu : y ≠ u) :
    Real.cos (arcV u x y) = ((x - u) ⬝ᵥ (y - u)) / (dist x u * dist y u) := by
  have hpos : (0:ℝ) < dist x u * dist y u :=
    mul_pos (dist_pos.mpr hxu) (dist_pos.mpr hyu)
  have hcs : |((x - u : V3)) ⬝ᵥ (y - u)| ≤ dist x u * dist y u := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (x - u) (y - u)
    rw [Real.norm_eq_abs] at h
    rw [inner_eq_dot] at h
    rw [dist_eq_norm]
    exact h
  have hb1 : -(1:ℝ) ≤ ((x - u) ⬝ᵥ (y - u)) / (dist x u * dist y u) := by
    rw [le_div_iff₀ hpos]
    have h2 := (abs_le.mp hcs).1
    linarith
  have hb2 : ((x - u) ⬝ᵥ (y - u)) / (dist x u * dist y u) ≤ 1 := by
    rw [div_le_iff₀ hpos]
    have h2 := (abs_le.mp hcs).2
    linarith
  rw [arcV, Real.cos_arccos hb1 hb2]

/-- Squaring against `√2` (used throughout the XYOFCGX family). -/
private theorem p7_sq_lt_two {r : ℝ} (hr0 : 0 ≤ r) (hrlt : r < Real.sqrt 2) : r ^ 2 < 2 := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have := sq_lt_sq' (by linarith [hr0, Real.sqrt_nonneg 2]) hrlt
  rwa [h2] at this

/-- Pi-level identity behind the `RLXWSTK` step of `XYOFCGX_4_0`: expanding
the dot of the two projected vectors (coercion-free at `Fin 3 → ℝ`, so the
`dotProduct` lemmas apply syntactically). -/
private theorem p7_dot_expand (x' y' v' : Fin 3 → ℝ) :
    ((v' ⬝ᵥ v') • x' - (x' ⬝ᵥ v') • v') ⬝ᵥ ((v' ⬝ᵥ v') • y' - (y' ⬝ᵥ v') • v')
        = (v' ⬝ᵥ v') * ((v' ⬝ᵥ v') * (x' ⬝ᵥ y') - (x' ⬝ᵥ v') * (y' ⬝ᵥ v')) := by
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  ring

/-- A finite set of cardinality `3` is a triple of pairwise distinct points
(analogue of PA6's `CARD_1_IMP_SING` / `CARD_2_IMP_DOUBLE`). -/
private theorem p7_card_3_imp_triple {α : Type*} (s : Set α) (h1 : s.Finite)
    (h2 : Nat.card s = 3) :
    ∃ a b c : α, s = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  haveI := h1.fintype
  have hF : (h1.toFinset : Set α) = s := h1.coe_toFinset
  have hc : h1.toFinset.card = 3 := by
    have hct : h1.toFinset.card = Nat.card s := by
      rw [h1.card_toFinset, Nat.card_eq_fintype_card]
    omega
  have hpos : 0 < h1.toFinset.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hmem : a ∈ s := by rw [← hF]; exact ha
  have hd : (↑(h1.toFinset.erase a) : Set α) = s \ ({a} : Set α) := by
    rw [Finset.coe_erase, hF]
  have h2' : Nat.card ↑(s \ ({a} : Set α)) = 2 := by
    rw [← hd, Nat.card_eq_fintype_card, ← Set.toFinset_card, Finset.toFinset_coe]
    have he := Finset.card_erase_of_mem ha
    omega
  obtain ⟨b, c, hSbc, hbc⟩ :=
    CARD_2_IMP_DOUBLE (s \ ({a} : Set α)) (h1.subset Set.sdiff_subset) h2'
  have hbS : b ∈ s \ ({a} : Set α) := by rw [hSbc]; simp
  have hba : b ≠ a := (Set.mem_sdiff_singleton.mp hbS).2
  have hcS : c ∈ s \ ({a} : Set α) := by rw [hSbc]; simp
  have hca : c ≠ a := (Set.mem_sdiff_singleton.mp hcS).2
  refine ⟨a, b, c, ?_, fun h => hba h.symm, fun h => hca h.symm, hbc⟩
  have hins : insert a (s \ ({a} : Set α)) = s := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmem]
  rw [← hins, hSbc]

/-- If `0` lies in the affine hull of three points, a nonzero vector is
orthogonal to all three (the `LOWDIM_SUBSET_HYPERPLANE` route of the HOL
`XYOFCGX_3_0`, done by finrank arithmetic). -/
private theorem p7_exists_normal3 {a b c : V3}
    (h0 : (0:V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3)) :
    ∃ n : V3, n ≠ 0 ∧ a ⬝ᵥ n = 0 ∧ b ⬝ᵥ n = 0 ∧ c ⬝ᵥ n = 0 := by
  classical
  set K : Submodule ℝ V3 := Submodule.span ℝ ({b - a, c - a} : Set V3) with hK
  have hmemBA : (b - a : V3) ∈ K := Submodule.subset_span (by simp)
  have hmemCA : (c - a : V3) ∈ K := Submodule.subset_span (by simp)
  have hKle : Module.finrank ℝ K ≤ 2 := by
    rcases eq_or_ne b c with hbc | hbc
    · have hK' : K = Submodule.span ℝ ({b - a} : Set V3) := by
        rw [hK]
        refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
        · intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl
          · simp
          · rw [hbc]
            simp
        · intro x hx
          simp only [Set.mem_singleton_iff] at hx
          simp [hx]
      rw [hK']
      have h := finrank_span_le_card (R := ℝ) (M := V3) ({b - a} : Set V3)
      rw [Set.toFinset_singleton, Finset.card_singleton] at h
      exact le_trans h (by norm_num)
    · have h := finrank_span_le_card (R := ℝ) (M := V3) ({b - a, c - a} : Set V3)
      rw [Set.toFinset_insert, Set.toFinset_singleton,
        Finset.card_insert_of_notMem (by simp [hbc])] at h
      exact le_trans h (by norm_num)
  -- every difference of two of `a b c` lies in `K`
  have hdiffs : ∀ p ∈ ({a, b, c} : Set V3), ∀ q ∈ ({a, b, c} : Set V3),
      p - q ∈ K := by
    intro p hp q hq
    have hpa : a = p ∨ b = p ∨ c = p := by
      rcases Set.mem_insert_iff.mp hp with h | h
      · exact Or.inl h.symm
      · rcases Set.mem_insert_iff.mp h with h2 | h2
        · exact Or.inr (Or.inl h2.symm)
        · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp h2).symm)
    have hqa : a = q ∨ b = q ∨ c = q := by
      rcases Set.mem_insert_iff.mp hq with h | h
      · exact Or.inl h.symm
      · rcases Set.mem_insert_iff.mp h with h2 | h2
        · exact Or.inr (Or.inl h2.symm)
        · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp h2).symm)
    rcases hpa with rfl | rfl | rfl <;> rcases hqa with rfl | rfl | rfl
    · simpa using Submodule.zero_mem K
    · rw [show (a - b : V3) = -(b - a) from by abel]
      exact Submodule.neg_mem K hmemBA
    · rw [show (a - c : V3) = -(c - a) from by abel]
      exact Submodule.neg_mem K hmemCA
    · exact hmemBA
    · simpa using Submodule.zero_mem K
    · rw [show (b - c : V3) = (b - a) - (c - a) from by abel]
      exact Submodule.sub_mem K hmemBA hmemCA
    · exact hmemCA
    · rw [show (c - b : V3) = -((b - a) - (c - a)) from by abel]
      exact Submodule.neg_mem K (Submodule.sub_mem K hmemBA hmemCA)
    · simpa using Submodule.zero_mem K
  have hvsle : vectorSpan ℝ ({a, b, c} : Set V3) ≤ K := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro x ⟨p, hp, q, hq, rfl⟩
    exact hdiffs p hp q hq
  have hmem0 : ((0:V3) -ᵥ a) ∈ vectorSpan ℝ ({a, b, c} : Set V3) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction h0 (mem_affineSpan ℝ (by simp))
  have hna : (-(a:V3)) ∈ K := by
    have h2 : ((0:V3) -ᵥ a) ∈ K := hvsle hmem0
    simpa using h2
  -- the orthogonal complement of `K` is nontrivial
  have hfdV3 : Module.Finite ℝ V3 := inferInstance
  have htop : Module.finrank ℝ V3 = 3 := finrank_euclideanSpace_fin
  have hadd := K.finrank_add_finrank_orthogonal
  have hpos : (0:ℕ) < Module.finrank ℝ (Submodule.orthogonal K) := by omega
  obtain ⟨n, hnK, hn0⟩ : ∃ n ∈ Submodule.orthogonal K, n ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hbot : Submodule.orthogonal K = ⊥ := by
      ext x
      constructor
      · intro hmem
        rw [Submodule.mem_bot]
        exact hcon x hmem
      · intro hzero
        rw [Submodule.mem_bot] at hzero
        simp [hzero]
    rw [hbot, finrank_bot] at hpos
    omega
  have horth : ∀ z ∈ K, inner ℝ n z = 0 := by
    rw [Submodule.mem_orthogonal'] at hnK
    exact hnK
  have hinna : inner ℝ n a = 0 := by
    have h2 : inner ℝ n (-(a:V3)) = 0 := horth _ hna
    rw [inner_neg_right] at h2
    linarith
  refine ⟨n, hn0, ?_, ?_, ?_⟩
  · rw [← inner_eq_dot, real_inner_comm]
    exact hinna
  · have h1 := horth (b - a) hmemBA
    rw [inner_sub_right] at h1
    rw [← inner_eq_dot, real_inner_comm]
    linarith
  · have h1 := horth (c - a) hmemCA
    rw [inner_sub_right] at h1
    rw [← inner_eq_dot, real_inner_comm]
    linarith


/-! ## XYOFCGX (nearest-neighbor gap) .. XNHPWAB1 -/

/-- HL `XYOFCGX_3_0` (Rogers.hl:6121): in a packing, no point of `V \ S`
is nearer the circumcenter than any point of `S` (3-point case). -/
theorem XYOFCGX_3_0 (V S : Set V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hc : circumcenter S = 0)
    (hr : radV S < Real.sqrt 2) (hcard : Nat.card S = 3) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v 0 > dist u 0 := by
  intro u v hu hv
  have hfin : S.Finite :=
    finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp hind)
  have hrad : ∀ z ∈ S, dist z 0 = radV S := fun z hz => by
    have h := OAPVION2 S hind z hz
    rw [hc, dist_comm] at h
    exact h.symm
  by_cases hcomp : dist v (0:V3) > dist u (0:V3)
  · exact hcomp
  · exfalso
    push_neg at hcomp
    have hdv : dist v 0 ≤ radV S := hcomp.trans (hrad u hu).le
    obtain ⟨a, b, c, hSab, hab, hac, hbc⟩ := p7_card_3_imp_triple S hfin hcard
    have hSne : S ≠ ∅ := by
      intro hcon
      rw [hcon] at hu
      exact hu
    have h0aff : (0:V3) ∈ (affineSpan ℝ ({a, b, c} : Set V3) : Set V3) := by
      rw [← hc, hSab]
      exact OAPVION1 _ (by rw [← hSab]; exact hSne) (by rw [← hSab]; exact hind)
    obtain ⟨n, hn0, han, hbn, hcn⟩ := p7_exists_normal3 h0aff
    have dotS : ∀ z ∈ S, z ⬝ᵥ n = 0 := by
      intro z hz
      rw [hSab] at hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact han
      · rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact hbn
        · rw [Set.mem_singleton_iff.mp hz]; exact hcn
    set w := projection v n with hwdef
    have hwn : w ⬝ᵥ n = 0 := by
      have hnn : inner ℝ n n ≠ 0 := by
        rw [inner_eq_dot]
        exact p7_dot_self_ne_zero n hn0
      rw [hwdef, projection, ← inner_eq_dot, inner_sub_left, real_inner_smul_left]
      rw [← inner_eq_dot v n]
      rw [← inner_eq_dot n n]
      rw [div_mul_cancel₀ _ hnn]
      ring
    have hwne : w ≠ 0 := by
      intro h0
      have h2le : (2:ℝ) ≤ dist u v :=
        hV.dist_ge_two (hSV hu) hv.1 (fun hh => hv.2 (by rw [← hh]; exact hu))
      have hpy := PYTHAGORAS_PROJECTION u v n (dotS u hu)
      rw [← hwdef, h0, hrad u hu, dist_comm 0 v] at hpy
      have hrad0 : 0 ≤ radV S := by rw [← hrad u hu]; exact dist_nonneg
      have hb1 := p7_sq_lt_two hrad0 hr
      have hb2 := p7_sq_lt_two dist_nonneg (lt_of_le_of_lt hdv hr)
      have hge : (4:ℝ) ≤ dist u v ^ 2 := by
        have hnn2 : (0:ℝ) ≤ dist u v := dist_nonneg
        nlinarith [h2le, hnn2]
      have hlt : dist u v ^ 2 < (2:ℝ) + 2 := by
        calc dist u v ^ 2 = radV S ^ 2 + dist v 0 ^ 2 := hpy
          _ < 2 + 2 := by linarith [hb1, hb2]
      linarith [hge, hlt]
    have hz0 : ∀ z ∈ S, z ≠ 0 := by
      intro z hz
      refine fun hzz => CIRCUMCENTER_NOT_EQ S hind (by omega) z hz ?_
      rw [hzz]
      exact hc
    have hobtuse : ∀ z ∈ S, Real.pi / 2 < EuclideanGeometry.angle z 0 w := by
      intro z hz
      have hL := XYOFCGX_lemma0 V S 0 v hV hSV hind hc.symm hr hv (by rwa [dist_comm])
        (by omega)
      have hobs := hL.1 z hz
      have hang : Real.pi / 2 < EuclideanGeometry.angle v 0 z := by
        rwa [p7_arcV_eq_angle] at hobs
      rw [EuclideanGeometry.angle_comm] at hang
      exact OBTUSE_ANGLE_PROJECTION z v n hang (dotS z hz)
    have hwnS : w ∉ S := by
      intro hws
      have h0w := hobtuse w hws
      rw [EuclideanGeometry.angle, vsub_eq_sub, sub_zero,
        InnerProductGeometry.angle_self hwne] at h0w
      linarith [Real.pi_pos]
    -- `insert w S` is a 4-point fan around the normal `n`, so the angle sum
    -- around `n` would exceed `2π` — contradiction.
    have hcardW : Nat.card ↑(insert w S) = 4 := by
      haveI : Fintype ↥S := hfin.fintype
      have h1 : Fintype.card ↥(insert w S) = Fintype.card ↥S + 1 := card_insert S hwnS
      have h3 : Fintype.card ↥S = 3 := by
        rw [← Nat.card_eq_fintype_card]
        exact hcard
      rw [Nat.card_eq_fintype_card, h1, h3]
    have hazim : ∀ x y : V3, x ∈ insert w S → y ∈ insert w S → x ≠ y →
        Real.pi / 2 < azim 0 n x y := by
      intro x y hx hy hxy
      have hx0 : x ≠ 0 := by
        rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · exact hwne
        · exact hz0 x hxS
      have hy0 : y ≠ 0 := by
        rcases Set.mem_insert_iff.mp hy with rfl | hyS
        · exact hwne
        · exact hz0 y hyS
      have hxn : x ⬝ᵥ n = 0 := by
        rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · exact hwn
        · exact dotS x hxS
      have hyn : y ⬝ᵥ n = 0 := by
        rcases Set.mem_insert_iff.mp hy with rfl | hyS
        · exact hwn
        · exact dotS y hyS
      have hncx : ¬ Collinear3 0 n x := by
        refine IN_PLANE_NOT_COLLINEAR x n hx0 hn0 ?_
        rw [dotProduct_comm]
        exact hxn
      have hncy : ¬ Collinear3 0 n y := by
        refine IN_PLANE_NOT_COLLINEAR y n hy0 hn0 ?_
        rw [dotProduct_comm]
        exact hyn
      have hang : Real.pi / 2 < EuclideanGeometry.angle x 0 y := by
        rcases Set.mem_insert_iff.mp hx with rfl | hxS
        · have hyS : y ∈ S := by
            rcases Set.mem_insert_iff.mp hy with h | h
            · exact absurd h.symm hxy
            · exact h
          have hyw := hobtuse y hyS
          rw [EuclideanGeometry.angle_comm w 0 y]
          exact hyw
        rcases Set.mem_insert_iff.mp hy with rfl | hyS
        · exact hobtuse x hxS
        · have hL := XYOFCGX_lemma0 V S 0 v hV hSV hind hc.symm hr hv
            (by rwa [dist_comm]) (by omega)
          have hobs := hL.2 x hxS y hyS hxy
          rwa [p7_arcV_eq_angle] at hobs
      have hdeq : EuclideanGeometry.angle x 0 y = dihV 0 n x y :=
        ANGLE_EQ_DIHV x y n hx0 hy0 hn0 (by rw [dotProduct_comm]; exact hxn)
          (by rw [dotProduct_comm]; exact hyn)
      rw [hdeq] at hang
      exact lt_of_lt_of_le hang (DIHV_LE_AZIM 0 n x y hncx hncy)
    have hWfin : (insert w S).Finite := hfin.insert w
    have hbound := ANGLE_SUM_BOUND (insert w S) n (Real.pi / 2) (by positivity) hWfin
      (by rw [hcardW]; norm_num) hazim
    rw [hcardW] at hbound
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    linarith

/-- With `v`, `x`, `y` pairwise non-collinear at the origin and all three
pairwise dot products (against `v`) negative, the dihedral angle along `0v`
between the half-planes of `x` and `y` is obtuse: `cos (dihV 0 v x y) < 0`
(the `RLXWSTK` step of the HOL `XYOFCGX_4_0`, done by direct computation). -/
private theorem p7_cos_dihV_lt_zero {x y v : V3} (hv : v ≠ 0) (hx : x ≠ 0)
    (hy : y ≠ 0) (hvv : 0 < v ⬝ᵥ v) (hxy : x ⬝ᵥ y < 0) (hβ : x ⬝ᵥ v < 0)
    (hγ : y ⬝ᵥ v < 0) (hncx : ¬ Collinear3 0 v x) (hncy : ¬ Collinear3 0 v y) :
    Real.cos (dihV 0 v x y) < 0 := by
  -- the orthogonal projections of `x`, `y` into the plane perpendicular to `v`
  have hvapne : ((v ⬝ᵥ v : ℝ) • x - (x ⬝ᵥ v) • v : V3) ≠ 0 := by
    intro h0
    have h2 : ((v ⬝ᵥ v : ℝ)) • x = (x ⬝ᵥ v) • v := eq_of_sub_eq_zero h0
    have h3 : x = ((x ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by
      have h4 : ((v ⬝ᵥ v : ℝ))⁻¹ • ((x ⬝ᵥ v) • v) = ((x ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by
        rw [smul_smul, inv_mul_eq_div]
      rw [← h4, ← h2, inv_smul_smul₀ (ne_of_gt hvv)]
    exact hncx
      ((collinear3_iff_smul (v := 0) (w := v) (w1 := x) hv).mpr
        ⟨(x ⬝ᵥ v) / (v ⬝ᵥ v), by rw [sub_zero, sub_zero]; exact h3⟩)
  have hvbpne : ((v ⬝ᵥ v : ℝ) • y - (y ⬝ᵥ v) • v : V3) ≠ 0 := by
    intro h0
    have h2 : ((v ⬝ᵥ v : ℝ)) • y = (y ⬝ᵥ v) • v := eq_of_sub_eq_zero h0
    have h3 : y = ((y ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by
      have h4 : ((v ⬝ᵥ v : ℝ))⁻¹ • ((y ⬝ᵥ v) • v) = ((y ⬝ᵥ v) / (v ⬝ᵥ v)) • v := by
        rw [smul_smul, inv_mul_eq_div]
      rw [← h4, ← h2, inv_smul_smul₀ (ne_of_gt hvv)]
    exact hncy
      ((collinear3_iff_smul (v := 0) (w := v) (w1 := y) hv).mpr
        ⟨(y ⬝ᵥ v) / (v ⬝ᵥ v), by rw [sub_zero, sub_zero]; exact h3⟩)
  rw [dihV]
  simp only [sub_zero]
  rw [p7_cos_arcV 0 _ _ hvapne hvbpne]
  simp only [sub_zero]
  -- the numerator: ⟨αx - βv, αy - γv⟩ = α²⟨x,y⟩ - αβγ < 0 with α = v·v,
  -- β = x·v < 0, γ = y·v < 0, ⟨x,y⟩ < 0
  have hden : (0:ℝ) < dist ((v ⬝ᵥ v) • x - (x ⬝ᵥ v) • v) 0 *
      dist ((v ⬝ᵥ v) • y - (y ⬝ᵥ v) • v) 0 :=
    mul_pos (dist_pos.mpr hvapne) (dist_pos.mpr hvbpne)
  have hnum : ((v ⬝ᵥ v : ℝ) • x - (x ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • y - (y ⬝ᵥ v) • v) < 0 := by
    have e2 : ((v ⬝ᵥ v : ℝ) • x - (x ⬝ᵥ v) • v) ⬝ᵥ ((v ⬝ᵥ v) • y - (y ⬝ᵥ v) • v)
        = (v ⬝ᵥ v) * ((v ⬝ᵥ v) * (x ⬝ᵥ y) - (x ⬝ᵥ v) * (y ⬝ᵥ v)) :=
      p7_dot_expand (x : Fin 3 → ℝ) (y : Fin 3 → ℝ) (v : Fin 3 → ℝ)
    rw [e2]
    have h3 : (0:ℝ) < (x ⬝ᵥ v) * (y ⬝ᵥ v) := by
      simpa using mul_pos (neg_pos.mpr hβ) (neg_pos.mpr hγ)
    have h4 : (v ⬝ᵥ v) * (x ⬝ᵥ y) < 0 := mul_neg_of_pos_of_neg hvv hxy
    nlinarith [h3, h4, hvv]
  have hzero : ((0:V3) : Fin 3 → ℝ) = 0 := rfl
  simp only [sub_zero, hzero]
  exact (div_lt_iff₀ hden).mpr (by rw [zero_mul]; exact hnum)

/-- Flyspeck `XYOFCGX_4_0` (`Rogers.hl`): nearest-neighbor distance gap for a 4-point affine-independent subset with circumcenter `0` and `radV S < √2`. -/
theorem XYOFCGX_4_0 (V S : Set V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hc : circumcenter S = 0)
    (hr : radV S < Real.sqrt 2) (hcard : Nat.card S = 4) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v 0 > dist u 0 := by
  intro u v hu hv
  have hfin : S.Finite :=
    finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp hind)
  have hrad : ∀ z ∈ S, dist z 0 = radV S := fun z hz => by
    have h := OAPVION2 S hind z hz
    rw [hc, dist_comm] at h
    exact h.symm
  by_cases hcomp : dist v (0:V3) > dist u (0:V3)
  · exact hcomp
  · exfalso
    push_neg at hcomp
    have hdv : dist v 0 ≤ radV S := hcomp.trans (hrad u hu).le
    have hSne : S ≠ ∅ := by
      intro hcon
      rw [hcon] at hu
      exact hu
    have hv0 : v ≠ 0 := by
      intro h0
      have h2le : (2:ℝ) ≤ dist u v :=
        hV.dist_ge_two (hSV hu) hv.1 (fun hh => hv.2 (by rw [← hh]; exact hu))
      rw [h0] at h2le
      rw [hrad u hu] at h2le
      have h3 : Real.sqrt 2 < 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      linarith
    have hz0 : ∀ z ∈ S, z ≠ 0 := by
      intro z hz
      refine fun hzz => CIRCUMCENTER_NOT_EQ S hind (by omega) z hz ?_
      rw [hzz]
      exact hc
    have hL := XYOFCGX_lemma0 V S 0 v hV hSV hind hc.symm hr hv
      (by rwa [dist_comm]) (by omega)
    obtain ⟨hLi, hLii⟩ := hL
    -- every `z ∈ S` has `v ⬝ᵥ z < 0`, and distinct points of `S` subtend
    -- negative dot products at the origin
    have hdoti : ∀ z ∈ S, v ⬝ᵥ z < 0 := by
      intro z hz
      have hobs := hLi z hz
      have hcos : Real.cos (arcV 0 v z) < 0 := (ARCV_GT_PI2 0 v z).mp hobs
      rw [p7_cos_arcV 0 v z hv0 (hz0 z hz)] at hcos
      have hpos : (0:ℝ) < dist v 0 * dist z 0 :=
        mul_pos (dist_pos.mpr hv0) (dist_pos.mpr (hz0 z hz))
      simpa using (div_lt_iff₀ hpos).mp hcos
    have hdotii : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x ⬝ᵥ y < 0 := by
      intro x hx y hy hxy
      have hobs := hLii x hx y hy hxy
      have hcos : Real.cos (arcV 0 x y) < 0 := (ARCV_GT_PI2 0 x y).mp hobs
      rw [p7_cos_arcV 0 x y (hz0 x hx) (hz0 y hy)] at hcos
      have hpos : (0:ℝ) < dist x 0 * dist y 0 :=
        mul_pos (dist_pos.mpr (hz0 x hx)) (dist_pos.mpr (hz0 y hy))
      simpa using (div_lt_iff₀ hpos).mp hcos
    -- `{0, v, z}` is never collinear for `z ∈ S`
    have hvv : (0:ℝ) < v ⬝ᵥ v := by
      have hnsq : ‖(v:V3)‖ ^ 2 = v ⬝ᵥ v := norm_sq_eq_dot v
      rw [← hnsq]; positivity
    have hncol : ∀ x ∈ S, ¬ Collinear3 0 v x := by
      intro x hx hcol
      obtain ⟨t, htx⟩ := (collinear3_iff_smul (v := 0) (w := v) (w1 := x) hv0).mp hcol
      have htx' : x = t • v := by simpa using htx
      have hxiv : inner ℝ v x < 0 := by rw [inner_eq_dot]; exact hdoti x hx
      have hxv2 : 0 < inner ℝ v v := by rw [inner_eq_dot]; exact hvv
      rw [htx', real_inner_smul_right] at hxiv
      have htneg : t < 0 := by
        by_contra hge
        push_neg at hge
        exact absurd (mul_nonneg hge hxv2.le) (not_le.mpr hxiv)
      -- pick another point of `S` and derive opposite signs
      obtain ⟨w, hwS, hwx⟩ : ∃ z ∈ S, z ≠ x := by
        by_contra hcon
        push_neg at hcon
        have hSx : S = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun z hz => hcon z hz⟩
        rw [hSx] at hcard
        simp at hcard
      have h2 := hdoti w hwS
      have h3 := hdotii x hx w hwS hwx.symm
      have hvw : inner ℝ v w < 0 := by rw [inner_eq_dot]; exact h2
      rw [htx', ← inner_eq_dot, real_inner_smul_left] at h3
      have hpos : (0:ℝ) < t * inner ℝ v w :=
        mul_pos_of_neg_of_neg htneg hvw
      linarith
    -- the azimuths around `0v` between points of `S` all exceed `π/2`
    have hazim : ∀ x y : V3, x ∈ S → y ∈ S → x ≠ y →
        Real.pi / 2 < azim 0 v x y := by
      intro x y hx hy hxy
      have hcx : ¬ Collinear3 0 v x := hncol x hx
      have hcy : ¬ Collinear3 0 v y := hncol y hy
      have hdi : Real.pi / 2 < dihV 0 v x y :=
        (DIHV_GT_PI2 0 v x y).mpr
          (p7_cos_dihV_lt_zero hv0 (hz0 x hx) (hz0 y hy) hvv (hdotii x hx y hy hxy)
            (by rw [dotProduct_comm]; exact hdoti x hx)
            (by rw [dotProduct_comm]; exact hdoti y hy) hcx hcy)
      exact lt_of_lt_of_le hdi (DIHV_LE_AZIM 0 v x y hcx hcy)
    -- the angle-sum bound around the edge `0v` closes the argument
    have hbound := ANGLE_SUM_BOUND S v (Real.pi / 2) (by positivity) hfin
      (by rw [hcard]; norm_num) hazim
    rw [hcard] at hbound
    have hpi : (0:ℝ) < Real.pi := Real.pi_pos
    linarith

/-- The translate of an affinely independent set is affinely independent
(same proof as PA6's private `p6_not_affdep_image`; needed to transport
`XYOFCGX_3_0`/`XYOFCGX_4_0` to general circumcenters). -/
private theorem p7_not_affdep_image (s : Set V3) (a : V3) (h2 : ¬affineDependent s) :
    ¬affineDependent ((fun x : V3 => a + x) '' s) := by
  let hidx : ↥s ≃ (↥((fun x : V3 => a + x) '' s : Set V3)) :=
    { toFun := fun x => ⟨a + (x : V3), ⟨x, x.2, rfl⟩⟩
      invFun := fun y => ⟨(y : V3) - a, by
        obtain ⟨z, hz, heq⟩ := y.2
        rw [← heq]
        simpa using hz⟩
      left_inv := fun x => Subtype.ext (show a + (x : V3) - a = (x : V3) from by simp)
      right_inv := fun y =>
        Subtype.ext (show a + ((y : V3) - a) = (y : V3) from by simp) }
  have hcoe : (fun y : ↥((fun x : V3 => a + x) '' s : Set V3) => (y : V3)) ∘ hidx =
      (AffineEquiv.constVAdd ℝ V3 a) ∘ (fun x : ↥s => (x : V3)) := by
    rfl
  rw [affineDependent, not_not]
  have hA : AffineIndependent ℝ
      ((fun y : ↥((fun x : V3 => a + x) '' s : Set V3) => (y : V3)) ∘ hidx) := by
    rw [hcoe, AffineEquiv.affineIndependent_iff]
    exact not_not.mp h2
  exact (affineIndependent_equiv hidx).mp hA

/-- The packing property is translation invariant. -/
private theorem p7_packing_image (V : Set V3) (a : V3) (hV : Packing V) :
    Packing ((fun x : V3 => a + x) '' V) := by
  intro w hw z hz hlt
  obtain ⟨w', hw', rfl⟩ := hw
  obtain ⟨z', hz', rfl⟩ := hz
  have h2 : dist w' z' < 2 := by
    rwa [← dist_add_left]
  exact congrArg (fun t => a + t) (hV w' hw' z' hz' h2)

/-- HL `XYOFCGX` (Rogers.hl:6559): the general circumcenter-gap statement. -/
theorem XYOFCGX (V S : Set V3) (p : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hind : ¬ affineDependent S) (hp : p = circumcenter S)
    (hr : radV S < Real.sqrt 2) :
    ∀ u v, u ∈ S → v ∈ V \ S → dist v p > dist u p := by
  intro u v hu hv
  have hfin : S.Finite :=
    finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp hind)
  haveI := hfin.fintype
  have hcardle : Nat.card S ≤ 4 := by
    have h2 := (not_not.mp hind).card_le_finrank_succ (k := ℝ) (V := V3) (P := V3)
    have h3 : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range fun x : ↥S => (x : V3))) ≤ 3 := by
      trans Module.finrank ℝ V3
      · exact Submodule.finrank_le _
      · rw [finrank_euclideanSpace_fin]
    rw [Nat.card_eq_fintype_card]
    omega
  have hcardpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨u, hu⟩, hfin⟩
  by_cases h1 : Nat.card S = 1
  · exact XYOFCGX_1 V S p hV hSV hind hp hr (by omega) u hu v hv
  by_cases h2 : Nat.card S = 2
  · exact XYOFCGX_2 V S p hV hSV hind hp hr h2 u hu v hv
  -- translation to the circumcenter-0 setting for the 3- and 4-point cases
  have hSne : S ≠ ∅ := fun hc0 => by
    rw [hc0] at hu; exact hu
  set K : Set V3 := (fun x : V3 => -p + x) '' S with hKdef
  set W : Set V3 := (fun x : V3 => -p + x) '' V with hWdef
  have hwV : Packing W := p7_packing_image V (-p) hV
  have hKV : K ⊆ W := Set.image_mono hSV
  have hindK : ¬ affineDependent K := p7_not_affdep_image S (-p) hind
  have hcK : circumcenter K = 0 := by
    rw [hKdef, CIRCUMCENTER_TRANSLATION S (-p) hSne hind, hp, neg_add_cancel]
  have hrK : radV K < Real.sqrt 2 := by
    rw [hKdef, RADV_TRANSLATION S (-p) hind]
    exact hr
  have hinj : Function.Injective (fun x : V3 => -p + x) := fun a b hab => add_left_cancel hab
  have hcardK : Nat.card K = Nat.card S := Nat.card_image_of_injective hinj S
  have huK : (-p + u) ∈ K := ⟨u, hu, rfl⟩
  have hvW : (-p + v) ∈ W \ K := by
    refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
    rintro ⟨z, hzS, hzeq⟩
    refine hv.2 ?_
    have hzv : z = v := add_left_cancel hzeq
    rw [← hzv]; exact hzS
  have hzp : ∀ z : V3, dist (-p + z) (0:V3) = dist z p := by
    intro z
    rw [show (0:V3) = -p + p from (neg_add_cancel p).symm, dist_add_left]
  by_cases h3 : Nat.card S = 3
  · have key := XYOFCGX_3_0 W K hwV hKV hindK hcK hrK (by rw [hcardK]; exact h3)
      (-p + u) (-p + v) huK hvW
    rwa [hzp, hzp] at key
  by_cases h4 : Nat.card S = 4
  · have key := XYOFCGX_4_0 W K hwV hKV hindK hcK hrK (by rw [hcardK]; exact h4)
      (-p + u) (-p + v) huK hvW
    rwa [hzp, hzp] at key
  exact (by omega : False).elim

end Kepler.Text
