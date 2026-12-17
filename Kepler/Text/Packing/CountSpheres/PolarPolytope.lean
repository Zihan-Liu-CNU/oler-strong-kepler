/-
Kepler.Text.Packing.CountSpheres.PolarPolytope — Direct polar-polytope and
2D convex-polygon cyclic vertex structure for spherical Voronoi cells,
completely bypassing `PolyAuto{3,5,7}`, `FAN`, `Hypermap`, and `Conforming`.
-/
module

public import Kepler.Text.Packing.CountSpheres.JensenArea
public import Kepler.Text.Fan.GaussBonnet.PolyCutHelpers
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.CountSpheres

open Kepler.Geom Kepler.Text Kepler.Text.Fan.GaussBonnet Set Classical
open scoped BigOperators

/-! ## Section 1: Polar Polytope Setup & Compactness -/

/-- Configuration of unit sphere centers `V'` with disjoint spherical caps of radii `theta v`. -/
structure CapConfig where
  V : Finset V3
  theta : V3 → ℝ
  r : ℝ
  hV : (V : Set V3) ⊆ ballAnnulus
  hP : Packing (V : Set V3)
  hws : weaklySaturatedP22 (V : Set V3) r (2 * h0)
  hr : 2 ≤ r ∧ r ≤ 2 * h0
  hcard : 13 ≤ V.card
  htheta : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → theta v + theta w ≤ arcV 0 v w
  htpos : ∀ v ∈ V, 0 < theta v ∧ theta v < Real.pi / 2

namespace CapConfig

variable (C : CapConfig)

noncomputable def u (_C : CapConfig) (v : V3) : V3 := ‖v‖⁻¹ • v
noncomputable def a (v : V3) : V3 := (Real.cos (C.theta v))⁻¹ • C.u v
noncomputable def center (v : V3) : V3 := Real.cos (C.theta v) • C.u v
def poly : Set V3 := {p : V3 | ∀ v ∈ C.V, dotV (C.a v) p ≤ 1}
def face (v : V3) : Set V3 := {p ∈ C.poly | dotV (C.a v) p = 1}
def openCone (v : V3) : Set V3 := {x : V3 | ∀ w ∈ C.V, w ≠ v → dotV (C.a w) x < dotV (C.a v) x}
def verts : Set V3 := Set.extremePoints ℝ C.poly
def faceVerts (v : V3) : Set V3 := Set.extremePoints ℝ (C.face v)
noncomputable def active (p : V3) : Finset V3 := C.V.filter (fun v => dotV (C.a v) p = 1)

lemma norm_ge_two {v : V3} (hv : v ∈ C.V) : 2 ≤ ‖v‖ := ((ckq_in_ball_annulus v).mp (C.hV hv)).1
lemma norm_le_2h0 {v : V3} (hv : v ∈ C.V) : ‖v‖ ≤ 2 * h0 := ((ckq_in_ball_annulus v).mp (C.hV hv)).2.1
lemma ne_zero {v : V3} (hv : v ∈ C.V) : v ≠ 0 := ((ckq_in_ball_annulus v).mp (C.hV hv)).2.2
lemma norm_pos {v : V3} (hv : v ∈ C.V) : 0 < ‖v‖ := norm_pos_iff.mpr (C.ne_zero hv)

lemma cos_pos {v : V3} (hv : v ∈ C.V) : 0 < Real.cos (C.theta v) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(C.htpos v hv).1, Real.pi_pos], (C.htpos v hv).2⟩

lemma sin_pos {v : V3} (hv : v ∈ C.V) : 0 < Real.sin (C.theta v) :=
  Real.sin_pos_of_pos_of_lt_pi (C.htpos v hv).1 (by linarith [(C.htpos v hv).2, Real.pi_pos])

lemma norm_u {v : V3} (hv : v ∈ C.V) : ‖C.u v‖ = 1 := by
  rw [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (C.norm_pos hv)),
    inv_mul_cancel₀ (C.norm_pos hv).ne']

lemma dotV_u_self {v : V3} (hv : v ∈ C.V) : dotV (C.u v) (C.u v) = 1 := by
  rw [dotV_self_eq_norm_sq, C.norm_u hv]; norm_num

lemma dotV_a_eq {v : V3} (x : V3) : dotV (C.a v) x = (Real.cos (C.theta v))⁻¹ * dotV (C.u v) x := by
  simp only [a, dotV_smul_left]

lemma dotV_u_eq {v : V3} (x : V3) : dotV (C.u v) x = ‖v‖⁻¹ * dotV v x := by
  simp only [u, dotV_smul_left]

lemma dotV_u_u_eq_cos {v w : V3} (hv : v ∈ C.V) (hw : w ∈ C.V) :
    dotV (C.u v) (C.u w) = Real.cos (arcV 0 v w) := by
  have h1 : dotV (C.u v) (C.u w) = dotV v w / (‖v‖ * ‖w‖) := by
    simp only [u, dotV_smul_left, dotV_smul_right]; ring
  rw [h1]
  have habs : |dotV v w / (‖v‖ * ‖w‖)| ≤ 1 := by
    rw [abs_div, abs_of_pos (mul_pos (C.norm_pos hv) (C.norm_pos hw)),
      div_le_one (mul_pos (C.norm_pos hv) (C.norm_pos hw)), ← inner_eq_dotV]
    exact abs_real_inner_le_norm v w
  have harc : arcV 0 v w = Real.arccos (dotV v w / (‖v‖ * ‖w‖)) := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right, dotV_eq_dotProduct]
  rw [harc, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]

lemma a_ne_a {v w : V3} (hv : v ∈ C.V) (hw : w ∈ C.V) (hvw : v ≠ w) : C.a v ≠ C.a w := by
  intro heq
  have hdot : dotV (C.u v) (C.u w) ≤ Real.cos (C.theta v + C.theta w) := by
    rw [C.dotV_u_u_eq_cos hv hw]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [(C.htpos v hv).1, (C.htpos w hw).1],
       by linarith [(C.htpos v hv).2, (C.htpos w hw).2]⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ (C.htheta v hv w hw hvw)
  have hlt : dotV (C.u v) (C.u w) < 1 := by
    have hcos_lt : Real.cos (C.theta v + C.theta w) < 1 := by
      have hpos : 0 < C.theta v + C.theta w := by linarith [(C.htpos v hv).1, (C.htpos w hw).1]
      have hpi : C.theta v + C.theta w < Real.pi := by linarith [(C.htpos v hv).2, (C.htpos w hw).2]
      calc Real.cos (C.theta v + C.theta w) < Real.cos 0 :=
            Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hpi.le⟩ hpos
        _ = 1 := Real.cos_zero
    linarith
  have hcol : C.u v = (Real.cos (C.theta v) / Real.cos (C.theta w)) • C.u w := by
    have h1 := congrArg (fun z => Real.cos (C.theta v) • z) heq
    simp only [a, smul_smul, mul_inv_cancel₀ (C.cos_pos hv).ne', one_smul] at h1
    simpa [div_eq_mul_inv] using h1
  have hnorm := congrArg (fun z => ‖z‖) hcol
  rw [C.norm_u hv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (C.cos_pos hv) (C.cos_pos hw)), C.norm_u hw, mul_one] at hnorm
  rw [← hnorm, one_smul] at hcol
  rw [hcol, C.dotV_u_self hw] at hlt
  exact lt_irrefl 1 hlt

/-- Every point inside the open spherical cap `dotV (u v) m > cos (theta v)` (for unit `m`)
strictly prefers `v` over every other `w ∈ V'`: `dotV (a w) m < dotV (a v) m`. -/
lemma cap_strict_dom {v w : V3} (hv : v ∈ C.V) (hw : w ∈ C.V) (hvw : v ≠ w)
    {m : V3} (hm : ‖m‖ = 1) (hcap : Real.cos (C.theta v) < dotV (C.u v) m) :
    dotV (C.a w) m < 1 ∧ 1 < dotV (C.a v) m := by
  have hav : 1 < dotV (C.a v) m := by
    rw [C.dotV_a_eq, ← div_eq_inv_mul, one_lt_div (C.cos_pos hv)]; exact hcap
  refine ⟨?_, hav⟩
  rw [C.dotV_a_eq, ← div_eq_inv_mul, div_lt_one (C.cos_pos hw)]
  -- Decompose `m = cα • u_v + m_perp` and `u_w = cγ • u_v + w_perp` via Cauchy-Schwarz.
  set cα := dotV (C.u v) m
  set cγ := dotV (C.u v) (C.u w)
  have hdm : dotV m m = 1 := by rw [dotV_self_eq_norm_sq, hm]; norm_num
  have hduv := C.dotV_u_self hv
  have hduw := C.dotV_u_self hw
  have hα_le : cα ≤ 1 := by
    have := abs_real_inner_le_norm (C.u v) m
    rw [inner_eq_dotV, C.norm_u hv, hm, mul_one] at this; exact (abs_le.mp this).2
  have hγ_le : |cγ| ≤ 1 := by
    have := abs_real_inner_le_norm (C.u v) (C.u w)
    rw [inner_eq_dotV, C.norm_u hv, C.norm_u hw, mul_one] at this; exact this
  set α := Real.arccos cα
  set γ := arcV 0 v w
  have hcα_eq : cα = Real.cos α := (Real.cos_arccos (by linarith [C.cos_pos hv, hcap]) hα_le).symm
  have hcγ_eq : cγ = Real.cos γ := C.dotV_u_u_eq_cos hv hw
  have hα_nonneg : 0 ≤ α := Real.arccos_nonneg _
  have hα_lt : α < C.theta v := by
    have h1 : Real.cos (C.theta v) < Real.cos α := by linarith [hcα_eq]
    by_contra hge; push Not at hge
    have h2 : Real.cos α ≤ Real.cos (C.theta v) :=
      Real.strictAntiOn_cos.antitoneOn ⟨(C.htpos v hv).1.le, by linarith [(C.htpos v hv).2, Real.pi_pos]⟩
        ⟨hα_nonneg, Real.arccos_le_pi _⟩ hge
    linarith
  have hγ_ge : C.theta v + C.theta w ≤ γ := C.htheta v hv w hw hvw
  have hγ_nonneg : 0 ≤ γ := Real.arccos_nonneg _
  have hγ_le_pi : γ ≤ Real.pi := Real.arccos_le_pi _
  have hmp : dotV (m - cα • C.u v) (m - cα • C.u v) = Real.sin α ^ 2 := by
    have h1 : dotV (C.u v) m = Real.cos α := hcα_eq
    simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
      hdm, hduv, dotV_comm m (C.u v), h1]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hwp : dotV (C.u w - cγ • C.u v) (C.u w - cγ • C.u v) = Real.sin γ ^ 2 := by
    have h1 : dotV (C.u v) (C.u w) = Real.cos γ := hcγ_eq
    simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
      hduw, hduv, dotV_comm (C.u w) (C.u v), h1]
    nlinarith [Real.sin_sq_add_cos_sq γ]
  have hnorm_mp : ‖m - cα • C.u v‖ = Real.sin α := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_mem_Icc ⟨hα_nonneg, Real.arccos_le_pi _⟩)).mp
    rw [← dotV_self_eq_norm_sq, hmp]
  have hnorm_wp : ‖C.u w - cγ • C.u v‖ = Real.sin γ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sin_nonneg_of_mem_Icc ⟨hγ_nonneg, hγ_le_pi⟩)).mp
    rw [← dotV_self_eq_norm_sq, hwp]
  have hcs : dotV (m - cα • C.u v) (C.u w - cγ • C.u v) ≤ Real.sin α * Real.sin γ := by
    have h := real_inner_le_norm (m - cα • C.u v) (C.u w - cγ • C.u v)
    rw [inner_eq_dotV, hnorm_mp, hnorm_wp] at h; exact h
  have hdot_exp : dotV (m - cα • C.u v) (C.u w - cγ • C.u v) = dotV (C.u w) m - cα * cγ := by
    simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right,
      hduv, dotV_comm m (C.u v), dotV_comm m (C.u w)]; ring
  have hbound : dotV (C.u w) m ≤ Real.cos (γ - α) := by
    rw [Real.cos_sub, ← hcα_eq, ← hcγ_eq]; linarith
  have hlt_cos : Real.cos (γ - α) < Real.cos (C.theta w) :=
    Real.strictAntiOn_cos ⟨(C.htpos w hw).1.le, by linarith [(C.htpos w hw).2, Real.pi_pos]⟩
      ⟨by linarith [(C.htpos w hw).1], by linarith⟩ (by linarith)
  linarith

lemma center_strict {v w : V3} (hv : v ∈ C.V) (hw : w ∈ C.V) (hvw : v ≠ w) :
    dotV (C.a w) (C.center v) < 1 := by
  have hcap : Real.cos (C.theta v) < dotV (C.u v) (C.u v) := by
    rw [C.dotV_u_self hv]
    have hpos := C.htpos v hv
    calc Real.cos (C.theta v) < Real.cos 0 :=
          Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.1.le, by linarith [hpos.2]⟩ hpos.1
      _ = 1 := Real.cos_zero
  have hdom := (C.cap_strict_dom hv hw hvw (C.norm_u hv) hcap).1
  rw [center, dotV_smul_right]
  have hcos_lt : Real.cos (C.theta v) < 1 := by linarith [C.dotV_u_self hv]
  nlinarith [C.cos_pos hv]

lemma center_mem_face {v : V3} (hv : v ∈ C.V) : C.center v ∈ C.face v := by
  refine ⟨fun w hw => ?_, ?_⟩
  · by_cases hvw : v = w
    · subst hvw; simp only [center, C.dotV_a_eq, dotV_smul_right, C.dotV_u_self hv, mul_one,
        inv_mul_cancel₀ (C.cos_pos hv).ne', le_rfl]
    · exact (C.center_strict hv hw hvw).le
  · simp only [center, C.dotV_a_eq, dotV_smul_right, C.dotV_u_self hv, mul_one,
      inv_mul_cancel₀ (C.cos_pos hv).ne']

/-- Weak saturation implies every nonzero vector has positive dot product with some `a v`. -/
lemma pos_support {x : V3} (hx : x ≠ 0) : ∃ v ∈ C.V, 0 < dotV (C.a v) x := by
  set y : V3 := (2 / ‖x‖) • x
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_norm : ‖y‖ = 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
  have h2le : 2 ≤ dist (0 : V3) y := by rw [dist_zero_left, hy_norm]
  have hle2h0 : dist (0 : V3) y ≤ 2 * h0 := by rw [dist_zero_left, hy_norm]; norm_num [h0]
  obtain ⟨v, hvV, -, hdist⟩ := C.hws y h2le hle2h0
  have hv_mem : v ∈ C.V := hvV
  have hdot_vy : 0 < dotV v y := by
    have hlaw : 2 * dotV v y = ‖v‖ ^ 2 + ‖y‖ ^ 2 - dist v y ^ 2 := by
      have h := norm_sub_sq_real v y; rw [inner_eq_dotV] at h; rw [dist_eq_norm]; linarith
    have hv2 : 2 ≤ ‖v‖ := C.norm_ge_two hv_mem
    have hdlt : dist v y < 2.52 := by linarith [C.hr.2, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
    have hdn : 0 ≤ dist v y := dist_nonneg
    nlinarith
  have hdot_vx : 0 < dotV v x := by
    simp only [y, dotV_smul_right] at hdot_vy
    exact pos_of_mul_pos_right hdot_vy (by positivity)
  refine ⟨v, hv_mem, ?_⟩
  rw [C.dotV_a_eq, C.dotV_u_eq]
  exact mul_pos (inv_pos.mpr (C.cos_pos hv_mem)) (mul_pos (inv_pos.mpr (C.norm_pos hv_mem)) hdot_vx)

lemma poly_convex : Convex ℝ C.poly := by
  intro x hx y hy a1 b1 ha1 hb1 hab w hw
  rw [dotV_add_right, dotV_smul_right, dotV_smul_right]
  nlinarith [hx w hw, hy w hw]

lemma poly_isClosed : IsClosed C.poly := by
  have heq : C.poly = ⋂ v ∈ C.V, {p : V3 | dotV (C.a v) p ≤ 1} := by
    ext p; simp [poly]
  rw [heq]
  exact isClosed_biInter fun v _ => isClosed_le (dotV_continuous_right (C.a v)) continuous_const

lemma poly_isCompact : IsCompact C.poly := by
  have hVne : C.V.Nonempty := Finset.card_pos.mp (by have := C.hcard; omega)
  let f : V3 → ℝ := fun x => C.V.sup' hVne (fun v => dotV (C.a v) x)
  have hf_cont : Continuous f := by
    have h : ∀ (S : Finset V3) (hS : S.Nonempty),
        Continuous (fun x => S.sup' hS (fun v => dotV (C.a v) x)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | insert v T hvT ih =>
        intro _
        by_cases hT : T.Nonempty
        · have heq : (fun x => (insert v T).sup' (Finset.insert_nonempty v T) (fun w => dotV (C.a w) x)) =
              fun x => max (dotV (C.a v) x) (T.sup' hT (fun w => dotV (C.a w) x)) := by
            ext x; exact Finset.sup'_insert hT _
          rw [heq]; exact (dotV_continuous_right (C.a v)).max (ih hT)
        · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
          simpa using dotV_continuous_right (C.a v)
    exact h C.V hVne
  have hS_comp : IsCompact (Metric.sphere (0 : V3) 1) := isCompact_sphere 0 1
  have hS_ne : (Metric.sphere (0 : V3) 1).Nonempty :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]⟩
  obtain ⟨x0, hx0S, hx0min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
  have hx0_ne : x0 ≠ 0 := by
    intro h; rw [Metric.mem_sphere, dist_zero_right, h, norm_zero] at hx0S; norm_num at hx0S
  obtain ⟨v0, hv0V, hv0pos⟩ := C.pos_support hx0_ne
  have hm_pos : 0 < f x0 := lt_of_lt_of_le hv0pos (Finset.le_sup' (f := fun v => dotV (C.a v) x0) hv0V)
  have hbdd : Bornology.IsBounded C.poly := by
    rw [Metric.isBounded_iff_subset_ball (0 : V3)]
    refine ⟨(f x0)⁻¹ + 1, fun p hp => ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hp0 : p = 0
    · rw [hp0, norm_zero]; positivity
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      have hunit : ‖p‖⁻¹ • p ∈ Metric.sphere (0 : V3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hp_pos), inv_mul_cancel₀ hp_pos.ne']
      have hmin : f x0 ≤ f (‖p‖⁻¹ • p) := hx0min hunit
      have hf_le : f (‖p‖⁻¹ • p) ≤ ‖p‖⁻¹ := by
        refine Finset.sup'_le _ _ fun v hv => ?_
        rw [dotV_smul_right]; nlinarith [hp v hv, inv_pos.mpr hp_pos]
      have hnorm_le : ‖p‖ ≤ (f x0)⁻¹ := by
        rw [le_inv_comm₀ hp_pos hm_pos]; linarith
      linarith
  exact Metric.isCompact_of_isClosed_isBounded C.poly_isClosed hbdd

lemma face_convex (v : V3) : Convex ℝ (C.face v) := by
  intro x hx y hy a1 b1 ha1 hb1 hab
  refine ⟨C.poly_convex hx.1 hy.1 ha1 hb1 hab, ?_⟩
  rw [dotV_add_right, dotV_smul_right, dotV_smul_right, hx.2, hy.2]; linarith

lemma face_isCompact (v : V3) : IsCompact (C.face v) :=
  C.poly_isCompact.of_isClosed_subset
    (C.poly_isClosed.inter (isClosed_eq (dotV_continuous_right (C.a v)) continuous_const))
    (fun _ h => h.1)

/-! ## Section 2: Extreme Points, Finiteness, `|S(p)| ≥ 3`, and Krein–Milman -/

lemma extreme_active_ker {p : V3} (hp : p ∈ C.verts) {z : V3}
    (hz : ∀ w ∈ C.active p, dotV (C.a w) z = 0) : z = 0 := by
  by_contra hz0
  let R := C.V.filter (fun w => dotV (C.a w) p ≠ 1)
  have hlt : ∀ w ∈ R, dotV (C.a w) p < 1 := fun w hw => by
    have hmem := Finset.mem_filter.mp hw
    exact lt_of_le_of_ne (hp.1 w hmem.1) hmem.2
  -- Choose `ε > 0` small enough that `p ± ε • z ∈ C.poly`.
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ R, ε * |dotV (C.a w) z| ≤ 1 - dotV (C.a w) p := by
    by_cases hR : R.Nonempty
    · let δ := R.inf' hR (fun w => 1 - dotV (C.a w) p)
      let M := R.sup' hR (fun w => |dotV (C.a w) z|) + 1
      have hδ : 0 < δ := (Finset.lt_inf'_iff hR).mpr fun w hw => sub_pos.mpr (hlt w hw)
      have hM : 0 < M := by
        have ⟨w0, hw0⟩ := hR
        have : 0 ≤ R.sup' hR (fun w => |dotV (C.a w) z|) :=
          le_trans (abs_nonneg _) (Finset.le_sup' (f := fun w => |dotV (C.a w) z|) hw0)
        linarith
      refine ⟨δ / M, div_pos hδ hM, fun w hw => ?_⟩
      have h1 : δ ≤ 1 - dotV (C.a w) p := Finset.inf'_le (f := fun w => 1 - dotV (C.a w) p) hw
      have h2 : |dotV (C.a w) z| ≤ M := by
        have := Finset.le_sup' (f := fun w => |dotV (C.a w) z|) hw; linarith
      calc (δ / M) * |dotV (C.a w) z| ≤ (δ / M) * M := mul_le_mul_of_nonneg_left h2 (div_pos hδ hM).le
        _ = δ := div_mul_cancel₀ δ hM.ne'
        _ ≤ 1 - dotV (C.a w) p := h1
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      exact ⟨1, zero_lt_one, fun w hw => by rw [hR] at hw; exact (Finset.notMem_empty w hw).elim⟩
  obtain ⟨ε, hε, hε_le⟩ := hex
  have hmem_pm : ∀ s : ℝ, |s| ≤ ε → p + s • z ∈ C.poly := by
    intro s hs w hwV
    rw [dotV_add_right, dotV_smul_right]
    by_cases hact : dotV (C.a w) p = 1
    · rw [hact, hz w (Finset.mem_filter.mpr ⟨hwV, hact⟩), mul_zero, add_zero]
    · have hwR : w ∈ R := Finset.mem_filter.mpr ⟨hwV, hact⟩
      have h1 : s * dotV (C.a w) z ≤ ε * |dotV (C.a w) z| :=
        le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
      linarith [hε_le w hwR]
  have hp1 : p + ε • z ∈ C.poly := hmem_pm ε (by rw [abs_of_pos hε])
  have hp2 : p + (-ε) • z ∈ C.poly := hmem_pm (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hmid : p ∈ openSegment ℝ (p + ε • z) (p + (-ε) • z) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq := hp.2 hp1 hp2 hmid
  have hcontra : ε • z = 0 := by
    have h : p + ε • z - p = 0 := sub_eq_zero.mpr heq
    simpa using h
  exact hz0 ((smul_eq_zero.mp hcontra).resolve_left hε.ne')

lemma active_card_ge_three {p : V3} (hp : p ∈ C.verts) : 3 ≤ (C.active p).card := by
  let L : V3 →ₗ[ℝ] ({w // w ∈ C.active p} → ℝ) :=
    { toFun := fun z w => dotV (C.a w.1) z
      map_add' := fun x y => by ext w; exact dotV_add_right _ x y
      map_smul' := fun r x => by ext w; exact dotV_smul_right _ r x }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    exact C.extreme_active_ker hp fun w hw => congrFun (LinearMap.mem_ker.mp hz) ⟨w, hw⟩
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simp [finrank_euclideanSpace_fin, Module.finrank_pi_fintype, Fintype.card_coe] at hrank
  exact hrank

lemma verts_finite : C.verts.Finite := by
  have hinj : Set.InjOn C.active C.verts := by
    intro p hp q hq heq
    have hdiff : p - q = 0 := C.extreme_active_ker hp fun w hw => by
      have hwq : w ∈ C.active q := heq ▸ hw
      rw [dotV_sub_right, (Finset.mem_filter.mp hw).2, (Finset.mem_filter.mp hwq).2, sub_self]
    exact sub_eq_zero.mp hdiff
  exact Set.Finite.of_finite_image
    (C.V.powerset.finite_toSet.subset (by
      rintro _ ⟨p, _, rfl⟩; exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)))
    hinj

lemma faceVerts_eq_verts_inter_face (v : V3) (hv : v ∈ C.V) :
    C.faceVerts v = C.verts ∩ C.face v := by
  ext p; constructor
  · rintro ⟨hpF, hpExt⟩
    refine ⟨⟨hpF.1, fun x hx y hy hmem => ?_⟩, hpF⟩
    obtain ⟨t1, t2, ht1, ht2, hsum, heq⟩ := hmem
    have hval : t1 * dotV (C.a v) x + t2 * dotV (C.a v) y = 1 := by
      rw [← hpF.2, ← heq, dotV_add_right, dotV_smul_right, dotV_smul_right]
    have hxv : dotV (C.a v) x = 1 := by nlinarith [hx v hv, hy v hv]
    have hyv : dotV (C.a v) y = 1 := by nlinarith [hx v hv, hy v hv]
    exact hpExt ⟨hx, hxv⟩ ⟨hy, hyv⟩ ⟨t1, t2, ht1, ht2, hsum, heq⟩
  · rintro ⟨⟨-, hpExt⟩, hpF⟩
    exact ⟨hpF, fun x hx y hy hmem => hpExt hx.1 hy.1 hmem⟩

lemma faceVerts_finite (v : V3) (hv : v ∈ C.V) : (C.faceVerts v).Finite := by
  rw [C.faceVerts_eq_verts_inter_face v hv]
  exact C.verts_finite.subset Set.inter_subset_left

lemma face_eq_convexHull_faceVerts (v : V3) (hv : v ∈ C.V) :
    C.face v = convexHull ℝ (C.faceVerts v) := by
  have hcl := closure_convexHull_extremePoints (C.face_isCompact v) (C.face_convex v)
  change closure (convexHull ℝ (C.faceVerts v)) = C.face v at hcl
  have hcomp : IsCompact (convexHull ℝ (C.faceVerts v)) :=
    (C.faceVerts_finite v hv).isCompact_convexHull ℝ
  rw [hcomp.isClosed.closure_eq] at hcl
  exact hcl.symm

/-- Small 2D ball inside `face v` around `center v`. -/
lemma exists_face_ball {v : V3} (hv : v ∈ C.V) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : V3, dotV (C.u v) z = 0 → ‖z‖ ≤ ρ →
      C.center v + z ∈ C.face v ∧ ∀ w ∈ C.V, w ≠ v → dotV (C.a w) (C.center v + z) < 1 := by
  let R := C.V.erase v
  have hR : R.Nonempty := by
    have hcard : 1 < C.V.card := by have := C.hcard; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    by_cases hav : a = v
    · exact ⟨b, Finset.mem_erase.mpr ⟨by rw [← hav]; exact hab.symm, hb⟩⟩
    · exact ⟨a, Finset.mem_erase.mpr ⟨hav, ha⟩⟩
  let δ := R.inf' hR (fun w => 1 - dotV (C.a w) (C.center v))
  let M := R.sup' hR (fun w => ‖C.a w‖) + 1
  have hδ : 0 < δ := (Finset.lt_inf'_iff hR).mpr fun w hw =>
    sub_pos.mpr (C.center_strict hv (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm)
  have hM : 0 < M := by
    have ⟨w0, hw0⟩ := hR
    have : 0 ≤ R.sup' hR (fun w => ‖C.a w‖) :=
      le_trans (norm_nonneg _) (Finset.le_sup' (f := fun w => ‖C.a w‖) hw0)
    linarith
  refine ⟨δ / (2 * M), by positivity, fun z hzu hzρ => ?_⟩
  have hstrict : ∀ w ∈ C.V, w ≠ v → dotV (C.a w) (C.center v + z) < 1 := by
    intro w hw hne
    have hwR : w ∈ R := Finset.mem_erase.mpr ⟨hne, hw⟩
    have h1 : δ ≤ 1 - dotV (C.a w) (C.center v) := Finset.inf'_le _ hwR
    have h2 : ‖C.a w‖ ≤ M := by have := Finset.le_sup' (f := fun w => ‖C.a w‖) hwR; linarith
    have hcs : dotV (C.a w) z ≤ ‖C.a w‖ * ‖z‖ := by
      rw [← inner_eq_dotV]; exact real_inner_le_norm _ _
    rw [dotV_add_right]
    have hbound : ‖C.a w‖ * ‖z‖ ≤ δ / 2 := by
      calc ‖C.a w‖ * ‖z‖ ≤ M * (δ / (2 * M)) :=
            mul_le_mul h2 hzρ (norm_nonneg z) hM.le
        _ = δ / 2 := by field_simp [hM.ne']
    linarith
  refine ⟨⟨fun w hw => ?_, ?_⟩, hstrict⟩
  · by_cases hvw : w = v
    · subst hvw; rw [dotV_add_right, (C.center_mem_face hv).2, C.dotV_a_eq, hzu, mul_zero, add_zero]
    · exact (hstrict w hw hvw).le
  · rw [dotV_add_right, (C.center_mem_face hv).2, C.dotV_a_eq, hzu, mul_zero, add_zero]


end CapConfig
end Kepler.Text.CountSpheres
