/-
Kepler.Text.Packing.CountSpheres.Defs — Public definitions, bank-consuming
`UKBRPFE_explicit`/`BIEFJHU_explicit`/`DLWCHEM_sum`/`XULJEPR_sum`, saturation,
and spherical-disk separation (`YSSKQOY_VECTOR`, `YSSKQOY_VECTOR2_ALT`,
`THETA_BOUNDS`) replacing `PackingAuto22/Part01` + `Part03` boilerplate.
-/
module

public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.CellCluster.PeriodicModel
public import Kepler.Text.Packing.MarchalCells.SmallestAngle
public import Kepler.Nli.Kernels.TextBridges.IneqClosureDefs
public import Kepler.Geom.LuneVolume
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Text

open Kepler.Geom Set Classical MeasureTheory

/-! ## Public definitions (exact names & bodies exported by `PackingAuto22`) -/

/-- HOL `asn` (arcsin). -/
noncomputable def asn (x : ℝ) : ℝ := Real.arcsin x

/-- HOL `acs` (arccos). -/
noncomputable def acs (x : ℝ) : ℝ := Real.arccos x

/-- HOL `arclength` (sphere.hl:258). -/
noncomputable def arclength22 (r h d : ℝ) : ℝ := arcLengthICD r h d

/-- HOL `regular_spherical_polygon_area th k`. -/
noncomputable def regularSphericalPolygonAreaP22 (th : ℝ) (k : ℕ) : ℝ :=
  2 * Real.pi - 2 * k * asn (th * Real.sin (Real.pi / k))

/-- HOL `weakly_saturated V r c`. -/
def weaklySaturatedP22 (V : Set V3) (r c : ℝ) : Prop := weakly_saturated V r c

/-- HOL `6096597438 b` + `6096597438 a` (`UKBRPFE`). -/
def UKBRPFE_bank : Prop :=
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 3 ≤ x1 → x1 ≤ 64 → 1 ≤ x2 → x2 ≤ 1 → 1 ≤ x3 → x3 ≤ 1 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asn797k x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x1 + 0.506 * lfun 1 + 1) ∧
  (∀ h : ℝ, 1 ≤ h → h ≤ 1 → 0.591 - 0.0331 * 64 + 0.506 * lfun 1 + 1 < 0)

/-- HOL `8055810915` (`WAZLDCD`). -/
def WAZLDCD_bank : Prop :=
  ∀ x1 x2 x3 x4 x5 x6 : ℝ,
    4 ≤ x1 → x1 ≤ (2.52 : ℝ) ^ 2 → 4 ≤ x2 → x2 ≤ 4 →
    (2 * h0) ^ 2 ≤ x3 → x3 ≤ (2 * h0) ^ 2 →
    1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.797 + acs (Real.sqrt x1 / 4) - Real.pi / 6 <
      arclength22 (Real.sqrt x1) (Real.sqrt x2) (Real.sqrt x3)

/-- HOL `1965189142 a` + `1965189142 34` (`BIEFJHU`). -/
def BIEFJHU_bank : Prop :=
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 3 ≤ x2 → x2 ≤ 34 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    2 * Real.pi - 2 * asnFnhk x1 x2 x3 x4 x5 x6 >
      0.591 - 0.0331 * x2 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6) ∧
  (∀ x1 x2 x3 x4 x5 x6 : ℝ, 1 ≤ x1 → x1 ≤ 1.26 → 1 ≤ x2 → x2 ≤ 1 →
    1 ≤ x3 → x3 ≤ 1 → 1 ≤ x4 → x4 ≤ 1 → 1 ≤ x5 → x5 ≤ 1 → 1 ≤ x6 → x6 ≤ 1 →
    0.591 - 0.0331 * 34 + 0.506 * lfunY1 x1 x2 x3 x4 x5 x6 < 0)

/-- HOL `pack_ineq_def_a` (YSSKQOY.hl:30-31). -/
def packIneqDefAP22 : Prop := UKBRPFE_bank ∧ WAZLDCD_bank ∧ BIEFJHU_bank

/-! ## Elementary annulus, `lmfun`, and `setSum` helpers -/

theorem fat_lemma1 (S : Set V3) (hP : Packing S) (hS : S ⊆ ballAnnulus) : S.Finite := by
  have hb : S ⊆ Metric.ball 0 (2 * h0 + 1) := fun v hv =>
    Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.mpr (hS hv).1)
  exact (hP.finite_inter_ball (2 * h0 + 1)).subset fun v hv => ⟨hv, hb hv⟩

theorem ckq_in_ball_annulus (v : V3) :
    v ∈ ballAnnulus ↔ 2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * h0 ∧ v ≠ 0 := by
  constructor
  · intro h
    have h2 : 2 ≤ ‖v‖ := by
      have hnb : ¬ ‖v‖ < 2 := by rw [← dist_zero_right]; exact h.2
      exact le_of_not_gt hnb
    have hle : ‖v‖ ≤ 2 * h0 := by
      have hm := Metric.mem_closedBall.mp h.1
      rwa [dist_zero_right] at hm
    exact ⟨h2, hle, fun hz => by rw [hz, norm_zero] at h2; norm_num at h2⟩
  · rintro ⟨h2, hle, -⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hle
    · rw [Metric.mem_ball, dist_zero_right]; exact not_lt.mpr h2

theorem cs_lmfun_nonneg (h : ℝ) : 0 ≤ lmfun h := by
  unfold lmfun; split
  · next hle => exact div_nonneg (by linarith) (by norm_num [h0])
  · exact le_refl 0

theorem cs_lmfun_le_one (h : ℝ) (hh : 1 ≤ h) : lmfun h ≤ 1 := by
  unfold lmfun; split
  · next hle =>
    rw [div_le_one (by norm_num [h0] : (0 : ℝ) < h0 - 1)]; linarith
  · norm_num

theorem cs_lmfun_eq_lfun {h : ℝ} (hle : h ≤ h0) : lmfun h = lfun h := by
  simp only [lmfun, lfun, if_pos hle]

theorem cs_hl_center (v : V3) : hl [0, v] = ‖v‖ / 2 := by
  rw [HL_2, dist_zero_left]

theorem cs_cosg (h : ℝ) (hb : -2 ≤ h ∧ h ≤ 2) :
    Real.cos (acs (h / 2) - Real.pi / 6) =
      h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2 := by
  have hac : Real.cos (acs (h / 2)) = h / 2 := Real.cos_arccos (by linarith) (by linarith)
  have hasin : Real.sin (acs (h / 2)) = Real.sqrt (1 - (h / 2) ^ 2) := Real.sin_arccos (h / 2)
  rw [Real.cos_sub, hac, hasin, Real.cos_pi_div_six, Real.sin_pi_div_six]
  unfold sqrt3; field_simp; ring

theorem cs_setSum_le {α : Type*} {s : Set α} {f g : α → ℝ}
    (hf : s.Finite) (h : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  rw [setSum, dif_pos hf, setSum, dif_pos hf]
  exact Finset.sum_le_sum fun x hx => h x (hf.mem_toFinset.mp hx)

theorem cs_setSum_const {α : Type*} {s : Set α} (hf : s.Finite) (c : ℝ) :
    setSum s (fun _ => c) = (s.ncard : ℝ) * c := by
  rw [setSum, dif_pos hf, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card s hf]

theorem cs_lmfun_ineq_center_imp_13 (V : Set V3) (hf : V.Finite) (hV : V ⊆ ballAnnulus)
    (hloc : ¬ localAnnulusInequality V) : 13 ≤ V.ncard := by
  unfold localAnnulusInequality at hloc
  have hterm : ∀ v ∈ V, lmfun (hl [0, v]) ≤ (1 : ℝ) := fun v hv => by
    rw [cs_hl_center]
    exact cs_lmfun_le_one (‖v‖ / 2) (by linarith [((ckq_in_ball_annulus v).mp (hV hv)).1])
  have hsum : setSum V (fun v => lmfun (hl [0, v])) ≤ (V.ncard : ℝ) := by
    calc setSum V (fun v => lmfun (hl [0, v]))
        ≤ setSum V (fun _ => (1 : ℝ)) := cs_setSum_le hf hterm
      _ = (V.ncard : ℝ) := by rw [cs_setSum_const hf 1, mul_one]
  by_contra hlt
  have h12 : (V.ncard : ℝ) ≤ 12 := by exact_mod_cast (show V.ncard ≤ 12 by omega)
  exact hloc (le_trans hsum h12)

theorem cs_lmfun_ineq_center_subset (V W : Set V3) (hfV : V.Finite) (hfW : W.Finite)
    (hWV : W ⊆ V) (h : localAnnulusInequality V) : localAnnulusInequality W := by
  unfold localAnnulusInequality at h ⊢
  refine le_trans ?_ h
  rw [setSum, dif_pos hfW, setSum, dif_pos hfV]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => hfV.mem_toFinset.mpr (hWV (hfW.mem_toFinset.mp hx)))
    (fun i _ _ => cs_lmfun_nonneg _)

/-! ## Bank-consuming `BIEFJHU_explicit`, `UKBRPFE_explicit`, `DLWCHEM_sum`, `XULJEPR_sum` -/

theorem cs_BIEFJHU_explicit (h : ℝ) (k : ℕ) (hpa : packIneqDefAP22)
    (hh : 1 ≤ h ∧ h ≤ h0) (hk : 3 ≤ k) :
    0.591 - 0.0331 * k + 0.506 * lfun h ≤
      max 0 (regularSphericalPolygonAreaP22
        (h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2) k) := by
  have hh0 : h ≤ (1.26 : ℝ) := by simpa [h0] using hh.2
  by_cases hk34 : k ≤ 34
  · have h1 := hpa.2.2.1 h (k : ℝ) 1 1 1 1 hh.1 hh0 (by exact_mod_cast hk) (by exact_mod_cast hk34)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    have heq : 2 * Real.pi - 2 * asnFnhk h (k : ℝ) 1 1 1 1 =
        regularSphericalPolygonAreaP22 (h * sqrt3 / 4 + Real.sqrt (1 - (h / 2) ^ 2) / 2) k := by
      unfold asnFnhk regularSphericalPolygonAreaP22 asn
      have h4 : (4.0 : ℝ) = 4 := by norm_num
      rw [h4]; ring
    rw [heq] at h1
    exact le_trans (le_of_lt h1) (le_max_right _ _)
  · have h2 := hpa.2.2.2 h 1 1 1 1 1 hh.1 hh0 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    have hkgt : (34 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 34 ≤ k by omega)
    have hle0 : 0.591 - 0.0331 * (k : ℝ) + 0.506 * lfun h ≤ 0 := by
      unfold lfunY1 at h2; linarith
    exact le_trans hle0 (le_max_left _ _)

theorem cs_UKBRPFE_explicit (k : ℕ) (hpa : packIneqDefAP22) (hk : 3 ≤ k) :
    0.591 - 0.0331 * k + 0.506 * lfun 1 + 1 ≤
      max 0 (regularSphericalPolygonAreaP22 (Real.cos 0.797) k) := by
  by_cases hk64 : k ≤ 64
  · have h1 := hpa.1.1 (k : ℝ) 1 1 1 1 1 (by exact_mod_cast hk) (by exact_mod_cast hk64)
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    have heq : 2 * Real.pi - 2 * asn797k (k : ℝ) 1 1 1 1 1 =
        regularSphericalPolygonAreaP22 (Real.cos 0.797) k := by
      unfold asn797k regularSphericalPolygonAreaP22 asn; ring
    rw [heq] at h1
    exact le_trans (le_of_lt h1) (le_max_right _ _)
  · have h2 := hpa.1.2 1 le_rfl le_rfl
    have hkgt : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 64 ≤ k by omega)
    exact le_trans (by linarith) (le_max_left _ _)

theorem cs_DLWCHEM_sum {V : Finset V3} (k : V3 → ℕ) (hpa : packIneqDefAP22)
    (_hn : 12 < V.card)
    (hik : ∀ v ∈ V, 3 ≤ k v ∧ 1 ≤ ‖v‖ / 2 ∧ ‖v‖ / 2 ≤ h0)
    (hksum : ∑ v ∈ V, (k v : ℝ) ≤ ((6 * V.card - 12 : ℕ) : ℝ))
    (hasum : ∑ v ∈ V, max 0 (regularSphericalPolygonAreaP22
        (‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi)
    (hlsum : 12 < ∑ v ∈ V, lfun (‖v‖ / 2)) : V.card < 16 := by
  by_contra hge
  have hn16 : (16 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 16 ≤ V.card by omega)
  have hsumle : ∑ v ∈ V, (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) ≤ 4 * Real.pi :=
    le_trans (Finset.sum_le_sum fun v hv =>
      cs_BIEFJHU_explicit (‖v‖ / 2) (k v) hpa ⟨(hik v hv).2.1, (hik v hv).2.2⟩ (hik v hv).1) hasum
  have hsplit : ∑ v ∈ V, (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) =
      0.591 * (V.card : ℝ) - 0.0331 * (∑ v ∈ V, (k v : ℝ)) +
        0.506 * (∑ v ∈ V, lfun (‖v‖ / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hka : ∑ v ∈ V, (k v : ℝ) ≤ 6 * (V.card : ℝ) - 12 := by
    have h12 : 12 ≤ 6 * V.card := by omega
    rwa [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hksum
  have hpi : (4 : ℝ) * Real.pi < 12.5664 := by linarith [Real.pi_lt_d4]
  linarith

theorem cs_XULJEPR_sum {V : Finset V3} (k : V3 → ℕ) (v0 : V3) (hpa : packIneqDefAP22)
    (hv0 : v0 ∈ V) (hn : 12 < V.card) (hv0n : ‖v0‖ = 2)
    (hik : ∀ v ∈ V, 3 ≤ k v ∧ 1 ≤ ‖v‖ / 2 ∧ ‖v‖ / 2 ≤ h0)
    (hksum : ∑ v ∈ V, (k v : ℝ) ≤ ((6 * V.card - 12 : ℕ) : ℝ))
    (hasum : ∑ v ∈ V, max 0 (regularSphericalPolygonAreaP22
        (if v = v0 then Real.cos 0.797
          else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) ≤ 4 * Real.pi)
    (hlsum : 12 < ∑ v ∈ V, lfun (‖v‖ / 2)) : False := by
  have hn13 : (13 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 13 ≤ V.card by omega)
  have hterm : ∀ v ∈ V, (if v = v0 then (1 : ℝ) else 0) +
      (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2)) ≤
      max 0 (regularSphericalPolygonAreaP22
        (if v = v0 then Real.cos 0.797
          else ‖v‖ / 2 * sqrt3 / 4 + Real.sqrt (1 - (‖v‖ / 2 / 2) ^ 2) / 2) (k v)) := by
    intro v hv
    by_cases hvv0 : v = v0
    · simp only [if_pos hvv0]
      have h1 : ‖v‖ / 2 = 1 := by rw [hvv0, hv0n]; norm_num
      rw [h1]; linarith [cs_UKBRPFE_explicit (k v) hpa (hik v hv).1]
    · simp only [if_neg hvv0, zero_add]
      exact cs_BIEFJHU_explicit (‖v‖ / 2) (k v) hpa ⟨(hik v hv).2.1, (hik v hv).2.2⟩ (hik v hv).1
  have hsumle := le_trans (Finset.sum_le_sum hterm) hasum
  have hsplit : ∑ v ∈ V, ((if v = v0 then (1 : ℝ) else 0) +
      (0.591 - 0.0331 * (k v : ℝ) + 0.506 * lfun (‖v‖ / 2))) =
      1 + 0.591 * (V.card : ℝ) - 0.0331 * (∑ v ∈ V, (k v : ℝ)) +
        0.506 * (∑ v ∈ V, lfun (‖v‖ / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' V v0 (fun _ => (1 : ℝ)), if_pos hv0,
      Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hka : ∑ v ∈ V, (k v : ℝ) ≤ 6 * (V.card : ℝ) - 12 := by
    have h12 : 12 ≤ 6 * V.card := by omega
    rwa [Nat.cast_sub h12, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hksum
  have hpi : (4 : ℝ) * Real.pi < 12.5664 := by linarith [Real.pi_lt_d4]
  linarith

/-! ## Saturation in `ballAnnulus` (`SATURATE_BALL_ANNULUS`) -/

private theorem cs_card_packing_ball (r : ℝ) (hr : 0 ≤ r) :
    ∃ n : ℕ, ∀ S : Set V3, Packing S → S ⊆ Metric.ball 0 r → S.Finite ∧ S.ncard ≤ n := by
  refine ⟨Nat.ceil ((r + 1) ^ 3), fun S hP hsub => ?_⟩
  have hfin : S.Finite := (hP.finite_inter_ball r).subset fun v hv => ⟨hv, hsub hv⟩
  refine ⟨hfin, ?_⟩
  obtain ⟨T, hT⟩ := hfin.exists_finset_coe
  have hdisj : (T : Set V3).PairwiseDisjoint (fun v => Metric.ball v 1) := by
    intro u hu v hv hne
    have hdist := hP.dist_ge_two (hT ▸ hu) (hT ▸ hv) hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty]
    by_contra hne'
    obtain ⟨w, hwu, hwv⟩ := Set.nonempty_iff_ne_empty.mpr hne'
    rw [Metric.mem_ball] at hwu hwv
    linarith [dist_triangle u w v, dist_comm u w]
  have hsubB : (⋃ v ∈ T, Metric.ball v 1) ⊆ Metric.ball 0 (r + 1) := by
    intro w hw; simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨v, hvT, hwv⟩ := hw
    have hvr := Metric.mem_ball.mp (hsub (by rw [← hT]; exact hvT))
    rw [Metric.mem_ball] at hwv ⊢; linarith [dist_triangle w v 0]
  have hle := MeasureTheory.measure_mono hsubB (μ := MeasureTheory.volume)
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)] at hle
  simp only [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    Finset.sum_const, nsmul_eq_mul] at hle
  rw [← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ r + 1), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hcard : (T.card : ℝ) ≤ (r + 1) ^ 3 := by nlinarith [Real.pi_pos]
  rw [← hT, Set.ncard_coe_finset]
  exact_mod_cast le_trans hcard (Nat.le_ceil _)

theorem cs_saturate_ball_annulus (W S : Set V3) (r : ℝ) (hP : Packing W)
    (hW : W ⊆ ballAnnulus) (hloc : ¬ localAnnulusInequality W) (hSW : S ⊆ W)
    (hr : 2 ≤ r ∧ r ≤ 2 * h0)
    (hsep : ∀ v w : V3, v ∈ S → w ∈ W → dist v w < r → v = w) :
    ∃ V : Set V3, V ⊆ ballAnnulus ∧ Packing V ∧ weaklySaturatedP22 V r (2 * h0) ∧
      V.Finite ∧ W ⊆ V ∧ (∀ v w : V3, v ∈ S → w ∈ V → dist v w < r → v = w) ∧
      ¬ localAnnulusInequality V ∧ 13 ≤ V.ncard := by
  obtain ⟨n, hn⟩ := cs_card_packing_ball (2 * h0 + 1) (by norm_num [h0])
  let WW : Set (Set V3) :=
    {V | W ⊆ V ∧ Packing V ∧ V ⊆ ballAnnulus ∧
      ∀ v w : V3, v ∈ S → w ∈ V → dist v w < r → v = w}
  have hWmem : W ∈ WW := ⟨Subset.rfl, hP, hW, hsep⟩
  have hbound : ∀ V ∈ WW, V.Finite ∧ V.ncard ≤ n := fun V hV =>
    hn V hV.2.1 fun v hv =>
      Metric.closedBall_subset_ball (by linarith) (Metric.mem_closedBall.mpr (hV.2.2.1 hv).1)
  have hImgFin : (Set.ncard '' WW).Finite :=
    (Set.finite_Iic n).subset fun _ ⟨V, hV, h⟩ => h ▸ (hbound V hV).2
  obtain ⟨a, ⟨x, hxWW, hxa⟩, hamax⟩ :=
    Set.exists_max_image (Set.ncard '' WW) id hImgFin ⟨W.ncard, W, hWmem, rfl⟩
  obtain ⟨hWx, hxP, hxann, hxsep⟩ := hxWW
  have hxfin : x.Finite := (hbound x ⟨hWx, hxP, hxann, hxsep⟩).1
  have hws : weaklySaturatedP22 x r (2 * h0) := by
    intro v hv2 hvc
    by_contra hcon
    have hno : ∀ u ∈ x, ¬ dist u v < r := fun u hu hlt =>
      hcon ⟨u, hu, ((ckq_in_ball_annulus u).mp (hxann hu)).2.2, hlt⟩
    have hvx : v ∉ x := fun hv =>
      hcon ⟨v, hv, fun h => by rw [h, dist_self] at hv2; norm_num at hv2,
        by rw [dist_self]; linarith [hr.1]⟩
    have hvann : v ∈ ballAnnulus := (ckq_in_ball_annulus v).mpr
      ⟨by simpa only [dist_zero_left] using hv2,
       by simpa only [dist_zero_left] using hvc,
       fun h => by rw [h, dist_self] at hv2; norm_num at hv2⟩
    have hyP : Packing (insert v x) := fun u hu w hw hd => by
      rcases hu with rfl | hux <;> rcases hw with rfl | hwx
      · rfl
      · exact absurd (by rw [dist_comm]; linarith [hr.1]) (hno w hwx)
      · exact absurd (by linarith [hr.1]) (hno u hux)
      · exact hxP u hux w hwx hd
    have hyWW : insert v x ∈ WW := ⟨hWx.trans (Set.subset_insert _ _), hyP,
      Set.insert_subset hvann hxann, fun p q hp hq hd => by
        rcases hq with rfl | hqx
        · exact absurd hd (hno p (hWx (hSW hp)))
        · exact hxsep p q hp hqx hd⟩
    have hcard : (insert v x).ncard ≤ a := hamax _ ⟨insert v x, hyWW, rfl⟩
    rw [Set.ncard_insert_of_notMem hvx hxfin, hxa] at hcard; omega
  have hnot : ¬ localAnnulusInequality x := fun hlocx =>
    hloc (cs_lmfun_ineq_center_subset x W hxfin (fat_lemma1 W hP hW) hWx hlocx)
  exact ⟨x, hxann, hxP, hws, hxfin, hWx, hxsep, hnot,
    cs_lmfun_ineq_center_imp_13 x hxfin hxann hnot⟩

/-! ## Spherical disk separation (`YSSKQOY_VECTOR`, `YSSKQOY_VECTOR2_ALT`, `THETA_BOUNDS`) -/

private noncomputable def csYssF (x b : ℝ) : ℝ :=
  acs (x / 4) + (acs (b / 4) - Real.pi / 3) - Real.arccos ((x ^ 2 + b ^ 2 - 4) / (2 * x * b))

private lemma csYssF_two {b : ℝ} (hb : 2 ≤ b) : csYssF 2 b = 0 := by
  unfold csYssF
  have hd : ((2 : ℝ) ^ 2 + b ^ 2 - 4) / (2 * 2 * b) = b / 4 := by field_simp; ring
  have h1 : acs ((2 : ℝ) / 4) = Real.pi / 3 := by
    rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, acs, ← Real.cos_pi_div_three]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [hd, h1, acs]; ring

private lemma csYssF_hasDerivAt {b x : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52)
    (hx : 2 ≤ x) (hx' : x ≤ 2.52) :
    HasDerivAt (fun x => csYssF x b)
      (-(1 / Real.sqrt (16 - x ^ 2)) +
        (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) *
          (1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2))) x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hden0 : 2 * x * b ≠ 0 := by positivity
  have hacs1 : HasDerivAt (fun y : ℝ => acs (y / 4)) (-(1 / Real.sqrt (16 - x ^ 2))) x := by
    have hcomp := (Real.hasDerivAt_arccos (by nlinarith) (by nlinarith)).comp x
      (show HasDerivAt (fun y : ℝ => y / 4) (1 / 4) x by simpa using (hasDerivAt_id x).div_const 4)
    refine hcomp.congr_deriv ?_
    have hs : Real.sqrt (1 - (x / 4) ^ 2) = Real.sqrt (16 - x ^ 2) / 4 := by
      rw [show (1 : ℝ) - (x / 4) ^ 2 = (16 - x ^ 2) / 16 by ring,
        Real.sqrt_div (by nlinarith : (0 : ℝ) ≤ 16 - x ^ 2) 16]; norm_num
    rw [hs]; field_simp
  have hd : HasDerivAt (fun y : ℝ => (y ^ 2 + b ^ 2 - 4) / (2 * y * b))
      ((x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b)) x := by
    have hnum : HasDerivAt (fun y : ℝ => y ^ 2 + b ^ 2 - 4) (2 * x) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 x).add_const (b ^ 2 - 4)
    have hden : HasDerivAt (fun y : ℝ => 2 * y * b) (2 * b) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const b
    refine (hnum.div hden hden0).congr_deriv ?_; field_simp; ring
  have hd1 : (x ^ 2 + b ^ 2 - 4) / (2 * x * b) ≠ 1 := fun h => by
    rw [div_eq_one_iff_eq hden0] at h; nlinarith [sq_nonneg (x - b)]
  have hd1' : (x ^ 2 + b ^ 2 - 4) / (2 * x * b) ≠ -1 := fun h => by
    rw [div_eq_iff hden0] at h; nlinarith [sq_nonneg (x + b)]
  have hcompd := (Real.hasDerivAt_arccos hd1' hd1).comp x hd
  refine ((hacs1.add (hasDerivAt_const x _)).sub hcompd).congr_deriv ?_; ring

private lemma csYssF_deriv_nonpos {b x : ℝ} (hb : 2 ≤ b) (hb' : b ≤ 2.52)
    (hx : 2 < x) (hx' : x < 2.52) :
    -(1 / Real.sqrt (16 - x ^ 2)) +
      (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) *
        (1 / Real.sqrt (1 - ((x ^ 2 + b ^ 2 - 4) / (2 * x * b)) ^ 2)) ≤ 0 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  set Q : ℝ := x ^ 2 + b ^ 2 - 4 with hQ
  have hS1 : 0 < Real.sqrt (16 - x ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hrad : 0 < 4 * x ^ 2 * b ^ 2 - Q ^ 2 := by
    have hfac : 4 * x ^ 2 * b ^ 2 - Q ^ 2 = ((x + b) ^ 2 - 4) * (4 - (x - b) ^ 2) := by rw [hQ]; ring
    rw [hfac]; exact mul_pos (by nlinarith) (by nlinarith [sq_nonneg (x - b)])
  have hS2eq : Real.sqrt (1 - (Q / (2 * x * b)) ^ 2) =
      Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2) / (2 * x * b) := by
    rw [show 1 - (Q / (2 * x * b)) ^ 2 = (4 * x ^ 2 * b ^ 2 - Q ^ 2) / (2 * x * b) ^ 2 by
      field_simp; ring, Real.sqrt_div hrad.le, Real.sqrt_sq (by positivity)]
  have hkey : (x ^ 2 - b ^ 2 + 4) * Real.sqrt (16 - x ^ 2) ≤
      x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2) := by
    have hL0 : 0 ≤ (x ^ 2 - b ^ 2 + 4) * Real.sqrt (16 - x ^ 2) :=
      mul_nonneg (by nlinarith) (Real.sqrt_nonneg _)
    have hR0 : 0 ≤ x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2) :=
      mul_nonneg hx0.le (Real.sqrt_nonneg _)
    have hsq : ((x ^ 2 - b ^ 2 + 4) * Real.sqrt (16 - x ^ 2)) ^ 2 ≤
        (x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt hrad.le]
      have hD : 16 * (b - 2) * (b + 2) * (2 * x ^ 2 - b ^ 2 + 4) =
          x ^ 2 * (4 * x ^ 2 * b ^ 2 - Q ^ 2) - (x ^ 2 - b ^ 2 + 4) ^ 2 * (16 - x ^ 2) := by
        rw [hQ]; ring
      have hD0 : 0 ≤ 16 * (b - 2) * (b + 2) * (2 * x ^ 2 - b ^ 2 + 4) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by nlinarith)
      linarith
    have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg hL0, abs_of_nonneg hR0] at h
  have hB : (x ^ 2 - b ^ 2 + 4) / (2 * x ^ 2 * b) * (1 / Real.sqrt (1 - (Q / (2 * x * b)) ^ 2)) =
      (x ^ 2 - b ^ 2 + 4) / (x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2)) := by
    rw [hS2eq]; field_simp
  rw [hB]
  have hfin : (x ^ 2 - b ^ 2 + 4) / (x * Real.sqrt (4 * x ^ 2 * b ^ 2 - Q ^ 2)) ≤
      1 / Real.sqrt (16 - x ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hS1]; simpa using hkey
  linarith

theorem cs_YSSKQOY_VECTOR (v w : V3) (hv : v ∈ ballAnnulus) (hw : w ∈ ballAnnulus)
    (hd : 2 ≤ dist v w) :
    (acs (‖v‖ / 4) - Real.pi / 6) + (acs (‖w‖ / 4) - Real.pi / 6) ≤ arcV 0 v w := by
  have hvn := (ckq_in_ball_annulus v).mp hv
  have hwn := (ckq_in_ball_annulus w).mp hw
  have hv52 : ‖v‖ ≤ 2.52 := by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have hw52 : ‖w‖ ≤ 2.52 := by linarith [hwn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have hant : AntitoneOn (fun x => csYssF x ‖w‖) (Set.Icc 2 2.52) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 2 2.52)
      (fun x hx => (csYssF_hasDerivAt hwn.1 hw52 hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (csYssF_hasDerivAt hwn.1 hw52 hx.1.le hx.2.le).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(csYssF_hasDerivAt hwn.1 hw52 hx.1.le hx.2.le).deriv]
        exact csYssF_deriv_nonpos hwn.1 hw52 hx.1 hx.2)
  have hle : csYssF ‖v‖ ‖w‖ ≤ 0 := by
    rw [← csYssF_two hwn.1]
    exact hant (by norm_num) ⟨hvn.1, hv52⟩ hvn.1
  have hdot : 2 * (v ⬝ᵥ w) = ‖v‖ ^ 2 + ‖w‖ ^ 2 - dist v w ^ 2 := by
    have h := norm_sub_sq_real v w; rw [inner_eq_dot] at h; rw [dist_eq_norm]; linarith
  have hfrac : (v ⬝ᵥ w) / (‖v‖ * ‖w‖) ≤ (‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / (2 * ‖v‖ * ‖w‖) := by
    have hden : 0 < ‖v‖ * ‖w‖ := mul_pos (by linarith [hvn.1]) (by linarith [hwn.1])
    rw [div_le_div_iff₀ hden (by linarith [hden] : 0 < 2 * ‖v‖ * ‖w‖)]
    nlinarith [hdot, show (4 : ℝ) ≤ dist v w ^ 2 by nlinarith]
  have hstep : Real.arccos ((‖v‖ ^ 2 + ‖w‖ ^ 2 - 4) / (2 * ‖v‖ * ‖w‖)) ≤ arcV 0 v w := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right]
    exact Real.arccos_le_arccos hfrac
  unfold csYssF at hle; linarith

private theorem cs_atn2_arccos {s t : ℝ} (hs : 0 ≤ s) (hr : 0 < s ^ 2 + t ^ 2) :
    Real.pi / 2 + atn2 s (-t) = Real.arccos (t / Real.sqrt (s * s + t * t)) := by
  have hr0 : 0 < s * s + t * t := by nlinarith
  have hr' : Real.sqrt (s * s + t * t) ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
  rw [atn2]; split
  · next h =>
    have hs1 : 0 < s := by linarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
    have hden : Real.sqrt (1 + (-(t / s)) ^ 2) = Real.sqrt (s * s + t * t) / s := by
      rw [show 1 + (-(t / s)) ^ 2 = (s * s + t * t) / (s * s) by field_simp,
        Real.sqrt_div hr0.le, Real.sqrt_mul_self hs1.le]
    have hcos : t / Real.sqrt (s * s + t * t) = Real.cos (Real.pi / 2 + Real.arctan (-(t / s))) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan, hden]
      field_simp [hs1.ne', hr']; ring
    rw [hcos, show -t / s = -(t / s) by ring]
    exact (Real.arccos_cos (by linarith [Real.neg_pi_div_two_lt_arctan (-(t / s))])
      (by linarith [Real.arctan_lt_pi_div_two (-(t / s))])).symm
  · next h1 =>
    split
    · next h2 =>
      have ht0 : t ≠ 0 := by linarith
      have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / -t := by
        rw [show 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) by field_simp; ring,
          Real.sqrt_div hr0.le, show t * t = t ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]
      have hcos : t / Real.sqrt (s * s + t * t) =
          Real.cos (Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t))) := by
        rw [show Real.pi / 2 + (Real.pi / 2 - Real.arctan (s / -t)) = Real.pi - Real.arctan (s / -t) by ring,
          Real.cos_pi_sub, Real.cos_arctan, hden]; field_simp [ht0, hr']
      rw [hcos]
      have hA0 : 0 ≤ s / -t := div_nonneg hs h2.le
      exact (Real.arccos_cos (by linarith [Real.arctan_lt_pi_div_two (s / -t), Real.pi_pos])
        (by linarith [Real.arctan_nonneg.mpr hA0])).symm
    · next h3 =>
      split
      · next h4 =>
        have ht0 : t ≠ 0 := by linarith
        have hden : Real.sqrt (1 + (s / -t) ^ 2) = Real.sqrt (s * s + t * t) / t := by
          rw [show 1 + (s / -t) ^ 2 = (s * s + t * t) / (t * t) by field_simp; ring,
            Real.sqrt_div hr0.le, show t * t = t ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
        have hcos : t / Real.sqrt (s * s + t * t) =
            Real.cos (Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t))) := by
          rw [show Real.pi / 2 + (-(Real.pi / 2) - Real.arctan (s / -t)) = -(Real.arctan (s / -t)) by ring,
            Real.cos_neg, Real.cos_arctan, hden]; field_simp [ht0, hr']
        rw [hcos]
        have hA1 : Real.arctan (s / -t) ≤ 0 := by
          have := Real.arctan_nonneg.mpr (show 0 ≤ -(s / -t) from
            neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hs h4.le))
          rw [Real.arctan_neg] at this; linarith
        exact (Real.arccos_cos (by linarith) (by linarith [Real.neg_pi_div_two_lt_arctan (s / -t)])).symm
      · next h5 =>
        exfalso
        have ht0 : t = 0 := by linarith [le_antisymm (not_lt.mp h3) (not_lt.mp h5)]
        have hs0 : s = 0 := by
          have : ¬ (0 < s) := fun hc => h1 (by simpa [ht0] using hc)
          linarith
        rw [hs0, ht0] at hr0; norm_num at hr0

private theorem cs_arcLengthICD_eq_acs {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc0 : 0 ≤ c) (hc1 : c ≤ a + b)
    (hc2 : a ≤ b + c) (hc3 : b ≤ c + a) :
    arcLengthICD a b c = acs ((a * a + b * b - c * c) / (2 * a * b)) := by
  have hu : 0 ≤ upsX (a * a) (b * b) (c * c) := by
    rw [show upsX (a * a) (b * b) (c * c) =
      (c - (a - b)) * (c + (a - b)) * ((a + b) - c) * ((a + b) + c) by simp [upsX]; ring]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hst : Real.sqrt (upsX (a * a) (b * b) (c * c)) ^ 2 + (a * a + b * b - c * c) ^ 2 =
      4 * a * a * b * b := by rw [Real.sq_sqrt hu]; simp [upsX]; ring
  have hkey := cs_atn2_arccos (Real.sqrt_nonneg _) (by rw [hst]; positivity)
  have hsqrt : Real.sqrt (Real.sqrt (upsX (a * a) (b * b) (c * c)) *
      Real.sqrt (upsX (a * a) (b * b) (c * c)) +
      (a * a + b * b - c * c) * (a * a + b * b - c * c)) = 2 * a * b := by
    have hsq1 : Real.sqrt (upsX (a * a) (b * b) (c * c)) *
        Real.sqrt (upsX (a * a) (b * b) (c * c)) +
        (a * a + b * b - c * c) * (a * a + b * b - c * c) = (2 * a * b) ^ 2 := by
      linarith [hst, sq (Real.sqrt (upsX (a * a) (b * b) (c * c))), sq (a * a + b * b - c * c)]
    rw [hsq1, Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hkey
  unfold arcLengthICD acs
  rwa [show c * c - a * a - b * b = -(a * a + b * b - c * c) by ring]

theorem cs_YSSKQOY_VECTOR2 (v0 w : V3) (hw : w ∈ ballAnnulus)
    (hd : 2 * h0 ≤ dist w v0) (hpa : packIneqDefAP22) (hv0n : ‖v0‖ = 2) :
    0.797 + acs (‖w‖ / 4) - Real.pi / 6 ≤ arcV 0 v0 w := by
  have hwn := (ckq_in_ball_annulus w).mp hw
  have hw52 : ‖w‖ ≤ 2.52 := by linarith [hwn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have hW := hpa.2.1 (‖w‖ ^ 2) 4 ((2 * h0) ^ 2) 1 1 1 (by nlinarith [hwn.1])
    (pow_le_pow_left₀ (norm_nonneg w) hw52 2) (by norm_num) (by norm_num) le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
  rw [Real.sqrt_sq (by linarith [hwn.1]),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_sq (by norm_num [h0] : (0 : ℝ) ≤ 2 * h0)] at hW
  have hA : arclength22 ‖w‖ 2 (2 * h0) = acs ((‖w‖ * ‖w‖ + 4 - (2 * h0) ^ 2) / (4 * ‖w‖)) := by
    unfold arclength22
    rw [cs_arcLengthICD_eq_acs (by linarith [hwn.1]) (by norm_num) (by norm_num [h0])
      (by linarith [hwn.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]])
      (by linarith [hwn.1, hwn.2.1]) (by linarith [hwn.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]])]
    congr 1; ring
  have hdot : 2 * (v0 ⬝ᵥ w) = 4 + ‖w‖ ^ 2 - dist w v0 ^ 2 := by
    have h := norm_sub_sq_real w v0
    rw [inner_eq_dot, dotProduct_comm, hv0n] at h; rw [dist_eq_norm]; linarith
  have harc : arcV 0 v0 w = acs ((4 + ‖w‖ ^ 2 - dist w v0 ^ 2) / (4 * ‖w‖)) := by
    simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right, hv0n, acs]
    congr 1; field_simp [hwn.2.2]; linarith
  have hle : arclength22 ‖w‖ 2 (2 * h0) ≤ arcV 0 v0 w := by
    rw [hA, harc]; unfold acs
    refine Real.arccos_le_arccos ?_
    have h4w : (0 : ℝ) < 4 * ‖w‖ := by linarith [hwn.1]
    rw [div_le_div_iff₀ h4w h4w]
    nlinarith [pow_le_pow_left₀ (by norm_num [h0] : (0 : ℝ) ≤ 2 * h0) hd 2]
  linarith

theorem cs_arcV_comm (a b : V3) : arcV 0 a b = arcV 0 b a := by
  simp only [arcV, sub_zero, WithLp.ofLp_zero, dist_zero_right, dotProduct_comm, mul_comm]

theorem cs_YSSKQOY_VECTOR2_ALT (V : Set V3) (v w v0 : V3)
    (hV : V ⊆ ballAnnulus) (hP : Packing V) (hv : v ∈ V) (hw : w ∈ V) (hvw : v ≠ w)
    (hfar : ∀ u ∈ V, u ≠ v0 → 2 * h0 ≤ dist u v0)
    (hpa : packIneqDefAP22) (hv0n : ‖v0‖ = 2) :
    (if v = v0 then (0.797 : ℝ) else acs (‖v‖ / 4) - Real.pi / 6) +
      (if w = v0 then (0.797 : ℝ) else acs (‖w‖ / 4) - Real.pi / 6) ≤ arcV 0 v w := by
  by_cases hvv : v = v0
  · subst hvv
    have hwv : w ≠ v := hvw.symm
    simp only [ite_true, if_neg hwv]
    linarith [cs_YSSKQOY_VECTOR2 v w (hV hw) (hfar w hw hwv) hpa hv0n]
  · by_cases hwv : w = v0
    · subst hwv
      simp only [if_neg hvv, ite_true]
      rw [cs_arcV_comm]
      linarith [cs_YSSKQOY_VECTOR2 w v (hV hv) (hfar v hv hvv) hpa hv0n]
    · simp only [if_neg hvv, if_neg hwv]
      exact cs_YSSKQOY_VECTOR v w (hV hv) (hV hw) (hP.dist_ge_two hv hw hvw)

theorem cs_THETA_BOUNDS (v : V3) (hv : v ∈ ballAnnulus) :
    0 < acs (‖v‖ / 4) - Real.pi / 6 ∧ acs (‖v‖ / 4) - Real.pi / 6 < Real.pi / 2 := by
  have hvn := (ckq_in_ball_annulus v).mp hv
  have hsq3 : (1.5 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hlt1 : ‖v‖ / 4 < Real.sqrt 3 / 2 := by
    linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]]
  have h1 : Real.pi / 6 < acs (‖v‖ / 4) := by
    have h6 : acs (Real.sqrt 3 / 2) = Real.pi / 6 := by
      rw [acs, ← Real.cos_pi_div_six]
      exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← h6]
    exact Real.arccos_lt_arccos (by linarith [hvn.1]) hlt1
      (by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3])
  have h2 : acs (‖v‖ / 4) < 2 * Real.pi / 3 := by
    have h23 : acs (-1 / 2) = 2 * Real.pi / 3 := by
      rw [acs, show (-1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three]; ring]
      exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← h23]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith [hvn.1])
      (by linarith [hvn.2.1, show (2 : ℝ) * h0 = 2.52 by norm_num [h0]])
  exact ⟨by linarith, by linarith⟩

end Kepler.Text
