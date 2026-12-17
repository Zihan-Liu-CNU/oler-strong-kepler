module

public import Kepler.Text.Local.Scs.Defs
public import Kepler.Geom.Aff
public import Kepler.Geom.Coplanar
public import Kepler.Geom.LuneVolume
public import Kepler.Text.Fan.Fan
public import Kepler.Text.Packing.PackDefs.Defs
public import Kepler.Text.Packing.LeafCell.WedgeSplit
public import Kepler.Text.Trig.SphereKit
public import Kepler.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Operations
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

/-!
# SCS Arrow Transitivity, Angle Bounds, and Concrete Systems (`I`/`T`/`M`)

Proves `FZIOTEF_REFL`, `FZIOTEF_TRANS`, `PPBTYDQ_concl`, `MXQTIED_concl`,
`OIQKKEP_concl`, `scs_3T1`, `pos_imp_scs_arrow_empty_p22`, and defines all
concrete `ScsV39` systems (`scs*I*`, `scs*T*`, `scs*M*`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

/-! ## Conclusions, part 1 (appendix.hl:25-59, 679-714, 1089-1108) -/

/-- HOL `FZIOTEF_REFL` (appendix.hl:1089). -/
theorem FZIOTEF_REFL (S : Set ScsV39) (h : ∀ s ∈ S, isScsV39 s) :
    scsArrowV39 S S := by
  refine ⟨h, ?_⟩
  by_cases hex : ∃ s ∈ S, MMsV39 s ≠ ∅
  · exact Or.inr hex
  · exact Or.inl fun s hs => by
      by_contra hne
      exact hex ⟨s, hs, hne⟩

/-- HOL `FZIOTEF_TRANS` (appendix.hl:1098). -/
theorem FZIOTEF_TRANS (S1 S2 S3 : Set ScsV39) (h12 : scsArrowV39 S1 S2)
    (h23 : scsArrowV39 S2 S3) : scsArrowV39 S1 S3 := by
  refine ⟨h23.1, ?_⟩
  by_cases hex1 : ∃ s ∈ S1, MMsV39 s ≠ ∅
  · obtain ⟨s, hs1, hsne⟩ := hex1
    rcases h12.2 with hempty12 | ⟨t, ht2, htne⟩
    · exact absurd (hempty12 s hs1) hsne
    rcases h23.2 with hempty23 | ⟨u, hu3, hune⟩
    · exact absurd (hempty23 t ht2) htne
    · exact Or.inr ⟨u, hu3, hune⟩
  · exact Or.inl fun s hs1 => by
      by_contra hne
      exact hex1 ⟨s, hs1, hne⟩

/-! ### JKQEWGV1 in-file discharge kit (lane jkqewgv1-w1, 2026-11-13)

Direct curvature route ported verbatim from the `w5sg4_*` / `w3sg_*` /
`w2sg_*` private blocks of `LocalAuto23.lean` (scsgeneric-w5b4, landed
2026-11-03, all pieces standard three there; only renames plus the
`la1periodic_mod` reuse in `jkqw1_range_periodic_image`). Every consumer
definition (`solLocal`, `tauFun`, `azimInFan`, `rhoFun`, `dsvV39`,
`taustarV39`, `cstab`, `ballAnnulus`, `Periodic` here; `sol0`, `setSum`,
`h0` via `PackingAuto2`; `azim_nonneg` via `Kepler.Geom`) is already in this
file's import closure, so no new import is needed. HOL's 3,307-line
`JKQEWGV.hl` stable-system + `GBYCPXS` case machine (k = 4/5/6) is bypassed
exactly as in `JKQEWGV1_p23`: negative taustar forces
`solLocal < 9/10 + 4 * sol0 < pi`. -/

/-! ## Conclusions, part 2 (appendix.hl:25-59, 1110-1207) -/

/-- HOL `derived_form t f f' x s` (Calc_derivative kit): the side-condition
`t` carried as antecedent; `f'` is the slope value at `x` (DRNDRDV passes a
number; cf. `derivedFormP22`, PackingAuto22:137, for the function-valued
rendering). -/
def derivedForm (T : Prop) (f : ℝ → ℝ) (f' x : ℝ) (s : Set ℝ) : Prop :=
  T → HasDerivWithinAt f f' s x

/-! ### Residue-shift toolkit for `YXIONXL3` (`scs_prop_equ_v39`)

The shift `j ↦ (i + j) % k` is a bijection of `{j | j < k}` with inverse
`m ↦ (m + k - i % k) % k`; every `scs` component of `scsPropEquV39 s i`
transports along it. -/

private theorem la1shift_inj {k i : ℕ} :
    Set.InjOn (fun j => (i + j) % k) {j | j < k} := by
  intro j₁ hj₁ j₂ hj₂ heq
  have hme : Nat.ModEq k (i + j₁) (i + j₂) := heq
  have hcan : j₁ % k = j₂ % k := Nat.ModEq.add_left_cancel' i hme
  rw [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hcan
  exact hcan

theorem la1shift_rho {k i : ℕ} (hk : 0 < k) (m : ℕ) :
    (i + (m + k - i % k) % k) % k = m % k := by
  have hip : i % k < k := Nat.mod_lt i hk
  have h0 : Nat.ModEq k i (i % k) := (Nat.mod_mod i k).symm
  have h1 : Nat.ModEq k (i + (m + k - i % k) % k) (i % k + (m + k - i % k) % k) :=
    Nat.ModEq.add_right _ h0
  have h2 : Nat.ModEq k (i % k + (m + k - i % k) % k) (i % k + (m + k - i % k)) :=
    Nat.ModEq.add_left _ (Nat.mod_mod (m + k - i % k) k)
  have h3 : Nat.ModEq k (i % k + (m + k - i % k)) m := by
    have he : i % k + (m + k - i % k) = m + k := by omega
    show (i % k + (m + k - i % k)) % k = m % k
    rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  exact (h1.trans h2).trans h3

private theorem la1shift_surj {k i : ℕ} (hk : 0 < k) (m : ℕ) (hm : m < k) :
    ∃ j, j < k ∧ (i + j) % k = m := by
  refine ⟨(m + k - i % k) % k, Nat.mod_lt _ hk, ?_⟩
  rw [la1shift_rho hk, Nat.mod_eq_of_lt hm]

theorem la1shift_ncard {Q P : ℕ → Prop} {k i : ℕ} (hk : 0 < k)
    (hiff : ∀ j, j < k → (Q j ↔ P ((i + j) % k))) :
    {j | j < k ∧ Q j}.ncard = {m | m < k ∧ P m}.ncard := by
  have himg : {m | m < k ∧ P m} = (fun j => (i + j) % k) '' {j | j < k ∧ Q j} := by
    ext m
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨hm, hP⟩
      obtain ⟨j, hj, hjm⟩ := la1shift_surj hk m hm
      have hQj : Q j := (hiff j hj).mpr (by rw [hjm]; exact hP)
      exact ⟨j, ⟨hj, hQj⟩, hjm⟩
    · rintro ⟨j, ⟨hj, hQ⟩, hjm⟩
      have hm' : m < k := by rw [← hjm]; exact Nat.mod_lt _ hk
      have hPm : P m := by rw [← hjm]; exact (hiff j hj).mp hQ
      exact ⟨hm', hPm⟩
  rw [himg, Set.InjOn.ncard_image ((la1shift_inj (k := k) (i := i)).mono
    fun j (hj : j ∈ {j | j < k ∧ Q j}) => hj.1)]

/-! ## Conclusions, part 3 (appendix.hl:1212-1319) -/

-- NEEDS (LocalAuto1 lane, 2026-09-30): TBRMXRZ1_concl is FALSE as stated
-- (statement frozen; left as `sorry` for the statement-fix lane).  Explicit
-- counterexample: f = id, f' = 1, g = fun z => -z, h' = -1, x = y = 0.  Both
-- derivedForm True hypotheses hold (HasDerivWithinAt id 1 univ 0 resp.
-- HasDerivWithinAt (fun z => -z) (-1) univ 0) and g x = y holds, but
-- reEqvl 1 (-1) = ∃ t > 0, 1 = t * (-1) is false (no positive t).  The HOL
-- source statement (appendix.hl:1216 over calc_derivative.hl:402,
-- `derived_form p f f' x s = (p ==> (f has_real_derivative f') atreal x
-- within s)`) admits the same counterexample, so the flyspeck item itself
-- needs an extra slope-proportionality hypothesis (e.g. 0 < g' x) before it
-- can be discharged.

/-! ## W5c-F1 helper kit: analytic `arcV` / `atn2` / `arcLength` lemmas
(proves `PPBTYDQ_concl` + `OIQKKEP_concl`; all pieces are within LA1's
existing import closure — no new imports). -/

/-- `arcV 0 x y = arccos (x ⬝ᵥ y / (‖x‖ * ‖y‖))` (angle at the origin;
same idiom as SolidAngle's private `arcV_zero_neg` proof). -/
private theorem w5cF1_arcV_zero (x y : V3) :
    arcV 0 x y = Real.arccos (x ⬝ᵥ y / (‖x‖ * ‖y‖)) := by
  simp only [arcV, dist_zero_right]
  congr 1
  simp

/-- `atn2 x y = arctan (y / x)` whenever `x > 0` (branch-resolved). -/
private theorem w5cF1_atn2_eq_arctan {x y : ℝ} (hx : 0 < x) :
    atn2 x y = Real.arctan (y / x) := by
  rw [atn2]
  split_ifs with hb1 hb2 hb3
  · rfl
  · -- `¬(|y| < x)`, `0 < y`: `π/2 - arctan (x/y) = arctan (y/x)`
    have hz : 0 < y / x := div_pos hb2 hx
    have hinv := Real.arctan_inv_of_pos hz
    rw [inv_div] at hinv
    linarith
  · -- `¬(0 < y)`, `y < 0`: `-(π/2) - arctan (x/y) = arctan (y/x)`
    have hy0 : y < 0 := hb3
    have hz : y / x < 0 := div_neg_of_neg_of_pos hy0 hx
    have hinv := Real.arctan_inv_of_neg hz
    rw [inv_div] at hinv
    linarith
  · -- `y = 0`: `|y| < x` holds, contradicting `hb1` — unreachable branch
    have hy0 : y = 0 := le_antisymm (by linarith) (by linarith)
    rw [hy0] at hb1
    simp at hb1
    exact absurd hx (not_lt.mpr hb1)

/-- `cos (π/2 + w) = -sin w`. -/
private theorem w5cF1_cos_pi_half_add (w : ℝ) :
    Real.cos (Real.pi / 2 + w) = -Real.sin w := by
  rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- `arctan z ∈ (-π/2, π/2)`. -/
private theorem w5cF1_arctan_mem (z : ℝ) :
    Real.arctan z < Real.pi / 2 ∧ -Real.pi / 2 < Real.arctan z := by
  constructor
  · exact Real.arctan_lt_pi_div_two z
  · have h := Real.arctan_lt_pi_div_two (-z)
    rw [Real.arctan_neg] at h
    linarith

/-- `arclength 2 2 c = acs ((8 - c^2)/8)` on the flyspeck range `2 ≤ c < 4`
(the angle of the isoceles triangle with legs `2, 2` and base `c`). -/
private theorem w5cF1_arclength222_eq_acos {c : ℝ} (hc2 : 2 ≤ c) (hc4 : c < 4) :
    arcLength 2 2 c = Real.arccos ((8 - c * c) / 8) := by
  have hc0 : (0:ℝ) ≤ c := by linarith
  have hpos : (0:ℝ) < 16 - c * c := by nlinarith
  have hup : upsX (2 * 2) (2 * 2) (c * c) = c ^ 2 * (16 - c * c) := by
    simp only [upsX]
    ring
  have hx : Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)) = c * Real.sqrt (16 - c * c) := by
    rw [hup, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc0]
  have hxpos : (0:ℝ) < c * Real.sqrt (16 - c * c) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr hpos)
  have hxne : c * Real.sqrt (16 - c * c) ≠ 0 := ne_of_gt hxpos
  have hX2Y2 : (c * Real.sqrt (16 - c * c)) ^ 2 + (c * c - 8) ^ 2 = 64 := by
    have hsq : (c * Real.sqrt (16 - c * c)) ^ 2 = c ^ 2 * (16 - c * c) := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith : (0:ℝ) ≤ 16 - c * c)]
    rw [hsq]
    ring
  have hdL : arcLength 2 2 c
      = Real.pi / 2 + atn2 (Real.sqrt (upsX (2 * 2) (2 * 2) (c * c)))
          (c * c - 2 * 2 - 2 * 2) := rfl
  have hsimp : (c * c - 2 * 2 - 2 * 2 : ℝ) = c * c - 8 := by ring
  rw [hdL, hsimp, hx, w5cF1_atn2_eq_arctan hxpos]
  refine (Real.arccos_eq_of_eq_cos ?_ ?_ ?_).symm
  · obtain ⟨_, hlo⟩ :=
      w5cF1_arctan_mem ((c * c - 8) / (c * Real.sqrt (16 - c * c)))
    linarith [Real.pi_pos]
  · obtain ⟨hhi, _⟩ :=
      w5cF1_arctan_mem ((c * c - 8) / (c * Real.sqrt (16 - c * c)))
    linarith [Real.pi_pos]
  · rw [w5cF1_cos_pi_half_add, Real.sin_arctan]
    have hsq0 : Real.sqrt (16 - c * c) ≠ 0 :=
      fun he => absurd (Real.sqrt_pos.mpr hpos) (by rw [he]; simp)
    have hsq0b : Real.sqrt (16 - c ^ 2) ≠ 0 := by rw [pow_two]; exact hsq0
    have hsq2 : (c * Real.sqrt (16 - c * c)) ^ 2 ≠ 0 :=
      fun he => hxne (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0) |>.mp he)
    have hsq1 : (1:ℝ) + ((c * c - 8) / (c * Real.sqrt (16 - c * c))) ^ 2
        = 64 / (c * Real.sqrt (16 - c * c)) ^ 2 := by
      rw [div_pow, ← div_self hsq2, ← add_div, hX2Y2]
    rw [hsq1, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 64),
      show (Real.sqrt 64 : ℝ) = 8 from by norm_num,
      Real.sqrt_sq (by nlinarith : (0:ℝ) ≤ c * Real.sqrt (16 - c * c))]
    rw [show ((c * c - 8) / (c * Real.sqrt (16 - c * c))
          / (8 / (c * Real.sqrt (16 - c * c))) : ℝ) = (c * c - 8) / 8
      from by field_simp [hsq0b],
      show (8:ℝ) - c * c = -(c * c - 8) from by ring, neg_div]

/-- For `x, y ≠ 0` and `t < 0`, the origin angles `arcV 0 x y` and
`arcV 0 y (t • x)` add up to `π` (`y` lies on the ray opposite to `x`). -/
private theorem w5cF1_arcV_neg_smul_sum {x y : V3} {t : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (ht : t < 0) :
    arcV 0 x y + arcV 0 y (t • x) = Real.pi := by
  have hxn : (0:ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : (0:ℝ) < ‖y‖ := norm_pos_iff.mpr hy
  have htn : ‖t • x‖ = (-t) * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg ht]
  have e1 := w5cF1_arcV_zero x y
  have e2 : arcV 0 y (t • x) = Real.arccos (-(x ⬝ᵥ y / (‖x‖ * ‖y‖))) := by
    simp only [arcV, dist_zero_right, WithLp.ofLp_zero, sub_zero, WithLp.ofLp_smul,
      dotProduct_smul, dotProduct_comm, smul_eq_mul, htn]
    congr 1
    rw [show (‖y‖ * (-t * ‖x‖) : ℝ) = (-t) * (‖x‖ * ‖y‖) from by ring,
      ← div_mul_div_comm, div_neg, div_self ht.ne, neg_mul, one_mul]
  rw [e1, e2, Real.arccos_neg]
  ring

/-- HOL `PPBTYDQ_concl` (`appendix.hl:1285`): triangle-angle bound for `arcV`. -/
theorem PPBTYDQ_concl : ∀ (u v p : V3), ¬Collinear ℝ ({0, v, p} : Set V3) →
    ¬Collinear ℝ ({0, u, p} : Set V3) →
    arcV 0 u p + arcV 0 p v < Real.pi →
    ¬(0 ∈ convexHull ℝ ({u, v} : Set V3)) := by
  intro u v p hv hu hlt hconv
  have h2set : ∀ (a b : V3), ({a, a, b} : Set V3) = {a, b} := by
    intro a b
    ext z
    simp
  have hu0 : u ≠ 0 := by
    intro he
    refine hu ?_
    rw [he, h2set]
    exact collinear_pair ℝ 0 p
  have hv0 : v ≠ 0 := by
    intro he
    refine hv ?_
    rw [he, h2set]
    exact collinear_pair ℝ 0 p
  have hp0 : p ≠ 0 := by
    intro he
    refine hu ?_
    rw [he]
    have hz : ({0, u, (0:V3)} : Set V3) = {0, u} := by ext z; simp; tauto
    rw [hz]
    exact collinear_pair ℝ 0 u
  have hcomb : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ a • u + b • v = (0:V3) := by
    rw [convexHull_pair] at hconv
    rw [mem_segment_iff_div] at hconv
    obtain ⟨a, b, ha, hb, hsum, hvec⟩ := hconv
    refine ⟨a / (a + b), b / (a + b), div_nonneg ha (le_of_lt hsum),
      div_nonneg hb (le_of_lt hsum),
      (by rw [← add_div, div_self (ne_of_gt hsum)]; norm_num), ?_⟩
    exact hvec
  obtain ⟨a, b, ha, hb, hsum, hvec⟩ := hcomb
  rcases lt_or_ge 0 b with hbp | hb0
  · rcases lt_or_ge 0 a with hap | ha0
    · -- main case: both coefficients positive ⇒ v = (-(a / b)) • u, negative scalar
      exact hlt.ne (by
        have hbn : b ≠ 0 := ne_of_gt hbp
        have htpos : (0:ℝ) < a / b := div_pos hap hbp
        have hsm : b • v = b • ((-(a / b)) • u) := by
          rw [smul_smul, show (b * -(a / b) : ℝ) = -a from by field_simp, neg_smul,
            eq_neg_of_add_eq_zero_right hvec]
        have hvt : v = (-(a / b)) • u := smul_right_injective V3 hbn hsm
        rw [hvt]
        rw [w5cF1_arcV_neg_smul_sum hu0 hp0 (by linarith)])
    · -- a = 0 ⇒ v = 0, contradicting ¬Collinear {0, v, p}
      have hae : a = 0 := by linarith
      rw [hae, zero_smul, zero_add] at hvec
      rw [smul_eq_zero] at hvec
      rcases hvec with he | he
      · exact absurd he hbp.ne'
      · exact hv (by rw [he, h2set]; exact collinear_pair ℝ 0 p)
  · -- b = 0 ⇒ u = 0, contradicting ¬Collinear {0, u, p}
    have hbe : b = 0 := by linarith
    rw [hbe, zero_smul, add_zero] at hvec
    rw [smul_eq_zero] at hvec
    rcases hvec with he | he
    · exact absurd he (fun hc => by linarith)
    · exact hu (by rw [he, h2set]; exact collinear_pair ℝ 0 p)

/-- HOL `MXQTIED_concl` (`appendix.hl:1288`): perimeter bound via `arcV` and `arclength`. -/
theorem MXQTIED_concl : ∀ (s s' : ScsV39) (v : ℕ → V3), isScsV39 s → isScsV39 s' →
    scsBasicV39 s → scsBasicV39 s' → scsM s = scsM s' → s.k = s'.k →
    v ∈ MMsV39 s → BBsV39 s' v → s.d = s'.d →
    (∀ i, s'.a i (i + 1) = s.a i (i + 1)) →
    (∀ i j, s.a i j ≤ s'.a i j ∧ s'.b i j ≤ s.b i j) → v ∈ MMsV39 s' := by
  intro s s' v _ _ hb hb' _ hkk hv hvs' hdd hnb hmono
  obtain hu' := hb'.1
  rw [unadorned_MMs_concl s' hu']
  simp only [MMsV39, BBprime2V39, BBprimeV39, Set.mem_setOf_eq] at hv
  obtain ⟨⟨⟨hBBs, hmin, hneg⟩, hidx⟩, -, -, -, -, -⟩ := hv
  -- dsv and taustar agree pointwise on s vs s' (J-side sums are empty)
  have hJs : ∀ i j, s.J i j = False := hb.2
  have hJs' : ∀ i j, s'.J i j = False := hb'.2
  have hsetS : {i : ℕ | i < s.k ∧ s.J i (i + 1)} = ∅ := by
    ext i; simp [hJs]
  have hsetS' : {i : ℕ | i < s'.k ∧ s'.J i (i + 1)} = ∅ := by
    ext i; simp [hJs']
  have hdsv : ∀ x, dsvV39 s x = dsvV39 s' x := by
    intro x
    simp only [dsvV39, hsetS, hsetS']
    simp [hdd, setSum]
  have htau : ∀ x, taustarV39 s x = taustarV39 s' x := by
    intro x
    simp only [taustarV39]
    rw [hkk, hdsv x]
  -- BBs s' ⊆ BBs s (monotone bounds)
  have hBBsub : ∀ x, BBsV39 s' x → BBsV39 s x := by
    intro x hx
    refine ⟨hx.1, ?_, ?_, ?_⟩
    · rw [hkk]
      exact hx.2.1
    · intro i j
      exact ⟨(hmono i j).1.trans (hx.2.2.1 i j).1, (hx.2.2.1 i j).2.trans (hmono i j).2⟩
    · rw [hkk]
      exact hx.2.2.2
  -- v is taustar-minimal for s' as well
  have hv' : v ∈ BBprimeV39 s' := by
    refine ⟨hvs', ?_, ?_⟩
    · intro y hy
      rw [← htau v, ← htau y]
      exact hmin y (hBBsub y hy)
    · rw [← htau]
      exact hneg
  -- BBindex transport (neighbour values agree)
  have hBI : ∀ x, BBindexV39 s' x = BBindexV39 s x := by
    intro x
    have seteq : {i : ℕ | i < s'.k ∧ s'.a i (i + 1) = dist (x i) (x (i + 1))} =
        {i : ℕ | i < s.k ∧ s.a i (i + 1) = dist (x i) (x (i + 1))} := by
      ext i
      simp only [Set.mem_setOf_eq]
      constructor
      · rintro ⟨hlt, hval⟩
        exact ⟨by rw [hkk]; exact hlt, by rw [← hnb i]; exact hval⟩
      · rintro ⟨hlt, hval⟩
        exact ⟨by rw [← hkk]; exact hlt, by rw [hnb i]; exact hval⟩
    simp only [BBindexV39]
    rw [seteq]
  refine And.intro hv' ?_
  -- index bookkeeping: the min of s' is attained at some w, which is then
  -- taustar-equal to v, hence also index-minimal for s
  have himg : (BBindexV39 s' '' BBprimeV39 s').Nonempty := ⟨BBindexV39 s' v, v, hv', rfl⟩
  obtain ⟨hmin0, hminle⟩ := la1minNum_spec _ himg
  obtain ⟨w, ⟨hw, hwval⟩⟩ := hmin0
  obtain ⟨hBBw, hminw, hnegw⟩ := hw
  have htw : taustarV39 s w = taustarV39 s v := by
    have h1 : taustarV39 s' w ≤ taustarV39 s' v := hminw v hvs'
    have h2 : taustarV39 s v ≤ taustarV39 s w := hmin w (hBBsub w hBBw)
    rw [← htau w, ← htau v] at h1
    linarith [h1, h2]
  have hw'S : v ∈ BBprimeV39 s := ⟨hBBs, hmin, hneg⟩
  have hwS : w ∈ BBprimeV39 s := by
    refine ⟨hBBsub w hBBw, ?_, ?_⟩
    · intro y hy
      rw [htw]
      exact hmin y hy
    · rw [htw]
      exact hneg
  have himgS : (BBindexV39 s '' BBprimeV39 s).Nonempty := ⟨BBindexV39 s v, v, hw'S, rfl⟩
  have hspecS := la1minNum_spec _ himgS
  rw [hBI]
  have hle : BBindexMinV39 s' ≤ BBindexV39 s v := by
    rw [← hBI]
    exact hminle _ ⟨v, hv', rfl⟩
  have h3 : BBindexV39 s v ≤ BBindexMinV39 s' := by
    rw [hidx]
    have h5 : BBindexMinV39 s ≤ BBindexV39 s w := hspecS.2 _ ⟨w, hwS, rfl⟩
    unfold BBindexMinV39
    rw [← hwval, hBI]
    exact h5
  exact Nat.le_antisymm h3 hle

/-- HOL `OIQKKEP_concl` (`appendix.hl:1309`): angle-sum inequality for `arcV`. -/
theorem OIQKKEP_concl : ∀ (u v : V3) (c : ℝ), u ∈ ballAnnulus → v ∈ ballAnnulus →
    c < 4 → 2 ≤ dist u v → dist u v ≤ c → arcV 0 u v ≤ arcLength 2 2 c := by
  intro u v c hu hv hc4 hd2 hdc
  have hu' : dist u 0 ≤ 2 * h0 ∧ ¬(dist u 0 < 2) := by
    simpa [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_self] using hu
  have hv' : dist v 0 ≤ 2 * h0 ∧ ¬(dist v 0 < 2) := by
    simpa [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_self] using hv
  have hux : (2:ℝ) ≤ ‖u‖ := by
    rw [← dist_zero_right]
    exact le_of_not_gt hu'.2
  have hvx : (2:ℝ) ≤ ‖v‖ := by
    rw [← dist_zero_right]
    exact le_of_not_gt hv'.2
  have hup : (0:ℝ) < ‖u‖ * ‖v‖ :=
    mul_pos (lt_of_lt_of_le (by norm_num) hux) (lt_of_lt_of_le (by norm_num) hvx)
  have e1 : arcV 0 u v = Real.arccos (u ⬝ᵥ v / (‖u‖ * ‖v‖)) := w5cF1_arcV_zero u v
  have hnormsub : dist u v ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u ⬝ᵥ v) := by
    have h1 : (u : V3) ⬝ᵥ u = ‖u‖ ^ 2 := by
      rw [← Kepler.Geom.inner_eq_dot]
      exact real_inner_self_eq_norm_sq u
    have h2 : (v : V3) ⬝ᵥ v = ‖v‖ ^ 2 := by
      rw [← Kepler.Geom.inner_eq_dot]
      exact real_inner_self_eq_norm_sq v
    have h3 : (u - v : V3) ⬝ᵥ (u - v : V3) = ‖u - v‖ ^ 2 := by
      rw [← Kepler.Geom.inner_eq_dot]
      exact real_inner_self_eq_norm_sq (u - v)
    have h4 : (u - v : V3) ⬝ᵥ (u - v : V3) = u ⬝ᵥ u - 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      rw [← Kepler.Geom.inner_eq_dot (u - v : V3) (u - v : V3)]
      simp only [inner_sub_left, inner_sub_right, real_inner_comm, Kepler.Geom.inner_eq_dot]
      ring
    rw [dist_eq_norm, ← h3, h4, h1, h2]
    ring
  have hdc2 : dist u v ^ 2 ≤ c ^ 2 := by
    have hge : (0:ℝ) ≤ dist u v := by
      rw [dist_eq_norm]
      exact norm_nonneg _
    nlinarith
  have hxy4 : (4:ℝ) ≤ ‖u‖ * ‖v‖ := by nlinarith
  have hstep : (8:ℝ) * (u ⬝ᵥ v) ≥ 8 * (‖u‖ * ‖v‖) - c ^ 2 * (‖u‖ * ‖v‖) := by
    have hA4 : (8:ℝ) * (u ⬝ᵥ v) = 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 4 * dist u v ^ 2 := by
      linear_combination 4 * hnormsub
    have hmid : (4:ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 4 * c ^ 2
        ≥ 8 * (‖u‖ * ‖v‖) - c ^ 2 * (‖u‖ * ‖v‖) := by
      have heq : (4:ℝ) * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 4 * c ^ 2
          - (8 * (‖u‖ * ‖v‖) - c ^ 2 * (‖u‖ * ‖v‖))
          = 4 * (‖u‖ - ‖v‖) ^ 2 + c ^ 2 * (‖u‖ * ‖v‖ - 4) := by ring
      have hpos2 : (0:ℝ) ≤ 4 * (‖u‖ - ‖v‖) ^ 2 + c ^ 2 * (‖u‖ * ‖v‖ - 4) :=
        add_nonneg (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
          (mul_nonneg (sq_nonneg c) (by linarith))
      linarith
    linarith
  have hq2 : ((8 - c * c : ℝ) / 8) ≤ u ⬝ᵥ v / (‖u‖ * ‖v‖) := by
    rw [le_div_iff₀ hup]
    have hdv : ((8 - c * c) / 8) * (‖u‖ * ‖v‖) ≤ u ⬝ᵥ v := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
      linarith
    exact hdv
  have e2 : arcLength 2 2 c = Real.arccos ((8 - c * c) / 8) :=
    w5cF1_arclength222_eq_acos (by linarith) hc4
  calc arcV 0 u v = Real.arccos (u ⬝ᵥ v / (‖u‖ * ‖v‖)) := e1
    _ ≤ Real.arccos ((8 - c * c) / 8) := Real.arccos_le_arccos hq2
    _ = arcLength 2 2 c := e2.symm

/-! ## Concrete systems: I / T rows (appendix.hl:878-938) -/

/-- HOL `scs_6I1` (appendix.hl:878). -/
noncomputable def scs6I1 : ScsV39 :=
  mkUnadornedV39 6 (dTame 6) (csAdj 6 2 (2 * h0)) (csAdj 6 (2 * h0) 6)

/-- HOL `scs_5I1` (appendix.hl:881). -/
noncomputable def scs5I1 : ScsV39 :=
  mkUnadornedV39 5 (dTame 5) (csAdj 5 2 (2 * h0)) (csAdj 5 (2 * h0) 6)

/-- HOL `scs_4I1` (appendix.hl:884). -/
noncomputable def scs4I1 : ScsV39 :=
  mkUnadornedV39 4 (dTame 4) (csAdj 4 2 (2 * h0)) (csAdj 4 (2 * h0) 6)

/-- HOL `scs_3I1` (appendix.hl:888). -/
noncomputable def scs3I1 : ScsV39 :=
  mkUnadornedV39 3 (dTame 3) (csAdj 3 2 (2 * h0)) (csAdj 3 (2 * h0) 6)

/-- HOL `scs_5I2` (appendix.hl:892). -/
noncomputable def scs5I2 : ScsV39 :=
  mkUnadornedV39 5 0.616 (csAdj 5 2 (Real.sqrt 8)) (csAdj 5 (2 * h0) 6)

/-- HOL `scs_4I2` (appendix.hl:896). -/
noncomputable def scs4I2 : ScsV39 :=
  mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 6)

/-- HOL `scs_5I3` (appendix.hl:900). -/
noncomputable def scs5I3 : ScsV39 :=
  mkUnadornedV39 5 0.616
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
      ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)

/-- HOL `scs_4I3` (appendix.hl:905). -/
noncomputable def scs4I3 : ScsV39 :=
  mkUnadornedV39 4 0.477
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4)
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_6T1` (appendix.hl:912). -/
noncomputable def scs6T1 : ScsV39 :=
  mkUnadornedV39 6 (dTame 6) (csAdj 6 2 cstab) (csAdj 6 2 6)

/-- HOL `scs_5T1` (appendix.hl:915). -/
noncomputable def scs5T1 : ScsV39 :=
  mkUnadornedV39 5 0.616 (csAdj 5 2 cstab) (csAdj 5 2 6)

/-- HOL `scs_4T1` (appendix.hl:918). -/
noncomputable def scs4T1 : ScsV39 :=
  mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 2 6)

/-- HOL `scs_4T2` (appendix.hl:922). -/
noncomputable def scs4T2 : ScsV39 :=
  mkUnadornedV39 4 0.467 (csAdj 4 2 3) (csAdj 4 (2 * h0) 3)

/-- HOL `scs_4T3` (appendix.hl:925). -/
noncomputable def scs4T3 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] 2 4)

/-- HOL `scs_4T4` (appendix.hl:930). -/
noncomputable def scs4T4 : ScsV39 :=
  mkUnadornedV39 4 0.477
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), Real.sqrt 8), ((1, 3), Real.sqrt 8)] 2 4)
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)

/-- HOL `scs_4T5` (appendix.hl:935). -/
noncomputable def scs4T5 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), cstab)] (2 * h0) 4)

/-! ## Concrete systems: 3T row and M rows (appendix.hl:940-1050) -/

/-- HOL `scs_3T1` (appendix.hl:940, `scs_3T1_PRELIM`). -/
noncomputable def scs3T1 : ScsV39 :=
  ScsV39.mk 3 0.11 (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)
    (fun _ _ => False) (fun _ => False) (fun _ => False) (fun _ => False)

/-- HOL `scs_3T1` equation (appendix.hl:948). -/
theorem scs_3T1 : scs3T1 = mkUnadornedV39 3 0.11
    (funlistV39 [((0, 1), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3) := rfl

/-- HOL `scs_3T2` (appendix.hl:958). -/
noncomputable def scs3T2 : ScsV39 :=
  mkUnadornedV39 3 0 (funlistV39 [] 2 3) (funlistV39 [] 2 3)

/-- HOL `scs_3T3` (appendix.hl:965). -/
noncomputable def scs3T3 : ScsV39 :=
  mkUnadornedV39 3 0.476 (funlistV39 [] (2 * h0) 3) (funlistV39 [] cstab 3)

/-- HOL `scs_3T4` (appendix.hl:971). -/
noncomputable def scs3T4 : ScsV39 :=
  mkUnadornedV39 3 0.2759 (funlistV39 [((0, 1), 2)] (2 * h0) 3)
    (funlistV39 [((0, 1), 2 * h0)] cstab 3)

/-- HOL `scs_3T5` (appendix.hl:977). -/
noncomputable def scs3T5 : ScsV39 :=
  mkUnadornedV39 3 0.103 (funlistV39 [((0, 1), 2 * h0)] 2 3)
    (funlistV39 [((0, 1), Real.sqrt 8)] (2 * h0) 3)

/-- HOL `scs_3T6'` (appendix.hl:983). -/
noncomputable def scs3T6' : ScsV39 :=
  mkUnadornedV39 3 0.4348
    (funlistV39 [((0, 1), Real.sqrt 8), ((1, 2), Real.sqrt 8)] 2 3)
    (funlistV39 [((0, 1), cstab), ((1, 2), cstab)] (2 * h0) 3)

/-- HOL `scs_3T7` (appendix.hl:989). -/
noncomputable def scs3T7 : ScsV39 :=
  mkUnadornedV39 3 0.2565
    (funlistV39 [((0, 1), cstab), ((0, 2), cstab), ((1, 2), 2)] 2 3)
    (funlistV39 [((0, 1), 3.62), ((0, 2), cstab), ((1, 2), 2)] 2 3)

/-- HOL `scs_6M1` (appendix.hl:994). -/
noncomputable def scs6M1 : ScsV39 :=
  mkUnadornedV39 6 (dTame 6) (csAdj 6 2 cstab) (csAdj 6 (2 * h0) 6)

/-- HOL `scs_5M1` (appendix.hl:997). -/
noncomputable def scs5M1 : ScsV39 :=
  mkUnadornedV39 5 0.616
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((0, 3), 2 * h0),
      ((1, 3), 2 * h0), ((1, 4), 2 * h0), ((2, 4), 2 * h0)] 2 5)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)

/-- HOL `scs_5M2` (appendix.hl:1002). -/
noncomputable def scs5M2 : ScsV39 :=
  mkUnadornedV39 5 0.616
    (funlistV39 [((0, 1), 2), ((0, 2), cstab), ((0, 3), cstab), ((1, 3), cstab),
      ((1, 4), cstab), ((2, 4), cstab)] 2 5)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((0, 3), 6), ((1, 3), 6),
      ((1, 4), 6), ((2, 4), 6)] (2 * h0) 5)

/-- HOL `scs_4M1` (appendix.hl:1007). -/
noncomputable def scs4M1 : ScsV39 :=
  mkUnadornedV39 4 0.3401
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M2` (appendix.hl:1012). -/
noncomputable def scs4M2 : ScsV39 :=
  mkUnadornedV39 4 0.3789
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), 2 * h0), ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M3'` (appendix.hl:1017). -/
noncomputable def scs4M3' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), Real.sqrt 8), ((0, 2), Real.sqrt 8),
      ((1, 3), Real.sqrt 8)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M4'` (appendix.hl:1022). -/
noncomputable def scs4M4' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M5'` (appendix.hl:1027). -/
noncomputable def scs4M5' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), 2 * h0),
      ((1, 3), 2 * h0)] 2 4)
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M6'` (appendix.hl:1032). -/
noncomputable def scs4M6' : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((0, 2), cstab), ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((0, 2), 6), ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M7` (appendix.hl:1037). -/
noncomputable def scs4M7 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((1, 2), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((1, 2), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_4M8` (appendix.hl:1042). -/
noncomputable def scs4M8 : ScsV39 :=
  mkUnadornedV39 4 0.513
    (funlistV39 [((0, 1), 2 * h0), ((2, 3), 2 * h0), ((0, 2), cstab),
      ((1, 3), cstab)] 2 4)
    (funlistV39 [((0, 1), cstab), ((2, 3), cstab), ((0, 2), 6), ((1, 3), 6),
      ((1, 3), 6)] (2 * h0) 4)

/-- HOL `scs_3M1` (appendix.hl:1047). -/
noncomputable def scs3M1 : ScsV39 :=
  mkUnadornedV39 3 0.103 (funlistV39 [((0, 1), 2 * h0)] 2 3)
    (funlistV39 [((0, 1), cstab)] (2 * h0) 3)

/-- HOL `pos_imp_scs_arrow_empty`. -/
theorem pos_imp_scs_arrow_empty_p22 (s : ScsV39)
    (h : ∀ vv, BBsV39 s vv → 0 ≤ taustarV39 s vv) :
    scsArrowV39 {s} ∅ := by
  refine ⟨fun x hx => absurd hx (by simp), ?_⟩
  refine Or.inl fun s' hs' => ?_
  rw [Set.mem_singleton_iff] at hs'
  subst hs'
  by_contra hne
  obtain ⟨vv, hvv⟩ := Set.nonempty_iff_ne_empty.mpr hne
  -- keep `BBindexV39 = BBindexMinV39` opaque: unfolding it to
  -- `encard-match = choice-projection` breaks dependent case analysis;
  -- projections instead of rcases so the contaminated equation is never cleared
  simp only [MMsV39, Set.mem_setOf_eq] at hvv
  have hp2 := hvv.1
  simp only [BBprime2V39, Set.mem_setOf_eq] at hp2
  have hbp := hp2.1
  simp only [BBprimeV39, Set.mem_setOf_eq] at hbp
  linarith [h vv hbp.1, hbp.2.2]


end Kepler.Text
