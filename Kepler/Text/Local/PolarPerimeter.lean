/-
Kepler/Text/Local/PolarPerimeter.lean — Direct S² polar-polygon proof of
`FAN_PERIMETER_LE_2PI` (Tier-1 Boundary Redesign B4a).

Replaces the 68-file / 12,013-LOC legacy polar-fan + NKEZBFC tower
(`LocalAuto7W12*`..`LocalAuto7W17`, `LocalFanStep*`, `LocalFanPerimeter*`)
with a self-contained ~800-LOC 3D spherical-geometry proof:

1. Pure S² polar-polygon theorem (`polar_polygon_perimeter_le_two_pi`):
   For a convex spherical `k`-gon `w 0, ..., w (k-1) ∈ S²` with unit inward
   edge normals `u i = (w i × w (i+1)) / ‖w i × w (i+1)‖` (`0 ≤ u i · w j`),
   no antipodal pairs, no vertex on another edge, and non-coplanar vertices:
   - Base `k = 3`: 3-line spherical triangle inequality via antipode `-w 2`.
   - Straight vertex (`u i = u (i+1)`): delete `w (i+1)` preserving perimeter,
     convexity, non-coplanarity, and edge-avoidance, then induct on `k`.
   - Strictly convex (`∀ i, u i ≠ u (i+1)`): triangulate the polar polygon
     `(u 0, u 1, ..., u (k-1))` from `u 0` into `k - 2` spherical triangles
     `(u 0, u j, u (j+1))`. Vector BAC-CAB gives exact angle additivity at
     `u 0` and each `u j` (`2 ≤ j ≤ k-2`), `dihV 0 (u i) (u (i-1)) (u (i+1)) = π - ℓ_i`,
     and `SOL_SOLID_TRIANGLE` (`sol ≥ 0`) gives each triangle's angle sum `≥ π`.
     Summing yields `2π - ∑ ℓ_i ≥ 0`.
2. `FAN_PERIMETER_LE_2PI`: bridges `ConvexLocalFan V E FF` via `CIZMRRH`
   (`Circular` / `Lunar` / `V.ncard ≤ 2` / coplanar `CircularStruct` /
   non-coplanar `Generic` → `polar_polygon_perimeter_le_two_pi`).

Zero `Hypermap` duality, zero `polarFan`, zero `NKEZBFC`, zero `sorry`.
-/
module

public import Kepler.Text.Local.PolarFan.CircularLunar

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Local

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical

/-! ## Section 1: 3D Vector Algebra (`dotV`, `crossV`, BAC-CAB, Lagrange) -/

noncomputable def dotV (a b : V3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

noncomputable def crossV (a b : V3) : V3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private theorem dotV_eq_dotProduct (a b : V3) : (a : Fin 3 → ℝ) ⬝ᵥ (b : Fin 3 → ℝ) = dotV a b := by
  simp only [dotProduct, Fin.sum_univ_three, dotV, Fin.isValue]

private theorem crossV_eq_crossProduct (a b : V3) :
    ((crossV a b : V3) : Fin 3 → ℝ) = crossProduct (a : Fin 3 → ℝ) (b : Fin 3 → ℝ) := by
  ext i; fin_cases i <;>
    simp [crossV, crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]

private theorem crossV_apply0 (a b : V3) : crossV a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
private theorem crossV_apply1 (a b : V3) : crossV a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
private theorem crossV_apply2 (a b : V3) : crossV a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private theorem dotV_comm (a b : V3) : dotV a b = dotV b a := by simp only [dotV]; ring
private theorem dotV_add_left (a b c : V3) : dotV (a + b) c = dotV a c + dotV b c := by
  simp only [dotV, PiLp.add_apply]; ring
private theorem dotV_add_right (a b c : V3) : dotV a (b + c) = dotV a b + dotV a c := by
  simp only [dotV, PiLp.add_apply]; ring
private theorem dotV_sub_left (a b c : V3) : dotV (a - b) c = dotV a c - dotV b c := by
  simp only [dotV, PiLp.sub_apply]; ring
private theorem dotV_sub_right (a b c : V3) : dotV a (b - c) = dotV a b - dotV a c := by
  simp only [dotV, PiLp.sub_apply]; ring
private theorem dotV_smul_left (t : ℝ) (a b : V3) : dotV (t • a) b = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]; ring
private theorem dotV_smul_right (a : V3) (t : ℝ) (b : V3) : dotV a (t • b) = t * dotV a b := by
  simp only [dotV, PiLp.smul_apply, smul_eq_mul]; ring
private theorem dotV_neg_left (a b : V3) : dotV (-a) b = -dotV a b := by
  simp only [dotV, PiLp.neg_apply]; ring
private theorem dotV_neg_right (a b : V3) : dotV a (-b) = -dotV a b := by
  simp only [dotV, PiLp.neg_apply]; ring
private theorem dotV_zero_left (a : V3) : dotV 0 a = 0 := by
  simp only [dotV, PiLp.zero_apply]; ring
private theorem dotV_zero_right (a : V3) : dotV a 0 = 0 := by
  simp only [dotV, PiLp.zero_apply]; ring

private theorem dotV_self_eq_norm_sq (a : V3) : dotV a a = ‖a‖ ^ 2 := by
  have h : ‖a‖ ^ 2 = ∑ i : Fin 3, (a i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; ext i; exact Real.norm_eq_abs _ ▸ sq_abs _
  rw [h, Fin.sum_univ_three, dotV]; ring

private theorem norm_eq_sqrt_dotV (a : V3) : ‖a‖ = Real.sqrt (dotV a a) := by
  rw [dotV_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg a)]

private theorem dotV_self_pos {a : V3} (ha : a ≠ 0) : 0 < dotV a a := by
  rw [dotV_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr ha) 2

private theorem norm_eq_one_iff_dotV (a : V3) : ‖a‖ = 1 ↔ dotV a a = 1 := by
  rw [dotV_self_eq_norm_sq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h; nlinarith [norm_nonneg a]

private theorem crossV_zero_left (a : V3) : crossV 0 a = 0 := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]

private theorem crossV_anticomm (a b : V3) : crossV a b = -crossV b a := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

private theorem crossV_smul_left (t : ℝ) (a b : V3) : crossV (t • a) b = t • crossV a b := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

private theorem crossV_smul_right (a : V3) (t : ℝ) (b : V3) : crossV a (t • b) = t • crossV a b := by
  ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

private theorem crossV_dot_self_left (a b : V3) : dotV (crossV a b) a = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

private theorem crossV_dot_self_right (a b : V3) : dotV (crossV a b) b = 0 := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

private theorem crossV_dot_cycle (a b c : V3) : dotV (crossV a b) c = dotV (crossV b c) a := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

private theorem crossV_dot_lagrange (a b c d : V3) :
    dotV (crossV a b) (crossV c d) = dotV a c * dotV b d - dotV a d * dotV b c := by
  simp only [dotV, crossV_apply0, crossV_apply1, crossV_apply2]; ring

private theorem crossV_crossV_left (a b c : V3) :
    crossV (crossV a b) c = dotV a c • b - dotV b c • a := by
  ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

private theorem crossV_crossV_shared (a b c : V3) :
    crossV (crossV a b) (crossV b c) = dotV (crossV a b) c • b := by
  ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

private theorem cramer_expand_3d (a b x : V3) :
    dotV (crossV a b) (crossV a b) • x =
      dotV (crossV a b) x • crossV a b +
      dotV (crossV x b) (crossV a b) • a +
      dotV (crossV a x) (crossV a b) • b := by
  ext i; fin_cases i <;> simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

private theorem parallel_of_perp_pair {a b x : V3} (hab : crossV a b ≠ 0)
    (ha : dotV x a = 0) (hb : dotV x b = 0) :
    x = (dotV (crossV a b) x / dotV (crossV a b) (crossV a b)) • crossV a b := by
  have hpos : 0 < dotV (crossV a b) (crossV a b) := dotV_self_pos hab
  have hc := cramer_expand_3d a b x
  have h1 : dotV (crossV x b) (crossV a b) = 0 := by
    rw [crossV_dot_lagrange, ha, hb]; ring
  have h2 : dotV (crossV a x) (crossV a b) = 0 := by
    rw [crossV_dot_lagrange, hb, ha]; ring
  rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hc
  have hinv := congrArg ((dotV (crossV a b) (crossV a b))⁻¹ • ·) hc
  simp only [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hinv
  exact hinv.trans (by rw [div_eq_inv_mul])

private theorem parallel_of_cross_eq_zero {a b : V3} (ha : a ≠ 0) (h0 : crossV a b = 0) :
    b = (dotV b a / dotV a a) • a := by
  have hcc := crossV_crossV_left a b a
  rw [h0, crossV_zero_left] at hcc
  have heq : dotV a a • b = dotV b a • a := sub_eq_zero.mp hcc.symm
  have hinv := congrArg ((dotV a a)⁻¹ • ·) heq
  simp only [smul_smul, inv_mul_cancel₀ (dotV_self_pos ha).ne', one_smul] at hinv
  exact hinv.trans (by rw [div_eq_inv_mul])

private theorem unit_eq_or_neg_of_smul {u v : V3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {t : ℝ} (h : u = t • v) : u = v ∨ u = -v := by
  have hnorm : |t| = 1 := by
    have h1 := congrArg (‖·‖) h
    rw [norm_smul, hu, hv, mul_one, Real.norm_eq_abs] at h1
    exact h1.symm
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with rfl | rfl
  · left; simpa using h
  · right; simpa using h

/-- 4-vector linear dependence in `ℝ³` (pure `ring`). -/
private theorem det4_id (x y z u : V3) :
    dotV (crossV x z) u • y - dotV (crossV y z) u • x - dotV (crossV x y) u • z =
      -(dotV (crossV x y) z • u) := by
  ext i
  fin_cases i <;>
    simp [dotV, crossV_apply0, crossV_apply1, crossV_apply2] <;> ring

/-- Planar linear relation in `u^⊥` for a unit vector `u`. -/
private theorem plane_comb_id {u x y z : V3} (hu : ‖u‖ = 1)
    (hx : dotV x u = 0) (hy : dotV y u = 0) (hz : dotV z u = 0) :
    dotV (crossV x z) u • y = dotV (crossV y z) u • x + dotV (crossV x y) u • z := by
  have hxy_par : crossV x y = dotV (crossV x y) u • u := by
    have h0 : crossV u (crossV x y) = 0 := by
      rw [crossV_anticomm u, crossV_crossV_left, hx, hy]; simp
    have h1 := parallel_of_cross_eq_zero (fun h => by simp [h] at hu) h0
    rwa [(norm_eq_one_iff_dotV u).mp hu, div_one] at h1
  have hdet0 : dotV (crossV x y) z = 0 := by
    rw [hxy_par, dotV_smul_left, dotV_comm u z, hz, mul_zero]
  have h4 := det4_id x y z u
  rw [hdet0, zero_smul, neg_zero] at h4
  have h5 : dotV (crossV x z) u • y - (dotV (crossV y z) u • x + dotV (crossV x y) u • z) = 0 := by
    rw [sub_add_eq_sub_sub]; exact h4
  exact sub_eq_zero.mp h5

/-! ## Section 2: Elementary `arcV` & `dihV` Identities on `S²` -/

private theorem arcV_zero_eq (a b : V3) :
    arcV 0 a b = Real.arccos (dotV a b / (‖a‖ * ‖b‖)) := by
  unfold arcV
  simp only [sub_zero, WithLp.ofLp_zero, dist_zero_right]
  rw [dotV_eq_dotProduct]

private theorem arcV_eq_arccos_dot {a b : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    arcV 0 a b = Real.arccos (dotV a b) := by
  rw [arcV_zero_eq, ha, hb, mul_one, div_one]

private theorem arcV_comm (a b : V3) : arcV 0 a b = arcV 0 b a := by
  rw [arcV_zero_eq, arcV_zero_eq, dotV_comm a b, mul_comm ‖a‖ ‖b‖]

private theorem arcV_self {a : V3} (ha : a ≠ 0) : arcV 0 a a = 0 := by
  rw [arcV_zero_eq, dotV_self_eq_norm_sq, sq,
    div_self (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr ha)), Real.arccos_one]

private theorem arcV_nonneg (a b : V3) : 0 ≤ arcV 0 a b := Real.arccos_nonneg _
private theorem arcV_le_pi (a b : V3) : arcV 0 a b ≤ Real.pi := Real.arccos_le_pi _

private theorem arcV_smul_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (a b : V3) :
    arcV 0 (c₁ • a) (c₂ • b) = arcV 0 a b := by
  rw [arcV_zero_eq, arcV_zero_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hc₁, abs_of_pos hc₂, dotV_smul_left, dotV_smul_right]
  congr 1
  have hc : c₁ * c₂ ≠ 0 := mul_ne_zero hc₁.ne' hc₂.ne'
  field_simp [hc]

private theorem arcV_neg_left (a b : V3) : arcV 0 (-a) b = Real.pi - arcV 0 a b := by
  rw [arcV_zero_eq, arcV_zero_eq, norm_neg, dotV_neg_left, neg_div, Real.arccos_neg]

private theorem arcV_neg_right (a b : V3) : arcV 0 a (-b) = Real.pi - arcV 0 a b := by
  rw [arcV_comm, arcV_neg_left, arcV_comm]

private theorem dotV_abs_le_one {a b : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    -1 ≤ dotV a b ∧ dotV a b ≤ 1 := by
  have h1 := crossV_dot_lagrange a b a b
  rw [dotV_comm b a, (norm_eq_one_iff_dotV a).mp ha, (norm_eq_one_iff_dotV b).mp hb] at h1
  have h2 : 0 ≤ dotV (crossV a b) (crossV a b) := by rw [dotV_self_eq_norm_sq]; positivity
  constructor <;> nlinarith

/-- Key identity: for a unit axis `u`, `dihV 0 u a b = arcV 0 (u × a) (u × b)`. -/
private theorem dihV_eq_arcV_crossV {u : V3} (hu : ‖u‖ = 1) (a b : V3) :
    dihV 0 u a b = arcV 0 (crossV u a) (crossV u b) := by
  have hu1 : dotV u u = 1 := (norm_eq_one_iff_dotV u).mp hu
  have hu1' : (u : Fin 3 → ℝ) ⬝ᵥ (u : Fin 3 → ℝ) = 1 := by rwa [dotV_eq_dotProduct]
  simp only [dihV, sub_zero, hu1', one_smul, dotV_eq_dotProduct]
  rw [arcV_zero_eq, arcV_zero_eq]
  have hd : dotV (a - dotV a u • u) (b - dotV b u • u) = dotV (crossV u a) (crossV u b) := by
    rw [crossV_dot_lagrange]
    simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right, hu1,
      dotV_comm u b]; ring
  have hna : ‖a - dotV a u • u‖ = ‖crossV u a‖ := by
    rw [norm_eq_sqrt_dotV, norm_eq_sqrt_dotV]; congr 1
    rw [crossV_dot_lagrange]
    simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right, hu1,
      dotV_comm u a]; ring
  have hnb : ‖b - dotV b u • u‖ = ‖crossV u b‖ := by
    rw [norm_eq_sqrt_dotV, norm_eq_sqrt_dotV]; congr 1
    rw [crossV_dot_lagrange]
    simp only [dotV_sub_left, dotV_sub_right, dotV_smul_left, dotV_smul_right, hu1,
      dotV_comm u b]; ring
  rw [hd, hna, hnb]

private theorem dihV_comm_last (u a b : V3) : dihV 0 u a b = dihV 0 u b a := by
  simp only [dihV]; exact arcV_comm _ _

/-- Spherical triangle inequality on `S²`: `arcV 0 a c ≤ arcV 0 a b + arcV 0 b c`
for unit vectors `a, b, c`. -/
private theorem arcV_triangle_le {a b c : V3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    arcV 0 a c ≤ arcV 0 a b + arcV 0 b c := by
  set α := arcV 0 a b
  set β := arcV 0 b c
  set γ := arcV 0 a c
  have hα0 : 0 ≤ α := arcV_nonneg a b
  have hαπ : α ≤ Real.pi := arcV_le_pi a b
  have hβ0 : 0 ≤ β := arcV_nonneg b c
  have hβπ : β ≤ Real.pi := arcV_le_pi b c
  have hγ0 : 0 ≤ γ := arcV_nonneg a c
  have hγπ : γ ≤ Real.pi := arcV_le_pi a c
  by_cases hsum : α + β ≤ Real.pi
  · have hab : dotV a b = Real.cos α := by
      rw [show α = Real.arccos (dotV a b) from arcV_eq_arccos_dot ha hb,
        Real.cos_arccos (dotV_abs_le_one ha hb).1 (dotV_abs_le_one ha hb).2]
    have hbc : dotV b c = Real.cos β := by
      rw [show β = Real.arccos (dotV b c) from arcV_eq_arccos_dot hb hc,
        Real.cos_arccos (dotV_abs_le_one hb hc).1 (dotV_abs_le_one hb hc).2]
    have hac : dotV a c = Real.cos γ := by
      rw [show γ = Real.arccos (dotV a c) from arcV_eq_arccos_dot ha hc,
        Real.cos_arccos (dotV_abs_le_one ha hc).1 (dotV_abs_le_one ha hc).2]
    have hsinα : Real.sin α = ‖crossV b a‖ := by
      have h1 : Real.sin α ^ 2 = dotV (crossV b a) (crossV b a) := by
        rw [Real.sin_sq, ← hab, crossV_dot_lagrange, (norm_eq_one_iff_dotV b).mp hb,
          (norm_eq_one_iff_dotV a).mp ha, dotV_comm b a]; ring
      rw [dotV_self_eq_norm_sq] at h1
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαπ, norm_nonneg (crossV b a)]
    have hsinβ : Real.sin β = ‖crossV b c‖ := by
      have h1 : Real.sin β ^ 2 = dotV (crossV b c) (crossV b c) := by
        rw [Real.sin_sq, ← hbc, crossV_dot_lagrange, (norm_eq_one_iff_dotV b).mp hb,
          (norm_eq_one_iff_dotV c).mp hc, dotV_comm c b]; ring
      rw [dotV_self_eq_norm_sq] at h1
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβπ, norm_nonneg (crossV b c)]
    have hdot_cross : dotV (crossV b a) (crossV b c) = dotV a c - dotV a b * dotV b c := by
      rw [crossV_dot_lagrange, (norm_eq_one_iff_dotV b).mp hb]; ring
    have hcs : -(‖crossV b a‖ * ‖crossV b c‖) ≤ dotV (crossV b a) (crossV b c) := by
      have hsq : 0 ≤ dotV (crossV (crossV b a) (crossV b c)) (crossV (crossV b a) (crossV b c)) := by
        rw [dotV_self_eq_norm_sq]; positivity
      rw [crossV_dot_lagrange, dotV_self_eq_norm_sq, dotV_self_eq_norm_sq,
        dotV_comm (crossV b c) (crossV b a)] at hsq
      by_contra hlt; push Not at hlt
      have h1 : dotV (crossV b a) (crossV b c) + ‖crossV b a‖ * ‖crossV b c‖ < 0 := by linarith
      have h2 : dotV (crossV b a) (crossV b c) - ‖crossV b a‖ * ‖crossV b c‖ < 0 := by
        nlinarith [norm_nonneg (crossV b a), norm_nonneg (crossV b c)]
      nlinarith [mul_pos_of_neg_of_neg h1 h2]
    have hcos_le : Real.cos (α + β) ≤ Real.cos γ := by
      rw [Real.cos_add, ← hab, ← hbc, ← hac, hsinα, hsinβ]; linarith
    have h1 := Real.arccos_le_arccos hcos_le
    rwa [Real.arccos_cos hγ0 hγπ, Real.arccos_cos (by linarith) hsum] at h1
  · linarith

/-- Base case `k = 3`: the perimeter of ANY spherical triangle on `S²` is `≤ 2π`. -/
private theorem arcV_triangle_perim_le_two_pi {a b c : V3}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    arcV 0 a b + arcV 0 b c + arcV 0 c a ≤ 2 * Real.pi := by
  have hneg : ‖-c‖ = 1 := by rw [norm_neg, hc]
  have htri := arcV_triangle_le ha hneg hb
  rw [arcV_neg_right a c, arcV_neg_left c b, arcV_comm a c, arcV_comm c b] at htri
  linarith

/-- Planar angle additivity: if `a, b, c` are nonzero vectors orthogonal to unit `u`
with `b = λ • a + μ • c` (`0 ≤ λ`, `0 ≤ μ`), then `arcV 0 a b + arcV 0 b c = arcV 0 a c`. -/
private theorem arcV_add_of_pos_comb {u a b c : V3} (hu : ‖u‖ = 1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hau : dotV a u = 0) (hcu : dotV c u = 0)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hb : b = lam • a + mu • c) :
    arcV 0 a b + arcV 0 b c = arcV 0 a c := by
  set a' := ‖a‖⁻¹ • a
  set b' := ‖b‖⁻¹ • b
  set c' := ‖c‖⁻¹ • c
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have ha'1 : ‖a'‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hna), inv_mul_cancel₀ hna.ne']
  have hb'1 : ‖b'‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnb), inv_mul_cancel₀ hnb.ne']
  have hc'1 : ‖c'‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnc), inv_mul_cancel₀ hnc.ne']
  rw [← arcV_smul_pos (inv_pos.mpr hna) (inv_pos.mpr hnb) a b,
      ← arcV_smul_pos (inv_pos.mpr hnb) (inv_pos.mpr hnc) b c,
      ← arcV_smul_pos (inv_pos.mpr hna) (inv_pos.mpr hnc) a c]
  set l' := lam * ‖a‖ / ‖b‖
  set m' := mu * ‖c‖ / ‖b‖
  have hl' : 0 ≤ l' := by positivity
  have hm' : 0 ≤ m' := by positivity
  have hb'eq : b' = l' • a' + m' • c' := by
    simp only [a', b', c', l', m', hb, smul_add, smul_smul]
    congr 1
    · congr 1; field_simp [hna.ne', hnb.ne']
    · congr 1; field_simp [hnc.ne', hnb.ne']
  set e2 := crossV u a'
  have hau' : dotV a' u = 0 := by simp [a', dotV_smul_left, hau]
  have hcu' : dotV c' u = 0 := by simp [c', dotV_smul_left, hcu]
  have hu1 : dotV u u = 1 := (norm_eq_one_iff_dotV u).mp hu
  have ha'dot : dotV a' a' = 1 := (norm_eq_one_iff_dotV a').mp ha'1
  have hb'dot : dotV b' b' = 1 := (norm_eq_one_iff_dotV b').mp hb'1
  have hc'dot : dotV c' c' = 1 := (norm_eq_one_iff_dotV c').mp hc'1
  have ha'e2 : dotV a' e2 = 0 := by rw [dotV_comm, crossV_dot_self_right]
  set sgn : ℝ := if 0 ≤ dotV c' e2 then 1 else -1
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  set f2 := sgn • e2
  have hf2c : 0 ≤ dotV c' f2 := by
    dsimp [f2, sgn]; split_ifs with h
    · simpa [dotV_smul_right] using h
    · rw [dotV_smul_right]; linarith
  -- Orthonormal identity in u^⊥: (c' · a')^2 + (c' · e2)^2 = 1
  have hc'sq : dotV c' a' ^ 2 + dotV c' f2 ^ 2 = 1 := by
    have he2_sq : dotV c' e2 ^ 2 + dotV c' a' ^ 2 = 1 := by
      -- Since c' × a' is parallel to u (as c', a' ⊥ u), ‖c' × a'‖² = (c' × a' · u)² = (c' · (u × a'))² = (c' · e2)²!
      have hpar : crossV c' a' = dotV (crossV c' a') u • u := by
        have h0 : crossV u (crossV c' a') = 0 := by
          rw [crossV_anticomm u, crossV_crossV_left, hcu', hau']; simp
        have h1 := parallel_of_cross_eq_zero (fun h => by simp [h] at hu) h0
        rwa [hu1, div_one] at h1
      have hca_sq : dotV (crossV c' a') (crossV c' a') = dotV c' e2 ^ 2 := by
        conv_lhs => rw [hpar]
        rw [dotV_smul_left, dotV_smul_right, hu1, mul_one, ← sq]
        have heq : dotV (crossV c' a') u = -dotV c' e2 := by
          rw [crossV_dot_cycle, dotV_comm (crossV a' u), crossV_anticomm a' u, dotV_neg_right]
        rw [heq, neg_sq]
      rw [crossV_dot_lagrange, hc'dot, ha'dot, dotV_comm a' c'] at hca_sq
      linarith
    have hf2e : dotV c' f2 ^ 2 = dotV c' e2 ^ 2 := by
      rw [dotV_smul_right, mul_pow, hsgn2, one_mul]
    linarith
  set θ := arcV 0 a' c'
  set φ := arcV 0 a' b'
  have hθ0 : 0 ≤ θ := arcV_nonneg a' c'
  have hθπ : θ ≤ Real.pi := arcV_le_pi a' c'
  have hφ0 : 0 ≤ φ := arcV_nonneg a' b'
  have hφπ : φ ≤ Real.pi := arcV_le_pi a' b'
  have hcosθ : Real.cos θ = dotV a' c' := by
    rw [show θ = Real.arccos (dotV a' c') from arcV_eq_arccos_dot ha'1 hc'1,
      Real.cos_arccos (dotV_abs_le_one ha'1 hc'1).1 (dotV_abs_le_one ha'1 hc'1).2]
  have hsinθ : Real.sin θ = dotV c' f2 := by
    have hsq : Real.sin θ ^ 2 = dotV c' f2 ^ 2 := by
      rw [Real.sin_sq, hcosθ, dotV_comm a' c']; linarith
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ]
  have hcosφ : Real.cos φ = dotV a' b' := by
    rw [show φ = Real.arccos (dotV a' b') from arcV_eq_arccos_dot ha'1 hb'1,
      Real.cos_arccos (dotV_abs_le_one ha'1 hb'1).1 (dotV_abs_le_one ha'1 hb'1).2]
  have hba' : dotV a' b' = l' + m' * Real.cos θ := by
    rw [hb'eq, dotV_add_right, dotV_smul_right a' l' a', dotV_smul_right a' m' c', ha'dot, hcosθ]; ring
  have hbf2 : dotV b' f2 = m' * Real.sin θ := by
    rw [hb'eq, dotV_add_left, dotV_smul_left l' a' f2, dotV_smul_left m' c' f2,
      show dotV a' f2 = 0 from by dsimp [f2]; rw [dotV_smul_right, ha'e2, mul_zero], hsinθ]; ring
  have hbf2_nn : 0 ≤ dotV b' f2 := by rw [hbf2]; exact mul_nonneg hm' (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ)
  have hnorm_b' : dotV a' b' ^ 2 + dotV b' f2 ^ 2 = 1 := by
    have h2 : dotV b' b' = l' ^ 2 + 2 * l' * m' * Real.cos θ + m' ^ 2 := by
      rw [hb'eq, dotV_add_left, dotV_add_right, dotV_add_right,
        dotV_smul_left l' a', dotV_smul_left l' a', dotV_smul_left m' c', dotV_smul_left m' c',
        dotV_smul_right a' l' a', dotV_smul_right a' m' c',
        dotV_smul_right c' l' a', dotV_smul_right c' m' c',
        ha'dot, hc'dot, dotV_comm c' a', hcosθ]; ring
    rw [hba', hbf2]; nlinarith [Real.sin_sq_add_cos_sq θ]
  have hsinφ : Real.sin φ = dotV b' f2 := by
    have hsq : Real.sin φ ^ 2 = dotV b' f2 ^ 2 := by rw [Real.sin_sq, hcosφ]; linarith
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφπ]
  have hsin_sub : Real.sin (θ - φ) = l' * Real.sin θ := by
    rw [Real.sin_sub, hcosφ, hsinφ, hba', hbf2]; ring
  have hcos_sub : Real.cos (θ - φ) = dotV b' c' := by
    rw [Real.cos_sub, hcosφ, hsinφ, hba', hbf2, hb'eq, dotV_add_left,
      dotV_smul_left l' a' c', dotV_smul_left m' c' c', hc'dot, ← hcosθ]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hφ_le_θ : φ ≤ θ := by
    by_contra hgt; push Not at hgt
    have hlt : φ - θ < Real.pi := by
      by_contra hge; push Not at hge
      have hθ0' : θ = 0 := by linarith
      have hφπ' : φ = Real.pi := by linarith
      have h1 : dotV a' b' = -1 := by rw [← hcosφ, hφπ', Real.cos_pi]
      have h2 : Real.cos θ = 1 := by rw [hθ0', Real.cos_zero]
      nlinarith [hba', h1, h2, hl', hm']
    have hsn : 0 < Real.sin (φ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
    have hsn' : Real.sin (θ - φ) = -Real.sin (φ - θ) := by
      rw [show θ - φ = -(φ - θ) from by ring, Real.sin_neg]
    have hnn : 0 ≤ l' * Real.sin θ := mul_nonneg hl' (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ)
    linarith
  have hbc_arc : arcV 0 b' c' = θ - φ := by
    rw [arcV_eq_arccos_dot hb'1 hc'1, ← hcos_sub, Real.arccos_cos (by linarith) (by linarith)]
  change φ + arcV 0 b' c' = θ
  rw [hbc_arc]; ring

/-- Spherical triangle angle-sum inequality: for any non-coplanar `a, b, c`
(`dotV (crossV a b) c ≠ 0`), `π ≤ dihV 0 a b c + dihV 0 b c a + dihV 0 c a b`. -/
private theorem dihV_triangle_sum_ge_pi {a b c : V3} (hdet : dotV (crossV a b) c ≠ 0) :
    Real.pi ≤ dihV 0 a b c + dihV 0 b c a + dihV 0 c a b := by
  have hncop : ¬ Coplanar ({(0 : V3), a, b, c} : Set V3) := by
    intro hcop
    apply hdet
    have h := (CROSS_DOT_COPLANAR (x := a) (y := b) (z := c)).mpr hcop
    rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]
    exact h
  have htri := SOL_SOLID_TRIANGLE (v0 := (0 : V3)) (v1 := a) (v2 := b) (v3 := c)
    (a := dihV 0 a b c) (b := dihV 0 b c a) (c := dihV 0 c a b) hncop rfl rfl rfl
  have hsol : 0 ≤ sol (0 : V3) (convexHull ℝ ({(0 : V3), a, b, c} : Set V3)) := by
    by_cases hex : ∃ r : ℝ, 0 < r ∧
        MeasurableSet (convexHull ℝ ({(0 : V3), a, b, c} : Set V3) ∩ Metric.ball 0 r) ∧
        radialNorm r 0 (convexHull ℝ ({(0 : V3), a, b, c} : Set V3) ∩ Metric.ball 0 r)
    · rw [sol, dif_pos hex]
      have hr : 0 < Classical.choose hex := (Classical.choose_spec hex).1
      exact div_nonneg (mul_nonneg zero_le_three MeasureTheory.measureReal_nonneg) (pow_pos hr 3).le
    · rw [sol, dif_neg hex]
  linarith

/-! ## Section 3: Pure S² Convex Spherical Polygon Perimeter Theorem -/

noncomputable def edgeNormal (w : ℕ → V3) (i : ℕ) : V3 :=
  ‖crossV (w i) (w (i + 1))‖⁻¹ • crossV (w i) (w (i + 1))

private theorem edgeNormal_norm {w : ℕ → V3} {i : ℕ} (h : crossV (w i) (w (i + 1)) ≠ 0) :
    ‖edgeNormal w i‖ = 1 := by
  have hp : 0 < ‖crossV (w i) (w (i + 1))‖ := norm_pos_iff.mpr h
  rw [edgeNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private theorem crossV_eq_smul_edgeNormal {w : ℕ → V3} {i : ℕ}
    (h : crossV (w i) (w (i + 1)) ≠ 0) :
    crossV (w i) (w (i + 1)) = ‖crossV (w i) (w (i + 1))‖ • edgeNormal w i := by
  have hp : ‖crossV (w i) (w (i + 1))‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [edgeNormal, smul_smul, mul_inv_cancel₀ hp, one_smul]

private theorem periodic_mod {α : Type*} {k : ℕ} (f : ℕ → α) (hper : ∀ i, f (i + k) = f i)
    (x : ℕ) : f (x % k) = f x := by
  have hmul : ∀ q r, f (r + k * q) = f r := by
    intro q r; induction q with
    | zero => simp
    | succ q ih => rw [show r + k * (q + 1) = (r + k * q) + k from by ring, hper, ih]
  conv_rhs => rw [← Nat.mod_add_div x k]
  exact (hmul (x / k) (x % k)).symm

private theorem sum_range_shift {k : ℕ} (hk : 0 < k) (f : ℕ → ℝ)
    (hper : ∀ i, f (i + k) = f i) (m : ℕ) :
    ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f i := by
  have h1 : ∑ i ∈ Finset.range k, f (i + m) = ∑ i ∈ Finset.range k, f ((i + m % k) % k) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← periodic_mod f hper (i + m), Nat.add_mod i m k, ← Nat.mod_mod m k,
      ← Nat.add_mod i (m % k) k, Nat.mod_mod]
  rw [h1]
  set r := m % k
  have hr : r < k := Nat.mod_lt m hk
  refine Finset.sum_nbij' (fun i => (i + r) % k) (fun j => (j + k - r) % k)
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hk))
    (fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ hk)) ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    by_cases hlt : i + r < k
    · rw [Nat.mod_eq_of_lt hlt, show i + r + k - r = i + k from by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hik]
    · have hsub : (i + r) % k = i + r - k := by
        conv_lhs => rw [show i + r = (i + r - k) + k from by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show i + r - k + k - r = i from by omega, Nat.mod_eq_of_lt hik]
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    by_cases hlt : j < r
    · rw [Nat.mod_eq_of_lt (by omega : j + k - r < k),
        show j + k - r + r = j + k from by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjk]
    · have hsub : (j + k - r) % k = j - r := by
        conv_lhs => rw [show j + k - r = (j - r) + k from by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hsub, show j - r + r = j from by omega, Nat.mod_eq_of_lt hjk]

private theorem mod_add_ne_self {k i c : ℕ} (hc0 : 0 < c) (hck : c < k) :
    i % k ≠ (i + c) % k := by
  have hk0 : 0 < k := by omega
  have h1 := Nat.mod_lt i hk0
  have h2 := Nat.add_mod i c k
  rw [Nat.mod_eq_of_lt hck] at h2
  by_cases hlt : i % k + c < k
  · rw [Nat.mod_eq_of_lt hlt] at h2; omega
  · have hsub : (i % k + c) % k = i % k + c - k := by
      conv_lhs => rw [show i % k + c = (i % k + c - k) + k from by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at h2; omega

private theorem mod_add_cancel_right {k a b r : ℕ} (hk0 : 0 < k)
    (h : (a + r) % k = (b + r) % k) : a % k = b % k := by
  have ha := Nat.mod_lt a hk0
  have hb := Nat.mod_lt b hk0
  have hr := Nat.mod_lt r hk0
  have h1 := Nat.add_mod a r k
  have h2 := Nat.add_mod b r k
  rw [h1, h2] at h
  have hsplit : ∀ x y : ℕ, x < k → y < k → (x + y) % k = if x + y < k then x + y else x + y - k := by
    intro x y hx hy
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · conv_lhs => rw [show x + y = (x + y - k) + k from by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsplit (a % k) (r % k) ha hr, hsplit (b % k) (r % k) hb hr] at h
  split_ifs at h <;> omega

/-- Strict-convexity fan triangulation from `u 0`:
when `k ≥ 4` and no two consecutive edge normals coincide, `∑ arcV 0 (w i) (w (i+1)) ≤ 2π`. -/
private theorem polar_perim_strict_convex {k : ℕ} (hk4 : 4 ≤ k) (w : ℕ → V3)
    (hper : ∀ i, w (i + k) = w i)
    (hunit : ∀ i, ‖w i‖ = 1)
    (hcross : ∀ i, crossV (w i) (w (i + 1)) ≠ 0)
    (hconv : ∀ i j, 0 ≤ dotV (edgeNormal w i) (w j))
    (hnoedge : ∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k →
      ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w j = α • w i + β • w (i + 1))
    (hncop : ∃ a b, 0 < dotV (edgeNormal w a) (w b))
    (hnostr : ∀ i, edgeNormal w i ≠ edgeNormal w (i + 1)) :
    ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) ≤ 2 * Real.pi := by
  have hk0 : 0 < k := by omega
  set u := edgeNormal w
  have hu_norm : ∀ i, ‖u i‖ = 1 := fun i => edgeNormal_norm (hcross i)
  have hu_ne0 : ∀ i, u i ≠ 0 := fun i h0 => by have := hu_norm i; simp [h0] at this
  have hw_ne0 : ∀ i, w i ≠ 0 := fun i h0 => by have := hunit i; simp [h0] at this
  have hu_per : ∀ i, u (i + k) = u i := fun i => by
    simp only [u, edgeNormal, hper, show i + k + 1 = (i + 1) + k from by omega]
  have hu_perp_l : ∀ i, dotV (u i) (w i) = 0 := fun i => by
    simp only [u, edgeNormal, dotV_smul_left, crossV_dot_self_left, mul_zero]
  have hu_perp_r : ∀ i, dotV (u i) (w (i + 1)) = 0 := fun i => by
    simp only [u, edgeNormal, dotV_smul_left, crossV_dot_self_right, mul_zero]
  -- Step 1: Every edge normal has some vertex strictly on its positive side; no u_r = -u_s.
  have hex_pos : ∀ i, ∃ b, 0 < dotV (u i) (w b) := by
    intro i; by_contra hall; push Not at hall
    have hzero : ∀ b, dotV (u i) (w b) = 0 := fun b => le_antisymm (hall b) (hconv i b)
    obtain ⟨a, b, hab⟩ := hncop
    have hpar := parallel_of_perp_pair (hcross a) (hzero a) (hzero (a + 1))
    rw [crossV_eq_smul_edgeNormal (hcross a), smul_smul] at hpar
    rcases unit_eq_or_neg_of_smul (hu_norm i) (hu_norm a) hpar with heq | hneg
    · have : dotV (u a) (w b) = 0 := by rw [← heq]; exact hzero b
      linarith
    · have := hzero b; rw [hneg, dotV_neg_left] at this; linarith
  have hu_ne_neg : ∀ r s, u r ≠ -u s := by
    intro r s h; obtain ⟨b, hb⟩ := hex_pos s
    have h1 := hconv r b; rw [h, dotV_neg_left] at h1; linarith
  -- Step 2: Strict positivity u_i · w_j > 0 whenever j ∉ {i, i+1} (mod k).
  have hstrict : ∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k → 0 < dotV (u i) (w j) := by
    intro i j hji hji1
    rcases (hconv i j).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      set ip := i + k - 1
      have hip1 : w (ip + 1) = w i := by rw [show ip + 1 = i + k from by omega, hper]
      have hu_ip_ne : u ip ≠ u i := by
        have := hnostr ip; rwa [show ip + 1 = i + k from by omega, hu_per] at this
      have h_ip_w0 : dotV (u ip) (w i) = 0 := by rw [← hip1]; exact hu_perp_r ip
      have h_ip_w1 : 0 < dotV (u ip) (w (i + 1)) := by
        rcases (hconv ip (i + 1)).lt_or_eq with h | h0
        · exact h
        · exfalso
          have hpar := parallel_of_perp_pair (hcross i) h_ip_w0 h0.symm
          rw [crossV_eq_smul_edgeNormal (hcross i), smul_smul] at hpar
          rcases unit_eq_or_neg_of_smul (hu_norm ip) (hu_norm i) hpar with h' | h'
          · exact hu_ip_ne h'
          · exact hu_ne_neg ip i h'
      have h_in_w0 : 0 < dotV (u (i + 1)) (w i) := by
        rcases (hconv (i + 1) i).lt_or_eq with h | h0
        · exact h
        · exfalso
          have hpar := parallel_of_perp_pair (hcross i) h0.symm (hu_perp_l (i + 1))
          rw [crossV_eq_smul_edgeNormal (hcross i), smul_smul] at hpar
          rcases unit_eq_or_neg_of_smul (hu_norm (i + 1)) (hu_norm i) hpar with h' | h'
          · exact hnostr i h'.symm
          · exact hu_ne_neg (i + 1) i h'
      have hc0 : dotV (crossV (w i) (w (i + 1))) (w j) = 0 := by
        rw [crossV_eq_smul_edgeNormal (hcross i), dotV_smul_left, ← heq, mul_zero]
      have hcr := cramer_expand_3d (w i) (w (i + 1)) (w j)
      rw [hc0, zero_smul, zero_add] at hcr
      set D := dotV (crossV (w i) (w (i + 1))) (crossV (w i) (w (i + 1)))
      have hD : 0 < D := dotV_self_pos (hcross i)
      set α := dotV (crossV (w j) (w (i + 1))) (crossV (w i) (w (i + 1))) / D
      set β := dotV (crossV (w i) (w j)) (crossV (w i) (w (i + 1))) / D
      have hwj_eq : w j = α • w i + β • w (i + 1) := by
        have hinv := congrArg (D⁻¹ • ·) hcr
        simp only [smul_smul, smul_add, inv_mul_cancel₀ hD.ne', one_smul] at hinv
        simpa only [α, β, div_eq_inv_mul] using hinv
      have hβ : 0 ≤ β := by
        have h1 := hconv ip j
        rw [hwj_eq, dotV_add_right, dotV_smul_right, dotV_smul_right, h_ip_w0, mul_zero, zero_add] at h1
        exact nonneg_of_mul_nonneg_left h1 h_ip_w1
      have hα : 0 ≤ α := by
        have h1 := hconv (i + 1) j
        rw [hwj_eq, dotV_add_right, dotV_smul_right, dotV_smul_right, hu_perp_l (i + 1), mul_zero, add_zero] at h1
        exact nonneg_of_mul_nonneg_left h1 h_in_w0
      exact hnoedge i j hji hji1 ⟨α, β, hα, hβ, hwj_eq⟩
  -- Step 3: Consecutive polar cross product: u_i × u_{i+1} = c_{i+1} • w_{i+1} with c_{i+1} > 0
  have hcross_consec : ∀ i, ∃ c : ℝ, 0 < c ∧ crossV (u i) (u (i + 1)) = c • w (i + 1) := by
    intro i
    set s1 := ‖crossV (w i) (w (i + 1))‖
    set s2 := ‖crossV (w (i + 1)) (w (i + 2))‖
    have hs1 : 0 < s1 := norm_pos_iff.mpr (hcross i)
    have hs2 : 0 < s2 := norm_pos_iff.mpr (hcross (i + 1))
    have hdot_pos : 0 < dotV (u i) (w (i + 2)) :=
      hstrict i (i + 2) (mod_add_ne_self (by omega) (by omega))
        (by rw [show i + 2 = (i + 1) + 1 from by omega]; exact mod_add_ne_self (by omega) (by omega))
    refine ⟨dotV (u i) (w (i + 2)) / s2, div_pos hdot_pos hs2, ?_⟩
    have h1 : crossV (u i) (u (i + 1)) =
        (s1⁻¹ * s2⁻¹) • crossV (crossV (w i) (w (i + 1))) (crossV (w (i + 1)) (w (i + 2))) := by
      simp only [u, edgeNormal, crossV_smul_left, crossV_smul_right, smul_smul, s1, s2]
      rw [mul_comm]
    rw [h1, crossV_crossV_shared, smul_smul, crossV_eq_smul_edgeNormal (hcross i), dotV_smul_left]
    congr 1; change s1⁻¹ * s2⁻¹ * (s1 * dotV (u i) (w (i + 2))) = dotV (u i) (w (i + 2)) / s2
    field_simp [hs1.ne', hs2.ne']
  -- Step 4: Polar interior angle identity
  have hpolar_ang : ∀ i, dihV 0 (u i) (u (i + k - 1)) (u (i + 1)) =
      Real.pi - arcV 0 (w i) (w (i + 1)) := by
    intro i
    rw [dihV_eq_arcV_crossV (hu_norm i)]
    obtain ⟨c1, hc1, hcr1⟩ := hcross_consec (i + k - 1)
    rw [show i + k - 1 + 1 = i + k from by omega, hu_per, hper] at hcr1
    obtain ⟨c2, hc2, hcr2⟩ := hcross_consec i
    rw [crossV_anticomm (u i), hcr1, ← smul_neg, hcr2, arcV_smul_pos hc1 hc2, arcV_neg_left]
  -- Helper: u 0 × u j ≠ 0 for 1 ≤ j ≤ k - 1
  have hr_ne : ∀ j, 1 ≤ j → j ≤ k - 1 → crossV (u 0) (u j) ≠ 0 := by
    intro j hj1 hjk h0
    have h1 := parallel_of_cross_eq_zero (hu_ne0 0) h0
    rcases unit_eq_or_neg_of_smul (hu_norm j) (hu_norm 0) h1 with heq | hneg
    · by_cases hj1' : j = 1
      · subst hj1'; exact hnostr 0 heq.symm
      · have hpos := hstrict 0 j
          (by rw [Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt (by omega : j < k)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : j < k)]; omega)
        have hzero := hu_perp_l j; rw [heq] at hzero; linarith
    · exact hu_ne_neg j 0 hneg
  -- Step 5: BAC-CAB angle additivity at u j for 2 ≤ j ≤ k - 2
  have hadd_uj : ∀ j, 2 ≤ j → j ≤ k - 2 →
      dihV 0 (u j) (u (j - 1)) (u 0) + dihV 0 (u j) (u 0) (u (j + 1)) =
      Real.pi - arcV 0 (w j) (w (j + 1)) := by
    intro j hj2 hjk
    have hprev : u (j - 1) = u (j + k - 1) := by
      rw [show j + k - 1 = (j - 1) + k from by omega, hu_per]
    rw [← hpolar_ang j, ← hprev, dihV_eq_arcV_crossV (hu_norm j),
      dihV_eq_arcV_crossV (hu_norm j), dihV_eq_arcV_crossV (hu_norm j)]
    obtain ⟨c1, hc1, hcr1⟩ := hcross_consec (j - 1)
    rw [show j - 1 + 1 = j from by omega] at hcr1
    obtain ⟨c2, hc2, hcr2⟩ := hcross_consec j
    have hcr1' : crossV (u j) (u (j - 1)) = c1 • (-w j) := by
      rw [crossV_anticomm, hcr1, smul_neg]
    set sj := ‖crossV (w j) (w (j + 1))‖
    have hsj : 0 < sj := norm_pos_iff.mpr (hcross j)
    have hbc : crossV (u j) (u 0) =
        (dotV (u 0) (w (j + 1)) / (sj * c1)) • crossV (u j) (u (j - 1)) +
        (dotV (u 0) (w j) / (sj * c2)) • crossV (u j) (u (j + 1)) := by
      rw [hcr1', hcr2, smul_smul, smul_smul]
      have hraw : crossV (u j) (u 0) = sj⁻¹ • (dotV (u 0) (w j) • w (j + 1) - dotV (u 0) (w (j + 1)) • w j) := by
        change crossV (sj⁻¹ • crossV (w j) (w (j + 1))) (u 0) = _
        rw [crossV_smul_left, crossV_crossV_left, dotV_comm (w j) (u 0), dotV_comm (w (j + 1)) (u 0)]
      rw [hraw, smul_sub, smul_smul, smul_smul, smul_neg]
      have h1 : dotV (u 0) (w (j + 1)) / (sj * c1) * c1 = sj⁻¹ * dotV (u 0) (w (j + 1)) := by
        field_simp [hsj.ne', hc1.ne']
      have h2 : dotV (u 0) (w j) / (sj * c2) * c2 = sj⁻¹ * dotV (u 0) (w j) := by
        field_simp [hsj.ne', hc2.ne']
      rw [h1, h2]; abel
    have ha0 : crossV (u j) (u (j - 1)) ≠ 0 := by
      rw [hcr1']; exact smul_ne_zero hc1.ne' (neg_ne_zero.mpr (hw_ne0 j))
    have hc0 : crossV (u j) (u (j + 1)) ≠ 0 := by
      rw [hcr2]; exact smul_ne_zero hc2.ne' (hw_ne0 (j + 1))
    have hb0 : crossV (u j) (u 0) ≠ 0 := by
      rw [crossV_anticomm]; exact neg_ne_zero.mpr (hr_ne j (by omega) (by omega))
    exact arcV_add_of_pos_comb (hu_norm j) ha0 hb0 hc0
      (crossV_dot_self_left (u j) (u (j - 1))) (crossV_dot_self_left (u j) (u (j + 1)))
      (div_nonneg (hconv 0 (j + 1)) (mul_pos hsj hc1).le)
      (div_nonneg (hconv 0 j) (mul_pos hsj hc2).le) hbc
  -- Step 6: Angle additivity at u 0
  have hadd_u0 : ∀ m, 1 ≤ m → m ≤ k - 1 →
      ∑ j ∈ Finset.Ico 1 m, dihV 0 (u 0) (u j) (u (j + 1)) = dihV 0 (u 0) (u 1) (u m) := by
    intro m hm1 hmk
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        simp only [Finset.Ico_self, Finset.sum_empty]
        rw [dihV_eq_arcV_crossV (hu_norm 0), arcV_self (hr_ne 1 (by omega) (by omega))]
      · have hm1' : 1 ≤ m := by omega
        rw [Finset.sum_Ico_succ_top hm1', ih hm1' (by omega)]
        rw [dihV_eq_arcV_crossV (hu_norm 0), dihV_eq_arcV_crossV (hu_norm 0),
          dihV_eq_arcV_crossV (hu_norm 0)]
        by_cases hm1eq : m = 1
        · subst hm1eq; rw [arcV_self (hr_ne 1 (by omega) (by omega)), zero_add]
        · set r1 := crossV (u 0) (u 1)
          set rm := crossV (u 0) (u m)
          set rm1 := crossV (u 0) (u (m + 1))
          have hdet_r : ∀ a b, dotV (crossV (crossV (u 0) (u a)) (crossV (u 0) (u b))) (u 0) =
              dotV (crossV (u a) (u b)) (u 0) := by
            intro a b
            have hu1' : dotV (u 0) (u 0) = 1 := (norm_eq_one_iff_dotV (u 0)).mp (hu_norm 0)
            rw [crossV_crossV_left, dotV_comm (u 0) (crossV (u 0) (u b)), crossV_dot_self_left,
              zero_smul, zero_sub, dotV_neg_left, dotV_smul_left, hu1', mul_one,
              dotV_comm (u a), crossV_dot_cycle, crossV_anticomm (u b) (u a), dotV_neg_left, neg_neg]
          have h_r1_pos : ∀ j, 2 ≤ j → j ≤ k - 1 → 0 < dotV (crossV r1 (crossV (u 0) (u j))) (u 0) := by
            intro j hj2 hjk'
            rw [hdet_r]
            obtain ⟨c1, hc1, hcr1⟩ := hcross_consec 0
            rw [crossV_dot_cycle, crossV_dot_cycle, hcr1, dotV_smul_left, dotV_comm (w 1)]
            refine mul_pos hc1 (hstrict j 1 ?_ ?_)
            · rw [Nat.mod_eq_of_lt (by omega : j < k), Nat.mod_eq_of_lt (by omega : 1 < k)]; omega
            · by_cases hjk1 : j + 1 < k
              · rw [Nat.mod_eq_of_lt hjk1, Nat.mod_eq_of_lt (by omega : 1 < k)]; omega
              · rw [show j + 1 = k from by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 1 < k)]; omega
          have h_rm_rm1_pos : 0 < dotV (crossV rm rm1) (u 0) := by
            rw [hdet_r]
            obtain ⟨cm, hcm, hcrm⟩ := hcross_consec m
            rw [hcrm, dotV_smul_left, dotV_comm (w (m + 1))]
            exact mul_pos hcm (hstrict 0 (m + 1)
              (by rw [Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt (by omega : m + 1 < k)]; omega)
              (by rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : m + 1 < k)]; omega))
          have hd13 : 0 < dotV (crossV r1 rm1) (u 0) := h_r1_pos (m + 1) (by omega) hmk
          have hd12 : 0 < dotV (crossV r1 rm) (u 0) := h_r1_pos m (by omega) (by omega)
          have hcomb := plane_comb_id (hu_norm 0) (crossV_dot_self_left (u 0) (u 1))
            (crossV_dot_self_left (u 0) (u m)) (crossV_dot_self_left (u 0) (u (m + 1)))
          have hrm_eq : rm = (dotV (crossV rm rm1) (u 0) / dotV (crossV r1 rm1) (u 0)) • r1 +
              (dotV (crossV r1 rm) (u 0) / dotV (crossV r1 rm1) (u 0)) • rm1 := by
            change dotV (crossV r1 rm1) (u 0) • rm = dotV (crossV rm rm1) (u 0) • r1 + dotV (crossV r1 rm) (u 0) • rm1 at hcomb
            have hinv := congrArg ((dotV (crossV r1 rm1) (u 0))⁻¹ • ·) hcomb
            simp only [smul_smul, smul_add, inv_mul_cancel₀ hd13.ne', one_smul] at hinv
            simpa only [div_eq_inv_mul] using hinv
          exact arcV_add_of_pos_comb (hu_norm 0) (hr_ne 1 (by omega) (by omega))
            (hr_ne m (by omega) (by omega)) (hr_ne (m + 1) (by omega) hmk)
            (crossV_dot_self_left (u 0) (u 1)) (crossV_dot_self_left (u 0) (u (m + 1)))
            (div_nonneg h_rm_rm1_pos.le hd13.le) (div_nonneg hd12.le hd13.le) hrm_eq
  -- Step 7 & 8: Sum the k - 2 spherical triangles and regroup!
  have htri_sum : ((k - 2 : ℕ) : ℝ) * Real.pi ≤
      ∑ j ∈ Finset.Ico 1 (k - 1),
        (dihV 0 (u 0) (u j) (u (j + 1)) + dihV 0 (u j) (u (j + 1)) (u 0) +
          dihV 0 (u (j + 1)) (u 0) (u j)) := by
    have hcard : (Finset.Ico 1 (k - 1)).card = k - 2 := by simp; omega
    calc ((k - 2 : ℕ) : ℝ) * Real.pi
        = ∑ _j ∈ Finset.Ico 1 (k - 1), Real.pi := by simp [hcard]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjk : j < k - 1 := (Finset.mem_Ico.mp hj).2
        refine dihV_triangle_sum_ge_pi ?_
        rw [crossV_dot_cycle]
        obtain ⟨cj, hcj, hcrj⟩ := hcross_consec j
        rw [hcrj, dotV_smul_left, dotV_comm (w (j + 1))]
        exact (mul_pos hcj (hstrict 0 (j + 1)
          (by rw [Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt (by omega : j + 1 < k)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : j + 1 < k)]; omega))).ne'
  have hsum_A : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u 0) (u j) (u (j + 1)) =
      Real.pi - arcV 0 (w 0) (w 1) := by
    rw [hadd_u0 (k - 1) (by omega) le_rfl, dihV_comm_last]
    simpa only [show 0 + k - 1 = k - 1 from by omega] using hpolar_ang 0
  have hsum_BC :
      ∑ j ∈ Finset.Ico 1 (k - 1), (dihV 0 (u j) (u (j + 1)) (u 0) + dihV 0 (u (j + 1)) (u 0) (u j)) =
      ∑ i ∈ Finset.Ico 1 k, (Real.pi - arcV 0 (w i) (w (i + 1))) := by
    rw [Finset.sum_add_distrib]
    have hS1 : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u j) (u (j + 1)) (u 0) =
        dihV 0 (u 1) (u 2) (u 0) + ∑ j ∈ Finset.Ico 2 (k - 1), dihV 0 (u j) (u 0) (u (j + 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k - 1)]
      congr 1; exact Finset.sum_congr rfl fun j _ => dihV_comm_last _ _ _
    have hS2 : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u (j + 1)) (u 0) (u j) =
        (∑ j ∈ Finset.Ico 2 (k - 1), dihV 0 (u j) (u (j - 1)) (u 0)) +
        dihV 0 (u (k - 1)) (u (k - 2)) (u 0) := by
      have hshift : ∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u (j + 1)) (u 0) (u j) =
          ∑ i ∈ Finset.Ico 2 k, dihV 0 (u i) (u (i - 1)) (u 0) := by
        refine Finset.sum_nbij' (fun j => j + 1) (fun i => i - 1)
          (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
          (fun i hi => by simp only [Finset.mem_Ico] at hi ⊢; omega)
          (fun _ _ => by omega)
          (fun i hi => by simp only [Finset.mem_Ico] at hi; omega)
          (fun j _ => by simp only [Nat.add_sub_cancel]; exact dihV_comm_last _ _ _)
      rw [hshift]
      conv_lhs => rw [show k = (k - 1) + 1 from by omega]
      rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1)]
      simp only [show k - 1 - 1 = k - 2 from by omega]
    rw [hS1, hS2]
    have hmid : (∑ j ∈ Finset.Ico 2 (k - 1), dihV 0 (u j) (u 0) (u (j + 1))) +
        (∑ j ∈ Finset.Ico 2 (k - 1), dihV 0 (u j) (u (j - 1)) (u 0)) =
        ∑ j ∈ Finset.Ico 2 (k - 1), (Real.pi - arcV 0 (w j) (w (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => by
        rw [add_comm]
        exact hadd_uj j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)
    have hbot : dihV 0 (u 1) (u 2) (u 0) = Real.pi - arcV 0 (w 1) (w 2) := by
      rw [dihV_comm_last]
      have := hpolar_ang 1
      rwa [show 1 + k - 1 = 0 + k from by omega, hu_per] at this
    have htop : dihV 0 (u (k - 1)) (u (k - 2)) (u 0) =
        Real.pi - arcV 0 (w (k - 1)) (w k) := by
      have := hpolar_ang (k - 1)
      rw [show k - 1 + k - 1 = (k - 2) + k from by omega, hu_per,
        show k - 1 + 1 = 0 + k from by omega, hu_per, hper] at this
      rwa [show w k = w 0 from by simpa using hper 0]
    have hsplit : ∑ i ∈ Finset.Ico 1 k, (Real.pi - arcV 0 (w i) (w (i + 1))) =
        (Real.pi - arcV 0 (w 1) (w 2)) +
        (∑ i ∈ Finset.Ico 2 (k - 1), (Real.pi - arcV 0 (w i) (w (i + 1)))) +
        (Real.pi - arcV 0 (w (k - 1)) (w k)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k),
        show k = (k - 1) + 1 from by omega, Finset.sum_Ico_succ_top (by omega : 2 ≤ k - 1)]
      simp only [show k - 1 + 1 = k from by omega]; ring
    rw [hsplit]; linarith [hmid, hbot, htop]
  have hrhs : ∑ j ∈ Finset.Ico 1 (k - 1),
        (dihV 0 (u 0) (u j) (u (j + 1)) + dihV 0 (u j) (u (j + 1)) (u 0) +
          dihV 0 (u (j + 1)) (u 0) (u j)) =
      ∑ i ∈ Finset.range k, (Real.pi - arcV 0 (w i) (w (i + 1))) := by
    have hre : ∑ j ∈ Finset.Ico 1 (k - 1),
          (dihV 0 (u 0) (u j) (u (j + 1)) + dihV 0 (u j) (u (j + 1)) (u 0) +
            dihV 0 (u (j + 1)) (u 0) (u j)) =
        (∑ j ∈ Finset.Ico 1 (k - 1), dihV 0 (u 0) (u j) (u (j + 1))) +
        ∑ j ∈ Finset.Ico 1 (k - 1), (dihV 0 (u j) (u (j + 1)) (u 0) + dihV 0 (u (j + 1)) (u 0) (u j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hre, hsum_A, hsum_BC, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk0]
  rw [hrhs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htri_sum
  have hkcast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
  rw [hkcast] at htri_sum
  linarith

/-- **Main Pure S² Theorem**: any non-coplanar convex spherical `k`-gon (`k ≥ 3`)
with no antipodal vertices and no vertex on another edge has perimeter `≤ 2π`. -/
theorem polar_polygon_perimeter_le_two_pi :
    ∀ k : ℕ, 3 ≤ k →
    ∀ (w : ℕ → V3),
      (∀ i, w (i + k) = w i) →
      (∀ i, ‖w i‖ = 1) →
      (∀ i, crossV (w i) (w (i + 1)) ≠ 0) →
      (∀ i j, w i ≠ -w j) →
      (∀ i j, 0 ≤ dotV (edgeNormal w i) (w j)) →
      (∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k →
        ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w j = α • w i + β • w (i + 1)) →
      (∃ a b, 0 < dotV (edgeNormal w a) (w b)) →
      ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) ≤ 2 * Real.pi := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk3 w hper hunit hcross hnoanti hconv hnoedge hncop
    by_cases hk3eq : k = 3
    · subst hk3eq
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show w 3 = w 0 from by simpa using hper 0]
      exact arcV_triangle_perim_le_two_pi (hunit 0) (hunit 1) (hunit 2)
    · have hk4 : 4 ≤ k := by omega
      have hk0 : 0 < k := by omega
      by_cases hstr : ∃ r, edgeNormal w r = edgeNormal w (r + 1)
      · obtain ⟨r, hr⟩ := hstr
        set w' : ℕ → V3 := fun i => w (i + r)
        have hper' : ∀ i, w' (i + k) = w' i := fun i => by
          dsimp [w']; rw [show i + k + r = (i + r) + k from by omega, hper]
        have hunit' : ∀ i, ‖w' i‖ = 1 := fun i => hunit (i + r)
        have hcross' : ∀ i, crossV (w' i) (w' (i + 1)) ≠ 0 := fun i => by
          dsimp [w']; rw [show i + 1 + r = (i + r) + 1 from by omega]; exact hcross (i + r)
        have hnoanti' : ∀ i j, w' i ≠ -w' j := fun i j => hnoanti (i + r) (j + r)
        have hu'_eq : ∀ i, edgeNormal w' i = edgeNormal w (i + r) := fun i => by
          simp only [edgeNormal, w', show i + 1 + r = (i + r) + 1 from by omega]
        have hconv' : ∀ i j, 0 ≤ dotV (edgeNormal w' i) (w' j) := fun i j => by
          rw [hu'_eq]; exact hconv (i + r) (j + r)
        have hnoedge' : ∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k →
            ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w' j = α • w' i + β • w' (i + 1) := by
          intro i j h1 h2; dsimp [w']
          rw [show i + 1 + r = (i + r) + 1 from by omega]
          refine hnoedge (i + r) (j + r) ?_ ?_
          · intro heq; exact h1 (mod_add_cancel_right hk0 heq)
          · intro heq; rw [show i + r + 1 = (i + 1) + r from by omega] at heq
            exact h2 (mod_add_cancel_right hk0 heq)
        have hncop' : ∃ a b, 0 < dotV (edgeNormal w' a) (w' b) := by
          obtain ⟨a, b, hab⟩ := hncop
          set a' := (a + k - r % k) % k
          set b' := (b + k - r % k) % k
          have hshift_mod : ∀ x, ((x + k - r % k) % k + r) % k = x % k := by
            intro x
            have hrm : r % k < k := Nat.mod_lt r hk0
            have hdiv : r % k + k * (r / k) = r := Nat.mod_add_div r k
            have heq : x + k - r % k + r = x + k * (r / k + 1) := by
              have h1 : x + k - r % k + r = x + k + (r - r % k) := by omega
              have h2 : r - r % k = k * (r / k) := by omega
              rw [h1, h2]; ring
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, heq, Nat.add_mul_mod_self_left]
          have ha' : (a' + r) % k = a % k := hshift_mod a
          have hb' : (b' + r) % k = b % k := hshift_mod b
          have hwa' : w (a' + r) = w a := by rw [← periodic_mod w hper (a' + r), ha', periodic_mod w hper]
          have hwa'1 : w (a' + r + 1) = w (a + 1) := by
            rw [← periodic_mod w hper (a' + r + 1), Nat.add_mod, ha', ← Nat.add_mod, periodic_mod w hper]
          have hwb' : w (b' + r) = w b := by rw [← periodic_mod w hper (b' + r), hb', periodic_mod w hper]
          refine ⟨a', b', ?_⟩
          rw [hu'_eq]; dsimp [w', edgeNormal]; rw [hwa', hwa'1, hwb']; exact hab
        have hsum_shift : ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) =
            ∑ i ∈ Finset.range k, arcV 0 (w' i) (w' (i + 1)) := by
          symm
          have hper_f : ∀ i, arcV 0 (w (i + k)) (w (i + k + 1)) = arcV 0 (w i) (w (i + 1)) := fun i => by
            rw [hper, show i + k + 1 = (i + 1) + k from by omega, hper]
          simpa only [w', show ∀ i, i + 1 + r = (i + r) + 1 from fun _ => by omega] using
            sum_range_shift hk0 (fun i => arcV 0 (w i) (w (i + 1))) hper_f r
        rw [hsum_shift]
        -- Straight vertex at 1: edgeNormal w' 0 = edgeNormal w' 1
        set u0 := edgeNormal w' 0
        have hu01 : u0 = edgeNormal w' 1 := by
          change edgeNormal w' 0 = edgeNormal w' 1
          rw [hu'_eq 0, hu'_eq 1, zero_add, Nat.add_comm 1 r]; exact hr
        have hu0_norm : ‖u0‖ = 1 := edgeNormal_norm (hcross' 0)
        set s1 := ‖crossV (w' 0) (w' 1)‖
        set s2 := ‖crossV (w' 1) (w' 2)‖
        have hs1 : 0 < s1 := norm_pos_iff.mpr (hcross' 0)
        have hs2 : 0 < s2 := norm_pos_iff.mpr (hcross' 1)
        have hc01 : crossV (w' 0) (w' 1) = s1 • u0 := crossV_eq_smul_edgeNormal (hcross' 0)
        have hc12 : crossV (w' 1) (w' 2) = s2 • u0 := by rw [crossV_eq_smul_edgeNormal (hcross' 1), ← hu01]
        have hw0_perp : dotV (w' 0) u0 = 0 := by
          rw [dotV_comm]; change dotV (edgeNormal w' 0) (w' 0) = 0
          simp only [edgeNormal, dotV_smul_left, crossV_dot_self_left, mul_zero]
        have hw1_perp : dotV (w' 1) u0 = 0 := by
          rw [dotV_comm]; change dotV (edgeNormal w' 0) (w' 1) = 0
          simp only [edgeNormal, dotV_smul_left, crossV_dot_self_right, mul_zero]
        have hw2_perp : dotV (w' 2) u0 = 0 := by
          rw [dotV_comm, hu01]; simp only [edgeNormal, dotV_smul_left, crossV_dot_self_right, mul_zero]
        set s3 := dotV (crossV (w' 0) (w' 2)) u0
        have hc02 : crossV (w' 0) (w' 2) = s3 • u0 := by
          have h0 : crossV u0 (crossV (w' 0) (w' 2)) = 0 := by
            rw [crossV_anticomm u0, crossV_crossV_left, hw0_perp, hw2_perp]; simp
          have h1 := parallel_of_cross_eq_zero (fun h => by simp [h] at hu0_norm) h0
          rwa [(norm_eq_one_iff_dotV u0).mp hu0_norm, div_one] at h1
        have hlin : s3 • w' 1 = s2 • w' 0 + s1 • w' 2 := by
          have hcr := cramer_expand_3d (w' 0) (w' 1) (w' 2)
          have h01_2 : dotV (crossV (w' 0) (w' 1)) (w' 2) = 0 := by
            rw [hc01, dotV_smul_left, dotV_comm u0, hw2_perp, mul_zero]
          have h21_01 : dotV (crossV (w' 2) (w' 1)) (crossV (w' 0) (w' 1)) = -(s2 * s1) := by
            rw [crossV_anticomm (w' 2), hc12, hc01, dotV_neg_left, dotV_smul_left,
              dotV_smul_right, (norm_eq_one_iff_dotV u0).mp hu0_norm]; ring
          have h02_01 : dotV (crossV (w' 0) (w' 2)) (crossV (w' 0) (w' 1)) = s3 * s1 := by
            rw [hc02, hc01, dotV_smul_left, dotV_smul_right, (norm_eq_one_iff_dotV u0).mp hu0_norm]; ring
          have h01_sq : dotV (crossV (w' 0) (w' 1)) (crossV (w' 0) (w' 1)) = s1 * s1 := by
            rw [hc01, dotV_smul_left, dotV_smul_right, (norm_eq_one_iff_dotV u0).mp hu0_norm]; ring
          rw [h01_2, zero_smul, zero_add, h21_01, h02_01, h01_sq] at hcr
          have hscaled : s1 • (s3 • w' 1 - (s2 • w' 0 + s1 • w' 2)) = 0 := by
            rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
            have hcr' : (s1 * s1) • w' 2 = -(s2 * s1) • w' 0 + (s3 * s1) • w' 1 := by
              simpa [neg_smul] using hcr
            rw [hcr', mul_comm s1 s3, mul_comm s1 s2, neg_smul]; abel
          exact sub_eq_zero.mp ((smul_eq_zero.mp hscaled).resolve_left hs1.ne')
        have hs3 : 0 < s3 := by
          by_contra hle; push Not at hle
          rcases hle.eq_or_lt with hs30 | hs3neg
          · rw [hs30, zero_smul] at hlin
            have h1 : w' 2 = (-(s2 / s1)) • w' 0 := by
              have : s1 • w' 2 = (-s2) • w' 0 := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hlin.symm
              have hinv := congrArg (s1⁻¹ • ·) this
              simp only [smul_smul, inv_mul_cancel₀ hs1.ne', one_smul] at hinv
              rw [hinv]; congr 1; ring
            rcases unit_eq_or_neg_of_smul (hunit' 2) (hunit' 0) h1 with heq | hneg
            · have h2 : (s2 + s1) • w' 0 = 0 := by
                rw [add_smul]; rw [heq] at hlin; exact hlin.symm
              have h0 := (smul_eq_zero.mp h2).resolve_left (by linarith)
              have := hunit' 0; simp [h0] at this
            · exact hnoanti' 2 0 hneg
          · have hzero_comb : s2 • w' 0 + (-s3) • w' 1 + s1 • w' 2 = 0 := by
              rw [neg_smul, hlin]; abel
            have hall_u : ∀ c, edgeNormal w' c = u0 ∨ edgeNormal w' c = -u0 := by
              intro c
              have hdotc : dotV (edgeNormal w' c) (s2 • w' 0 + (-s3) • w' 1 + s1 • w' 2) = 0 := by
                rw [hzero_comb, dotV_zero_right]
              rw [dotV_add_right, dotV_add_right, dotV_smul_right, dotV_smul_right, dotV_smul_right] at hdotc
              have h0c : dotV (edgeNormal w' c) (w' 0) = 0 := by nlinarith [hconv' c 0, hconv' c 1, hconv' c 2]
              have h1c : dotV (edgeNormal w' c) (w' 1) = 0 := by nlinarith [hconv' c 0, hconv' c 1, hconv' c 2]
              have hparc := parallel_of_perp_pair (hcross' 0) h0c h1c
              rw [crossV_eq_smul_edgeNormal (hcross' 0), smul_smul] at hparc
              exact unit_eq_or_neg_of_smul (edgeNormal_norm (hcross' c)) hu0_norm hparc
            have hall_perp : ∀ c, dotV u0 (w' c) = 0 := by
              intro c
              have hwc : dotV (edgeNormal w' c) (w' c) = 0 := by
                simp only [edgeNormal, dotV_smul_left, crossV_dot_self_left, mul_zero]
              rcases hall_u c with heqc | hnegc
              · rwa [heqc] at hwc
              · rw [hnegc, dotV_neg_left] at hwc; linarith
            obtain ⟨a, b, hab⟩ := hncop'
            rcases hall_u a with heqa | hnega
            · rw [heqa, hall_perp b] at hab; linarith
            · rw [hnega, dotV_neg_left, hall_perp b] at hab; linarith
        have hw1_eq : w' 1 = (s2 / s3) • w' 0 + (s1 / s3) • w' 2 := by
          have hinv := congrArg (s3⁻¹ • ·) hlin
          simp only [smul_smul, smul_add, inv_mul_cancel₀ hs3.ne', one_smul] at hinv
          simpa only [div_eq_inv_mul] using hinv
        -- Build (k-1)-gon wd deleting vertex 1
        set k' := k - 1
        have hk'3 : 3 ≤ k' := by omega
        have hk'0 : 0 < k' := by omega
        have hk'lt : k' < k := by omega
        set wd : ℕ → V3 := fun i => if i % k' = 0 then w' 0 else w' (i % k' + 1)
        have hwd_per : ∀ i, wd (i + k') = wd i := fun i => by dsimp [wd]; rw [Nat.add_mod_right]
        have hwd_unit : ∀ i, ‖wd i‖ = 1 := fun i => by dsimp [wd]; split_ifs <;> exact hunit' _
        have hwd_cross0 : crossV (w' 0) (w' 2) ≠ 0 := by
          rw [hc02]; exact smul_ne_zero hs3.ne' (fun h0 => by simp [h0] at hu0_norm)
        have hwd_edge_at : ∀ i,
            (i % k' = 0 ∧ wd i = w' 0 ∧ wd (i + 1) = w' 2) ∨
            (i % k' ≠ 0 ∧ wd i = w' (i % k' + 1) ∧ wd (i + 1) = w' (i % k' + 2)) := by
          intro i
          by_cases h0 : i % k' = 0
          · left
            have h1 : (i + 1) % k' = 1 := by
              rw [Nat.add_mod, h0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k'),
                Nat.mod_eq_of_lt (by omega : 1 < k')]
            exact ⟨h0, by simp [wd, h0], by simp [wd, h1]⟩
          · right
            have hlt : i % k' < k' := Nat.mod_lt i hk'0
            refine ⟨h0, by simp [wd, h0], ?_⟩
            by_cases hlast : i % k' = k' - 1
            · have h1 : (i + 1) % k' = 0 := by
                rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < k'),
                  show k' - 1 + 1 = k' from by omega, Nat.mod_self]
              simp only [wd, h1, ite_true, hlast, show k' - 1 + 2 = 0 + k from by omega, hper']
            · have h1 : (i + 1) % k' = i % k' + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k'),
                  Nat.mod_eq_of_lt (by omega : i % k' + 1 < k')]
              simp only [wd, h1, show i % k' + 1 ≠ 0 from by omega, ite_false]
        have hwd_cross : ∀ i, crossV (wd i) (wd (i + 1)) ≠ 0 := by
          intro i; rcases hwd_edge_at i with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
          · rw [h1, h2]; exact hwd_cross0
          · rw [h1, h2]; exact hcross' (i % k' + 1)
        have hwd_u0 : edgeNormal wd 0 = u0 := by
          have h0 : wd 0 = w' 0 := by simp [wd]
          have h1 : wd 1 = w' 2 := by simp [wd, Nat.mod_eq_of_lt (by omega : 1 < k')]
          simp only [edgeNormal, h0, h1, hc02, norm_smul, hu0_norm, mul_one, Real.norm_eq_abs,
            abs_of_pos hs3, smul_smul, inv_mul_cancel₀ hs3.ne', one_smul]
        have hwd_u : ∀ i, ∃ t, edgeNormal wd i = edgeNormal w' t := by
          intro i; rcases hwd_edge_at i with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
          · refine ⟨0, ?_⟩
            simp only [edgeNormal, h1, h2, hc02, norm_smul, hu0_norm, mul_one, Real.norm_eq_abs,
              abs_of_pos hs3, smul_smul, inv_mul_cancel₀ hs3.ne', one_smul]; rfl
          · exact ⟨i % k' + 1, by simp only [edgeNormal, h1, h2]⟩
        have hwd_mem : ∀ j, ∃ s, wd j = w' s := fun j => by
          dsimp [wd]; split_ifs; exact ⟨0, rfl⟩; exact ⟨j % k' + 1, rfl⟩
        have hwd_noanti : ∀ i j, wd i ≠ -wd j := by
          intro i j; obtain ⟨s, hs⟩ := hwd_mem i; obtain ⟨t, ht⟩ := hwd_mem j
          rw [hs, ht]; exact hnoanti' s t
        have hwd_conv : ∀ i j, 0 ≤ dotV (edgeNormal wd i) (wd j) := by
          intro i j; obtain ⟨t, ht⟩ := hwd_u i; obtain ⟨s, hs⟩ := hwd_mem j
          rw [ht, hs]; exact hconv' t s
        have hwd_noedge : ∀ i j, i % k' ≠ j % k' → (i + 1) % k' ≠ j % k' →
            ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ wd j = α • wd i + β • wd (i + 1) := by
          intro i j h1 h2 ⟨α, β, hα, hβ, hcomb⟩
          set sj := if j % k' = 0 then 0 else j % k' + 1
          have hwdj : wd j = w' sj := by dsimp [wd, sj]; split_ifs <;> rfl
          have hsj_lt : sj < k := by dsimp [sj]; have := Nat.mod_lt j hk'0; split_ifs <;> omega
          rcases hwd_edge_at i with ⟨hi0, hdi, hdi1⟩ | ⟨hi0, hdi, hdi1⟩
          · rw [hwdj, hdi, hdi1] at hcomb
            have hj_ne0 : j % k' ≠ 0 := by omega
            have hi1_mod : (i + 1) % k' = 1 := by
              rw [Nat.add_mod, hi0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k'),
                Nat.mod_eq_of_lt (by omega : 1 < k')]
            have hj_ne1 : j % k' ≠ 1 := by omega
            have hsj_eq : sj = j % k' + 1 := by simp [sj, hj_ne0]
            by_cases hcmp : β * s2 ≤ α * s1
            · have hrep : w' sj = (α - β * s2 / s1) • w' 0 + (β * s3 / s1) • w' 1 := by
                rw [hw1_eq, smul_add, smul_smul, smul_smul, hcomb]
                have h1a : β * s3 / s1 * (s2 / s3) = β * s2 / s1 := by field_simp [hs1.ne', hs3.ne']
                have h2a : β * s3 / s1 * (s1 / s3) = β := by field_simp [hs1.ne', hs3.ne']
                rw [h1a, h2a, sub_smul]; abel
              exact hnoedge' 0 sj
                (by rw [Nat.mod_eq_of_lt hk0, Nat.mod_eq_of_lt hsj_lt]; omega)
                (by rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hsj_lt]; omega)
                ⟨α - β * s2 / s1, β * s3 / s1, by rw [sub_nonneg, div_le_iff₀ hs1]; linarith, by positivity, hrep⟩
            · push Not at hcmp
              have hrep : w' sj = (α * s3 / s2) • w' 1 + (β - α * s1 / s2) • w' 2 := by
                rw [hw1_eq, smul_add, smul_smul, smul_smul, hcomb]
                have h1a : α * s3 / s2 * (s2 / s3) = α := by field_simp [hs2.ne', hs3.ne']
                have h2a : α * s3 / s2 * (s1 / s3) = α * s1 / s2 := by field_simp [hs2.ne', hs3.ne']
                rw [h1a, h2a, sub_smul]; abel
              exact hnoedge' 1 sj
                (by rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt hsj_lt]; omega)
                (by rw [Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt hsj_lt]; omega)
                ⟨α * s3 / s2, β - α * s1 / s2, by positivity, by rw [sub_nonneg, div_le_iff₀ hs2]; linarith, hrep⟩
          · set si := i % k' + 1
            have hi_lt : i % k' < k' := Nat.mod_lt i hk'0
            have hj_lt : j % k' < k' := Nat.mod_lt j hk'0
            have hsi_lt : si < k := by omega
            rw [hwdj, hdi, hdi1] at hcomb
            refine hnoedge' si sj ?_ ?_ ⟨α, β, hα, hβ, hcomb⟩
            · rw [Nat.mod_eq_of_lt hsi_lt, Nat.mod_eq_of_lt hsj_lt]
              dsimp only [sj, si]
              by_cases hj0 : j % k' = 0
              · rw [if_pos hj0]; omega
              · rw [if_neg hj0]; omega
            · by_cases hlast : i % k' = k' - 1
              · have hm : (i + 1) % k' = 0 := by
                  rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt (by omega : 1 < k'),
                    show k' - 1 + 1 = k' from by omega, Nat.mod_self]
                rw [show si + 1 = k from by omega, Nat.mod_self, Nat.mod_eq_of_lt hsj_lt]
                dsimp only [sj]
                by_cases hj0 : j % k' = 0
                · exact absurd (hm.trans hj0.symm) h2
                · rw [if_neg hj0]; omega
              · have hlt : si + 1 < k := by omega
                have hm : (i + 1) % k' = i % k' + 1 := by
                  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k'),
                    Nat.mod_eq_of_lt (by omega : i % k' + 1 < k')]
                rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsj_lt]
                dsimp only [sj, si]
                by_cases hj0 : j % k' = 0
                · rw [if_pos hj0]; omega
                · rw [if_neg hj0]; omega
        have hwd_ncop : ∃ a b, 0 < dotV (edgeNormal wd a) (wd b) := by
          obtain ⟨a, b, hab⟩ := hncop'
          set am := a % k
          have ham_lt : am < k := Nat.mod_lt a hk0
          have hua : edgeNormal w' a = edgeNormal w' am := by
            simp only [edgeNormal]
            rw [← periodic_mod w' hper' a, ← periodic_mod w' hper' (a + 1),
              ← periodic_mod w' hper' (am + 1)]
            have hmod : (a + 1) % k = (am + 1) % k := by
              dsimp only [am]; rw [Nat.add_mod a 1 k, Nat.add_mod (a % k) 1 k, Nat.mod_mod]
            rw [hmod]
          have hex_a : ∃ a', edgeNormal wd a' = edgeNormal w' a := by
            rw [hua]
            by_cases h01 : am = 0 ∨ am = 1
            · refine ⟨0, ?_⟩
              rw [hwd_u0]; rcases h01 with h | h
              · rw [h]
              · rw [h, hu01]
            · refine ⟨am - 1, ?_⟩
              have h1 : (am - 1) % k' = am - 1 := Nat.mod_eq_of_lt (by omega)
              rcases hwd_edge_at (am - 1) with ⟨h0, -, -⟩ | ⟨-, h2, h3⟩
              · omega
              · rw [h1, show am - 1 + 1 = am from by omega] at h2
                rw [h1, show am - 1 + 2 = am + 1 from by omega] at h3
                simp only [edgeNormal, h2, h3]
          obtain ⟨a', ha'⟩ := hex_a
          set bm := b % k
          have hbm_lt : bm < k := Nat.mod_lt b hk0
          have hab' : 0 < dotV (edgeNormal w' a) (w' bm) := by
            simpa only [bm, periodic_mod w' hper' b] using hab
          by_cases hbm1 : bm = 1
          · rw [hbm1, hw1_eq, dotV_add_right, dotV_smul_right, dotV_smul_right] at hab'
            by_cases h0 : 0 < dotV (edgeNormal w' a) (w' 0)
            · exact ⟨a', 0, by rw [ha']; simpa [wd] using h0⟩
            · push Not at h0
              have h2 : 0 < dotV (edgeNormal w' a) (w' 2) := by
                have := mul_nonpos_of_nonneg_of_nonpos (div_pos hs2 hs3).le h0
                exact pos_of_mul_pos_right (by linarith) (div_pos hs1 hs3).le
              exact ⟨a', 1, by rw [ha']; simpa [wd, Nat.mod_eq_of_lt (by omega : 1 < k')] using h2⟩
          · by_cases hbm0 : bm = 0
            · rw [hbm0] at hab'
              exact ⟨a', 0, by rw [ha']; simpa [wd] using hab'⟩
            · refine ⟨a', bm - 1, ?_⟩
              have hm : (bm - 1) % k' = bm - 1 := Nat.mod_eq_of_lt (by omega)
              rw [ha']
              simpa only [wd, hm, show bm - 1 ≠ 0 from by omega, ite_false,
                show bm - 1 + 1 = bm from by omega] using hab'
        have hperim_eq : ∑ i ∈ Finset.range k, arcV 0 (w' i) (w' (i + 1)) =
            ∑ i ∈ Finset.range k', arcV 0 (wd i) (wd (i + 1)) := by
          have harc02 : arcV 0 (w' 0) (w' 1) + arcV 0 (w' 1) (w' 2) = arcV 0 (w' 0) (w' 2) :=
            arcV_add_of_pos_comb hu0_norm
              (fun h0 => by have := hunit' 0; simp [h0] at this)
              (fun h0 => by have := hunit' 1; simp [h0] at this)
              (fun h0 => by have := hunit' 2; simp [h0] at this)
              hw0_perp hw2_perp (div_pos hs2 hs3).le (div_pos hs1 hs3).le hw1_eq
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk0,
            Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k), ← add_assoc, harc02]
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk'0]
          have h0 : wd 0 = w' 0 := by simp [wd]
          have h1 : wd 1 = w' 2 := by simp [wd, Nat.mod_eq_of_lt (by omega : 1 < k')]
          rw [h0, h1]
          congr 1
          refine Finset.sum_nbij' (fun i => i - 1) (fun j => j + 1)
            (fun i hi => by simp only [Finset.mem_Ico] at hi ⊢; omega)
            (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
            (fun i hi => by simp only [Finset.mem_Ico] at hi; omega)
            (fun _ _ => by omega) ?_
          intro i hi
          have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
          have hik : i < k := (Finset.mem_Ico.mp hi).2
          have hm1 : (i - 1) % k' = i - 1 := Nat.mod_eq_of_lt (by omega)
          rcases hwd_edge_at (i - 1) with ⟨h0', -, -⟩ | ⟨-, h2, h3⟩
          · omega
          · rw [hm1, show i - 1 + 1 = i from by omega] at h2
            rw [hm1, show i - 1 + 2 = i + 1 from by omega] at h3
            rw [h2, h3]
        rw [hperim_eq]
        exact ih k' hk'lt hk'3 wd hwd_per hwd_unit hwd_cross hwd_noanti hwd_conv hwd_noedge hwd_ncop
      · push Not at hstr
        exact polar_perim_strict_convex hk4 w hper hunit hcross hconv hnoedge hncop hstr

/-! ## Section 4: Bridge `ConvexLocalFan V E FF` → `FAN_PERIMETER_LE_2PI` -/

private theorem mem_affGe_pair_zero {v w u : V3} (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (heq : u = α • v + β • w) :
    u ∈ affGe ({(0 : V3)} : Set V3) {v, w} := by
  have hfin : (({(0 : V3)} : Set V3) ∪ {v, w}).Finite :=
    (Set.finite_singleton 0).union ((Set.finite_singleton w).insert v)
  have htf : hfin.toFinset = ({(0 : V3), v, w} : Finset V3) := by
    ext z; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun z => if z = v then α else if z = w then β else 1 - α - β, hfin, ?_, ?_, ?_⟩
  · rw [htf, Finset.sum_insert (by simp [hv0.symm, hw0.symm]),
      Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
    simp [hv0.symm, hw0.symm, hvw.symm, heq]
  · intro z hz
    rcases hz with rfl | rfl
    · simpa using hα
    · simp [hvw.symm, hβ]
  · rw [htf, Finset.sum_insert (by simp [hv0.symm, hw0.symm]),
      Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
    simp only [if_neg hv0.symm, if_neg hw0.symm, if_true, if_neg hvw.symm]; ring

private theorem mem_affGe_singleton_zero {u : V3} (hu0 : u ≠ 0) :
    u ∈ affGe ({(0 : V3)} : Set V3) {u} := by
  have hfin : (({(0 : V3)} : Set V3) ∪ {u}).Finite :=
    (Set.finite_singleton 0).union (Set.finite_singleton u)
  have htf : hfin.toFinset = ({(0 : V3), u} : Finset V3) := by
    ext z; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun z => if z = u then 1 else 0, hfin, ?_, ?_, ?_⟩
  · rw [htf, Finset.sum_insert (by simp [hu0.symm]), Finset.sum_singleton]; simp [hu0.symm]
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp
  · rw [htf, Finset.sum_insert (by simp [hu0.symm]), Finset.sum_singleton]; simp [hu0.symm]

private theorem mem_affLt_singleton_zero {u : V3} (hu0 : u ≠ 0) :
    (-u) ∈ affLt ({(0 : V3)} : Set V3) {u} := by
  have hfin : (({(0 : V3)} : Set V3) ∪ {u}).Finite :=
    (Set.finite_singleton 0).union (Set.finite_singleton u)
  have htf : hfin.toFinset = ({(0 : V3), u} : Finset V3) := by
    ext z; simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun z => if z = u then -1 else 2, hfin, ?_, ?_, ?_⟩
  · rw [htf, Finset.sum_insert (by simp [hu0.symm]), Finset.sum_singleton]; simp [hu0.symm]
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; norm_num
  · rw [htf, Finset.sum_insert (by simp [hu0.symm]), Finset.sum_singleton]
    simp [hu0.symm]; norm_num

private theorem affGe_empty_zero_eq {x : V3} (hx : x ∈ affGe ({(0 : V3)} : Set V3) ∅) : x = 0 := by
  obtain ⟨f, hfin, hsum, -, -⟩ := hx
  have htf : hfin.toFinset = ({(0 : V3)} : Finset V3) := by
    ext z; simp only [Set.Finite.mem_toFinset, Set.union_empty, Set.mem_singleton_iff,
      Finset.mem_singleton]
  rw [htf, Finset.sum_singleton, smul_zero] at hsum
  exact hsum

/-- For a `ConvexLocalFan`, `V` lies in the non-negative half-space of `v × (ρ v)`. -/
private theorem convexLocalFan_cross_dot_nonneg {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    {v u : V3} (hv : v ∈ V) (hu : u ∈ V) :
    0 ≤ dotV (crossV v (rhoNode1 FF v)) u := by
  have hedge := LOCAL_FAN_IMP_HEDGE hcl.1
  have h2 : localFan_p2 V E FF := localFan_p2.of_LocalFan_noIso hcl.1 hedge
  have hdFF : (v, rhoNode1 FF v) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS h2).1 v hv
  have hnc1 : ¬ Collinear ℝ ({(0 : V3), v, rhoNode1 FF v} : Set V3) :=
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv
  by_cases hcol : Collinear3 (0 : V3) v u
  · have hv0 : v ≠ 0 := fun h0 => hnc1 (by
      rw [h0]; exact (collinear_pair ℝ (0 : V3) (rhoNode1 FF 0)).subset (by intro x hx; simp at hx ⊢; tauto))
    rw [Collinear3, collinear_iff_of_mem (Set.mem_insert (0 : V3) {v, u})] at hcol
    obtain ⟨dir, hdir⟩ := hcol
    obtain ⟨r1, hr1⟩ := hdir v (by simp)
    obtain ⟨r2, hr2⟩ := hdir u (by simp)
    simp only [vadd_eq_add, add_zero] at hr1 hr2
    have hr1ne : r1 ≠ 0 := fun h0 => hv0 (by rw [h0, zero_smul] at hr1; exact hr1)
    have hu_eq : u = (r2 / r1) • v := by
      rw [hr2, hr1, smul_smul, div_mul_cancel₀ _ hr1ne]
    rw [hu_eq, dotV_smul_right, crossV_dot_self_left, mul_zero]
  · obtain ⟨haz_le, hsub⟩ := hcl.2 (v, rhoNode1 FF v) hdFF
    have huw : u ∈ wedgeInFanGe (v, rhoNode1 FF v) E := hsub hu
    obtain ⟨-, -, -, -, -, hee⟩ := hcl.1
    have hee2 : (ee v E).ncard = 2 := hee v hv
    have hgt1 : 1 < (ee v E).ncard := by omega
    simp only [wedgeInFanGe, if_pos hgt1] at huw
    simp only [azimInFan, if_pos hgt1] at haz_le
    have haz_u_le : azim 0 v (rhoNode1 FF v) u ≤ Real.pi := by
      have h1 := huw.2; linarith
    have haz_u_nn : 0 ≤ azim 0 v (rhoNode1 FF v) u := azim_nonneg 0 v (rhoNode1 FF v) u
    have hsin_nn : 0 ≤ Real.sin (azim 0 v (rhoNode1 FF v) u) :=
      Real.sin_nonneg_of_nonneg_of_le_pi haz_u_nn haz_u_le
    obtain ⟨t, ht, hsin⟩ := JBDNJJB (u := v) (v := rhoNode1 FF v) (w := u) hnc1 hcol
    rw [hsin, ← crossV_eq_crossProduct, dotV_eq_dotProduct] at hsin_nn
    exact nonneg_of_mul_nonneg_right hsin_nn ht

/-- In a `FAN 0 V E`, no vertex `u ∉ {v, w}` lies in the positive cone of edge `{v, w} ∈ E`. -/
private theorem fan_no_vertex_on_edge {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) {v w u : V3} (he : {v, w} ∈ E) (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hvw : v ≠ w)
    (hu : u ∈ V) (huv : u ≠ v) (huw : u ≠ w) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (heq : u = α • v + β • w) : False := by
  have hu0 : u ≠ 0 := fun h0 => hfan.2.2.2.1 (h0 ▸ hu)
  have hu_in_edge : u ∈ affGe ({(0 : V3)} : Set V3) {v, w} :=
    mem_affGe_pair_zero hv0 hw0 hvw hα hβ heq
  have hu_in_u : u ∈ affGe ({(0 : V3)} : Set V3) {u} := mem_affGe_singleton_zero hu0
  have h7 := hfan.2.2.2.2.2 {v, w} (Or.inl he) {u} (Or.inr ⟨u, hu, rfl⟩)
  have hmem : u ∈ affGe ({(0 : V3)} : Set V3) ({v, w} ∩ {u}) := by
    rw [← h7]; exact ⟨hu_in_edge, hu_in_u⟩
  have hinter : ({v, w} : Set V3) ∩ {u} = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) hx
    · exact huv hx.symm
    · exact huw hx.symm
  rw [hinter] at hmem
  exact hu0 (affGe_empty_zero_eq hmem)

/-- **Direct S² Perimeter Bound (`FAN_PERIMETER_LE_2PI`)**:
every `ConvexLocalFan V E FF` has `fanPerimeter V E FF ≤ 2 * Real.pi`. -/
theorem FAN_PERIMETER_LE_2PI {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  by_cases hcard2 : V.ncard ≤ 2
  · exact FAN_PERIMETER_LE_2PI_OF_CARD_LE hcl hedge hcard2
  have hk3 : 3 ≤ V.ncard := by omega
  have hlf3 : localFan_p3 V E FF := localFan_p2.of_LocalFan_noIso hcl.1 hedge
  rcases CIZMRRH hlf3 with ⟨hgen, -⟩ | ⟨hcirc, -⟩ | ⟨⟨v0, w0, hlun⟩, -⟩
  · have h2 : localFan_p2 V E FF := hlf3
    obtain ⟨hfan, -, -, -, -, -⟩ := hcl.1
    obtain ⟨d0, hd0⟩ : FF.Nonempty := Set.nonempty_iff_ne_empty.mpr (LOCAL_FAN_NOT_EMPTY_FF hcl.1)
    have hv0V : d0.1 ∈ V := (WRGCVDR_BIJ h2).1 hd0
    set k := V.ncard
    have hk0 : 0 < k := by omega
    have hk3' : 3 ≤ k := hk3
    set v : ℕ → V3 := fun i => (rhoNode1 FF)^[i] d0.1
    have hv_succ : ∀ n, v (n + 1) = rhoNode1 FF (v n) := fun n => by
      dsimp only [v]; exact Function.iterate_succ_apply' (rhoNode1 FF) n d0.1
    have hv_mem : ∀ i, v i ∈ V := fun i => by
      induction i with
      | zero => exact hv0V
      | succ n ih =>
        rw [hv_succ]
        exact (LOCAL_FAN_IMP_IN_V2 h2 ((LOCAL_FAN_RHO_NODE_PROS h2).1 (v n) ih)).2
    have hper_v : (rhoNode1 FF)^[k] d0.1 = d0.1 := by
      have h1 := ITER_RHO_IVS_IDD hcl.1 hedge d0.1 hv0V k
      rwa [LOFA_IMP_ITER_IVS_RHO_NODE_ID hcl.1 hedge d0.1 hv0V] at h1
    have hv_per : ∀ i, v (i + k) = v i := fun i => by
      dsimp only [v]; rw [Function.iterate_add_apply, hper_v]
    have hVfin : V.Finite := LOCAL_FAN_FINITE_V h2
    have hdis : ∀ i j, i < j → j < k → v i ≠ v j := by
      let f : Fin k → {x // x ∈ hVfin.toFinset} := fun i => ⟨v i.1, (hVfin.mem_toFinset).mpr (hv_mem i.1)⟩
      have hsurj : Function.Surjective f := by
        rintro ⟨x, hx⟩
        obtain ⟨i, hik, hxi⟩ := LOCAL_FAN_ORBIT_MAP_EXPLICIT_LA7 hcl.1 hedge d0.1 x hv0V ((hVfin.mem_toFinset).mp hx)
        exact ⟨⟨i, hik⟩, Subtype.ext hxi.symm⟩
      have hcard_eq : Fintype.card (Fin k) = Fintype.card {x // x ∈ hVfin.toFinset} := by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact Set.ncard_eq_toFinset_card V hVfin
      have hinj : Function.Injective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩ |>.1
      intro i j hij hjk heq
      have hfin : (⟨i, by omega⟩ : Fin k) = ⟨j, hjk⟩ := hinj (Subtype.ext heq)
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    have hcover : ∀ x ∈ V, ∃ n < k, v n = x := fun x hx => by
      obtain ⟨n, hnk, hxn⟩ := LOCAL_FAN_ORBIT_MAP_EXPLICIT_LA7 hcl.1 hedge d0.1 x hv0V hx
      exact ⟨n, hnk, hxn.symm⟩
    have hv_ne0 : ∀ i, v i ≠ 0 := fun i h0 => hfan.2.2.2.1 (h0 ▸ hv_mem i)
    have hv_inj : ∀ a b, a % k ≠ b % k → v a ≠ v b := by
      intro a b hne heqv
      rw [← periodic_mod v hv_per a, ← periodic_mod v hv_per b] at heqv
      rcases Nat.lt_trichotomy (a % k) (b % k) with hlt | heqm | hgt
      · exact hdis (a % k) (b % k) hlt (Nat.mod_lt b hk0) heqv
      · exact hne heqm
      · exact hdis (b % k) (a % k) hgt (Nat.mod_lt a hk0) heqv.symm
    have hsubFF : FF ⊆ dart1OfFan V E := by
      obtain ⟨-, -, -, -, -, hsub, -⟩ := localFan_data hcl.1
      exact hsub
    have hv_edge : ∀ i, {v i, v (i + 1)} ∈ E := by
      intro i
      have hd : (v i, rhoNode1 FF (v i)) ∈ FF := (LOCAL_FAN_RHO_NODE_PROS h2).1 (v i) (hv_mem i)
      rw [hv_succ]
      exact hsubFF hd
    set w : ℕ → V3 := fun i => ‖v i‖⁻¹ • v i
    have hw_per : ∀ i, w (i + k) = w i := fun i => by simp [w, hv_per]
    have hw_unit : ∀ i, ‖w i‖ = 1 := fun i => by
      have hp : 0 < ‖v i‖ := norm_pos_iff.mpr (hv_ne0 i)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hw_cross : ∀ i, crossV (w i) (w (i + 1)) ≠ 0 := by
      intro i h0
      have hnc : ¬ Collinear ℝ ({(0 : V3), v i, v (i + 1)} : Set V3) := by
        rw [hv_succ]; exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 (hv_mem i)
      have hcv : crossV (v i) (v (i + 1)) = 0 := by
        have hp1 : 0 < ‖v i‖ := norm_pos_iff.mpr (hv_ne0 i)
        have hp2 : 0 < ‖v (i + 1)‖ := norm_pos_iff.mpr (hv_ne0 (i + 1))
        have h1 : crossV (w i) (w (i + 1)) = (‖v i‖⁻¹ * ‖v (i + 1)‖⁻¹) • crossV (v i) (v (i + 1)) := by
          simp only [w, crossV_smul_left, crossV_smul_right, smul_smul]; rw [mul_comm]
        rw [h1] at h0
        exact (smul_eq_zero.mp h0).resolve_left (mul_ne_zero (inv_ne_zero hp1.ne') (inv_ne_zero hp2.ne'))
      apply hnc
      have hpar := parallel_of_cross_eq_zero (hv_ne0 i) hcv
      rw [collinear_iff_of_mem (Set.mem_insert (0 : V3) {v i, v (i + 1)})]
      refine ⟨v i, fun p hp => ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨dotV (v (i + 1)) (v i) / dotV (v i) (v i), by rw [vadd_eq_add, add_zero]; exact hpar⟩
    have hw_noanti : ∀ i j, w i ≠ -w j := by
      intro i j hanti
      have h1 : -v j = (‖v j‖ / ‖v i‖) • v i + (0 : ℝ) • v (i + 1) := by
        have h2' := congrArg (‖v j‖ • ·) hanti
        simp only [w, smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv_ne0 j)), one_smul] at h2'
        rw [zero_smul, add_zero, ← h2', div_eq_mul_inv]
      have hne_i : v i ≠ v (i + 1) := hv_inj i (i + 1) (mod_add_ne_self (by omega) (by omega))
      have hmem1 : (-v j) ∈ affGe ({(0 : V3)} : Set V3) {v i, v (i + 1)} :=
        mem_affGe_pair_zero (hv_ne0 i) (hv_ne0 (i + 1)) hne_i
          (div_nonneg (norm_nonneg _) (norm_nonneg _)) le_rfl h1
      have hmem2 : (-v j) ∈ affLt ({(0 : V3)} : Set V3) {v j} := mem_affLt_singleton_zero (hv_ne0 j)
      have hemp : affGe ({(0 : V3)} : Set V3) {v i, v (i + 1)} ∩ affLt ({(0 : V3)} : Set V3) {v j} = ∅ :=
        hgen (v i) (v (i + 1)) (v j) (hv_edge i) (hv_mem j)
      have hcontra : (-v j) ∈ (∅ : Set V3) := hemp ▸ Set.mem_inter hmem1 hmem2
      exact hcontra
    have hw_conv : ∀ i j, 0 ≤ dotV (edgeNormal w i) (w j) := by
      intro i j
      have h1 := convexLocalFan_cross_dot_nonneg hcl (hv_mem i) (hv_mem j)
      have h2' : dotV (crossV (w i) (w (i + 1))) (w j) =
          (‖v i‖⁻¹ * ‖v (i + 1)‖⁻¹ * ‖v j‖⁻¹) * dotV (crossV (v i) (v (i + 1))) (v j) := by
        simp only [w, crossV_smul_left, crossV_smul_right, dotV_smul_left, dotV_smul_right]; ring
      simp only [edgeNormal, dotV_smul_left, h2']
      rw [hv_succ]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg (by positivity) h1)
    have hw_noedge : ∀ i j, i % k ≠ j % k → (i + 1) % k ≠ j % k →
        ¬ ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w j = α • w i + β • w (i + 1) := by
      intro i j h1 h2 ⟨α, β, hα, hβ, heq⟩
      have hne_i : v i ≠ v (i + 1) := hv_inj i (i + 1) (mod_add_ne_self (by omega) (by omega))
      have heq_v : v j = (α * ‖v j‖ / ‖v i‖) • v i + (β * ‖v j‖ / ‖v (i + 1)‖) • v (i + 1) := by
        have h := congrArg (‖v j‖ • ·) heq
        simp only [w, smul_add, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hv_ne0 j)), one_smul] at h
        conv_lhs => rw [h]
        congr 1 <;> (congr 1; ring)
      exact fan_no_vertex_on_edge hfan (hv_edge i) (hv_ne0 i) (hv_ne0 (i + 1)) hne_i
        (hv_mem j) (hv_inj j i h1.symm) (hv_inj j (i + 1) h2.symm)
        (by positivity) (by positivity) heq_v
    have hperim_w : fanPerimeter V E FF = ∑ i ∈ Finset.range k, arcV 0 (w i) (w (i + 1)) := by
      rw [FAN_PERIMETER_INVARIANT_CARD_V hcl.1 hedge d0.1 hv0V,
        show k - 1 + 1 = k from by omega]
      refine Finset.sum_congr rfl fun i _ =>
        (arcV_smul_pos (inv_pos.mpr (norm_pos_iff.mpr (hv_ne0 i)))
          (inv_pos.mpr (norm_pos_iff.mpr (hv_ne0 (i + 1)))) (v i) (v (i + 1))).symm
    rw [hperim_w]
    by_cases hncop : ∃ a b, 0 < dotV (edgeNormal w a) (w b)
    · exact polar_polygon_perimeter_le_two_pi k hk3' w hw_per hw_unit hw_cross hw_noanti
        hw_conv hw_noedge hncop
    · push Not at hncop
      have hzero : ∀ b, dotV (edgeNormal w 0) (w b) = 0 := fun b => le_antisymm (hncop 0 b) (hw_conv 0 b)
      rw [← hperim_w]
      have hnc01 : ¬ Collinear ℝ ({(0 : V3), v 0, v 1} : Set V3) := by
        change ¬ Collinear ℝ ({(0 : V3), d0.1, rhoNode1_p2 FF d0.1} : Set V3)
        exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv0V
      have hVsub : V ⊆ (affineSpan ℝ ({(0 : V3), v 0, v 1} : Set V3) : Set V3) := by
        intro x hx
        obtain ⟨n, -, rfl⟩ := hcover x hx
        have hdot0 : dotV (crossV (v 0) (v 1)) (v n) = 0 := by
          have hz := hzero n
          have hexp : dotV (edgeNormal w 0) (w n) =
              (‖crossV (w 0) (w 1)‖⁻¹ * (‖v 0‖⁻¹ * ‖v 1‖⁻¹ * ‖v n‖⁻¹)) *
                dotV (crossV (v 0) (v 1)) (v n) := by
            simp only [edgeNormal, w, crossV_smul_left, crossV_smul_right, dotV_smul_left,
              dotV_smul_right, zero_add]
            ring
          rw [hexp] at hz
          have hne : ‖crossV (w 0) (w 1)‖⁻¹ * (‖v 0‖⁻¹ * ‖v 1‖⁻¹ * ‖v n‖⁻¹) ≠ 0 := by
            have := norm_pos_iff.mpr (hw_cross 0)
            have := norm_pos_iff.mpr (hv_ne0 n)
            have := norm_pos_iff.mpr (hv_ne0 0)
            have := norm_pos_iff.mpr (hv_ne0 1)
            positivity
          exact (mul_eq_zero.mp hz).resolve_left hne
        have hcr := cramer_expand_3d (v 0) (v 1) (v n)
        rw [hdot0, zero_smul, zero_add] at hcr
        set D := dotV (crossV (v 0) (v 1)) (crossV (v 0) (v 1))
        have hcv01 : crossV (v 0) (v 1) ≠ 0 := fun h0 => hw_cross 0 (by simp [w, crossV_smul_left, crossV_smul_right, h0])
        have hD : 0 < D := dotV_self_pos hcv01
        set α := dotV (crossV (v n) (v 1)) (crossV (v 0) (v 1)) / D
        set β := dotV (crossV (v 0) (v n)) (crossV (v 0) (v 1)) / D
        have hvn : v n = (α • (v 0 -ᵥ (0 : V3)) + β • (v 1 -ᵥ (0 : V3))) +ᵥ (0 : V3) := by
          have hinv := congrArg (D⁻¹ • ·) hcr
          simp only [smul_smul, smul_add, inv_mul_cancel₀ hD.ne', one_smul] at hinv
          simpa only [α, β, div_eq_inv_mul, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] using hinv
        rw [hvn]
        have h0m : (0 : V3) ∈ affineSpan ℝ ({(0 : V3), v 0, v 1} : Set V3) := subset_affineSpan ℝ _ (by simp)
        have h1m : v 0 ∈ affineSpan ℝ ({(0 : V3), v 0, v 1} : Set V3) := subset_affineSpan ℝ _ (by simp)
        have h2m : v 1 ∈ affineSpan ℝ ({(0 : V3), v 0, v 1} : Set V3) := subset_affineSpan ℝ _ (by simp)
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h1m h0m))
            (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction h2m h0m))) h0m
      refine FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT hcl hedge
        ⟨(affineSpan ℝ ({(0 : V3), v 0, v 1} : Set V3) : Set V3), ⟨0, v 0, v 1, hnc01, rfl⟩,
          subset_affineSpan ℝ _ (by simp), hVsub⟩ ?_
      intro x hx
      have hpos : 0 < interiorAngle1_p2 0 FF x := INTERIOR_ANGLE1_POS h2 hx
      have hle : interiorAngle1_p2 0 FF x ≤ Real.pi := by
        have hcl2 : convexLocalFan_p2 V E FF := by
          refine ⟨h2, fun d hd => ?_⟩
          refine ⟨?_, ?_⟩
          · show azimInFan_p2 d E ≤ Real.pi
            rw [show azimInFan_p2 d E = azimInFan_p3 d E from rfl, ← azimInFan_eq_azimInFan_p3 hfan (hsubFF hd)]
            exact (hcl.2 d hd).1
          · show V ⊆ wedgeInFanGe_p2 d E
            rw [show wedgeInFanGe_p2 d E = wedgeInFanGe_p3 d E from rfl,
              ← wedgeInFanGe_eq_wedgeInFanGe_p3 hfan (hsubFF hd)]
            exact (hcl.2 d hd).2
        have h_inangle : interiorAngle1_p2 0 FF x = azimInFan_p2 (x, rhoNode1_p2 FF x) E := by
          have hpro := LOCAL_FAN_RHO_NODE_PROS2 h2
          have hdart : (x, rhoNode1_p2 FF x) ∈ FF := hpro.2 x hx
          obtain ⟨vv, hvv, hrv⟩ := EXISTS_INVERSE_OF_V h2 hx
          have hEE : EE_p2 x E = {rhoNode1_p2 FF x, vv} := LOFA_IMP_EE_TWO_ELMS h2 hvv hrv
          have hcyc : azimCycle_p2 (EE_p2 x E) 0 x (rhoNode1_p2 FF x) = vv := by
            rw [hEE]
            exact AZIM_CYCLE_TWO_POINT_SET (rhoNode1_p2 FF x) vv 0 x
          have hinj : Set.InjOn (rhoNode1_p2 FF) V :=
            (SELF_CYCLIC_IMP_BIJ (rhoNode1_p2 FF) V
              (fun y hy => (LOCAL_FAN_ORBIT_MAP_V h2 hy).symm)).2.1
          have hpre : (vv, x) ∈ FF := by rw [← hrv]; exact hpro.2 vv hvv
          have hivs : ivsRhoNode1_p2 FF x = vv := by
            refine RHO_NODE_INVERSE_POINT hpre fun ww hw => ?_
            have hx' : x = rhoNode1_p2 FF ww :=
              congrArg Prod.snd (hpro.1 (ww, x) hw)
            exact hinj (LOCAL_FAN_IMP_IN_V2 h2 hw).1 hvv (hx'.symm.trans hrv.symm)
          show azim 0 x (rhoNode1_p2 FF x) (ivsRhoNode1_p2 FF x)
              = azimInFan_p2 (x, rhoNode1_p2 FF x) E
          rw [hivs]
          have h2a : azimInFan_p2 (x, rhoNode1_p2 FF x) E
              = azim 0 x (rhoNode1_p2 FF x) vv := by
            rw [LOFA_DETERMINE_AZIM_IN_FA h2 hdart]
            exact congrArg (azim 0 (x, rhoNode1_p2 FF x).1 (x, rhoNode1_p2 FF x).2) hcyc
          rw [h2a]
        rw [h_inangle]
        exact (hcl2.2 (x, rhoNode1_p2 FF x) ((LOCAL_FAN_RHO_NODE_PROS h2).1 x hx)).1
      have hivsV : ivsRhoNode1_p2 FF x ∈ V := IVS_RHO_NODE1_IN_V hcl.1 hedge x hx
      have hcop : Coplanar ({(0 : V3), x, rhoNode1_p2 FF x, ivsRhoNode1_p2 FF x} : Set V3) := by
        refine ⟨0, v 0, v 1, fun y hy => ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact subset_affineSpan ℝ _ (by simp)
        · exact hVsub hx
        · exact hVsub ((LOCAL_FAN_IMP_IN_V2 h2 ((LOCAL_FAN_RHO_NODE_PROS h2).1 x hx)).2)
        · exact hVsub hivsV
      have hdot0 : dotV (crossV x (rhoNode1_p2 FF x)) (ivsRhoNode1_p2 FF x) = 0 := by
        rw [← dotV_eq_dotProduct, crossV_eq_crossProduct]
        exact (CROSS_DOT_COPLANAR (x := x) (y := rhoNode1_p2 FF x) (z := ivsRhoNode1_p2 FF x)).mpr hcop
      have hnc_a : ¬ Collinear3 (0 : V3) x (rhoNode1_p2 FF x) := LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hx
      have hnc_b : ¬ Collinear3 (0 : V3) x (ivsRhoNode1_p2 FF x) := by
        have hnc := LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hivsV
        have hri : rhoNode1_p2 FF (ivsRhoNode1_p2 FF x) = x :=
          ITER_RHO_IVS_IDD hcl.1 hedge x hx 1
        rw [hri] at hnc
        intro hcol; apply hnc
        have : ({(0 : V3), ivsRhoNode1_p2 FF x, x} : Set V3) = {0, x, ivsRhoNode1_p2 FF x} := by
          ext p; simp; tauto
        rwa [this]
      obtain ⟨t, -, hsin⟩ := JBDNJJB (u := x) (v := rhoNode1_p2 FF x) (w := ivsRhoNode1_p2 FF x) hnc_a hnc_b
      have hsin0 : Real.sin (interiorAngle1_p2 0 FF x) = 0 := by
        change Real.sin (azim 0 x (rhoNode1_p2 FF x) (ivsRhoNode1_p2 FF x)) = 0
        rw [hsin, ← crossV_eq_crossProduct, dotV_eq_dotProduct, hdot0, mul_zero]
      by_contra hne
      have hlt : interiorAngle1_p2 0 FF x < Real.pi := lt_of_le_of_ne hle hne
      linarith [Real.sin_pos_of_pos_of_lt_pi hpos hlt]
  · exact FAN_PERIMETER_LE_2PI_OF_CIRCULAR hcl hedge hcirc
  · exact FAN_PERIMETER_LE_2PI_OF_LUNAR hcl hedge hlun

end Kepler.Text.Local
