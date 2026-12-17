/-
Kepler.Text.Local.PolarFan.CircularLunar — Circular & lunar `fanPerimeter ≤ 2π`
branches extracted during `LocalAuto7.lean` retirement (B4b-Phase1).

HOL provenance: `scripts/local/polar_fan.hl:2272-2537`
(`FAN_PERIMETER_LE_2PI_OF_CIRCULAR`, `FAN_PERIMETER_LE_2PI_OF_LUNAR`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Text.Local.PolarFan.OrbitPerimeter

@[expose] public section

set_option maxHeartbeats 5000000
attribute [local instance 2000] instDecidableEqProd

namespace Kepler.Text

open Kepler.Geom Kepler.Text.Fan Set Classical

private theorem p9w_azimSpec_axis_smul {v w u w1 w2 : V3} {θ c : ℝ}
    (hc : 0 < c) (hu : u - v = c • (w - v))
    (hspec : AzimSpec v w w1 w2 θ) :
    AzimSpec v u w1 w2 θ := by
  obtain ⟨hθ0, hθ1, h1, h2, hframes⟩ := hspec
  refine ⟨hθ0, hθ1, h1 / c, h2 / c, ?_⟩
  intro e1 e2 e3 he hax hu_ne
  have hcne : c ≠ 0 := ne_of_gt hc
  have hwv : w ≠ v := by
    intro hwv
    apply hu_ne
    have hzero : u - v = 0 := by rw [hu, hwv, sub_self, smul_zero]
    exact sub_eq_zero.mp hzero
  have hwv_eq : (w - v : V3) = (c⁻¹ * dist u v) • e3 := by
    have hthis : c • (w - v) = dist u v • e3 := by rw [← hu, hax]
    calc (w - v : V3) = c⁻¹ • (c • (w - v)) := by
          rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
      _ = c⁻¹ • (dist u v • e3) := by rw [hthis]
      _ = (c⁻¹ * dist u v) • e3 := by rw [smul_smul]
  have hdist : dist w v = c⁻¹ * dist u v := by
    rw [dist_eq_norm, hwv_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) dist_nonneg)]
    have he3 : ‖e3‖ = 1 := by
      have hsq : ‖e3‖ ^ 2 = 1 := by rw [norm_sq_eq_dot, he.2.2.1]
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · exfalso; linarith [norm_nonneg e3, h]
    rw [he3, mul_one]
  have hwv_hax : (w - v : V3) = dist w v • e3 := by rw [hwv_eq, hdist]
  obtain ⟨ψ, r1, r2, hrep1, hrep2, hr1, hr2⟩ := hframes e1 e2 e3 he hwv_hax hwv
  refine ⟨ψ, r1, r2, ?_, ?_, hr1, hr2⟩
  · rw [hrep1, hu, smul_smul, div_mul_cancel₀ _ hcne]
  · rw [hrep2, hu, smul_smul, div_mul_cancel₀ _ hcne]

private theorem p9w_collinear3_axis_smul {e z : V3} {a : ℝ} (ha : a ≠ 0)
    (hw : e ≠ 0) : Collinear3 0 (a • e) z ↔ Collinear3 0 e z := by
  constructor
  · intro hcol
    by_cases hwz : z = 0
    · rw [hwz]
      exact p7w_col_131 0 e
    · obtain ⟨t, ht⟩ := (collinear3_iff_smul (v := 0) (w := a • e) (w1 := z)
        (smul_ne_zero ha hw)).mp hcol
      exact (collinear3_iff_smul (v := 0) (w := e) (w1 := z) hw).mpr
        ⟨t * a, by simp only [ht, sub_zero, smul_smul]⟩
  · intro hcol
    by_cases hwz : z = 0
    · rw [hwz]
      exact p7w_col_131 0 (a • e)
    · obtain ⟨t, ht⟩ := (collinear3_iff_smul (v := 0) (w := e) (w1 := z) hw).mp hcol
      exact (collinear3_iff_smul (v := 0) (w := a • e) (w1 := z)
        (smul_ne_zero ha hw)).mpr
        ⟨t / a, by simp only [ht, sub_zero, smul_smul, div_mul_cancel₀ _ ha]⟩

private theorem p9w_azim_axis_smul {e u w1 w2 : V3} {a : ℝ} (ha : 0 < a)
    (hu : u = a • e) : azim 0 u w1 w2 = azim 0 e w1 w2 := by
  have hcne : a ≠ 0 := ne_of_gt ha
  have hct : ∀ z : V3, Collinear3 0 u z ↔ Collinear3 0 e z := by
    intro z
    by_cases hw : e = 0
    · subst hw
      have hu0 : u = 0 := by rw [hu, smul_zero]
      subst hu0
      exact Iff.rfl
    · rw [hu]
      exact p9w_collinear3_axis_smul hcne hw
  by_cases h1c : Collinear3 0 e w1
  · have h1u : Collinear3 0 u w1 := (hct w1).mpr h1c
    unfold azim
    rw [if_pos (Or.inl h1u), if_pos (Or.inl h1c)]
  · by_cases h2c : Collinear3 0 e w2
    · have h2u : Collinear3 0 u w2 := (hct w2).mpr h2c
      unfold azim
      rw [if_pos (Or.inr h2u), if_pos (Or.inr h2c)]
    · have hn1 : ¬ Collinear3 0 u w1 := fun hcon => h1c ((hct w1).mp hcon)
      have hn2 : ¬ Collinear3 0 u w2 := fun hcon => h2c ((hct w2).mp hcon)
      have hspecE : AzimSpec 0 e w1 w2 (azim 0 e w1 w2) := by
        have hnd : ¬ (Collinear3 0 e w1 ∨ Collinear3 0 e w2) := by tauto
        unfold azim
        rw [if_neg hnd]
        exact Classical.epsilon_spec (azimSpec_exists h1c h2c)
      exact azim_eq_of_spec hn1 hn2
        (p9w_azimSpec_axis_smul ha (by rw [hu, sub_zero, sub_zero]) hspecE)

private theorem p9w_smul_mem_affineSpan_zero (a : V3) (c : ℝ) :
    c • a ∈ affineSpan ℝ ({0, a} : Set V3) := by
  show c • a ∈ (affineSpan ℝ (insert 0 ({a} : Set V3)) : Set V3)
  rw [affineSpan_insert_zero]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton a))

private theorem p9w_notCollinear3_of_cyclicSet {W : Set V3} {e x : V3}
    (hcy : cyclicSet_p3 W 0 e) (hx : x ∈ W) : ¬ Collinear3 0 e x := by
  intro hcol
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := e) (w1 := x)
    (Ne.symm hcy.1)).mp hcol
  have hxm : x ∈ affineSpan ℝ ({0, e} : Set V3) := by
    have h1 : x - 0 = c • (e - 0) := hc
    simp only [sub_zero] at h1
    rw [h1]
    exact p9w_smul_mem_affineSpan_zero e c
  have hmem : x ∈ W ∩ (affineSpan ℝ ({0, e} : Set V3) : Set V3) := Set.mem_inter hx hxm
  have hmem2 : x ∈ (∅ : Set V3) := hcy.2.2.2 ▸ hmem
  exact absurd hmem2 (by simp)

private theorem p9w_coe_addP (a b : V3) :
    ((a + b : V3) : Fin 3 → ℝ) = ((a : V3) : Fin 3 → ℝ) + ((b : V3) : Fin 3 → ℝ) := rfl

private theorem p9w_azim_zero_render {ax a x : V3} (ha0 : a ≠ (0:V3))
    (hnc : ¬ Collinear3 0 ax a) (hncx : ¬ Collinear3 0 ax x)
    (h : azim 0 ax a x = 0) :
    ∃ e c : ℝ, 0 < c ∧ x - 0 = e • (ax - 0) + c • (a - 0) := by
  obtain ⟨c, hc, e, he⟩ :=
    (affGt_pair_iff (v0 := (0:V3)) (v1 := ax) (x := a) (y := x)
      (fun hz => hnc (by rw [hz]; exact collinear3_of_eq rfl))
      ha0 (fun hz => hnc (by rw [hz]; exact collinear3_pair_right rfl))).mp
    ((azim_eq_zero_iff_alt (v0 := (0:V3)) (v1 := ax) (w := a) (x := x) hnc hncx).mp h)
  exact ⟨e, c, hc, by rw [he]; exact add_comm _ _⟩

/-- Exact `ℝ³` vector identity:
`(a · a)((b × c) · d) - ((b × c) · a)(a · d) = (a · b)((a × c) · d) - (a · c)((a × b) · d)`. -/
private theorem dot_cross_ortho_id (a b c d : Fin 3 → ℝ) :
    (a ⬝ᵥ a) * (crossProduct b c ⬝ᵥ d) - (crossProduct b c ⬝ᵥ a) * (a ⬝ᵥ d) =
      (a ⬝ᵥ b) * (crossProduct a c ⬝ᵥ d) - (a ⬝ᵥ c) * (crossProduct a b ⬝ᵥ d) := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three]
  ring

/-- Standalone planar KCHMAMG core (decoupled from retired `LA35/KchmamgAsm`):
given a `localFan_p2` whose vertices lie in a plane `P` through `0`, produces
a normal axis `e ⊥ P` with `cyclicSet_p3 V 0 e` and `azim 0 e v (ρ v) = arcV 0 v (ρ v) < π`. -/
private theorem kchmamg_of_planar {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF)
    (hplane : ∃ P : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        P = affineSpan ℝ ({u, v, w} : Set V3)) ∧ (0:V3) ∈ P ∧ V ⊆ P) :
    ∃ A : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        A = affineSpan ℝ ({u, v, w} : Set V3)) ∧
      (0 : V3) ∈ A ∧ V ⊆ A ∧
      ∃ e : V3,
        (∀ x ∈ A, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0) ∧
        cyclicSet_p3 V 0 e ∧
        ∀ v ∈ V,
          azimCycle_p2 V 0 e v = rhoNode1_p2 FF v ∧
            azim 0 e v (rhoNode1_p2 FF v) = dihV 0 e v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) = arcV 0 v (rhoNode1_p2 FF v) ∧
            azim 0 e v (rhoNode1_p2 FF v) < Real.pi := by
  obtain ⟨P, ⟨uP, vP, wP, hncP, hdefP⟩, h0P, hVP⟩ := hplane
  have hP2 : plane_p2 P := ⟨uP, vP, wP, hncP, hdefP⟩
  have ⟨H, _, _, _, _, _, ⟨z0, _, hFFz⟩, _⟩ := h2
  have hd0 : z0 ∈ FF := by rw [hFFz]; exact ⟨0, rfl⟩
  set p : V3 := z0.1
  have hp : p ∈ V := (WRGCVDR_BIJ h2).1 hd0
  set q : V3 := rhoNode1_p2 FF p
  have hq : q ∈ V := LOFA_IN_V_SO_DO_RHO_NODE_V h2 hp
  have hnc : ¬ Collinear ℝ ({(0:V3), p, q} : Set V3) := LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hp
  set e : V3 := WithLp.toLp 2 (crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ))
  have hecoe : ((e : V3) : Fin 3 → ℝ) = crossProduct ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ) := rfl
  have hne0 : e ≠ 0 := by
    intro hcon
    exact hnc (COLLINEAR_CROSS_0.mpr (by simpa [sub_zero, e] using hcon))
  have h2e : (0:ℝ) < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
    have hn : (0:ℝ) < ‖e‖ := norm_pos_iff.mpr hne0
    have h2' : (0:ℝ) < ‖e‖ ^ 2 := by positivity
    rwa [norm_sq_eq_dot, p7w_dot_coe] at h2'
  -- Normal vector to plane P = affineSpan ℝ {uP, vP, wP}
  set n : Fin 3 → ℝ := crossProduct ((vP - uP : V3) : Fin 3 → ℝ) ((wP - uP : V3) : Fin 3 → ℝ)
  have hn0 : n ≠ 0 := by
    intro hcon
    have h0 : (WithLp.toLp 2 n : V3) = 0 := by rw [hcon]; rfl
    exact hncP (COLLINEAR_CROSS_0.mpr h0)
  have hnn : (0:ℝ) < n ⬝ᵥ n := by
    have hne_lp : (WithLp.toLp 2 n : V3) ≠ 0 := fun h => hn0 (congrArg (fun x : V3 => (x : Fin 3 → ℝ)) h)
    have hn' : (0:ℝ) < ‖(WithLp.toLp 2 n : V3)‖ ^ 2 := by
      have := norm_pos_iff.mpr hne_lp; positivity
    rwa [norm_sq_eq_dot, p7w_dot_coe] at hn'
  -- Every point x ∈ P satisfies n ⬝ᵥ (x - uP) = 0, hence (since 0 ∈ P) n ⬝ᵥ x = 0
  have hn_sub : ∀ x ∈ P, n ⬝ᵥ ((x - uP : V3) : Fin 3 → ℝ) = 0 := by
    let f : V3 →ₗ[ℝ] ℝ :=
      { toFun := fun y => n ⬝ᵥ ((y : V3) : Fin 3 → ℝ)
        map_add' := fun a b => dotProduct_add _ _ _
        map_smul' := fun c a => by simp [dotProduct_smul] }
    let S : AffineSubspace ℝ V3 := AffineSubspace.mk' uP (LinearMap.ker f)
    have hsubS : affineSpan ℝ ({uP, vP, wP} : Set V3) ≤ S := by
      rw [affineSpan_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      change f (y -ᵥ uP) = 0
      rcases hy with hy | hy | hy
      · rw [hy]; simp [f, n]
      · rw [hy]; show n ⬝ᵥ ((vP - uP : V3) : Fin 3 → ℝ) = 0
        exact (dotProduct_comm _ _).trans (dot_self_cross _ _)
      · rw [hy]; show n ⬝ᵥ ((wP - uP : V3) : Fin 3 → ℝ) = 0
        exact (dotProduct_comm _ _).trans (dot_cross_self _ _)
    intro x hx
    rw [hdefP] at hx
    exact hsubS hx
  have hn_zero : ∀ x ∈ P, n ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 := by
    intro x hx
    have h1 := hn_sub x hx
    have h0 := hn_sub 0 h0P
    have h1' : n ⬝ᵥ ((x : V3) : Fin 3 → ℝ) - n ⬝ᵥ ((uP : V3) : Fin 3 → ℝ) = 0 := by
      simpa [coe_subP, dotProduct_sub] using h1
    have h0' : -(n ⬝ᵥ ((uP : V3) : Fin 3 → ℝ)) = 0 := by
      simpa [coe_subP, coe_zeroV, dotProduct_sub] using h0
    linarith
  have hdotA : ∀ x ∈ P, ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((x : V3) : Fin 3 → ℝ) = 0 := by
    intro x hx
    have hnp := hn_zero p (hVP hp)
    have hnq := hn_zero q (hVP hq)
    have hnx := hn_zero x hx
    have hid := dot_cross_ortho_id n ((p : V3) : Fin 3 → ℝ) ((q : V3) : Fin 3 → ℝ) ((x : V3) : Fin 3 → ℝ)
    rw [hnp, hnq, hnx] at hid
    simp only [zero_mul, mul_zero, sub_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (ne_of_gt hnn)
  have hVset : {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} = V :=
    LOOP_SET_DETER_FIRTS_ELMS (f := rhoNode1_p2 FF) (V := V)
      (fun y hy => LOCAL_FAN_ORBIT_MAP_V h2 hy) p hp
  have hiterC : (rhoNode1_p2 FF)^[V.ncard] p ∈ V :=
    LOCAL_FAN_ORBIT_MAP_VITER h2 hp _
  have hUinsert : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard}
      = insert ((rhoNode1_p2 FF)^[V.ncard] p)
        {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases Nat.lt_or_ge m V.ncard with h | h
      · exact Or.inr ⟨m, h, rfl⟩
      · exact Or.inl (by rw [show m = V.ncard by omega])
    · rintro (hz | ⟨m, hm, hzn⟩)
      · exact ⟨V.ncard, by omega, hz.symm⟩
      · exact ⟨m, by omega, hzn⟩
  have hU : {(rhoNode1_p2 FF)^[n0] p | n0 ≤ V.ncard} = V := by
    rw [hUinsert, hVset, Set.insert_eq_of_mem hiterC]
  obtain ⟨hcyc, hpos, hcycaz, -⟩ := KOMWBWC (v := p) (l := V.ncard) (U := V)
    (P := P) (e := e) (ls := q) h2 hp hU hP2 h0P hVP rfl
  refine ⟨P, ⟨uP, vP, wP, hncP, hdefP⟩, h0P, hVP, e, hdotA, hcyc, ?_⟩
  intro z hzV
  have hncE : ∀ y ∈ V, ¬ Collinear3 0 e y := by
    intro y hy hc2
    refine CYCLIC_SET_IMP_NOT_COLLINEAR hcyc y hy ?_
    have hset : ({y, (0:V3), e} : Set V3) = {(0:V3), e, y} := by ext a; simp; tauto
    show Collinear ℝ ({y, (0:V3), e} : Set V3)
    rw [hset]; exact hc2
  have hzV' : z ∈ {(rhoNode1_p2 FF)^[n0] p | n0 < V.ncard} := hVset.symm ▸ hzV
  obtain ⟨m, hm, hzm⟩ := hzV'
  have hrz : rhoNode1_p2 FF z = (rhoNode1_p2 FF)^[m + 1] p := by
    rw [Function.iterate_succ_apply', ← hzm]
  have hmix : 0 < (WithLp.toLp 2 (crossProduct ((e : V3) : Fin 3 → ℝ)
      ((z : V3) : Fin 3 → ℝ)) : V3) ⬝ᵥ (rhoNode1_p2 FF z : V3) := by
    show crossProduct ((e : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) ⬝ᵥ
      ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) > 0
    have hcyc_dot : crossProduct ((e : V3) : Fin 3 → ℝ) ((z : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) =
        crossProduct ((z : V3) : Fin 3 → ℝ) ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) ⬝ᵥ
        ((e : V3) : Fin 3 → ℝ) := by
      simp [dotProduct, cross_apply, Fin.sum_univ_three]
      ring
    rw [hcyc_dot, hrz, ← hzm]
    exact hpos m hm
  have hpair := MIXED_PROD_POS_IMP_RANGE_AZIM (u := e) (v := z)
    (w := rhoNode1_p2 FF z) (hncE z hzV)
    (hncE _ (LOFA_IN_V_SO_DO_RHO_NODE_V h2 hzV)) hmix
  refine ⟨hcycaz z m hzm.symm hm, ?_, ?_, hpair.2⟩
  · exact azim_dihv_same (hncE z hzV)
      (hncE _ (LOFA_IN_V_SO_DO_RHO_NODE_V h2 hzV)) hpair.2
  · have hve' : ((z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm]; exact hdotA z (hVP hzV)
    have hrve' : ((rhoNode1_p2 FF z : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm]; exact hdotA _ (hVP (LOFA_IN_V_SO_DO_RHO_NODE_V h2 hzV))
    rw [azim_dihv_same (hncE z hzV)
        (hncE _ (LOFA_IN_V_SO_DO_RHO_NODE_V h2 hzV)) hpair.2]
    unfold dihV
    simp only [sub_zero, hve', hrve', zero_smul, sub_zero]
    exact (WHEN_A_B_POS_ARCV_STABLE
      (a := ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ))
      (b := ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) h2e h2e).symm

theorem FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hplane : ∃ P : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        P = affineSpan ℝ ({u, v, w} : Set V3)) ∧ (0:V3) ∈ P ∧ V ⊆ P)
    (hint : ∀ v ∈ V, interiorAngle1 0 FF v = Real.pi) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  obtain ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩ := hcl.1
  have hcl' : LocalFan V E FF := ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl' hed
  have hEE2 : ∀ u ∈ V, (EE_p3 u E).ncard = 2 := fun u hu => hee u hu
  obtain ⟨A, hplaneA, h0A, hVA, e, heA, hcyc, hvc⟩ := kchmamg_of_planar h2 hplane
  obtain ⟨uP, vP, wP, hncP, hdefP⟩ := hplaneA
  have hP2 : plane_p2 A := ⟨uP, vP, wP, hncP, hdefP⟩
  -- base vertex from a dart
  obtain ⟨d0, hd0⟩ : FF.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (LOCAL_FAN_NOT_EMPTY_FF ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩)
  have hv0 : d0.1 ∈ V := (WRGCVDR_BIJ h2).1 hd0
  have hv0cl := hvc d0.1 hv0
  have hmem : ∀ i : ℕ, (rhoNode1 FF)^[i] d0.1 ∈ V := w6a_iter_rho_mem h2 hv0
  -- non-collinearity of {0, e, z} for all z ∈ V
  have hncE : ∀ z ∈ V, ¬ Collinear ℝ ({(0:V3), e, z} : Set V3) :=
    fun z hz => p9w_notCollinear3_of_cyclicSet hcyc hz
  have he0 : e ≠ 0 := by
    intro hz
    refine hncE (rhoNode1 FF d0.1) (hmem 1) ?_
    subst hz
    exact collinear3_of_eq (v := 0) (w := 0) rfl
  -- azim at the base vertex is strictly positive (render route: azim = 0 would
  -- put ρv0 in span{e, v0} with zero e-component, hence ρv0 ∥ v0 — CHARACTER2)
  have hv0ne : d0.1 ≠ 0 := fun hz =>
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv0 (by rw [hz]; exact collinear3_of_eq rfl)
  have hpos : 0 < azim 0 e d0.1 (rhoNode1 FF d0.1) := by
    refine lt_of_le_of_ne (azim_nonneg 0 e d0.1 (rhoNode1 FF d0.1)) (Ne.symm ?_)
    intro hz0
    obtain ⟨e', c', hc'0, hx'⟩ :=
      p9w_azim_zero_render (ax := e) (a := d0.1) (x := rhoNode1 FF d0.1) hv0ne
        (hncE d0.1 hv0) (hncE (rhoNode1 FF d0.1) (hmem 1)) hz0
    have hx'' : rhoNode1 FF d0.1 = e' • e + c' • d0.1 := by
      simpa using hx'
    have hdot : ((rhoNode1 FF d0.1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm]
      exact heA _ (hVA (hmem 1))
    have hdotv : ((d0.1 : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) = 0 := by
      rw [dotProduct_comm]
      exact heA _ (hVA hv0)
    have hcongr : e' * (((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) = 0 := by
      have h := congrArg
        (fun w : V3 => ((w : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ)) hx''
      simp only [p9w_coe_addP, coe_smulP, add_dotProduct, smul_dotP] at h
      rw [hdot, hdotv, mul_zero, add_zero] at h
      exact h.symm
    have hee : (0:ℝ) < ((e : V3) : Fin 3 → ℝ) ⬝ᵥ ((e : V3) : Fin 3 → ℝ) := by
      have hn : (0:ℝ) < ‖e‖ := norm_pos_iff.mpr he0
      have h2' : (0:ℝ) < ‖e‖ ^ 2 := by positivity
      rwa [norm_sq_eq_dot, p7w_dot_coe] at h2'
    have he'0 : e' = 0 := by
      rcases mul_eq_zero.mp hcongr with h | h
      · exact h
      · linarith [hee, h]
    have hpar : rhoNode1 FF d0.1 = c' • d0.1 := by
      rw [he'0] at hx''
      simpa using hx''
    exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hv0
      ((collinear3_iff_smul (v := 0) (w := d0.1) (w1 := rhoNode1 FF d0.1) hv0ne).mpr
        ⟨c', by rw [hpar, sub_zero, sub_zero]⟩)
  -- the rho orbit axis equals a positive multiple of the KCHMAMG axis
  obtain ⟨a, ha0, hcpl⟩ :=
    CROSS_POSITIVE_MULTIPLE_AZIM_AXIS he0
      (by rw [p7w_dot_coe]; exact heA d0.1 (hVA hv0))
      (by rw [p7w_dot_coe]; exact heA _ (hVA (hmem 1)))
      hpos hv0cl.2.2.2
  -- transport non-collinearity to the cross axis
  have hcnc : ∀ z ∈ V,
      ¬ Collinear ℝ ({(0:V3), cross3 d0.1 (rhoNode1 FF d0.1), z} : Set V3) :=
    fun z hz hcon =>
      hncE z hz ((p9w_collinear3_axis_smul (ne_of_gt ha0) he0).mp (hcpl ▸ hcon))
  -- cross3 as the RHO_NODE1_MONO axis (WithLp transport)
  have hcroe : (WithLp.toLp 2 (crossProduct ((d0.1 : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF d0.1 : V3) : Fin 3 → ℝ)) : V3)
      = cross3 d0.1 (rhoNode1 FF d0.1) := by
    refine p7w_v3_eq ?_
    rw [coe_toLp, coe_cross3P]
    rfl
  set g : ℕ → V3 := fun i => (rhoNode1 FF)^[i] d0.1 with hge
  have hge2 : 2 ≤ V.ncard := by
    have hge3 := LOCAL_FAN_NOT_CARD_FF_GE_2 hcl'
    rw [LOFA_IMP_CARD_FF_V_EQ h2] at hge3
    exact hge3
  have hncard : (V.ncard - 1 : ℕ) + 1 = V.ncard := by omega
  have hper : ∀ n : ℕ, (rhoNode1 FF)^[n + V.ncard] d0.1 = (rhoNode1 FF)^[n] d0.1 := by
    intro n
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact p7w3_period_all (rhoNode1 FF) (w6a_iter_rho_card h2 hv0) n
  -- orbit monotonicity around the cross axis (LA5 real)
  have hmono := RHO_NODE1_MONO_WITH_AZIM h2 hv0
    (l := V.ncard - 1)
    (U := {(rhoNode1_p2 FF)^[n] d0.1 | n ≤ V.ncard - 1})
    (rfl) hP2 h0A
    (fun z hz => by
      obtain ⟨n, hn, rfl⟩ := hz
      exact hVA (hmem n))
    hcroe
  -- ORDER_AZIM_SUM2Pi_0 instance
  have hsum := ORDER_AZIM_SUM2Pi_0
    (x := 0) (y := cross3 d0.1 (rhoNode1 FF d0.1)) (z := d0.1) (n := V.ncard - 1)
    (g := g)
    (by exact hcnc d0.1 hv0)
    (fun i hi => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hi
      exact hcnc (g i) (hmem i))
    (by show (rhoNode1 FF)^[((V.ncard - 1 : ℕ) + 1)] d0.1 = (rhoNode1 FF)^[0] d0.1
        rw [hncard]
        have h0 := hper 0
        rwa [Nat.zero_add] at h0)
    (by omega)
    (fun j hj k hk hjk => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hj hk
      exact hmono j k hjk (by omega) (by omega))
  -- the perimeter sum rewrites into the ORDER sum pointwise
  refine le_of_eq ?_
  rw [FAN_PERIMETER_INVARIANT ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩ hed d0.1 hv0,
    LOFA_IMP_CARD_FF_V_EQ h2]
  have hIco : (Finset.Ico 0 ((V.ncard - 1 : ℕ) + 1) : Finset ℕ)
      = Finset.range ((V.ncard - 1 : ℕ) + 1) := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_range]
    omega
  rw [hIco] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
  rw [p9w_azim_axis_smul ha0 hcpl]
  simp only [hge]
  rw [Function.iterate_succ_apply']
  exact (hvc ((rhoNode1 FF)^[i] d0.1) (hmem i)).2.2.1.symm

private theorem p10w_coe_addP (a b : V3) :
    ((a + b : V3) : Fin 3 → ℝ) = ((a : V3) : Fin 3 → ℝ) + ((b : V3) : Fin 3 → ℝ) := rfl

private theorem p10w_sum_range_telescope (f : ℕ → ℝ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (f (k + 1) - f k)) = f n - f 0
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, p10w_sum_range_telescope f n]
    ring

private theorem p10w_half_sum {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (h2 : localFan_p2 V E FF) {b e : V3} (hb : b ∈ V) {p : ℕ} (hp0 : 0 < p)
    (hpV : p < V.ncard) (hend : (rhoNode1 FF)^[p] b = e)
    (hcol : Collinear ℝ ({(0:V3), b, e} : Set V3))
    (hperp : ∀ k : ℕ, k ≤ p →
      (cross3 b (rhoNode1 FF b)) ⬝ᵥ ((rhoNode1 FF)^[k] b) = 0)
    (hplane : ∀ k : ℕ, k ≤ p →
      (rhoNode1 FF)^[k] b ∈ affineSpan ℝ ({(0:V3), b, rhoNode1 FF b} : Set V3)) :
    (∑ k ∈ Finset.range p,
        arcV (0:V3) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b)) ≤ Real.pi := by
  have hmem : ∀ k : ℕ, (rhoNode1 FF)^[k] b ∈ V := w6a_iter_rho_mem h2 hb
  have hnc0 : ¬ Collinear ℝ ({(0:V3), b, rhoNode1 FF b} : Set V3) :=
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hb
  have haxtolp : (WithLp.toLp 2 (crossProduct ((b : V3) : Fin 3 → ℝ)
      ((rhoNode1_p2 FF b : V3) : Fin 3 → ℝ)) : V3) = cross3 b (rhoNode1 FF b) := by
    refine p7w_v3_eq ?_
    rw [coe_toLp, coe_cross3P]
    rfl
  have haxne : cross3 b (rhoNode1 FF b) ≠ 0 := by
    intro hz
    refine hnc0 (COLLINEAR_CROSS_0.mpr ?_)
    have hcoe : (WithLp.toLp 2 (crossProduct ((b - 0 : V3) : Fin 3 → ℝ)
        ((rhoNode1 FF b - 0 : V3) : Fin 3 → ℝ)) : V3) = cross3 b (rhoNode1 FF b) := by
      refine p7w_v3_eq ?_
      rw [coe_toLp, coe_subP, coe_subP, coe_zeroV, sub_zero, sub_zero, coe_cross3P]
    rw [hcoe, hz]
  -- per-term non-collinearity {0, axis, orbit point}
  have hcnc : ∀ k : ℕ, k ≤ p →
      ¬ Collinear3 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) := by
    intro k hk hcon
    obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := cross3 b (rhoNode1 FF b))
      (w1 := (rhoNode1 FF)^[k] b) haxne).mp hcon
    have hx : (rhoNode1 FF)^[k] b = c • cross3 b (rhoNode1 FF b) := by
      have hc' := hc
      rw [sub_zero, sub_zero] at hc'
      exact hc'
    have hd : c * ((cross3 b (rhoNode1 FF b)) ⬝ᵥ (cross3 b (rhoNode1 FF b))) = 0 := by
      have h := hperp k hk
      rw [hx] at h
      rw [p7w_dot_coe, p7w_dot_coe, coe_smulP, dotProduct_smul] at h
      rw [p7w_dot_coe]
      exact h
    have haxax : (0:ℝ) < (cross3 b (rhoNode1 FF b)) ⬝ᵥ (cross3 b (rhoNode1 FF b)) := by
      have hn : (0:ℝ) < ‖cross3 b (rhoNode1 FF b)‖ := norm_pos_iff.mpr haxne
      have h2' : (0:ℝ) < ‖cross3 b (rhoNode1 FF b)‖ ^ 2 := by positivity
      rwa [norm_sq_eq_dot] at h2'
    have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hd with h | h
      · exact h
      · exact absurd h (ne_of_gt haxax)
    have hx0 : (rhoNode1 FF)^[k] b = 0 := by rw [hx, hc0, zero_smul]
    exact LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 (hmem k)
      (by rw [hx0]; exact collinear3_of_eq rfl)
  -- orbit monotonicity around the cross axis (LA5 real)
  have hP2p : plane_p2 (affineSpan ℝ ({(0:V3), b, rhoNode1 FF b} : Set V3)) :=
    ⟨0, b, rhoNode1 FF b, hnc0, rfl⟩
  have h0p : (0:V3) ∈ affineSpan ℝ ({(0:V3), b, rhoNode1 FF b} : Set V3) :=
    subset_affineSpan ℝ ({0, b, rhoNode1 FF b} : Set V3) (Set.mem_insert _ _)
  have hmemb : ∀ z ∈ {(rhoNode1_p2 FF)^[n'] b | n' ≤ p},
      z ∈ affineSpan ℝ ({(0:V3), b, rhoNode1 FF b} : Set V3) := by
    intro z hz
    obtain ⟨n', hn', rfl⟩ := hz
    exact hplane n' hn'
  have hmono := RHO_NODE1_MONO_WITH_AZIM h2 hb
    (l := p) (U := {(rhoNode1_p2 FF)^[n'] b | n' ≤ p}) (rfl) hP2p h0p hmemb haxtolp
  set A : ℕ → ℝ := fun k => azim 0 (cross3 b (rhoNode1 FF b)) b ((rhoNode1 FF)^[k] b) with hA
  have hAend : A p = azim 0 (cross3 b (rhoNode1 FF b)) b e := by
    simp only [hA, hend]
  have hA0 : A 0 = 0 := by
    simp only [hA, Function.iterate_zero_apply, azim_self]
  have hAendle : azim 0 (cross3 b (rhoNode1 FF b)) b e ≤ Real.pi := by
    rcases COLLINEAR_AZIM_0_OR_PI 0 (cross3 b (rhoNode1 FF b)) b e hcol with h | h
    · exact le_trans (le_of_eq h) (le_of_lt Real.pi_pos)
    · exact le_of_eq h
  have hAendA : A p ≤ Real.pi := by
    simp only [hA]
    rw [hend]
    exact hAendle
  -- per-term difference identity: azim(ρ^k → ρ^(k+1)) = A(k+1) - A(k)
  have hdiff : ∀ k, k < p →
      azim 0 (cross3 b (rhoNode1 FF b)) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b)
        = A (k + 1) - A k := by
    intro k hk
    have hsum4 := sum4_azim_fan (x := (0:V3)) (v := cross3 b (rhoNode1 FF b)) (u := b)
      (w1 := (rhoNode1 FF)^[k] b) (w2 := (rhoNode1 FF)^[k + 1] b)
      haxne (hcnc 0 (by omega))
      (hcnc k (by omega))
      (hcnc (k + 1) (by omega))
      (by
        rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · rw [hk0, Function.iterate_zero_apply, Function.iterate_one, azim_self]
          exact azim_nonneg _ _ _ _
        · exact (hmono k (k + 1) (by omega) (by omega) (by omega)).le)
    simp only [hA]
    linarith [hsum4]
  -- per-term arcV = A(k+1) - A(k) (AZIM_ARCV with the ≤π bound from monotonicity)
  have hterm : ∀ k, k < p →
      arcV (0:V3) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) = A (k + 1) - A k := by
    intro k hk
    have hpi : azim 0 (cross3 b (rhoNode1 FF b))
        ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b) ≤ Real.pi := by
      have hd := hdiff k hk
      have hAk : A (k + 1) ≤ Real.pi := by
        rcases Nat.lt_or_ge (k + 1) p with hlt | hge
        · exact le_trans (hmono (k + 1) p hlt hpV (le_refl p)).le hAendA
        · have heq : k + 1 = p := by omega
          rw [heq]
          exact hAendA
      have hAk0 : (0:ℝ) ≤ A k := azim_nonneg 0 _ b ((rhoNode1 FF)^[k] b)
      linarith [hd]
    have haeq := AZIM_ARCV (e := cross3 b (rhoNode1 FF b)) (u := (0:V3))
      (v := (rhoNode1 FF)^[k] b) (w := (rhoNode1 FF)^[k + 1] b)
      (by
        show ((cross3 b (rhoNode1 FF b) - 0 : V3) ⬝ᵥ ((rhoNode1 FF)^[k] b - 0 : V3)) = 0
        rw [sub_zero, sub_zero]
        exact hperp k (by omega))
      (by
        show ((cross3 b (rhoNode1 FF b) - 0 : V3)
          ⬝ᵥ ((rhoNode1 FF)^[k + 1] b - 0 : V3)) = 0
        rw [sub_zero, sub_zero]
        exact hperp (k + 1) (by omega))
      (hcnc k (by omega))
      (hcnc (k + 1) (by omega))
      hpi
    rw [← haeq]
    exact hdiff k hk
  calc (∑ k ∈ Finset.range p,
        arcV (0:V3) ((rhoNode1 FF)^[k] b) ((rhoNode1 FF)^[k + 1] b))
      = ∑ k ∈ Finset.range p, (A (k + 1) - A k) :=
        Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_range.mp hk)
    _ = A p - A 0 := p10w_sum_range_telescope A p
    _ = azim 0 (cross3 b (rhoNode1 FF b)) b e - 0 := by rw [hAend, hA0]
    _ ≤ Real.pi := by rw [sub_zero]; exact hAendle

theorem FAN_PERIMETER_LE_2PI_OF_LUNAR_STRUCT {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hvV : v ∈ V) (hwV : w ∈ V)
    (hcol : Collinear ℝ ({(0:V3), v, w} : Set V3))
    (m n : ℕ) (hn0 : 0 < n) (hm0 : 0 < m)
    (hmV : m < V.ncard) (hnV : n < V.ncard)
    (hvw : v = (rhoNode1 FF)^[n] w) (hwv : w = (rhoNode1 FF)^[m] v)
    (hperp1 : ∀ k : ℕ, k ≤ n →
      (cross3 w (rhoNode1 FF w)) ⬝ᵥ ((rhoNode1 FF)^[k] w) = 0)
    (hperp2 : ∀ k : ℕ, k ≤ m →
      (cross3 v (rhoNode1 FF v)) ⬝ᵥ ((rhoNode1 FF)^[k] v) = 0)
    (hplane1 : ∀ k : ℕ, k ≤ n →
      (rhoNode1 FF)^[k] w ∈ affineSpan ℝ ({(0:V3), w, rhoNode1 FF w} : Set V3))
    (hplane2 : ∀ k : ℕ, k ≤ m →
      (rhoNode1 FF)^[k] v ∈ affineSpan ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3)) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  obtain ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩ := hcl.1
  have hcl' : LocalFan V E FF := ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl' hed
  have hcardpos : 0 < V.ncard := by omega
  have hperw : (rhoNode1 FF)^[V.ncard] w = w := w6a_iter_rho_card h2 hwV
  have hpermn : (rhoNode1 FF)^[m + n] w = w := by
    rw [Function.iterate_add_apply, ← hvw, ← hwv]
  -- V.ncard divides m + n (minimal-period divisibility via the w6a orbit cycle)
  have hpdiv : V.ncard ∣ m + n := by
    have hmod : (rhoNode1 FF)^[(m + n) % V.ncard] w = w := by
      rw [← w6a_period_mod (rhoNode1 FF) hperw (m + n)]
      exact hpermn
    rcases Nat.eq_zero_or_pos ((m + n) % V.ncard) with h0 | hpos
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      obtain ⟨p', -, -, hdis, -, hcard_eq⟩ :=
        w6a_orbit_cycle (fun z hz => WRGCVDR_ORBIT h2 z hz) hwV
      have hlt : (m + n) % V.ncard < V.ncard := Nat.mod_lt _ hcardpos
      have hltp : (m + n) % V.ncard < p' := by
        rw [← hcard_eq]
        exact hlt
      exact (hdis 0 ((m + n) % V.ncard) hpos hltp)
        (by rw [Function.iterate_zero_apply]; exact hmod.symm)
  have hcard : V.ncard = m + n := by
    obtain ⟨q, hq⟩ := hpdiv
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with hq0 | hqpos
      · rw [hq0, mul_zero] at hq
        omega
      · exact hqpos
    have hqlt : q < 2 := by
      have hlt : V.ncard * q < V.ncard * 2 := by
        rw [← hq]
        omega
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hq1 : q = 1 := by omega
    rw [hq1, mul_one] at hq
    omega
  rw [FAN_PERIMETER_INVARIANT hcl' hed w hwV, LOFA_IMP_CARD_FF_V_EQ h2]
  rw [show (V.ncard - 1 : ℕ) + 1 = V.ncard from by omega, hcard]
  rw [Nat.add_comm m n]
  have hcol' : Collinear ℝ ({(0:V3), w, v} : Set V3) := by
    simpa [Set.pair_comm] using hcol
  have h1half := p10w_half_sum h2 hwV hn0 hnV hvw.symm hcol' hperp1 hplane1
  have h2half : (∑ i ∈ Finset.range m,
      arcV (0:V3) ((rhoNode1 FF)^[n + i] w) ((rhoNode1 FF)^[n + i + 1] w)) ≤ Real.pi := by
    have h := p10w_half_sum h2 hvV hm0 hmV hwv.symm hcol hperp2 hplane2
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (rhoNode1 FF)^[n + i] w = (rhoNode1 FF)^[i] v := by
      rw [Nat.add_comm n i, Function.iterate_add_apply, ← hvw]
    have h2' : (rhoNode1 FF)^[n + i + 1] w = (rhoNode1 FF)^[i + 1] v := by
      rw [show n + i + 1 = (i + 1) + n from by ring]
      rw [Function.iterate_add_apply, ← hvw]
    rw [h1, h2']
  calc (∑ i ∈ Finset.range (n + m),
        arcV (0:V3) ((rhoNode1 FF)^[i] w) ((rhoNode1 FF)^[i + 1] w))
      = (∑ i ∈ Finset.range n,
          arcV (0:V3) ((rhoNode1 FF)^[i] w) ((rhoNode1 FF)^[i + 1] w))
        + (∑ i ∈ Finset.range m,
            arcV (0:V3) ((rhoNode1 FF)^[n + i] w) ((rhoNode1 FF)^[n + i + 1] w)) :=
        Finset.sum_range_add _ n m
    _ ≤ Real.pi + Real.pi := add_le_add h1half h2half
    _ = 2 * Real.pi := by ring

private theorem p10w_affine_perp {a b x : V3}
    (hx : x ∈ affineSpan ℝ ({(0:V3), a, b} : Set V3)) :
    (cross3 a b) ⬝ᵥ x = 0 := by
  have hx' : x ∈ Submodule.span ℝ ({a, b} : Set V3) := by
    have h := affineSpan_subset_span (k := ℝ) hx
    rw [SetLike.mem_coe] at h
    rwa [show ({(0:V3), a, b} : Set V3) = insert 0 ({a, b} : Set V3) from rfl,
      Submodule.span_insert_zero] at h
  obtain ⟨α, β, hxab⟩ := Submodule.mem_span_pair.mp hx'
  rw [← hxab]
  rw [p7w_dot_coe, p10w_coe_addP, dotProduct_add, coe_smulP, coe_smulP,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have ha : ((cross3 a b : V3) : Fin 3 → ℝ) ⬝ᵥ ((a : V3) : Fin 3 → ℝ) = 0 := by
    rw [coe_cross3P, dotProduct_comm]
    exact dot_self_cross _ _
  have hb : ((cross3 a b : V3) : Fin 3 → ℝ) ⬝ᵥ ((b : V3) : Fin 3 → ℝ) = 0 := by
    rw [coe_cross3P, dotProduct_comm]
    exact dot_cross_self _ _
  rw [ha, hb, mul_zero, mul_zero, add_zero]

private theorem p10w_lunar_data {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧ m < V.ncard ∧ n < V.ncard ∧
      w = (rhoNode1 FF)^[m] v ∧ v = (rhoNode1 FF)^[n] w ∧
      ((fun l => (rhoNode1 FF)^[l] v) '' {l : ℕ | 0 < l ∧ l < m}) =
        (affGt ({0, v} : Set V3) ({rhoNode1 FF v} : Set V3) ∩ V) ∧
      ((fun l => (rhoNode1 FF)^[l] w) '' {l : ℕ | 0 < l ∧ l < n}) =
        (affGt ({0, v} : Set V3) ({ivsRhoNode1 FF v} : Set V3) ∩ V) := by
  obtain ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩ := hcl.1
  have hcl' : LocalFan V E FF := ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl' hed
  have hFFsub : FF ⊆ dart1OfFan V E := by
    rw [hFF0]
    exact (orbitMap_subset_of_permutesOn (hypermapOfFan 0 V E hfanL).faceMap_permutes hxd0).trans
      (p7w2_coe_darts hfanL).subset
  have hcv2 : convexLocalFan_p2 V E FF := by
    refine ⟨h2, fun x hx => ?_⟩
    obtain ⟨haz, hwedge⟩ := hcl.2 x hx
    have hxd : x ∈ dart1OfFan V E := hFFsub hx
    refine ⟨?_, ?_⟩
    · rw [show azimInFan_p2 x E = azimInFan_p3 x E from rfl,
        ← azimInFan_eq_azimInFan_p3 hfanL hxd]
      exact haz
    · rw [show wedgeInFanGe_p2 x E = wedgeInFanGe_p3 x E from rfl,
        ← wedgeInFanGe_eq_wedgeInFanGe_p3 hfanL hxd]
      exact hwedge
  have hk := HKIRPEP hcv2 hlun
  obtain ⟨-, -, -, -, hi, hj⟩ := hk
  obtain ⟨i, hiV, hi0, hi1, hiw, hiarc⟩ := hi
  obtain ⟨j, hjV, hj0, hj1, hjv, hjarc⟩ := hj
  exact ⟨i, j, by omega, by omega, hiV, hjV, hiw, hjv, hiarc, hjarc⟩

theorem LUNAR_VHALF_SLOTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ m : ℕ, 0 < m ∧ m < V.ncard ∧ w = (rhoNode1 FF)^[m] v ∧
      (∀ k : ℕ, k ≤ m →
        (rhoNode1 FF)^[k] v ∈ affineSpan ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3)) ∧
      (∀ k : ℕ, k ≤ m →
        (cross3 v (rhoNode1 FF v)) ⬝ᵥ ((rhoNode1 FF)^[k] v) = 0) := by
  obtain ⟨m, n, hm0, hn0, hmV, hnV, hwv, hvw, harc, -⟩ :=
    p10w_lunar_data hcl hed hlun
  have hvV : v ∈ V := hlun.2.1 (Set.mem_insert v ({w} : Set V3))
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl.1 hed
  have hvne : v ≠ 0 := fun hz =>
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hvV (by rw [hz]; exact collinear3_of_eq rfl)
  -- Lunar collinearity: w = c • v
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := v) (w1 := w) hvne).mp hlun.2.2.2
  have hcw : w = c • v := by
    have hc' := hc
    rw [sub_zero, sub_zero] at hc'
    exact hc'
  -- the plane membership at every orbit index k ≤ m
  have hpl : ∀ k : ℕ, k ≤ m →
      (rhoNode1 FF)^[k] v ∈ affineSpan ℝ ({(0:V3), v, rhoNode1 FF v} : Set V3) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, Function.iterate_zero_apply]
      exact subset_affineSpan ℝ _ (by simp)
    · rcases Nat.lt_or_ge k m with hlt | hge
      · -- interior: the arc equation + affGt ⊆ affineSpan
        have hmem : (rhoNode1 FF)^[k] v ∈ (affGt ({0, v} : Set V3)
            ({rhoNode1 FF v} : Set V3) ∩ V) := by
          rw [← harc]
          exact ⟨k, ⟨hkpos, hlt⟩, rfl⟩
        have hunion : (({0, v} : Set V3) ∪ ({rhoNode1 FF v} : Set V3))
            = ({(0:V3), v, rhoNode1 FF v} : Set V3) := by
          ext z
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have hres := AFF_GT_SUB_AFF_UNION ({0, v} : Set V3) ({rhoNode1 FF v} : Set V3) hmem.1
        rwa [hunion] at hres
      · -- endpoint k = m: w fills the plane through the Lunar line
        have hkm : k = m := by omega
        rw [hkm, ← hwv, hcw]
        exact affineSpan_mono ℝ
          (by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          (p9w_smul_mem_affineSpan_zero v c)
  refine ⟨m, hm0, hmV, hwv, hpl, fun k hk => ?_⟩
  exact p10w_affine_perp (a := v) (b := rhoNode1 FF v) (hpl k hk)

theorem LUNAR_WHALF_SLOTS {V : Set V3} {E : Set (Set V3)} {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    ∃ n : ℕ, 0 < n ∧ n < V.ncard ∧ v = (rhoNode1 FF)^[n] w ∧
      (∀ k : ℕ, k ≤ n →
        (rhoNode1 FF)^[k] w ∈ affineSpan ℝ ({(0:V3), w, rhoNode1 FF w} : Set V3)) ∧
      (∀ k : ℕ, k ≤ n →
        (cross3 w (rhoNode1 FF w)) ⬝ᵥ ((rhoNode1 FF)^[k] w) = 0) := by
  obtain ⟨m, n, hm0, hn0, hmV, hnV, hwv, hvw, -, harc2⟩ :=
    p10w_lunar_data hcl hed hlun
  -- p2-world convex fan + cone identity
  obtain ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩ := hcl.1
  have hcl' : LocalFan V E FF := ⟨hfanL, x0, hxd0, hFF0, hD, hee⟩
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl' hed
  have hFFsub : FF ⊆ dart1OfFan V E := by
    rw [hFF0]
    exact (orbitMap_subset_of_permutesOn (hypermapOfFan 0 V E hfanL).faceMap_permutes hxd0).trans
      (p7w2_coe_darts hfanL).subset
  have hcv2 : convexLocalFan_p2 V E FF := by
    refine ⟨h2, fun x hx => ?_⟩
    obtain ⟨haz, hwedge⟩ := hcl.2 x hx
    have hxd : x ∈ dart1OfFan V E := hFFsub hx
    refine ⟨?_, ?_⟩
    · rw [show azimInFan_p2 x E = azimInFan_p3 x E from rfl,
        ← azimInFan_eq_azimInFan_p3 hfanL hxd]
      exact haz
    · rw [show wedgeInFanGe_p2 x E = wedgeInFanGe_p3 x E from rfl,
        ← wedgeInFanGe_eq_wedgeInFanGe_p3 hfanL hxd]
      exact hwedge
  have hcone : affGt ({0, v} : Set V3) ({ivsRhoNode1 FF v} : Set V3)
      = affGt ({0, w} : Set V3) ({rhoNode1 FF w} : Set V3) :=
    (AFF_IVS_RHO_NODE_EQQ hcv2 hlun).symm
  have hwV : w ∈ V := hlun.2.1 (Set.mem_insert_of_mem v (Set.mem_singleton w))
  have hvV : v ∈ V := hlun.2.1 (Set.mem_insert v ({w} : Set V3))
  have hwne : w ≠ 0 := fun hz =>
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hwV (by rw [hz]; exact collinear3_of_eq rfl)
  have hvne : v ≠ 0 := fun hz =>
    LOCAL_FAN_CHARACTER_OF_RHO_NODE2 h2 hvV (by rw [hz]; exact collinear3_of_eq rfl)
  -- Lunar collinearity: w = c • v (v ≠ 0), hence v = c⁻¹ • w
  obtain ⟨c, hc⟩ := (collinear3_iff_smul (v := 0) (w := v) (w1 := w) hvne).mp hlun.2.2.2
  have hcw : w = c • v := by
    have hc' := hc
    rw [sub_zero, sub_zero] at hc'
    exact hc'
  have hcne : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hcw
    exact hwne hcw
  have hcv : v = c⁻¹ • w := by
    rw [hcw, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  have hpl : ∀ k : ℕ, k ≤ n →
      (rhoNode1 FF)^[k] w ∈ affineSpan ℝ ({(0:V3), w, rhoNode1 FF w} : Set V3) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, Function.iterate_zero_apply]
      exact subset_affineSpan ℝ _ (by simp)
    · rcases Nat.lt_or_ge k n with hlt | hge
      · -- interior: the w-arc cone IS the w-dart cone (AFF_IVS_RHO_NODE_EQQ)
        have hmem : (rhoNode1 FF)^[k] w ∈ (affGt ({0, v} : Set V3)
            ({ivsRhoNode1 FF v} : Set V3) ∩ V) := by
          rw [← harc2]
          exact ⟨k, ⟨hkpos, hlt⟩, rfl⟩
        rw [hcone] at hmem
        have hunion : (({0, w} : Set V3) ∪ ({rhoNode1 FF w} : Set V3))
            = ({(0:V3), w, rhoNode1 FF w} : Set V3) := by
          ext z
          simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have hres := AFF_GT_SUB_AFF_UNION ({0, w} : Set V3) ({rhoNode1 FF w} : Set V3)
          hmem.1
        rwa [hunion] at hres
      · -- endpoint k = n: v fills the plane through the Lunar line
        have hkn : k = n := by omega
        rw [hkn, ← hvw, hcv]
        exact affineSpan_mono ℝ
          (by
            intro z hz
            rcases Set.mem_insert_iff.mp hz with rfl | hz2
            · exact Set.mem_insert _ _
            · rw [Set.mem_singleton_iff] at hz2
              subst hz2
              exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          (p9w_smul_mem_affineSpan_zero w c⁻¹)
  refine ⟨n, hn0, hnV, hvw, hpl, fun k hk => ?_⟩
  exact p10w_affine_perp (a := w) (b := rhoNode1 FF w) (hpl k hk)

theorem FAN_PERIMETER_LE_2PI_OF_LUNAR {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hed : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    {v w : V3} (hlun : Lunar v w V E) :
    fanPerimeter V E FF ≤ 2 * Real.pi := by
  obtain ⟨m, n, hm0, hn0, hmV, hnV, hwv, hvw, -, -⟩ := p10w_lunar_data hcl hed hlun
  obtain ⟨m', hm0', hmV', hwv', hpl2, hperp2⟩ := LUNAR_VHALF_SLOTS hcl hed hlun
  obtain ⟨n', hn0', hnV', hvw', hpl1, hperp1⟩ := LUNAR_WHALF_SLOTS hcl hed hlun
  have hvV : v ∈ V := hlun.2.1 (Set.mem_insert v ({w} : Set V3))
  have hwV : w ∈ V := hlun.2.1 (Set.mem_insert_of_mem v (Set.mem_singleton w))
  have hcol : Collinear ℝ ({(0:V3), v, w} : Set V3) := hlun.2.2.2
  -- witness alignment (both directions inherit uniqueness from the rho cycle)
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl.1 hed
  have hmm : m = m' := by
    by_contra hne
    have heq : (rhoNode1 FF)^[m'] v = (rhoNode1 FF)^[m] v := by
      rw [← hwv', ← hwv]
    have heqP : (rhoNode1_p2 FF)^[m'] v = (rhoNode1_p2 FF)^[m] v := heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (rhoNode1_p2 FF)^[m'] v ≠ (rhoNode1_p2 FF)^[m] v :=
        LOFA_IMP_DIS_ELMS2 h2 hvV m m' hlt (by
          rw [LOFA_IMP_CARD_FF_V_EQ h2]
          exact hmV')
      exact h1 heqP
    · have h1 : (rhoNode1_p2 FF)^[m] v ≠ (rhoNode1_p2 FF)^[m'] v :=
        LOFA_IMP_DIS_ELMS2 h2 hvV m' m hgt (by
          rw [LOFA_IMP_CARD_FF_V_EQ h2]
          exact hmV)
      exact h1 heqP.symm
  have hnn : n = n' := by
    by_contra hne
    have heq : (rhoNode1 FF)^[n'] w = (rhoNode1 FF)^[n] w := by
      rw [← hvw', ← hvw]
    have heqP : (rhoNode1_p2 FF)^[n'] w = (rhoNode1_p2 FF)^[n] w := heq
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (rhoNode1_p2 FF)^[n'] w ≠ (rhoNode1_p2 FF)^[n] w :=
        LOFA_IMP_DIS_ELMS2 h2 hwV n n' hlt (by
          rw [LOFA_IMP_CARD_FF_V_EQ h2]
          exact hnV')
      exact h1 heqP
    · have h1 : (rhoNode1_p2 FF)^[n] w ≠ (rhoNode1_p2 FF)^[n'] w :=
        LOFA_IMP_DIS_ELMS2 h2 hwV n' n hgt (by
          rw [LOFA_IMP_CARD_FF_V_EQ h2]
          exact hnV)
      exact h1 heqP.symm
  subst hmm
  subst hnn
  exact FAN_PERIMETER_LE_2PI_OF_LUNAR_STRUCT hcl hed hvV hwV hcol m n hn0 hm0
    hmV hnV hvw hwv hperp1 hperp2 hpl1 hpl2

private theorem p11w3_circular_hplane {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hcirc : Circular V E) :
    ∃ P : Set V3,
      (∃ u v w : V3, ¬ Collinear ℝ ({u, v, w} : Set V3) ∧
        P = affineSpan ℝ ({u, v, w} : Set V3)) ∧ (0:V3) ∈ P ∧ V ⊆ P := by
  obtain ⟨a, b, c, he, hcV, hne⟩ := hcirc
  have h2 : localFan_p2 V E FF := w6a_to_p2 hcl.1 hedge
  have hclf2 : convexLocalFan_p2 V E FF := w6a9_clf2 hcl hedge
  have hsub : V ⊆ (affineSpan ℝ ({a, b, (0:V3)} : Set V3) : Set V3) := by
    rcases LOFA_IN_E_IMP_IN_FF h2 he with hFF | hFF
    · exact (LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV hne).1
    · have hne' : ¬(affGt ({0} : Set V3) ({b, a} : Set V3) ∩
          affLt ({0} : Set V3) ({c} : Set V3) = ∅) := by
        rwa [Set.pair_comm]
      have hset : ({b, a, (0:V3)} : Set V3) = {a, b, 0} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simpa only [hset] using (LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV hne').1
  have hnc : ¬ Collinear ℝ ({a, b, (0:V3)} : Set V3) := by
    rcases LOFA_IN_E_IMP_IN_FF h2 he with hFF | hFF
    · have hset : ({0, a, b} : Set V3) = {a, b, 0} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simpa only [hset] using (LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV hne).2
    · have hne' : ¬(affGt ({0} : Set V3) ({b, a} : Set V3) ∩
          affLt ({0} : Set V3) ({c} : Set V3) = ∅) := by
        rwa [Set.pair_comm]
      have hset : ({0, b, a} : Set V3) = {a, b, 0} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simpa only [hset] using (LOFA_V_SUBSET_AFF_HULL hFF hclf2 hcV hne').2
  exact ⟨affineSpan ℝ ({a, b, (0:V3)} : Set V3), ⟨a, b, 0, hnc, rfl⟩,
    subset_affineSpan ℝ _ (by simp), hsub⟩

private theorem p11w3_circular_hint {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)}
    (hcl : ConvexLocalFan V E FF) (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E)
    (hcirc : Circular V E) :
    ∀ v ∈ V, interiorAngle1 (0 : V3) FF v = Real.pi := by
  obtain ⟨a, b, c, he, hcV, hne⟩ := hcirc
  have hclf2 : convexLocalFan_p2 V E FF := w6a9_clf2 hcl hedge
  have hcirc2 : circular_p2 V E := ⟨a, b, c, he, hcV, hne⟩
  have hk := (KCHMAMG hclf2 hcirc2).1
  intro v hv
  exact hk v hv

theorem FAN_PERIMETER_LE_2PI_OF_CIRCULAR {V : Set V3} {E : Set (Set V3)}
    {FF : Set (V3 × V3)} (hcl : ConvexLocalFan V E FF)
    (hedge : ∀ v ∈ V, ∃ w, {v, w} ∈ E) (hcirc : Circular V E) :
    fanPerimeter V E FF ≤ 2 * Real.pi :=
  FAN_PERIMETER_LE_2PI_OF_CIRCULAR_STRUCT hcl hedge
    (p11w3_circular_hplane hcl hedge hcirc)
    (p11w3_circular_hint hcl hedge hcirc)
end Kepler.Text
