/-
Copyright (c) 2026 Kepler Conjecture Lean 4 Formalization.
Single-face bijection (`faceCone_bijection_components`), degree-1 `S^2`
partition (`faceCones_partition_yfan`), `Simple H`, `|f| >= 3`, and strict
convexity of face cones (`face_vertex_strict_pos`).
-/
module

public import Kepler.Text.Fan.GaussBonnet.FaceBijectionA

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kepler.Text.Fan.GaussBonnet

open Kepler.Geom Kepler.Text Kepler.Text.Fan Set Classical
open scoped Topology BigOperators

/-- **Claim 2c (Single-Face Bijection via Clopenness on `ℝ → ∂U ∩ S²`)**:
For every connected component `U` of `yfan 0 V E`, `FU = {d ∈ dart1OfFan V E | compOfDart hfan d = U}`
is a SINGLE face `f ∈ (hypermapOfFan 0 V E hfan).faceSet`, and `U = faceCone f`! -/
theorem component_eq_unique_faceCone {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {U : Set V3} (hU : U ∈ topologicalComponentYfan 0 V E) :
    ∃ f ∈ (hypermapOfFan 0 V E hfan).faceSet,
      {d ∈ dart1OfFan V E | compOfDart hfan d = U} = f ∧ U = faceCone f := by
  set H := hypermapOfFan 0 V E hfan
  set FU : Set (V3 × V3) := {d ∈ dart1OfFan V E | compOfDart hfan d = U}
  obtain ⟨⟨d0, hd0, hcd0⟩, hU_eq⟩ := component_eq_iInter_FU hfan hcard h80 hU
  have hd0_H : d0 ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hd0
  set f : Set (V3 × V3) := H.face d0
  have hf_mem : f ∈ H.faceSet := ⟨d0, hd0_H, rfl⟩
  have hf_sub_FU : f ⊆ FU := by
    intro d hd
    have hdH : d ∈ H.darts := by
      obtain ⟨k, rfl⟩ := hd
      exact H.faceMap_permutes.pow_apply_mem k hd0_H
    exact ⟨(finite_dart1_fan hfan).mem_toFinset.mp hdH,
      (compOfDart_eq_of_mem_face hfan hcard h80 hd0_H hd).trans hcd0⟩
  -- Pick a unit basepoint `p0 ∈ U` (`‖p0‖ = 1`).
  have hU_sub : U ⊆ yfan 0 V E := by
    obtain ⟨b0, _, hUb0⟩ := hU; rw [← hUb0]; exact connectedComponentIn_subset (yfan 0 V E) b0
  obtain ⟨p, hpU⟩ : U.Nonempty := by
    obtain ⟨b0, hb0, rfl⟩ := hU; exact ⟨b0, mem_connectedComponentIn hb0⟩
  have hp0_ne : p ≠ 0 := ne_zero_of_mem_yfan hfan hcard (hU_sub hpU)
  set p0 : V3 := (‖p‖)⁻¹ • p
  have hp0U : p0 ∈ U := smul_mem_component_yfan hfan hU hpU (inv_pos.mpr (norm_pos_iff.mpr hp0_ne))
  have dp0 : dotV p0 p0 = 1 := by
    rw [show p0 = (‖p‖)⁻¹ • p from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
    have : 0 < ‖p‖ := norm_pos_iff.mpr hp0_ne; field_simp
  have hp0_norm : ‖p0‖ = 1 := by
    have := dotV_self_eq_norm_sq p0; rw [dp0] at this; nlinarith [norm_nonneg p0]
  obtain ⟨e1, e2, e3, hon, halign⟩ := exists_on3_eq_smul (p0 - 0) (by
    simp only [sub_zero]; intro h; rw [h, dotV_zero_left] at dp0; norm_num at dp0)
  have hon_keep := hon
  have he3_eq : e3 = p0 := by
    simp only [sub_zero, hp0_norm, one_smul] at halign; exact halign.symm
  obtain ⟨d11, d22, d33, d12, d13, d23, _⟩ := hon
  rw [dotV_eq_dotProduct] at d11 d22 d33 d12 d13 d23
  rw [he3_eq] at d13 d23
  have d21 : dotV e2 e1 = 0 := by rw [dotV_comm]; exact d12
  -- Define continuous map `Φ : ℝ → frontier U ∩ S²`!
  have hFU_fin : FU.Finite := (finite_dart1_fan hfan).subset fun _ h => h.1
  have hFU_fs_ne : hFU_fin.toFinset.Nonempty := ⟨d0, hFU_fin.mem_toFinset.mpr ⟨hd0, hcd0⟩⟩
  set u : ℝ → V3 := fun θ => Real.cos θ • e1 + Real.sin θ • e2
  have hu_cont : Continuous u :=
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))
  set g : (V3 × V3) → ℝ → ℝ := fun d θ => -(dotV (crossV d.1 d.2) (u θ)) / dotV (crossV d.1 d.2) p0
  set M : ℝ → ℝ := fun θ => hFU_fin.toFinset.sup' hFU_fs_ne (fun d => g d θ)
  have hM_cont : Continuous M := by
    have hcont_sup : ∀ (S : Finset (V3 × V3)) (hS : S.Nonempty),
        Continuous (fun θ => S.sup' hS (fun d => g d θ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
      | insert a s ha ih =>
        intro hS'
        by_cases hs : s.Nonempty
        · have heq : (fun θ => (insert a s).sup' hS' (fun d => g d θ)) =
              fun θ => max (g a θ) (s.sup' hs (fun d => g d θ)) := by
            ext θ; exact Finset.sup'_insert hs (fun d => g d θ)
          rw [heq]
          exact (((((dotV_continuous_right _).comp hu_cont).neg).div_const _)).max (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          have heq : (fun θ => Finset.sup' (insert a ∅) hS' (fun d => g d θ)) =
              fun θ => g a θ := by ext θ; simp
          rw [heq]
          exact (((dotV_continuous_right _).comp hu_cont).neg).div_const _
    exact hcont_sup hFU_fin.toFinset hFU_fs_ne
  set tθ : ℝ → ℝ := fun θ => Real.pi / 2 - Real.arctan (M θ)
  have htθ_cont : Continuous tθ := continuous_const.sub (Real.continuous_arctan.comp hM_cont)
  have htθ_mem : ∀ θ : ℝ, tθ θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
    intro θ
    have hlb := Real.neg_pi_div_two_lt_arctan (M θ)
    have hub := Real.arctan_lt_pi_div_two (M θ)
    simp only [tθ, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  set Φ : ℝ → V3 := fun θ => Real.cos (tθ θ) • p0 + Real.sin (tθ θ) • u θ
  have hΦ_cont : Continuous Φ :=
    ((Real.continuous_cos.comp htθ_cont).smul continuous_const).add
      ((Real.continuous_sin.comp htθ_cont).smul hu_cont)
  have hp0_pos : ∀ d ∈ FU, 0 < dotV (crossV d.1 d.2) p0 := by
    intro d hd
    have h := Set.mem_iInter₂.mp (hU_eq ▸ hp0U) d hd
    exact h
  have hsin_tθ_pos : ∀ θ : ℝ, 0 < Real.sin (tθ θ) :=
    fun θ => Real.sin_pos_of_pos_of_lt_pi (htθ_mem θ).1 (htθ_mem θ).2
  have hcot_tθ : ∀ θ : ℝ, Real.cos (tθ θ) / Real.sin (tθ θ) = M θ := by
    intro θ
    simp only [tθ, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  -- Property 1: `Φ θ ∈ closure U` and `Φ θ ∈ xfan 0 V E` for ALL `θ : ℝ`!
  have hΦ_cl_xf : ∀ θ : ℝ, Φ θ ∈ closure U ∧ Φ θ ∈ xfan 0 V E := by
    intro θ
    -- For every `s ∈ (0, tθ θ)`, `cos s • p0 + sin s • u θ ∈ U`!
    have hlt_U : ∀ s ∈ Set.Ioo (0 : ℝ) (tθ θ), Real.cos s • p0 + Real.sin s • u θ ∈ U := by
      intro s hs
      rw [hU_eq]
      simp only [Set.mem_iInter]
      intro d hd
      change 0 < dotV (crossV d.1 d.2) (Real.cos s • p0 + Real.sin s • u θ)
      rw [dotV_add_right, dotV_smul_right _ (Real.cos s) p0, dotV_smul_right _ (Real.sin s) (u θ)]
      have hs_lt_pi : s < Real.pi := lt_trans hs.2 (htθ_mem θ).2
      have hsin_s : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs_lt_pi
      have hcot_gt : M θ < Real.cos s / Real.sin s := by
        rw [← hcot_tθ θ]
        -- `cos s / sin s > cos (tθ θ) / sin (tθ θ)` since `sin(tθ θ - s) > 0`!
        have hdiff_pos : 0 < Real.sin (tθ θ - s) :=
          Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2) (by linarith [(htθ_mem θ).2, hs.1])
        rw [Real.sin_sub] at hdiff_pos
        rw [div_lt_div_iff₀ (hsin_tθ_pos θ) hsin_s]
        linarith
      have hle_M : g d θ ≤ M θ := Finset.le_sup' (fun d' => g d' θ) (hFU_fin.mem_toFinset.mpr hd)
      have hgt : -(dotV (crossV d.1 d.2) (u θ)) / dotV (crossV d.1 d.2) p0 < Real.cos s / Real.sin s :=
        lt_of_le_of_lt hle_M hcot_gt
      have hdp := hp0_pos d hd
      rw [div_lt_div_iff₀ hdp hsin_s] at hgt
      linarith
    -- Hence `Φ θ ∈ closure U`!
    have hcl : Φ θ ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont_s : Continuous (fun s : ℝ => Real.cos s • p0 + Real.sin s • u θ) :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont_s (tθ θ) ε hε
      set s := max (tθ θ / 2) (tθ θ - δ / 2)
      have hs_pos : 0 < s := lt_of_lt_of_le (half_pos (htθ_mem θ).1) (le_max_left _ _)
      have hs_lt : s < tθ θ := max_lt (half_lt_self (htθ_mem θ).1) (by linarith)
      have hdist : dist s (tθ θ) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
        have : tθ θ - δ / 2 ≤ s := le_max_right _ _
        linarith
      exact ⟨Real.cos s • p0 + Real.sin s • u θ, hlt_U s ⟨hs_pos, hs_lt⟩,
        by rw [dist_comm]; exact hball s hdist⟩
    -- And `Φ θ ∉ U` (since `M θ` is achieved by some `d ∈ FU`, giving `dotV n_d (Φ θ) = 0`)!
    have hnotU : Φ θ ∉ U := by
      obtain ⟨d_max, hd_max_fs, hd_max_eq⟩ := Finset.exists_mem_eq_sup' hFU_fs_ne (fun d => g d θ)
      have hd_max : d_max ∈ FU := hFU_fin.mem_toFinset.mp hd_max_fs
      intro hmemU
      have hpos : 0 < dotV (crossV d_max.1 d_max.2) (Φ θ) :=
        Set.mem_iInter₂.mp (hU_eq ▸ hmemU) d_max hd_max
      have h0 : dotV (crossV d_max.1 d_max.2) (Φ θ) = 0 := by
        simp only [Φ, dotV_add_right, dotV_smul_right]
        have hcot_eq : Real.cos (tθ θ) / Real.sin (tθ θ) = g d_max θ :=
          (hcot_tθ θ).trans hd_max_eq
        have hdp := hp0_pos d_max hd_max
        have hs := hsin_tθ_pos θ
        have hcos_eq : Real.cos (tθ θ) = g d_max θ * Real.sin (tθ θ) :=
          (div_eq_iff hs.ne').mp hcot_eq
        rw [hcos_eq]; simp only [g]; field_simp; ring
      exact hpos.ne' h0
    -- Since `Φ θ ∈ closure U \ U` and `U` is a connected component of open `yfan`, `Φ θ ∈ xfan 0 V E`!
    have hxf : Φ θ ∈ xfan 0 V E := by
      by_contra hnot_xf
      have hyf : Φ θ ∈ yfan 0 V E := ⟨Set.mem_univ _, hnot_xf⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_yfan hfan) (Φ θ) hyf
      obtain ⟨y, hyU, hyd⟩ := Metric.mem_closure_iff.mp hcl ε hε
      have hU_copy := hU
      obtain ⟨b0, _, hUb0⟩ := hU_copy
      rw [← hUb0] at hyU
      have hy_in : y ∈ Metric.ball (Φ θ) ε := by simpa [Metric.mem_ball, dist_comm] using hyd
      have hsub := (convex_ball (Φ θ) ε).isPreconnected.subset_connectedComponentIn hy_in hball
      have hmem := hsub (Metric.mem_ball_self hε)
      rw [(connectedComponentIn_eq hyU).symm, hUb0] at hmem
      exact hnotU hmem
    exact ⟨hcl, hxf⟩
  -- Property 2: Surjectivity onto unit boundary points (`z ∈ closure U`, `z ∉ U`, `‖z‖ = 1` → `∃ θ, Φ θ = z`).
  have hΦ_surj : ∀ z : V3, z ∈ closure U → z ∉ U → dotV z z = 1 → ∃ θ : ℝ, Φ θ = z := by
    intro z hz_cl hz_notU hdz
    have hz_nonneg : ∀ d ∈ FU, 0 ≤ dotV (crossV d.1 d.2) z := by
      intro d hd
      have hcl_sub : closure U ⊆ {y : V3 | 0 ≤ dotV (crossV d.1 d.2) y} :=
        closure_minimal (fun y hy => show 0 ≤ dotV (crossV d.1 d.2) y from
          le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hy) d hd))
          (isClosed_le continuous_const (dotV_continuous_right _))
      exact hcl_sub hz_cl
    -- Expand `z = c1 e1 + c2 e2 + c3 p0`.
    have hz_exp := on3_expand hon_keep z
    simp only [dotV_eq_dotProduct, dotV_comm z, he3_eq] at hz_exp
    set c1 := dotV e1 z
    set c2 := dotV e2 z
    set c3 := dotV p0 z
    have hsum_sq : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 1 := by
      have := hdz
      conv_lhs at this => rw [hz_exp]
      simp only [dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
        d11, d22, dp0, d12, d21, d13, d23, dotV_comm p0 e1, dotV_comm p0 e2] at this
      nlinarith
    have hρ_pos : 0 < Real.sqrt (c1 ^ 2 + c2 ^ 2) := by
      have hne0 : c1 ^ 2 + c2 ^ 2 ≠ 0 := by
        intro h0
        have hc1 : c1 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
        have hc2 : c2 = 0 := by nlinarith [sq_nonneg c1, sq_nonneg c2]
        have hc3_sq : c3 ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hc3_sq with hc3 | hc3
        · have hz_eq : z = p0 := by rw [hz_exp, hc1, hc2, hc3]; simp
          exact hz_notU (hz_eq.symm ▸ hp0U)
        · have hz_eq : z = -p0 := by rw [hz_exp, hc1, hc2, hc3]; simp
          have hpos := hp0_pos d0 ⟨hd0, hcd0⟩
          have hnn := hz_nonneg d0 ⟨hd0, hcd0⟩
          rw [hz_eq, dotV_neg_right] at hnn
          linarith
      exact Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hne0))
    set ρ := Real.sqrt (c1 ^ 2 + c2 ^ 2)
    set zc : ℂ := ⟨c1, c2⟩
    have hzc_ne : zc ≠ 0 := by
      intro h
      have h1 : c1 = 0 := congrArg Complex.re h
      have h2 : c2 = 0 := congrArg Complex.im h
      have : ρ = 0 := by simp [ρ, h1, h2]
      linarith
    set θ := Complex.arg zc
    have hnorm_zc : ‖zc‖ = ρ := by rw [Complex.norm_def, Complex.normSq_apply]; simp [zc, ρ, sq]
    have hcos_θ : Real.cos θ = c1 / ρ := by simpa [θ, hnorm_zc] using Complex.cos_arg hzc_ne
    have hsin_θ : Real.sin θ = c2 / ρ := by simpa [θ, hnorm_zc] using Complex.sin_arg zc
    have hz_u : z = c3 • p0 + ρ • u θ := by
      rw [hz_exp]
      simp only [u, hcos_θ, hsin_θ, smul_add, smul_smul, mul_div_cancel₀ _ hρ_pos.ne']
      abel
    -- Show `M θ = c3 / ρ`!
    have hM_le : M θ ≤ c3 / ρ := by
      refine Finset.sup'_le hFU_fs_ne _ fun d hd_fs => ?_
      have hd : d ∈ FU := hFU_fin.mem_toFinset.mp hd_fs
      have hnn := hz_nonneg d hd
      rw [hz_u, dotV_add_right, dotV_smul_right _ c3 p0, dotV_smul_right _ ρ (u θ)] at hnn
      have hdp := hp0_pos d hd
      simp only [g]
      rw [div_le_div_iff₀ hdp hρ_pos]; linarith
    have hM_ge : c3 / ρ ≤ M θ := by
      -- Since `z ∉ U`, some `d ∈ FU` has `dotV (crossV d.1 d.2) z ≤ 0`, hence `= 0`!
      have hex : ∃ d ∈ FU, dotV (crossV d.1 d.2) z = 0 := by
        by_contra hall
        push Not at hall
        apply hz_notU
        rw [hU_eq]; simp only [Set.mem_iInter]
        intro d hd
        exact lt_of_le_of_ne (hz_nonneg d hd) (Ne.symm (hall d hd))
      obtain ⟨d, hd, h0⟩ := hex
      rw [hz_u, dotV_add_right, dotV_smul_right _ c3 p0, dotV_smul_right _ ρ (u θ)] at h0
      have hdp := hp0_pos d hd
      have hgd : g d θ = c3 / ρ := by
        simp only [g]; rw [div_eq_div_iff hdp.ne' hρ_pos.ne']; linarith
      exact hgd ▸ Finset.le_sup' (fun d' => g d' θ) (hFU_fin.mem_toFinset.mpr hd)
    have hM_eq : M θ = c3 / ρ := le_antisymm hM_le hM_ge
    refine ⟨θ, ?_⟩
    have hρ_sq : ρ ^ 2 = c1 ^ 2 + c2 ^ 2 := Real.sq_sqrt (by positivity)
    have h1_eq : 1 + (c3 / ρ) ^ 2 = (1 / ρ) ^ 2 := by field_simp; nlinarith
    have hsin_val : Real.sin (tθ θ) = ρ := by
      simp only [tθ, Real.sin_pi_div_two_sub, hM_eq, Real.cos_arctan, h1_eq,
        Real.sqrt_sq (div_pos one_pos hρ_pos).le]
      field_simp
    have hcos_val : Real.cos (tθ θ) = c3 := by
      have h := hcot_tθ θ
      rw [hsin_val, hM_eq] at h
      exact (div_eq_div_iff hρ_pos.ne' hρ_pos.ne').mp h |> fun h' => mul_right_cancel₀ hρ_pos.ne' h'
    simp only [Φ, hcos_val, hsin_val, hz_u]
  -- Define `Af = ⋃ d ∈ f, affGe {0} {d.1, d.2}` and `Sf = {θ : ℝ | Φ θ ∈ Af}`.
  set Af : Set V3 := ⋃ d ∈ f, affGe ({0} : Set V3) {d.1, d.2}
  set Sf : Set ℝ := {θ : ℝ | Φ θ ∈ Af}
  -- 1. `Sf` is NONEMPTY (unit midpoint of `d0 ∈ f`).
  have hSf_ne : Sf.Nonempty := by
    have hnc0 : ¬ Collinear3 0 d0.1 d0.2 := hfan.2.2.2.2.1 _ hd0
    set m0 := d0.1 + d0.2
    have hm0_gt : m0 ∈ affGt ({0} : Set V3) {d0.1, d0.2} :=
      (mem_affGt_zero_pair_iff hnc0).mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp [m0]⟩
    have hm0_ne0 : m0 ≠ 0 := by
      intro h0
      have hcw := congrArg (crossV · d0.2) h0
      simp only [m0, crossV_add_left, crossV_self, add_zero] at hcw
      have hz : crossV 0 d0.2 = 0 := by
        ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
      rw [hz] at hcw
      exact (crossV_ne_zero_iff_not_collinear3.mpr hnc0) hcw
    set z0 : V3 := (‖m0‖)⁻¹ • m0
    have hdz0 : dotV z0 z0 = 1 := by
      rw [show z0 = (‖m0‖)⁻¹ • m0 from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
      have : 0 < ‖m0‖ := norm_pos_iff.mpr hm0_ne0; field_simp
    have hz0_ge : z0 ∈ affGe ({0} : Set V3) {d0.1, d0.2} :=
      (mem_affGe_zero_pair_iff hnc0).mpr ⟨(‖m0‖)⁻¹, (‖m0‖)⁻¹,
        (inv_pos.mpr (norm_pos_iff.mpr hm0_ne0)).le, (inv_pos.mpr (norm_pos_iff.mpr hm0_ne0)).le,
        by simp [z0, m0, smul_add]⟩
    have hz0_notU : z0 ∉ U := fun h => (hU_sub h).2 ⟨{d0.1, d0.2}, hd0, hz0_ge⟩
    have hz0_cl : z0 ∈ closure U := by
      obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan hd0 hm0_gt
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcr_ne : crossV d0.1 d0.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc0
      set r := min (δm / (2 * ‖crossV d0.1 d0.2‖)) (‖m0‖ * ε / (2 * ‖crossV d0.1 d0.2‖))
      have hr : 0 < r := lt_min (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
        (div_pos (mul_pos (norm_pos_iff.mpr hm0_ne0) hε) (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
      have hpt_U : m0 + r • crossV d0.1 d0.2 ∈ U := by
        rw [← hcd0]; apply hhb
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show m0 + r • crossV d0.1 d0.2 - m0 =
            r • crossV d0.1 d0.2 by abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          have h1 : r ≤ δm / (2 * ‖crossV d0.1 d0.2‖) := min_le_left _ _
          have h2 : δm / (2 * ‖crossV d0.1 d0.2‖) * ‖crossV d0.1 d0.2‖ = δm / 2 := by field_simp
          nlinarith [norm_nonneg (crossV d0.1 d0.2)]
        · change 0 < dotV (crossV d0.1 d0.2) (m0 + r • crossV d0.1 d0.2)
          simp only [m0, dotV_add_right, dotV_smul_right, crossV_dot_self_left,
            crossV_dot_self_right, add_zero, zero_add]
          exact mul_pos hr (dotV_self_pos hcr_ne)
      refine ⟨(‖m0‖)⁻¹ • (m0 + r • crossV d0.1 d0.2),
        smul_mem_component_yfan hfan hU hpt_U (inv_pos.mpr (norm_pos_iff.mpr hm0_ne0)), ?_⟩
      rw [dist_eq_norm, show z0 - (‖m0‖)⁻¹ • (m0 + r • crossV d0.1 d0.2) =
        -(((‖m0‖)⁻¹ * r) • crossV d0.1 d0.2) by simp only [z0, smul_add, smul_smul]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hm0_ne0)) hr)]
      have h1 : r ≤ ‖m0‖ * ε / (2 * ‖crossV d0.1 d0.2‖) := min_le_right _ _
      have h2 : (‖m0‖)⁻¹ * (‖m0‖ * ε / (2 * ‖crossV d0.1 d0.2‖)) * ‖crossV d0.1 d0.2‖ = ε / 2 := by
        have : ‖m0‖ ≠ 0 := (norm_pos_iff.mpr hm0_ne0).ne'
        field_simp
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (norm_pos_iff.mpr hm0_ne0)).le) (norm_nonneg (crossV d0.1 d0.2))
      linarith
    obtain ⟨θ0, hθ0⟩ := hΦ_surj z0 hz0_cl hz0_notU hdz0
    exact ⟨θ0, show Φ θ0 ∈ Af by rw [hθ0]; exact Set.mem_biUnion (mem_orbitMap_self _ d0) hz0_ge⟩
  -- 2. `Sf` is CLOSED (`Af` is a finite union of closed `affGe` sets).
  have hSf_closed : IsClosed Sf := by
    have hAf_closed : IsClosed Af := by
      refine Set.Finite.isClosed_biUnion (Hypermap.face_finite H d0) fun d hd => ?_
      have hd1 : d ∈ dart1OfFan V E := (hf_sub_FU hd).1
      exact isClosed_affGe_zero_pair (hfan.2.2.2.2.1 _ hd1)
    exact hAf_closed.preimage hΦ_cont
  -- 3. `Sf` is OPEN!
  have hSf_open : IsOpen Sf := by
    rw [isOpen_iff_mem_nhds]
    intro θ hθ
    set z := Φ θ
    have hz_Af : z ∈ Af := hθ
    simp only [Af, Set.mem_iUnion] at hz_Af
    obtain ⟨d, hd_f, hz_ge⟩ := hz_Af
    have hd_FU : d ∈ FU := hf_sub_FU hd_f
    have hd1 : d ∈ dart1OfFan V E := hd_FU.1
    have hnc : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 _ hd1
    obtain ⟨a, b, ha, hb, hzeq⟩ := (mem_affGe_zero_pair_iff hnc).mp hz_ge
    -- Notice `z ≠ 0` because `‖z‖ = 1`!
    have hz_ne0 : z ≠ 0 := by
      intro h0
      have hd : dotV z z = 1 := by
        simp only [z, Φ, u, dotV_add_left, dotV_add_right, dotV_smul_left, dotV_smul_right,
          dp0, d11, d22, d12, d21, d13, d23, dotV_comm p0 e1, dotV_comm p0 e2]
        have h1 := Real.sin_sq_add_cos_sq θ
        have h2 := Real.sin_sq_add_cos_sq (tθ θ)
        nlinarith
      rw [h0, dotV_zero_left] at hd; norm_num at hd
    -- Build an open neighborhood `W` of `z` in `V3` such that `W ∩ closure U ∩ xfan ⊆ Af`!
    have hW_ex : ∃ W : Set V3, IsOpen W ∧ z ∈ W ∧ W ∩ closure U ∩ xfan 0 V E ⊆ Af := by
      by_cases ha_pos : 0 < a
      · by_cases hb_pos : 0 < b
        · -- Edge interior: `B(z, δ) ∩ xfan ⊆ affGe {0} {d.1, d.2} ⊆ Af`!
          obtain ⟨δ, hδ, hball⟩ := exists_ball_edge_interior hfan hd1
            ((mem_affGt_zero_pair_iff hnc).mpr ⟨a, b, ha_pos, hb_pos, hzeq⟩)
          exact ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
            fun y ⟨⟨hyb, _⟩, hyx⟩ => Set.mem_biUnion hd_f (hball ⟨hyb, hyx⟩)⟩
        · -- Vertex `v = d.1` (`z = a • d.1`, `a > 0`):
          have hb0 : b = 0 := le_antisymm (not_lt.mp hb_pos) hb
          have hz_v : z = a • d.1 := by simp [hzeq, hb0]
          have hv : d.1 ∈ V := (fan_mem_of_edge hfan hd1).1
          obtain ⟨δ, hδ, hball⟩ := exists_ball_vertex hfan hv ha_pos
          set d_prev : V3 × V3 := (sigmaFan 0 V E d.1 d.2, d.1)
          -- Show `d_prev ∈ f` (because `H.faceMap d_prev = d`!).
          have hd_prev_f : d_prev ∈ f := by
            have hw_mem : d.2 ∈ setOfEdge d.1 V E := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd1
            have hne_s : setOfEdge d.1 V E ≠ {d.2} := by
              intro hs; have := hcard d.1 hv; rw [hs, Set.ncard_singleton] at this; omega
            have hσ_mem := (SIGMA_FAN hne_s hfan hw_mem).1
            have hσ_e : {d.1, sigmaFan 0 V E d.1 d.2} ∈ E :=
              (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr hσ_mem
            have hprev1 : d_prev ∈ dart1OfFan V E := by
              show {sigmaFan 0 V E d.1 d.2, d.1} ∈ E; rwa [Set.pair_comm]
            have hprev_H : d_prev ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hprev1
            have hf_prev : H.faceMap d_prev = d := by
              have h1 : H.faceMap d_prev = fFanPair 0 V E d_prev :=
                hypermapOfFan_faceMap_apply hfan hprev_H
              rw [h1]; unfold fFanPair
              refine Prod.ext rfl ?_
              show inverseSigmaFan 0 V E d.1 (sigmaFan 0 V E d.1 d.2) = d.2
              rw [← inverse_sigma_fan_eq_inverse1 hfan hσ_e]
              exact (INVERSE1_SIGMA_FAN (v := d.1) hfan).2.2 d.2 hd1
            have hd_in_prev : d ∈ H.face d_prev := ⟨1, by simpa using hf_prev⟩
            have hfeq : H.face d_prev = H.face d := Hypermap.face_eq_of_mem H hd_in_prev
            have hfeq0 : H.face d = f := (Hypermap.face_eq_of_mem H hd_f).symm
            rw [← hfeq0, ← hfeq]
            exact mem_orbitMap_self _ d_prev
          refine ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun y ⟨⟨hyb, hycl⟩, hyx⟩ => ?_⟩
          have hy_edges := hball ⟨hz_v ▸ hyb, hyx⟩
          simp only [Set.mem_iUnion] at hy_edges
          obtain ⟨u, hu_mem, hy_ge⟩ := hy_edges
          have hu_e : {d.1, u} ∈ E := (properties_of_setOfEdge_fan 0 V E d.1 u hfan).mpr hu_mem
          have hnc_u : ¬ Collinear3 0 d.1 u := hfan.2.2.2.2.1 _ hu_e
          obtain ⟨a', b', ha', hb', rfl⟩ := (mem_affGe_zero_pair_iff hnc_u).mp hy_ge
          rcases eq_or_lt_of_le hb' with rfl | hb'_pos
          · -- `y = a' • d.1 ∈ affGe {0} {d.1, d.2}`!
            exact Set.mem_biUnion hd_f ((mem_affGe_zero_pair_iff hnc).mpr ⟨a', 0, ha', le_rfl, by simp⟩)
          · -- `b' > 0`: since `y ∈ closure U` and `d, d_prev ∈ FU`, `dotV (crossV d.1 d.2) u ≥ 0`
            -- and `dotV (crossV (σ d.2) d.1) u ≥ 0`, forcing `u = d.2` or `u = σ d.2`!
            have hcl_d : 0 ≤ dotV (crossV d.1 d.2) (a' • d.1 + b' • u) :=
              closure_minimal (fun x hx => show 0 ≤ dotV (crossV d.1 d.2) x from
                le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hx) d hd_FU))
                (isClosed_le continuous_const (dotV_continuous_right _)) hycl
            have hcl_p : 0 ≤ dotV (crossV d_prev.1 d_prev.2) (a' • d.1 + b' • u) :=
              closure_minimal (fun x hx => show 0 ≤ dotV (crossV d_prev.1 d_prev.2) x from
                le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hx) d_prev (hf_sub_FU hd_prev_f)))
                (isClosed_le continuous_const (dotV_continuous_right _)) hycl
            rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left, mul_zero, zero_add] at hcl_d
            have hnn1 : 0 ≤ dotV (crossV d.1 d.2) u := nonneg_of_mul_nonneg_right hcl_d hb'_pos
            simp only [d_prev] at hcl_p
            rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero, zero_add] at hcl_p
            have hnn2 : 0 ≤ dotV (crossV (sigmaFan 0 V E d.1 d.2) d.1) u := nonneg_of_mul_nonneg_right hcl_p hb'_pos
            by_cases hu_w : u = d.2
            · subst hu_w; exact Set.mem_biUnion hd_f hy_ge
            · by_cases hu_σ : u = sigmaFan 0 V E d.1 d.2
              · subst hu_σ
                exact Set.mem_biUnion hd_prev_f (by rw [Set.pair_comm]; exact hy_ge)
              · exfalso
                have hw_mem : d.2 ∈ setOfEdge d.1 V E := (properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hd1
                have hne_s : setOfEdge d.1 V E ≠ {d.2} := by
                  intro hs; have := hcard d.1 hv; rw [hs, Set.ncard_singleton] at this; omega
                obtain ⟨hσ_mem, _, hσ_min⟩ := SIGMA_FAN hne_s hfan hw_mem
                have hσ_e : {d.1, sigmaFan 0 V E d.1 d.2} ∈ E :=
                  (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr hσ_mem
                have hnc_σ : ¬ Collinear3 0 d.1 (sigmaFan 0 V E d.1 d.2) := hfan.2.2.2.2.1 _ hσ_e
                have hpos1 : 0 < dotV (crossV d.1 d.2) u := by
                  rcases eq_or_lt_of_le hnn1 with h0 | hpos
                  · exfalso
                    obtain ⟨c, hc, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc hnc_u
                    rw [← h0] at hdot
                    have hsin0 : Real.sin (azim 0 d.1 d.2 u) = 0 := (mul_eq_zero.mp hdot.symm).resolve_left hc.ne'
                    have haz0 := azim_nonneg 0 d.1 d.2 u
                    have haz2 := azim_lt_two_pi 0 d.1 d.2 u
                    rcases sin_eq_zero_of_mem_Ico_two_pi haz0 haz2 hsin0 with h | h
                    · exact hu_w (unique_azim0_point_fan hfan hd1 hu_e h).symm
                    · -- `azim 0 d.1 d.2 u = π`: then `dotV (crossV σ d.1) u < 0`!
                      have ⟨hσ_pos, hσ_lt⟩ := h80 d.1 d.2 hd1
                      have hadd := azim_add_of_le hnc hnc_σ hnc_u (by linarith)
                      have hσu_pos : 0 < azim 0 d.1 (sigmaFan 0 V E d.1 d.2) u := by linarith
                      have hσu_lt : azim 0 d.1 (sigmaFan 0 V E d.1 d.2) u < Real.pi := by linarith
                      have hpos_σu := (crossV_dot_pos_iff_azim hnc_σ hnc_u).mpr ⟨hσu_pos, hσu_lt⟩
                      rw [crossV_anticomm d.1 (sigmaFan 0 V E d.1 d.2), dotV_neg_left] at hpos_σu
                      linarith
                  · exact hpos
                have hpos2 : 0 < dotV (crossV (sigmaFan 0 V E d.1 d.2) d.1) u := by
                  rcases eq_or_lt_of_le hnn2 with h0 | hpos
                  · exfalso
                    obtain ⟨c, hc, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc_σ hnc_u
                    have h0' : dotV (crossV d.1 (sigmaFan 0 V E d.1 d.2)) u = 0 := by
                      rw [crossV_anticomm, dotV_neg_left, ← h0, neg_zero]
                    rw [h0'] at hdot
                    have hsin0 : Real.sin (azim 0 d.1 (sigmaFan 0 V E d.1 d.2) u) = 0 :=
                      (mul_eq_zero.mp hdot.symm).resolve_left hc.ne'
                    have haz0 := azim_nonneg 0 d.1 (sigmaFan 0 V E d.1 d.2) u
                    have haz2 := azim_lt_two_pi 0 d.1 (sigmaFan 0 V E d.1 d.2) u
                    rcases sin_eq_zero_of_mem_Ico_two_pi haz0 haz2 hsin0 with h | h
                    · exact hu_σ (unique_azim0_point_fan hfan hσ_e hu_e h).symm
                    · -- `azim 0 d.1 σ u = π`: then `azim 0 d.1 d.2 u = azim 0 d.1 d.2 σ + π > π`, so `dotV (crossV d.1 d.2) u < 0`!
                      have ⟨hσ_pos, hσ_lt⟩ := h80 d.1 d.2 hd1
                      have h1_lt : azim 0 d.1 d.2 u < Real.pi := ((crossV_dot_pos_iff_azim hnc hnc_u).mp hpos1).2
                      by_cases hle : azim 0 d.1 d.2 u ≤ azim 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2)
                      · have := hσ_min u hu_mem hu_w
                        exact hu_σ (unique_azim_point_fan hfan hd1 hu_e hσ_e (le_antisymm hle this))
                      · have hadd := azim_add_of_le hnc hnc_σ hnc_u (le_of_not_ge hle)
                        linarith
                  · exact hpos
                have ⟨hσ_pos, hσ_lt⟩ := h80 d.1 d.2 hd1
                have hu_wedge : u ∈ wedge 0 d.1 d.2 (sigmaFan 0 V E d.1 d.2) := by
                  rw [wedge_eq_inter_halfSpaces hnc hnc_σ hσ_pos hσ_lt]; exact ⟨hpos1, hpos2⟩
                have hle := hσ_min u hu_mem hu_w
                linarith [hu_wedge.2.2]
      · -- Vertex `w = d.2` (`z = b • d.2`, `b > 0`): same argument using `d_next = H.faceMap d ∈ f`!
        have ha0 : a = 0 := le_antisymm (not_lt.mp ha_pos) ha
        have hb_pos : 0 < b := by
          rcases eq_or_lt_of_le hb with rfl | h
          · exfalso; exact hz_ne0 (by simp [hzeq, ha0])
          · exact h
        have hz_w : z = b • d.2 := by simp [hzeq, ha0]
        set d_next : V3 × V3 := H.faceMap d
        have hd_next_f : d_next ∈ f := by
          obtain ⟨k, rfl⟩ := hd_f
          exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
        have hd_next_FU : d_next ∈ FU := hf_sub_FU hd_next_f
        have hd_next1 : d_next ∈ dart1OfFan V E := hd_next_FU.1
        have hd_next_eq : d_next = fFanPair 0 V E d :=
          hypermapOfFan_faceMap_apply hfan ((finite_dart1_fan hfan).mem_toFinset.mpr hd1)
        have h1_eq : d_next.1 = d.2 := by rw [hd_next_eq]; rfl
        have hσ_eq : sigmaFan 0 V E d_next.1 d_next.2 = d.1 := by
          have hd1_e : {d.2, d.1} ∈ E := by rw [Set.pair_comm]; exact hd1
          have hinv_eq : d_next.2 = inverse1SigmaFan 0 V E d.2 d.1 := by
            rw [hd_next_eq]; exact (inverse_sigma_fan_eq_inverse1 hfan hd1_e).symm
          rw [h1_eq, hinv_eq]; exact (INVERSE1_SIGMA_FAN (v := d.2) hfan).2.1 d.1 hd1_e
        have hv : d_next.1 ∈ V := (fan_mem_of_edge hfan hd_next1).1
        obtain ⟨δ, hδ, hball⟩ := exists_ball_vertex hfan hv hb_pos
        refine ⟨Metric.ball z δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, fun y ⟨⟨hyb, hycl⟩, hyx⟩ => ?_⟩
        have hy_edges := hball ⟨by rw [← h1_eq] at hz_w; exact hz_w ▸ hyb, hyx⟩
        simp only [Set.mem_iUnion] at hy_edges
        obtain ⟨u, hu_mem, hy_ge⟩ := hy_edges
        have hu_e : {d_next.1, u} ∈ E := (properties_of_setOfEdge_fan 0 V E d_next.1 u hfan).mpr hu_mem
        have hnc_u : ¬ Collinear3 0 d_next.1 u := hfan.2.2.2.2.1 _ hu_e
        obtain ⟨a', b', ha', hb', rfl⟩ := (mem_affGe_zero_pair_iff hnc_u).mp hy_ge
        rcases eq_or_lt_of_le hb' with rfl | hb'_pos
        · exact Set.mem_biUnion hd_next_f ((mem_affGe_zero_pair_iff (hfan.2.2.2.2.1 _ hd_next1)).mpr
            ⟨a', 0, ha', le_rfl, by simp⟩)
        · have hcl_n : 0 ≤ dotV (crossV d_next.1 d_next.2) (a' • d_next.1 + b' • u) :=
            closure_minimal (fun x hx => show 0 ≤ dotV (crossV d_next.1 d_next.2) x from
              le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hx) d_next hd_next_FU))
              (isClosed_le continuous_const (dotV_continuous_right _)) hycl
          have hcl_d : 0 ≤ dotV (crossV d.1 d.2) (a' • d_next.1 + b' • u) :=
            closure_minimal (fun x hx => show 0 ≤ dotV (crossV d.1 d.2) x from
              le_of_lt (Set.mem_iInter₂.mp (hU_eq ▸ hx) d hd_FU))
              (isClosed_le continuous_const (dotV_continuous_right _)) hycl
          rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_left, mul_zero, zero_add] at hcl_n
          have hnn1 : 0 ≤ dotV (crossV d_next.1 d_next.2) u := nonneg_of_mul_nonneg_right hcl_n hb'_pos
          rw [← hσ_eq, ← h1_eq] at hcl_d
          rw [dotV_add_right, dotV_smul_right, dotV_smul_right, crossV_dot_self_right, mul_zero, zero_add] at hcl_d
          have hnn2 : 0 ≤ dotV (crossV (sigmaFan 0 V E d_next.1 d_next.2) d_next.1) u :=
            nonneg_of_mul_nonneg_right hcl_d hb'_pos
          by_cases hu_w : u = d_next.2
          · subst hu_w; exact Set.mem_biUnion hd_next_f hy_ge
          · by_cases hu_σ : u = sigmaFan 0 V E d_next.1 d_next.2
            · subst hu_σ
              have heq_p : ({d_next.1, sigmaFan 0 V E d_next.1 d_next.2} : Set V3) = {d.1, d.2} := by
                rw [hσ_eq, h1_eq, Set.pair_comm]
              exact Set.mem_biUnion hd_f (heq_p ▸ hy_ge)
            · exfalso
              have hw_mem : d_next.2 ∈ setOfEdge d_next.1 V E :=
                (properties_of_setOfEdge_fan 0 V E d_next.1 d_next.2 hfan).mp hd_next1
              have hne_s : setOfEdge d_next.1 V E ≠ {d_next.2} := by
                intro hs; have := hcard d_next.1 hv; rw [hs, Set.ncard_singleton] at this; omega
              obtain ⟨hσ_mem, _, hσ_min⟩ := SIGMA_FAN hne_s hfan hw_mem
              have hσ_e : {d_next.1, sigmaFan 0 V E d_next.1 d_next.2} ∈ E :=
                (properties_of_setOfEdge_fan 0 V E d_next.1 _ hfan).mpr hσ_mem
              have hnc_n : ¬ Collinear3 0 d_next.1 d_next.2 := hfan.2.2.2.2.1 _ hd_next1
              have hnc_σ : ¬ Collinear3 0 d_next.1 (sigmaFan 0 V E d_next.1 d_next.2) := hfan.2.2.2.2.1 _ hσ_e
              have ⟨hσ_pos, hσ_lt⟩ := h80 d_next.1 d_next.2 hd_next1
              have hpos1 : 0 < dotV (crossV d_next.1 d_next.2) u := by
                rcases eq_or_lt_of_le hnn1 with h0 | hpos
                · exfalso
                  obtain ⟨c, hc, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc_n hnc_u
                  rw [← h0] at hdot
                  have hsin0 : Real.sin (azim 0 d_next.1 d_next.2 u) = 0 :=
                    (mul_eq_zero.mp hdot.symm).resolve_left hc.ne'
                  have haz0 := azim_nonneg 0 d_next.1 d_next.2 u
                  have haz2 := azim_lt_two_pi 0 d_next.1 d_next.2 u
                  rcases sin_eq_zero_of_mem_Ico_two_pi haz0 haz2 hsin0 with h | h
                  · exact hu_w (unique_azim0_point_fan hfan hd_next1 hu_e h).symm
                  · have hadd := azim_add_of_le hnc_n hnc_σ hnc_u (by linarith)
                    have hpos_σu := (crossV_dot_pos_iff_azim hnc_σ hnc_u).mpr ⟨by linarith, by linarith⟩
                    rw [crossV_anticomm d_next.1 (sigmaFan 0 V E d_next.1 d_next.2), dotV_neg_left] at hpos_σu
                    linarith
                · exact hpos
              have hpos2 : 0 < dotV (crossV (sigmaFan 0 V E d_next.1 d_next.2) d_next.1) u := by
                rcases eq_or_lt_of_le hnn2 with h0 | hpos
                · exfalso
                  obtain ⟨c, hc, hdot⟩ := crossV_dot_eq_mul_sin_azim hnc_σ hnc_u
                  have h0' : dotV (crossV d_next.1 (sigmaFan 0 V E d_next.1 d_next.2)) u = 0 := by
                    rw [crossV_anticomm, dotV_neg_left, ← h0, neg_zero]
                  rw [h0'] at hdot
                  have hsin0 : Real.sin (azim 0 d_next.1 (sigmaFan 0 V E d_next.1 d_next.2) u) = 0 :=
                    (mul_eq_zero.mp hdot.symm).resolve_left hc.ne'
                  have haz0 := azim_nonneg 0 d_next.1 (sigmaFan 0 V E d_next.1 d_next.2) u
                  have haz2 := azim_lt_two_pi 0 d_next.1 (sigmaFan 0 V E d_next.1 d_next.2) u
                  rcases sin_eq_zero_of_mem_Ico_two_pi haz0 haz2 hsin0 with h | h
                  · exact hu_σ (unique_azim0_point_fan hfan hσ_e hu_e h).symm
                  · have h1_lt : azim 0 d_next.1 d_next.2 u < Real.pi := ((crossV_dot_pos_iff_azim hnc_n hnc_u).mp hpos1).2
                    by_cases hle : azim 0 d_next.1 d_next.2 u ≤ azim 0 d_next.1 d_next.2 (sigmaFan 0 V E d_next.1 d_next.2)
                    · have := hσ_min u hu_mem hu_w
                      exact hu_σ (unique_azim_point_fan hfan hd_next1 hu_e hσ_e (le_antisymm hle this))
                    · have hadd := azim_add_of_le hnc_n hnc_σ hnc_u (le_of_not_ge hle)
                      linarith
                · exact hpos
              have hu_w_mem : u ∈ wedge 0 d_next.1 d_next.2 (sigmaFan 0 V E d_next.1 d_next.2) :=
                (wedge_eq_inter_halfSpaces hnc_n hnc_σ hσ_pos hσ_lt).symm ▸ ⟨hpos1, hpos2⟩
              have hle := hσ_min u hu_mem hu_w
              linarith [hu_w_mem.2.2]
    obtain ⟨W, hW_open, hzW, hW_sub⟩ := hW_ex
    have hpre : Φ ⁻¹' W ∈ 𝓝 θ := hΦ_cont.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hzW)
    refine Filter.mem_of_superset hpre fun θ' hθ' => ?_
    have ⟨hcl', hxf'⟩ := hΦ_cl_xf θ'
    exact hW_sub ⟨⟨hθ', hcl'⟩, hxf'⟩
  -- 4. By connectedness of `ℝ`, `Sf = Set.univ`!
  have hSf_univ : Sf = Set.univ := isClopen_iff.mp ⟨hSf_closed, hSf_open⟩ |>.resolve_left hSf_ne.ne_empty
  -- 5. Hence `FU = f`!
  have hFU_eq_f : FU = f := by
    refine Set.Subset.antisymm (fun d' hd' => ?_) hf_sub_FU
    have hd'1 : d' ∈ dart1OfFan V E := hd'.1
    have hnc' : ¬ Collinear3 0 d'.1 d'.2 := hfan.2.2.2.2.1 _ hd'1
    set m' := d'.1 + d'.2
    have hm'_gt : m' ∈ affGt ({0} : Set V3) {d'.1, d'.2} :=
      (mem_affGt_zero_pair_iff hnc').mpr ⟨1, 1, zero_lt_one, zero_lt_one, by simp [m']⟩
    have hm'_ne0 : m' ≠ 0 := by
      intro h0
      have hcw := congrArg (crossV · d'.2) h0
      simp only [m', crossV_add_left, crossV_self, add_zero] at hcw
      have hz : crossV 0 d'.2 = 0 := by
        ext i; fin_cases i <;> simp [crossV_apply0, crossV_apply1, crossV_apply2]
      rw [hz] at hcw
      exact (crossV_ne_zero_iff_not_collinear3.mpr hnc') hcw
    set z' : V3 := (‖m'‖)⁻¹ • m'
    have hdz' : dotV z' z' = 1 := by
      rw [show z' = (‖m'‖)⁻¹ • m' from rfl, dotV_smul_left, dotV_smul_right, dotV_self_eq_norm_sq]
      have : 0 < ‖m'‖ := norm_pos_iff.mpr hm'_ne0; field_simp
    have hz'_gt : z' ∈ affGt ({0} : Set V3) {d'.1, d'.2} :=
      (mem_affGt_zero_pair_iff hnc').mpr ⟨(‖m'‖)⁻¹, (‖m'‖)⁻¹,
        inv_pos.mpr (norm_pos_iff.mpr hm'_ne0), inv_pos.mpr (norm_pos_iff.mpr hm'_ne0),
        by simp [z', m', smul_add]⟩
    have hz'_notU : z' ∉ U := fun h => (hU_sub h).2 ⟨{d'.1, d'.2}, hd'1,
      (mem_affGe_zero_pair_iff hnc').mpr ⟨(‖m'‖)⁻¹, (‖m'‖)⁻¹,
        (inv_pos.mpr (norm_pos_iff.mpr hm'_ne0)).le, (inv_pos.mpr (norm_pos_iff.mpr hm'_ne0)).le,
        by simp [z', m', smul_add]⟩⟩
    have hz'_cl : z' ∈ closure U := by
      obtain ⟨δm, hδm, hhb⟩ := edge_halfBall_subset_compOfDart hfan hd'1 hz'_gt
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcr_ne : crossV d'.1 d'.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc'
      set r := min (δm / (2 * ‖crossV d'.1 d'.2‖)) (ε / (2 * ‖crossV d'.1 d'.2‖))
      have hr : 0 < r := lt_min (div_pos hδm (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
        (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hcr_ne)))
      refine ⟨z' + r • crossV d'.1 d'.2, ?_, ?_⟩
      · rw [← hd'.2]; apply hhb
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show z' + r • crossV d'.1 d'.2 - z' =
            r • crossV d'.1 d'.2 by abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          have h1 : r ≤ δm / (2 * ‖crossV d'.1 d'.2‖) := min_le_left _ _
          have h2 : δm / (2 * ‖crossV d'.1 d'.2‖) * ‖crossV d'.1 d'.2‖ = δm / 2 := by field_simp
          nlinarith [norm_nonneg (crossV d'.1 d'.2)]
        · change 0 < dotV (crossV d'.1 d'.2) (z' + r • crossV d'.1 d'.2)
          simp only [z', m', dotV_add_right, dotV_smul_right, crossV_dot_self_left,
            crossV_dot_self_right, add_zero, mul_zero, zero_add]
          exact mul_pos hr (dotV_self_pos hcr_ne)
      · rw [dist_eq_norm, show z' - (z' + r • crossV d'.1 d'.2) = -(r • crossV d'.1 d'.2) by abel,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have h1 : r ≤ ε / (2 * ‖crossV d'.1 d'.2‖) := min_le_right _ _
        have h2 : ε / (2 * ‖crossV d'.1 d'.2‖) * ‖crossV d'.1 d'.2‖ = ε / 2 := by field_simp
        nlinarith [norm_nonneg (crossV d'.1 d'.2)]
    obtain ⟨θ', hθ'⟩ := hΦ_surj z' hz'_cl hz'_notU hdz'
    have hz'_Af : z' ∈ Af := hθ' ▸ (hSf_univ.symm ▸ Set.mem_univ θ' : θ' ∈ Sf)
    simp only [Af, Set.mem_iUnion] at hz'_Af
    obtain ⟨d, hd_f, hz'_ge⟩ := hz'_Af
    have hd1 : d ∈ dart1OfFan V E := (hf_sub_FU hd_f).1
    have heq_set : ({d.1, d.2} : Set V3) = {d'.1, d'.2} := by
      by_contra hne
      exact not_mem_other_edge_of_affGt hfan hd'1 hz'_gt hd1 hne hz'_ge
    have hcases : d' = d ∨ d' = (d.2, d.1) := by
      have h1 : d'.1 ∈ ({d.1, d.2} : Set V3) := heq_set.symm ▸ Set.mem_insert _ _
      have h2 : d'.2 ∈ ({d.1, d.2} : Set V3) := heq_set.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
      have hne' : d'.1 ≠ d'.2 := edge_ne_of_fan hfan hd'1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne'
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
      · exact absurd (h1.trans h2.symm) hne'
    rcases hcases with rfl | hswap
    · exact hd_f
    · exfalso
      have hp1 := hp0_pos d' hd'
      have hp2 := hp0_pos d (hf_sub_FU hd_f)
      rw [hswap, crossV_anticomm, dotV_neg_left] at hp1
      linarith
  exact ⟨f, hf_mem, hFU_eq_f, hU_eq.trans (by change ⋂ d ∈ FU, halfSpace d = faceCone f; rw [hFU_eq_f]; rfl)⟩

/-- **Degree-1 Face-Cone Bijection (`conformingBijectionFan` & `conformingHalfSpaceFan`)**:
`f ↦ faceCone f` is a bijection between `(hypermapOfFan 0 V E hfan).faceSet` and
`topologicalComponentYfan 0 V E`! -/
theorem faceCone_bijection_components {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (∀ f ∈ (hypermapOfFan 0 V E hfan).faceSet,
      faceCone f ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ f, compOfDart hfan d = faceCone f) ∧
    (∀ U ∈ topologicalComponentYfan 0 V E,
      ∃! f, f ∈ (hypermapOfFan 0 V E hfan).faceSet ∧ U = faceCone f) := by
  set H := hypermapOfFan 0 V E hfan
  have hface_eq : ∀ f ∈ H.faceSet, faceCone f ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ f, compOfDart hfan d = faceCone f := by
    rintro f ⟨d0, hd0, rfl⟩
    have hd01 : d0 ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd0
    set U := compOfDart hfan d0
    have hU : U ∈ topologicalComponentYfan 0 V E := compOfDart_mem_components hfan hd01
    obtain ⟨f', hf', hFU_eq, hU_eq⟩ := component_eq_unique_faceCone hfan hcard h80 hU
    have hd0_f' : d0 ∈ f' := hFU_eq ▸ ⟨hd01, rfl⟩
    obtain ⟨d', _, rfl⟩ := hf'
    have hff : H.face d0 = H.face d' := (Hypermap.face_eq_of_mem H hd0_f').symm
    have hU_eq' : U = faceCone (H.face d') := hU_eq
    change faceCone (H.face d0) ∈ topologicalComponentYfan 0 V E ∧
      ∀ d ∈ H.face d0, compOfDart hfan d = faceCone (H.face d0)
    rw [hff, ← hU_eq']
    refine ⟨hU, fun d hd => ?_⟩
    rw [← hff] at hd
    exact compOfDart_eq_of_mem_face hfan hcard h80 hd0 hd
  refine ⟨hface_eq, fun U hU => ?_⟩
  obtain ⟨f, hf, hFU, hU_eq⟩ := component_eq_unique_faceCone hfan hcard h80 hU
  refine ⟨f, ⟨hf, hU_eq⟩, fun f' ⟨hf', hU_eq'⟩ => ?_⟩
  obtain ⟨d', hd', rfl⟩ := hf'
  have hd'1 : d' ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd'
  have hc : compOfDart hfan d' = U :=
    ((hface_eq _ ⟨d', hd', rfl⟩).2 d' (mem_orbitMap_self _ d')).trans hU_eq'.symm
  have hd'_f : d' ∈ f := hFU ▸ ⟨hd'1, hc⟩
  obtain ⟨d0, _, rfl⟩ := hf
  exact (Hypermap.face_eq_of_mem H hd'_f).symm

/-- Pairwise disjointness and full `yfan` coverage by `{faceCone f | f ∈ H.faceSet}`! -/
theorem faceCones_partition_yfan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    ((hypermapOfFan 0 V E hfan).faceSet.PairwiseDisjoint faceCone) ∧
    (⋃ f ∈ (hypermapOfFan 0 V E hfan).faceSet, faceCone f) = yfan 0 V E := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨hmem_comp, hbij⟩ := faceCone_bijection_components hfan hcard h80
  constructor
  · intro f1 hf1 f2 hf2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨b1, _, hb1⟩ := (hmem_comp f1 hf1).1
    obtain ⟨b2, _, hb2⟩ := (hmem_comp f2 hf2).1
    have hEq : faceCone f1 = faceCone f2 := by
      rw [← hb1] at hx1 ⊢; rw [← hb2] at hx2 ⊢
      rw [connectedComponentIn_eq hx1, ← connectedComponentIn_eq hx2]
    obtain ⟨f, _, huniq⟩ := hbij (faceCone f1) (hmem_comp f1 hf1).1
    exact hne ((huniq f1 ⟨hf1, rfl⟩).trans (huniq f2 ⟨hf2, hEq⟩).symm)
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨f, hf, hxf⟩
      obtain ⟨b, _, hb⟩ := (hmem_comp f hf).1
      exact connectedComponentIn_subset (yfan 0 V E) b (hb.symm ▸ hxf)
    · intro hx
      have hU : connectedComponentIn (yfan 0 V E) x ∈ topologicalComponentYfan 0 V E := ⟨x, hx, rfl⟩
      obtain ⟨f, ⟨hf, hEq⟩, _⟩ := hbij _ hU
      exact ⟨f, hf, hEq ▸ mem_connectedComponentIn hx⟩

/-- **`SRPRNPL` in 15 lines (`(hypermapOfFan 0 V E hfan).Simple`)**:
Every face visits each vertex at most once! -/
theorem simple_hypermapOfFan {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E) :
    (hypermapOfFan 0 V E hfan).Simple := by
  set H := hypermapOfFan 0 V E hfan
  intro d hd
  ext d'
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hd'_n, hd'_f⟩
    -- `d' ∈ H.node d` implies `d'.1 = d.1`!
    have h1_eq : d'.1 = d.1 := by
      have hpow : ∀ k : ℕ, ((H.nodeMap ^ k) d).1 = d.1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          have hk : (H.nodeMap ^ k) d ∈ H.darts := H.nodeMap_permutes.pow_apply_mem k hd
          have hstep : H.nodeMap ((H.nodeMap ^ k) d) = nFanPair 0 V E ((H.nodeMap ^ k) d) :=
            hypermapOfFan_nodeMap_apply hfan hk
          rw [hstep]; exact ih
      obtain ⟨k, rfl⟩ := hd'_n
      exact hpow k
    by_contra hne
    have h2_ne : d.2 ≠ d'.2 := fun h => hne (Prod.ext h1_eq h.symm)
    -- Both `d` and `d'` belong to `f = H.face d`, so `faceCone f` lies in BOTH vertex wedges at `d.1`!
    have hd1 : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd
    have hd'H : d' ∈ H.darts := by
      obtain ⟨k, rfl⟩ := hd'_f; exact H.faceMap_permutes.pow_apply_mem k hd
    have hd'1 : d' ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd'H
    have hcomp_ne : (faceCone (H.face d)).Nonempty := by
      obtain ⟨b0, hb0, hb0_eq⟩ := (faceCone_bijection_components hfan hcard h80).1 (H.face d) ⟨d, hd, rfl⟩ |>.1
      exact ⟨b0, hb0_eq ▸ mem_connectedComponentIn hb0⟩
    obtain ⟨p, hp⟩ := hcomp_ne
    -- Helper: for any `e ∈ H.face d`, `faceCone (H.face d) ⊆ wedge 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2)`.
    have hsub_wedge : ∀ e ∈ H.face d, p ∈ wedge 0 e.1 e.2 (sigmaFan 0 V E e.1 e.2) := by
      intro e he_f
      have heH : e ∈ H.darts := by
        obtain ⟨k, rfl⟩ := he_f; exact H.faceMap_permutes.pow_apply_mem k hd
      have he1 : e ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp heH
      have hv : e.1 ∈ V := (fan_mem_of_edge hfan he1).1
      have hw_mem : e.2 ∈ setOfEdge e.1 V E := (properties_of_setOfEdge_fan 0 V E e.1 e.2 hfan).mp he1
      have hne_s : setOfEdge e.1 V E ≠ {e.2} := by
        intro hs; have := hcard e.1 hv; rw [hs, Set.ncard_singleton] at this; omega
      have hσ_e : {e.1, sigmaFan 0 V E e.1 e.2} ∈ E :=
        (properties_of_setOfEdge_fan 0 V E e.1 _ hfan).mpr (SIGMA_FAN hne_s hfan hw_mem).1
      set e_prev : V3 × V3 := (sigmaFan 0 V E e.1 e.2, e.1)
      have he_prev1 : e_prev ∈ dart1OfFan V E := by show {sigmaFan 0 V E e.1 e.2, e.1} ∈ E; rwa [Set.pair_comm]
      have he_prevH : e_prev ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr he_prev1
      have hf_prev : H.faceMap e_prev = e := by
        have h1 : H.faceMap e_prev = fFanPair 0 V E e_prev :=
          hypermapOfFan_faceMap_apply hfan he_prevH
        rw [h1]; unfold fFanPair; refine Prod.ext rfl ?_
        show inverseSigmaFan 0 V E e.1 (sigmaFan 0 V E e.1 e.2) = e.2
        rw [← inverse_sigma_fan_eq_inverse1 hfan hσ_e]
        exact (INVERSE1_SIGMA_FAN (v := e.1) hfan).2.2 e.2 he1
      have he_prev_f : e_prev ∈ H.face d := by
        have h1 : e ∈ H.face e_prev := ⟨1, by simpa using hf_prev⟩
        rw [Hypermap.face_eq_of_mem H he_f, ← Hypermap.face_eq_of_mem H h1]
        exact mem_orbitMap_self _ e_prev
      have hp1 : p ∈ halfSpace e := Set.mem_iInter₂.mp hp e he_f
      have hp2 : p ∈ halfSpace e_prev := Set.mem_iInter₂.mp hp e_prev he_prev_f
      have ⟨hpos, hlt⟩ := h80 e.1 e.2 he1
      have hweq := wedge_eq_inter_halfSpaces (hfan.2.2.2.2.1 _ he1) (hfan.2.2.2.2.1 _ hσ_e) hpos hlt
      rw [hweq]; exact ⟨hp1, hp2⟩
    have hp_w1 := hsub_wedge d (mem_orbitMap_self _ d)
    have hp_w2 := hsub_wedge d' hd'_f
    rw [h1_eq] at hp_w2
    have hdisj := vertex_wedges_disjoint hfan hcard h80 hd1 (h1_eq ▸ hd'1) h2_ne
    exact Set.disjoint_left.mp hdisj hp_w1 hp_w2
  · rintro rfl
    exact ⟨mem_orbitMap_self _ _, mem_orbitMap_self _ _⟩

/-- Every face of a fully-surrounded fan has size `≥ 3`! -/
theorem face_ncard_ge_three {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet) :
    3 ≤ f.ncard := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨d0, hd0, rfl⟩ := hf
  have hd01 : d0 ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd0
  set d1 := H.faceMap d0
  set d2 := H.faceMap d1
  have hd1_f : d1 ∈ H.face d0 := ⟨1, by simp [d1]⟩
  have hd2_f : d2 ∈ H.face d0 := ⟨2, by simp [d2, d1, pow_succ', Equiv.Perm.mul_apply]⟩
  have hd0_f : d0 ∈ H.face d0 := mem_orbitMap_self _ d0
  have hd1_eq : d1 = fFanPair 0 V E d0 := hypermapOfFan_faceMap_apply hfan hd0
  have hd0_ne_d1 : d0 ≠ d1 := by
    rw [hd1_eq]; exact (f_fan_no_fix hfan d0 hd01).symm
  have hd1H : d1 ∈ H.darts := H.faceMap_permutes.apply_mem hd0
  have hd11 : d1 ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd1H
  have hd2_eq : d2 = fFanPair 0 V E d1 := hypermapOfFan_faceMap_apply hfan hd1H
  have hd1_ne_d2 : d1 ≠ d2 := by
    rw [hd2_eq]; exact (f_fan_no_fix hfan d1 hd11).symm
  have hd0_ne_d2 : d0 ≠ d2 := by
    intro heq
    -- If `H.faceMap d1 = d0`, then `d1.2 = d0.1` and `d1.1 = d0.2`, so `d1 = (d0.2, d0.1)`,
    -- making `faceCone (H.face d0) ⊆ halfSpace d0 ∩ halfSpace (d0.2, d0.1) = ∅`!
    have h1 : d1.1 = d0.2 := by rw [hd1_eq]; rfl
    have h2 : d1.2 = d0.1 := by
      have := congrArg Prod.fst heq
      rw [hd2_eq] at this; exact this.symm
    have hd1_swap : d1 = (d0.2, d0.1) := Prod.ext h1 h2
    obtain ⟨b0, hb0, hb0_eq⟩ := (faceCone_bijection_components hfan hcard h80).1 (H.face d0) ⟨d0, hd0, rfl⟩ |>.1
    have hp : b0 ∈ faceCone (H.face d0) := hb0_eq ▸ mem_connectedComponentIn hb0
    have hpos0 : 0 < dotV (crossV d0.1 d0.2) b0 := Set.mem_iInter₂.mp hp d0 hd0_f
    have hpos1 : 0 < dotV (crossV d1.1 d1.2) b0 := Set.mem_iInter₂.mp hp d1 hd1_f
    rw [hd1_swap, crossV_anticomm, dotV_neg_left] at hpos1
    linarith
  have hsub : ({d0, d1, d2} : Set (V3 × V3)) ⊆ H.face d0 := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({d0, d1, d2} : Set (V3 × V3)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hd0_ne_d1, hd0_ne_d2]),
      Set.ncard_insert_of_notMem (by simp [hd1_ne_d2]), Set.ncard_singleton]
  exact le_trans (le_of_eq hcard3.symm) (Set.ncard_le_ncard hsub (Hypermap.face_finite H d0))

/-- Strict convexity of face vertices (also yields `GGZWYRM` / `conformingDiagonalFan`!):
for any dart `d1 ∈ f` and any vertex `v = d2.1` (`d2 ∈ f`) distinct from `d1.1` and `d1.2`,
`0 < dotV (crossV d1.1 d1.2) v`! -/
theorem face_vertex_strict_pos {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E) (hcard : ∀ v ∈ V, 1 < (setOfEdge v V E).ncard) (h80 : fan80 0 V E)
    {f : Set (V3 × V3)} (hf : f ∈ (hypermapOfFan 0 V E hfan).faceSet)
    {d1 d2 : V3 × V3} (hd1 : d1 ∈ f) (hd2 : d2 ∈ f)
    (hne1 : d2.1 ≠ d1.1) (hne2 : d2.1 ≠ d1.2) :
    0 < dotV (crossV d1.1 d1.2) d2.1 := by
  set H := hypermapOfFan 0 V E hfan
  obtain ⟨hmem_comp, _⟩ := faceCone_bijection_components hfan hcard h80
  have hd1H : d1 ∈ H.darts := by
    obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hd1; exact H.faceMap_permutes.pow_apply_mem k hd0
  have hd2H : d2 ∈ H.darts := by
    obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hd2; exact H.faceMap_permutes.pow_apply_mem k hd0
  have hd11 : d1 ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd1H
  have hd21 : d2 ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hd2H
  -- Every vertex `d.1` (`d ∈ f`) lies in `closure (faceCone f)`!
  have hcl_vertex : ∀ d ∈ f, d.1 ∈ closure (faceCone f) := by
    intro d hdf
    have hdH : d ∈ H.darts := by
      obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hdf; exact H.faceMap_permutes.pow_apply_mem k hd0
    have hde : d ∈ dart1OfFan V E := (finite_dart1_fan hfan).mem_toFinset.mp hdH
    have hc : compOfDart hfan d = faceCone f := (hmem_comp f hf).2 d hdf
    obtain ⟨δ, hδ, hsub, _⟩ := vertex_wedge_subset_compOfDart hfan hcard h80 hde
    rw [Metric.mem_closure_iff]
    intro ε hε
    set z := sigmaFan 0 V E d.1 d.2
    have hnc_d : ¬ Collinear3 0 d.1 d.2 := hfan.2.2.2.2.1 _ hde
    have hv : d.1 ∈ V := (fan_mem_of_edge hfan hde).1
    have hne_s : setOfEdge d.1 V E ≠ {d.2} := by
      intro hs; have := hcard d.1 hv; rw [hs, Set.ncard_singleton] at this; omega
    have hz_e : {d.1, z} ∈ E := (properties_of_setOfEdge_fan 0 V E d.1 _ hfan).mpr
      (SIGMA_FAN hne_s hfan ((properties_of_setOfEdge_fan 0 V E d.1 d.2 hfan).mp hde)).1
    have ⟨hpos, hlt⟩ := h80 d.1 d.2 hde
    have hdot1 : 0 < dotV (crossV d.1 d.2) z :=
      (crossV_dot_pos_iff_azim hnc_d (hfan.2.2.2.2.1 _ hz_e)).mpr ⟨hpos, hlt⟩
    have hdot2 : 0 < dotV (crossV z d.1) d.2 := by
      rw [crossV_dot_cycle z d.1 d.2]; exact hdot1
    set u := d.2 + z
    have hu0 : u ≠ 0 := by
      intro h0
      have := congrArg (dotV (crossV d.1 d.2)) h0
      rw [dotV_add_right, crossV_dot_self_right, zero_add, dotV_zero_right] at this
      exact hdot1.ne' this
    set r := min (δ / (2 * ‖u‖)) (ε / (2 * ‖u‖))
    have hr : 0 < r := lt_min (div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hu0)))
      (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hu0)))
    refine ⟨d.1 + r • u, ?_, ?_⟩
    · rw [← hc]; apply hsub
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show d.1 + r • u - d.1 = r • u by abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have h1 : r ≤ δ / (2 * ‖u‖) := min_le_left _ _
        have h2 : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by field_simp
        nlinarith [norm_nonneg u]
      · change 0 < dotV (crossV d.1 d.2) (d.1 + r • (d.2 + z))
        rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_left,
          crossV_dot_self_right, zero_add, zero_add]
        exact mul_pos hr hdot1
      · change 0 < dotV (crossV z d.1) (d.1 + r • (d.2 + z))
        rw [dotV_add_right, dotV_smul_right, dotV_add_right, crossV_dot_self_right,
          crossV_dot_self_left, add_zero, zero_add]
        exact mul_pos hr hdot2
    · rw [dist_eq_norm, show d.1 - (d.1 + r • u) = -(r • u) by abel, norm_neg,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have h1 : r ≤ ε / (2 * ‖u‖) := min_le_right _ _
      have h2 : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp
      nlinarith [norm_nonneg u]
  have hcl_nn : ∀ d ∈ f, ∀ d' ∈ f, 0 ≤ dotV (crossV d.1 d.2) d'.1 := fun d hdf d' hd'f =>
    closure_minimal (fun y hy => show 0 ≤ dotV (crossV d.1 d.2) y from le_of_lt (Set.mem_iInter₂.mp hy d hdf))
      (isClosed_le continuous_const (dotV_continuous_right _)) (hcl_vertex d' hd'f)
  have hnn : 0 ≤ dotV (crossV d1.1 d1.2) d2.1 := hcl_nn d1 hd1 d2 hd2
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hnc1 : ¬ Collinear3 0 d1.1 d1.2 := hfan.2.2.2.2.1 _ hd11
    have hcr1 : crossV d1.1 d1.2 ≠ 0 := crossV_ne_zero_iff_not_collinear3.mpr hnc1
    have hexp := expand_in_plane hcr1 h0.symm
    set a := dotV (crossV d2.1 d1.2) (crossV d1.1 d1.2) / dotV (crossV d1.1 d1.2) (crossV d1.1 d1.2)
    set b := dotV (crossV d1.1 d2.1) (crossV d1.1 d1.2) / dotV (crossV d1.1 d1.2) (crossV d1.1 d1.2)
    -- `d2.1 = a • d1.1 + b • d1.2`.
    have hv2 : d2.1 ∈ V := (fan_mem_of_edge hfan hd21).1
    have hv2_ne0 : d2.1 ≠ 0 := fun h => hfan.2.2.2.1 (h ▸ hv2)
    -- Cannot have `a ≥ 0 ∧ b ≥ 0` (by `fan7`!).
    have hnot_nn : ¬ (0 ≤ a ∧ 0 ≤ b) := by
      rintro ⟨ha, hb⟩
      have hmem1 : d2.1 ∈ affGe ({0} : Set V3) {d1.1, d1.2} :=
        (mem_affGe_zero_pair_iff hnc1).mpr ⟨a, b, ha, hb, hexp⟩
      have hmem2 : d2.1 ∈ affGe ({0} : Set V3) {d2.1} := by
        have hfin : ({0} ∪ {d2.1} : Set V3).Finite := (Set.finite_singleton 0).union (Set.finite_singleton _)
        refine ⟨fun z => if z = d2.1 then 1 else 0, hfin, ?_, ?_, ?_⟩
        · rw [sum_insert_single_v hfin hv2_ne0.symm]; simp [hv2_ne0.symm]
        · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz; simp
        · rw [sum_insert_single_s hfin hv2_ne0.symm]; simp [hv2_ne0.symm]
      have hinter := hfan.2.2.2.2.2 {d2.1} (Or.inr ⟨d2.1, hv2, rfl⟩) {d1.1, d1.2} (Or.inl hd11)
      have hemp : ({d2.1} ∩ {d1.1, d1.2} : Set V3) = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hz, h1 | h2⟩; exact hne1 (hz.symm.trans h1); exact hne2 (hz.symm.trans h2)
      have hmem0 : d2.1 ∈ affGe ({0} : Set V3) ∅ := by
        rw [← hemp, ← hinter]; exact ⟨hmem2, hmem1⟩
      obtain ⟨g, hfin, hsum, _, _⟩ := hmem0
      have hfs : hfin.toFinset = {0} := by ext z; simp
      rw [hfs, Finset.sum_singleton, smul_zero] at hsum
      exact hv2_ne0 hsum
    -- Helper: `d_prev` and `d_next` of `d1` in `f` give strictly positive triple products!
    set d1_next := H.faceMap d1
    have hd1_next_f : d1_next ∈ f := by
      obtain ⟨d0, hd0, rfl⟩ := hf; obtain ⟨k, rfl⟩ := hd1
      exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
    have hd1_next_eq : d1_next = fFanPair 0 V E d1 := hypermapOfFan_faceMap_apply hfan hd1H
    have hdot_next : 0 < dotV (crossV d1_next.1 d1_next.2) d1.1 := by
      have hd1_next1 : d1_next ∈ dart1OfFan V E :=
        (finite_dart1_fan hfan).mem_toFinset.mp (H.faceMap_permutes.apply_mem hd1H)
      have hσ : sigmaFan 0 V E d1_next.1 d1_next.2 = d1.1 := by
        have he_sw : {d1.2, d1.1} ∈ E := by rw [Set.pair_comm]; exact hd11
        have hinv : d1_next.2 = inverse1SigmaFan 0 V E d1.2 d1.1 := by
          rw [hd1_next_eq]; exact (inverse_sigma_fan_eq_inverse1 hfan he_sw).symm
        have h1 : d1_next.1 = d1.2 := by rw [hd1_next_eq]; rfl
        rw [h1, hinv]; exact (INVERSE1_SIGMA_FAN (v := d1.2) hfan).2.1 d1.1 he_sw
      have ⟨hp, hl⟩ := h80 d1_next.1 d1_next.2 hd1_next1
      have hnc_n := hfan.2.2.2.2.1 _ hd1_next1
      have hnc_σ : ¬ Collinear3 0 d1_next.1 (sigmaFan 0 V E d1_next.1 d1_next.2) := by
        rw [hσ]; have : d1_next.1 = d1.2 := by rw [hd1_next_eq]; rfl
        rw [this]; exact hfan.2.2.2.2.1 _ (by rw [Set.pair_comm]; exact hd11)
      rw [← hσ]
      exact (crossV_dot_pos_iff_azim hnc_n hnc_σ).mpr ⟨hp, hl⟩
    set z1 := sigmaFan 0 V E d1.1 d1.2
    set d1_prev : V3 × V3 := (z1, d1.1)
    have hd1_prev_f : d1_prev ∈ f := by
      have hv1 : d1.1 ∈ V := (fan_mem_of_edge hfan hd11).1
      have hw1 : d1.2 ∈ setOfEdge d1.1 V E := (properties_of_setOfEdge_fan 0 V E d1.1 d1.2 hfan).mp hd11
      have hne_s : setOfEdge d1.1 V E ≠ {d1.2} := by
        intro hs; have := hcard d1.1 hv1; rw [hs, Set.ncard_singleton] at this; omega
      have hz1_e : {d1.1, z1} ∈ E := (properties_of_setOfEdge_fan 0 V E d1.1 _ hfan).mpr (SIGMA_FAN hne_s hfan hw1).1
      have hp1 : d1_prev ∈ dart1OfFan V E := by show {z1, d1.1} ∈ E; rwa [Set.pair_comm]
      have hpH : d1_prev ∈ H.darts := (finite_dart1_fan hfan).mem_toFinset.mpr hp1
      have hfp : H.faceMap d1_prev = d1 := by
        have h1 : H.faceMap d1_prev = fFanPair 0 V E d1_prev := hypermapOfFan_faceMap_apply hfan hpH
        rw [h1]; unfold fFanPair; refine Prod.ext rfl ?_
        show inverseSigmaFan 0 V E d1.1 z1 = d1.2
        rw [← inverse_sigma_fan_eq_inverse1 hfan hz1_e]
        exact (INVERSE1_SIGMA_FAN (v := d1.1) hfan).2.2 d1.2 hd11
      obtain ⟨d0, hd0, rfl⟩ := hf
      have h1 : d1 ∈ H.face d1_prev := ⟨1, by simpa using hfp⟩
      change d1_prev ∈ H.face d0
      rw [Hypermap.face_eq_of_mem H hd1, ← Hypermap.face_eq_of_mem H h1]
      exact mem_orbitMap_self _ d1_prev
    have hdot_prev : 0 < dotV (crossV d1_prev.1 d1_prev.2) d1.2 := by
      have hv1 : d1.1 ∈ V := (fan_mem_of_edge hfan hd11).1
      have hw1 : d1.2 ∈ setOfEdge d1.1 V E := (properties_of_setOfEdge_fan 0 V E d1.1 d1.2 hfan).mp hd11
      have hne_s : setOfEdge d1.1 V E ≠ {d1.2} := by
        intro hs; have := hcard d1.1 hv1; rw [hs, Set.ncard_singleton] at this; omega
      have hz1_e : {d1.1, z1} ∈ E := (properties_of_setOfEdge_fan 0 V E d1.1 _ hfan).mpr (SIGMA_FAN hne_s hfan hw1).1
      have ⟨hp, hl⟩ := h80 d1.1 d1.2 hd11
      have hpos := (crossV_dot_pos_iff_azim hnc1 (hfan.2.2.2.2.1 _ hz1_e)).mpr ⟨hp, hl⟩
      show 0 < dotV (crossV z1 d1.1) d1.2
      rw [crossV_dot_cycle z1 d1.1 d1.2]; exact hpos
    -- Now dot `d2.1 = a • d1.1 + b • d1.2` with `crossV d1_next.1 d1_next.2` and `crossV d1_prev.1 d1_prev.2`!
    have hdn_ge : 0 ≤ dotV (crossV d1_next.1 d1_next.2) d2.1 := hcl_nn d1_next hd1_next_f d2 hd2
    have hdp_ge : 0 ≤ dotV (crossV d1_prev.1 d1_prev.2) d2.1 := hcl_nn d1_prev hd1_prev_f d2 hd2
    have h1_next : d1_next.1 = d1.2 := by rw [hd1_next_eq]; rfl
    have hdn_eq : dotV (crossV d1_next.1 d1_next.2) d2.1 = a * dotV (crossV d1_next.1 d1_next.2) d1.1 := by
      conv_lhs => rw [hexp]
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right, ← h1_next, crossV_dot_self_left, mul_zero, add_zero]
    have hdp_eq : dotV (crossV d1_prev.1 d1_prev.2) d2.1 = b * dotV (crossV d1_prev.1 d1_prev.2) d1.2 := by
      conv_lhs => rw [hexp]
      rw [dotV_add_right, dotV_smul_right, dotV_smul_right,
        show d1_prev.2 = d1.1 from rfl, crossV_dot_self_right, mul_zero, zero_add]
    have ha_nn : 0 ≤ a := nonneg_of_mul_nonneg_left (hdn_eq ▸ hdn_ge) hdot_next
    have hb_nn : 0 ≤ b := nonneg_of_mul_nonneg_left (hdp_eq ▸ hdp_ge) hdot_prev
    exact hnot_nn ⟨ha_nn, hb_nn⟩
  · exact hpos

end Kepler.Text.Fan.GaussBonnet
