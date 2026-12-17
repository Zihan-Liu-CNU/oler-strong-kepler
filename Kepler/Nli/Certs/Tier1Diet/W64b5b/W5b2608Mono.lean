/-
Kepler.Nli.Tier1Diet.W64b5b.W5b2608Mono — Zero-sqrt/zero-atan `y1`-monotonicity
bridge (`d1_pos_260`) for `#11 nliLp_2608321088x` (`y4 = 63/25`, `y3 ≤ y2`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Lp232Concave
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound
public import Kepler.Nli.Engines.FlatJet56.Sound
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_2608321088x

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 FoldI deltaXY boxValidB)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.FlatJet56

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 2500000

private theorem sq_mem_252_m {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 :=
  ⟨by nlinarith, by nlinarith⟩

private theorem checkSimTreeFlat56_sound_v_m
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (tagOk : Nat → Nat → Bool)
    (guard : Option LpGuard)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ (b : CBox6) (_ : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : FlatJet6),
        (∀ x, (tBox b).mem x → (tBox root).mem x) →
        tagOk idx tags = true →
        pEvalRootFlat56 (mkFlatBox56 b) (mk tags sqrts) = some r →
        mk tags sqrts ≠ [] →
        ∃ ff fs, FoldI evalLpFunI (mk tags sqrts) [] = some (ff :: fs) ∧
          (∀ x, (tBox b).mem x → ff x = F x))) :
    ∀ (tree : SimTreeL2Plus) (symPairs : List (Fin 6 × Fin 6)) (cur : CBox6),
      (∀ x, (tBox cur).mem x → (tBox root).mem x) →
      simTreeTagOk tagOk tree = true →
      checkSimTreeFlat56 mkDags guard symPairs cur tree = true →
      ∀ x, (tBox cur).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) → guardActive guard x →
        ∃ F ∈ Fs, 0 < F x :=
  checkSimTreeFlat56_sound mkDags Fs tagOk guard root hlen
    (fun idx mk F hmk hF => (hspec idx mk F hmk hF).2)

private theorem sqrt_ge_quad_133_513 {t : ℝ} (hlo : 133 ≤ t) (hhi : t ≤ 513) :
    57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2 ≤ Real.sqrt t := by
  have hq_nonneg : 0 ≤ 57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2 := by nlinarith
  rw [Real.le_sqrt hq_nonneg (by linarith)]
  have hP : 0 ≤ t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2 := by
    by_cases h1 : t ≤ 323
    · set u := t - 133; set v := 323 - t
      have hu : 0 ≤ u := by linarith
      have hv : 0 ≤ v := by linarith
      have hid : 190 ^ 4 * (t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2) =
          (350972674673151 / 100000000000000 : ℝ) * v ^ 4 +
          4 * (862837786119081 / 100000000000000 : ℝ) * u * v ^ 3 +
          6 * (810090506444911 / 100000000000000 : ℝ) * u ^ 2 * v ^ 2 +
          4 * (546336449907641 / 100000000000000 : ℝ) * u ^ 3 * v +
          (335039498274271 / 100000000000000 : ℝ) * u ^ 4 := by
        simp only [u, v]; ring
      have hpos : 0 ≤ 190 ^ 4 * (t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2) := by
        rw [hid]; positivity
      nlinarith
    · push Not at h1
      by_cases h2 : t ≤ 418
      · set u := t - 323; set v := 418 - t
        have hu : 0 ≤ u := by linarith
        have hv : 0 ≤ v := by linarith
        have hid : 95 ^ 4 * (t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2) =
            (335039498274271 / 100000000000000 : ℝ) * v ^ 4 +
            4 * (114695511228793 / 50000000000000 : ℝ) * u * v ^ 3 +
            6 * (34214205716719 / 25000000000000 : ℝ) * u ^ 2 * v ^ 2 +
            4 * (11296235590377 / 12500000000000 : ℝ) * u ^ 3 * v +
            (7326833435391 / 6250000000000 : ℝ) * u ^ 4 := by
          simp only [u, v]; ring
        have hpos : 0 ≤ 95 ^ 4 * (t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2) := by
          rw [hid]; positivity
        nlinarith
      · push Not at h2
        set u := t - 418; set v := 513 - t
        have hu : 0 ≤ u := by linarith
        have hv : 0 ≤ v := by linarith
        have hid : 95 ^ 4 * (t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2) =
            (7326833435391 / 6250000000000 : ℝ) * v ^ 4 +
            4 * (18011098151187 / 12500000000000 : ℝ) * u * v ^ 3 +
            6 * (61073655959959 / 25000000000000 : ℝ) * u ^ 2 * v ^ 2 +
            4 * (222572988898763 / 50000000000000 : ℝ) * u ^ 3 * v +
            (768308115742191 / 100000000000000 : ℝ) * u ^ 4 := by
          simp only [u, v]; ring
        have hpos : 0 ≤ 95 ^ 4 * (t - (57 / 10 + (231 / 5000 : ℝ) * t - (263 / 10000000 : ℝ) * t ^ 2) ^ 2) := by
          rw [hid]; positivity
        nlinarith
  linarith

private theorem w5b_arctan_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - (t - t ^ 3 / 3)
  have hhd : ∀ t : ℝ, HasDerivAt f (t ^ 4 / (1 + t ^ 2)) t := fun t => by
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 3) (1 - t ^ 2) t := by
      have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3) t :=
        (hasDerivAt_pow 3 t).div_const 3
      exact ((hasDerivAt_id t).sub h3).congr_deriv (by norm_num)
    refine (h1.sub h2).congr_deriv ?_
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hhd t).continuousAt.continuousWithinAt)
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hhd t).deriv]; positivity)
  have h0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  simp only [f, Real.arctan_zero] at h0; norm_num at h0; linarith

private theorem w5b_arctan_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  let f : ℝ → ℝ := fun t => (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t
  have hhd : ∀ t : ℝ, HasDerivAt f (t ^ 6 / (1 + t ^ 2)) t := fun t => by
    have h1 := Real.hasDerivAt_arctan t
    have h2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 3 + u ^ 5 / 5) (1 - t ^ 2 + t ^ 4) t := by
      have h3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3) t :=
        (hasDerivAt_pow 3 t).div_const 3
      have h5 : HasDerivAt (fun u : ℝ => u ^ 5 / 5) (((5 : ℕ) : ℝ) * t ^ (5 - 1) / 5) t :=
        (hasDerivAt_pow 5 t).div_const 5
      exact (((hasDerivAt_id t).sub h3).add h5).congr_deriv (by norm_num)
    refine (h2.sub h1).congr_deriv ?_
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hhd t).continuousAt.continuousWithinAt)
      (fun t _ => (hhd t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hhd t).deriv]; positivity)
  have h0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  simp only [f, Real.arctan_zero] at h0; norm_num at h0; linarith

private theorem atan_ge_96_sub {t : ℝ} (ht : t ≤ 7 / 20) :
    (24 / 25 : ℝ) * t - 6 / 1000 ≤ Real.arctan t := by
  let h : ℝ → ℝ := fun u => Real.arctan u - (24 / 25 : ℝ) * u + 6 / 1000
  have hhd : ∀ u : ℝ, HasDerivAt h (1 / (1 + u ^ 2) - 24 / 25) u := fun u => by
    have h1 := Real.hasDerivAt_arctan u
    have h2 : HasDerivAt (fun v : ℝ => (24 / 25 : ℝ) * v) ((24 / 25 : ℝ) * 1) u :=
      (hasDerivAt_id u).const_mul (24 / 25 : ℝ)
    exact ((h1.sub h2).add_const (6 / 1000 : ℝ)).congr_deriv (by simp [one_div])
  set s := (Real.sqrt 24)⁻¹
  have hs24_pos : (0 : ℝ) < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < s := inv_pos.mpr hs24_pos
  have hs_sq : s ^ 2 = 1 / 24 := by
    simp only [s, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]; ring
  have hs24_gt : (489 / 100 : ℝ) < Real.sqrt 24 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_lt : s < 7 / 20 := by
    simp only [s]; rw [inv_lt_comm₀ hs24_pos (by norm_num)]; linarith
  have hneg_val : 0 ≤ h (-s) := by
    have hp5 := w5b_arctan_le_poly5 (le_of_lt hs_pos)
    have hodd : Real.arctan (-s) = -Real.arctan s := Real.arctan_neg s
    have hs3 : s ^ 3 = s / 24 := by rw [show s ^ 3 = s * s ^ 2 by ring, hs_sq]; ring
    have hs5 : s ^ 5 = s / 576 := by rw [show s ^ 5 = s * (s ^ 2) ^ 2 by ring, hs_sq]; ring
    have hs_ub : s < 100 / 489 := by
      simp only [s]; rw [inv_lt_comm₀ hs24_pos (by norm_num)]; linarith
    simp only [h, hodd]
    rw [hs3, hs5] at hp5; linarith
  have htop_val : 0 ≤ h (7 / 20) := by
    have hc := w5b_arctan_ge_sub_cube (x := (7 / 20 : ℝ)) (by norm_num)
    simp only [h]; norm_num at hc; linarith
  have hres : 0 ≤ h t := by
    by_cases h1 : t ≤ -s
    · have hanti : AntitoneOn h (Set.Iic (-s)) :=
        antitoneOn_of_deriv_nonpos (convex_Iic (-s))
          (fun u _ => (hhd u).continuousAt.continuousWithinAt)
          (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            have hu' : u ∈ Set.Iic (-s) := interior_subset hu
            change u ≤ -s at hu'
            rw [(hhd u).deriv]
            have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
            rw [sub_nonpos, div_le_div_iff₀ hpos (by norm_num)]
            have hu2 : s ^ 2 ≤ u ^ 2 := by nlinarith
            rw [hs_sq] at hu2; linarith)
      exact le_trans hneg_val (hanti h1 Set.self_mem_Iic h1)
    · push Not at h1
      by_cases h2 : t ≤ s
      · have hmono : MonotoneOn h (Set.Icc (-s) s) :=
          monotoneOn_of_deriv_nonneg (convex_Icc (-s) s)
            (fun u _ => (hhd u).continuousAt.continuousWithinAt)
            (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu; rw [(hhd u).deriv]
              have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
              rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hpos]
              have hu2 : u ^ 2 ≤ s ^ 2 := by nlinarith [hu.1, hu.2]
              rw [hs_sq] at hu2; linarith)
        exact le_trans hneg_val (hmono ⟨le_rfl, by linarith⟩ ⟨le_of_lt h1, h2⟩ (le_of_lt h1))
      · push Not at h2
        have hanti : AntitoneOn h (Set.Icc s (7 / 20)) :=
          antitoneOn_of_deriv_nonpos (convex_Icc s (7 / 20))
            (fun u _ => (hhd u).continuousAt.continuousWithinAt)
            (fun u _ => (hhd u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [interior_Icc] at hu; rw [(hhd u).deriv]
              have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
              rw [sub_nonpos, div_le_div_iff₀ hpos (by norm_num)]
              have hu2 : s ^ 2 ≤ u ^ 2 := by nlinarith [hu.1, hu.2]
              rw [hs_sq] at hu2; linarith)
        exact le_trans htop_val (hanti ⟨le_of_lt h2, ht⟩ ⟨le_of_lt hs_lt, le_rfl⟩ ht)
  simp only [h] at hres; linarith

private theorem vocab_mkD1AlgQuadAdapter (aDih c0 c1 c2 cSlope : OxI.QR)
    (tags : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ Shards.mkD1AlgQuadAdapter aDih c0 c1 c2 cSlope tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold Shards.mkD1AlgQuadAdapter Shards.mkD1AlgQuadNodes at h
  repeat' (first | rcases List.mem_append.mp h with h | h)
  · exact vocab_lpPrelude nd h
  · simp only [Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    repeat' (rcases h with rfl | h; simp)
  · exact vocab_deltaFromABlock _ _ _ _ _ _ _ nd h
  · exact vocab_ups _ _ _ _ nd h
  · exact vocab_ups _ _ _ _ nd h
  · simp only [Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
  · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
  · exact vocab_d4 _ _ _ _ _ _ _ _ nd h
  · simp only [Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    repeat' (rcases h with rfl | h; simp)
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
      List.mem_cons, List.not_mem_nil, or_false] at h
    repeat' (rcases h with rfl | h; simp)

open OxI (idxGetG) in
open Kepler.Nli.Engines.OxCompact (mk2 mkc FoldI fold_cons_eq fold_append_chain idxGetG_append idxGetG_cons_old idxGetG_cons_top sumX) in
private theorem fold_mkD1AlgQuadNodes (aDih c0 c1 c2 cSlope : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (Shards.mkD1AlgQuadNodes aDih c0 c1 c2 cSlope) [] = some (ff :: fs) ∧
      (∀ x : Fin 6 → ℝ,
        let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
        let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
        let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
        let d41 := deltaX4 x1 x2 x3 x4 x5 x6
        let d42 := deltaX4 x2 x3 x1 x5 x6 x4
        let d43 := deltaX4 x3 x1 x2 x6 x4 x5
        let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) +
          d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
        let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
        let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
        ff x = ((rho (x 0) + (qrToQ aDih : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
          ((qrToQ c0 : ℝ) + deltaXY x * ((qrToQ c1 : ℝ) - deltaXY x * (qrToQ c2 : ℝ))) +
          (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ cSlope : ℝ)) * (x 0 * 2)⁻¹) := by
  obtain ⟨acc0, hfold0, hlen0, hinv0⟩ := fold_lpPreludeNodes
  -- bHead: 11 nodes (24..34)
  obtain ⟨h0, hh0⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 * x 1 + x 2 * x 2)
  obtain ⟨h1, hh1⟩ := opaque_fn (fun x : Fin 6 → ℝ => h0 x - x 3 * x 3)
  obtain ⟨h2, hh2⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * x 0 + x 2 * x 2)
  obtain ⟨h3, hh3⟩ := opaque_fn (fun x : Fin 6 → ℝ => h2 x - x 4 * x 4)
  obtain ⟨h4, hh4⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * x 0 + x 1 * x 1)
  obtain ⟨h5, hh5⟩ := opaque_fn (fun x : Fin 6 → ℝ => h4 x - x 5 * x 5)
  obtain ⟨h6, hh6⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * x 0 + x 1 * x 1)
  obtain ⟨h7, hh7⟩ := opaque_fn (fun x : Fin 6 → ℝ => h6 x + x 2 * x 2)
  obtain ⟨h8, hh8⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 3 * x 3 + x 4 * x 4)
  obtain ⟨h9, hh9⟩ := opaque_fn (fun x : Fin 6 → ℝ => h8 x + x 5 * x 5)
  obtain ⟨h10, hh10⟩ := opaque_fn (fun x : Fin 6 → ℝ => h7 x + h9 x)
  set mH : List ((Fin 6 → ℝ) → ℝ) := [h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0]
  have hfH : FoldI evalLpFunI
      [mk2 2 7 8, mk2 3 24 9, mk2 2 6 8, mk2 3 26 10, mk2 2 6 7, mk2 3 28 11,
       mk2 2 6 7, mk2 2 30 8, mk2 2 9 10, mk2 2 32 11, mk2 2 31 33] acc0 = some (mH ++ acc0) := by
    have hx0_at : ∀ (j : Fin 6) (k : Nat), k = 6 + j.val → idxGetG acc0 k = some (fun x => x j * x j) :=
      fun j k hk => hk ▸ hinv0.hx j
    have h0o : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6) (k : Nat), k = 6 + j.val →
        idxGetG (m ++ acc0) k = some (fun x => x j * x j) := fun m j k hk => by
      subst hk; rw [idxGetG_append m acc0 _ (by rw [hlen0]; omega)]; exact hinv0.hx j
    have step : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc0) (24 + q.length) = some f := fun f p q _ hm => by
      rw [← hlen0]; exact get_in_m_lp p q acc0 f hm
    have hd : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) → idxGetG (m ++ acc0) (24 + q.length) = some f := fun f q _ hm => by
      rw [← hlen0]; exact get_head_lp f q acc0 hm
    have e0 : evalLpFunI acc0 (mk2 2 7 8) = some h0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hx0_at 1 7 rfl, hx0_at 2 8 rfl, hh0]
    have e1 : evalLpFunI ([h0] ++ acc0) (mk2 3 24 9) = some h1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (24 : Nat) = 24 + [].length from rfl, hd h0 _, h0o _ 3 9 rfl, hh1]
    have e2 : evalLpFunI ([h1, h0] ++ acc0) (mk2 2 6 8) = some h2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [h0o _ 0 6 rfl, h0o _ 2 8 rfl, hh2]
    have e3 : evalLpFunI ([h2, h1, h0] ++ acc0) (mk2 3 26 10) = some h3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (26 : Nat) = 24 + [h1, h0].length from rfl, hd h2 _, h0o _ 4 10 rfl, hh3]
    have e4 : evalLpFunI ([h3, h2, h1, h0] ++ acc0) (mk2 2 6 7) = some h4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [h0o _ 0 6 rfl, h0o _ 1 7 rfl, hh4]
    have e5 : evalLpFunI ([h4, h3, h2, h1, h0] ++ acc0) (mk2 3 28 11) = some h5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (28 : Nat) = 24 + [h3, h2, h1, h0].length from rfl, hd h4 _, h0o _ 5 11 rfl, hh5]
    have e6 : evalLpFunI ([h5, h4, h3, h2, h1, h0] ++ acc0) (mk2 2 6 7) = some h6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [h0o _ 0 6 rfl, h0o _ 1 7 rfl, hh6]
    have e7 : evalLpFunI ([h6, h5, h4, h3, h2, h1, h0] ++ acc0) (mk2 2 30 8) = some h7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (30 : Nat) = 24 + [h5, h4, h3, h2, h1, h0].length from rfl, hd h6 _, h0o _ 2 8 rfl, hh7]
    have e8 : evalLpFunI ([h7, h6, h5, h4, h3, h2, h1, h0] ++ acc0) (mk2 2 9 10) = some h8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [h0o _ 3 9 rfl, h0o _ 4 10 rfl, hh8]
    have e9 : evalLpFunI ([h8, h7, h6, h5, h4, h3, h2, h1, h0] ++ acc0) (mk2 2 32 11) = some h9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (32 : Nat) = 24 + [h7, h6, h5, h4, h3, h2, h1, h0].length from rfl, hd h8 _, h0o _ 5 11 rfl, hh9]
    have e10 : evalLpFunI ([h9, h8, h7, h6, h5, h4, h3, h2, h1, h0] ++ acc0) (mk2 2 31 33) = some h10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (31 : Nat) = 24 + [h6, h5, h4, h3, h2, h1, h0].length from rfl, step h7 [h9, h8] _, show (33 : Nat) = 24 + [h8, h7, h6, h5, h4, h3, h2, h1, h0].length from rfl, hd h9 _, hh10]
    exact fold_cons_eq e0 (fold_cons_eq e1 (fold_cons_eq e2 (fold_cons_eq e3 (fold_cons_eq e4
      (fold_cons_eq e5 (fold_cons_eq e6 (fold_cons_eq e7 (fold_cons_eq e8 (fold_cons_eq e9 (fold_cons_eq e10 rfl))))))))))
  set accH := mH ++ acc0
  have hlenH : accH.length = 35 := by simp [accH, mH, hlen0]
  have hinvH : LpPreludeInv accH := hinv0.append mH
  have hh10_eq : h10 = sumX := funext fun x => by simp [hh10, hh9, hh8, hh7, hh6, sumX]; ring
  have hgetS_H : idxGetG accH 34 = some sumX := by
    rw [show (34 : Nat) = acc0.length + [h9, h8, h7, h6, h5, h4, h3, h2, h1, h0].length from by rw [hlen0]; rfl,
        get_head_lp h10 _ acc0, hh10_eq]
  have hgetA1 : idxGetG accH 25 = some h1 := by
    rw [show (25 : Nat) = acc0.length + [h0].length from by rw [hlen0]; rfl]
    exact get_in_m_lp [h10, h9, h8, h7, h6, h5, h4, h3, h2] [h0] acc0 h1
  have hgetA2 : idxGetG accH 27 = some h3 := by
    rw [show (27 : Nat) = acc0.length + [h2, h1, h0].length from by rw [hlen0]; rfl]
    exact get_in_m_lp [h10, h9, h8, h7, h6, h5, h4] [h2, h1, h0] acc0 h3
  have hgetA3 : idxGetG accH 29 = some h5 := by
    rw [show (29 : Nat) = acc0.length + [h4, h3, h2, h1, h0].length from by rw [hlen0]; rfl]
    exact get_in_m_lp [h10, h9, h8, h7, h6] [h4, h3, h2, h1, h0] acc0 h5
  -- bDel: 15 nodes (35..49)
  obtain ⟨fDel, mDel, hfDel, hlDel, hDelVal⟩ := fold_deltaFromABlock 6 7 8 25 27 29 accH
    (fun x => x 0 * x 0) (fun x => x 1 * x 1) (fun x => x 2 * x 2) h1 h3 h5 hinvH
    (hinvH.hx 0) (by rw [hlenH]; omega) (hinvH.hx 1) (by rw [hlenH]; omega) (hinvH.hx 2) (by rw [hlenH]; omega)
    hgetA1 (by rw [hlenH]; omega) hgetA2 (by rw [hlenH]; omega) hgetA3 (by rw [hlenH]; omega)
  rw [hlenH] at hfDel
  have hfDel_eq : fDel = deltaXY := funext fun x => by
    rw [hDelVal x]; simp only [hh1, hh0, hh3, hh2, hh5, hh4, deltaXY, deltaX]; ring
  set accDel := (fDel :: mDel) ++ accH
  have hinvDel : LpPreludeInv accDel := hinvH.append (fDel :: mDel)
  have hlenDel : accDel.length = 50 := by simp [accDel, hlDel, hlenH]
  have hgetDel : idxGetG accDel 49 = some deltaXY := by
    rw [show (49 : Nat) = accH.length + mDel.length from by rw [hlenH, hlDel],
        get_head_lp fDel mDel accH, hfDel_eq]
  have hgetS_Del : idxGetG accDel 34 = some sumX := by
    rw [show accDel = (fDel :: mDel) ++ accH from rfl, idxGetG_append _ accH 34 (by rw [hlenH]; omega), hgetS_H]
  -- bu1 (50..55), bu2 (56..61)
  obtain ⟨mu1, hfu1, hlu1⟩ := fold_upsBlock 0 1 5 accDel hinvDel
  rw [hlenDel] at hfu1
  set fu1 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5)
  set accU1 := (fu1 :: mu1) ++ accDel
  have hinvU1 : LpPreludeInv accU1 := hinvDel.append (fu1 :: mu1)
  have hlenU1 : accU1.length = 56 := by simp [accU1, hlu1, hlenDel]
  obtain ⟨mu2, hfu2, hlu2⟩ := fold_upsBlock 0 2 4 accU1 hinvU1
  rw [hlenU1] at hfu2
  set fu2 : (Fin 6 → ℝ) → ℝ := fun x => upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4)
  set accU2 := (fu2 :: mu2) ++ accU1
  have hinvU2 : LpPreludeInv accU2 := hinvU1.append (fu2 :: mu2)
  have hlenU2 : accU2.length = 62 := by simp [accU2, hlu2, hlenU1]
  -- bInvU (62, 63)
  set finv1 : (Fin 6 → ℝ) → ℝ := fun x => (fu1 x)⁻¹
  set finv2 : (Fin 6 → ℝ) → ℝ := fun x => (fu2 x)⁻¹
  have hgu1 : idxGetG accU2 55 = some fu1 := by
    rw [show accU2 = (fu2 :: mu2) ++ accU1 from rfl,
        idxGetG_append (fu2 :: mu2) accU1 55 (by rw [hlenU1]; omega),
        show (55 : Nat) = accDel.length + mu1.length from by rw [hlenDel, hlu1], get_head_lp fu1 mu1 accDel]
  have hgu2 : idxGetG accU2 61 = some fu2 := by
    rw [show (61 : Nat) = accU1.length + mu2.length from by rw [hlenU1, hlu2], get_head_lp fu2 mu2 accU1]
  have hfinv : FoldI evalLpFunI [mk2 5 55 0, mk2 5 61 0] accU2 = some (finv2 :: finv1 :: accU2) := by
    refine fold_cons_eq ?_ (fold_cons_eq ?_ rfl)
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [hgu1]
    · simp only [evalLpFunI, evalLpFun, mk2]; rw [idxGetG_cons_old _ _ _ (by rw [hlenU2]; omega), hgu2]
  set accInv := finv2 :: finv1 :: accU2
  have hinvInv : LpPreludeInv accInv := hinvU2.append [finv2, finv1]
  have hlenInv : accInv.length = 64 := by simp [accInv, hlenU2]
  have hInv_to_Del : ∀ idx < 50, idxGetG accInv idx = idxGetG accDel idx := fun idx hi => by
    have hm : accInv = ([finv2, finv1] ++ (fu2 :: mu2) ++ (fu1 :: mu1)) ++ accDel := by
      simp [accInv, accU2, accU1, List.append_assoc]
    rw [hm, idxGetG_append _ accDel idx (by rw [hlenDel]; exact hi)]
  -- bd41 (64..72), bd42 (73..81), bd43 (82..90)
  obtain ⟨md41, hfd41, hld41⟩ := fold_d4Block 0 1 2 3 4 5 34 accInv hinvInv (by rw [hInv_to_Del 34 (by omega)]; exact hgetS_Del) (by rw [hlenInv]; omega) (fun x => by unfold sumX; ring)
  rw [hlenInv] at hfd41
  set fd41 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
  set accD41 := (fd41 :: md41) ++ accInv
  have hinvD41 : LpPreludeInv accD41 := hinvInv.append (fd41 :: md41)
  have hlenD41 : accD41.length = 73 := by simp [accD41, hld41, hlenInv]
  obtain ⟨md42, hfd42, hld42⟩ := fold_d4Block 1 2 0 4 5 3 34 accD41 hinvD41
    (by rw [show accD41 = (fd41 :: md41) ++ accInv from rfl, idxGetG_append _ accInv 34 (by rw [hlenInv]; omega), hInv_to_Del 34 (by omega)]; exact hgetS_Del)
    (by rw [hlenD41]; omega) (fun x => by unfold sumX; ring)
  rw [hlenD41] at hfd42
  set fd42 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)
  set accD42 := (fd42 :: md42) ++ accD41
  have hinvD42 : LpPreludeInv accD42 := hinvD41.append (fd42 :: md42)
  have hlenD42 : accD42.length = 82 := by simp [accD42, hld42, hlenD41]
  obtain ⟨md43, hfd43, hld43⟩ := fold_d4Block 2 0 1 5 3 4 34 accD42 hinvD42
    (by have hm : accD42 = ((fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by simp [accD42, accD41, List.append_assoc]
        rw [hm, idxGetG_append _ accInv 34 (by rw [hlenInv]; omega), hInv_to_Del 34 (by omega)]; exact hgetS_Del)
    (by rw [hlenD42]; omega) (fun x => by unfold sumX; ring)
  rw [hlenD42] at hfd43
  set fd43 : (Fin 6 → ℝ) → ℝ := fun x => deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)
  set accD43 := (fd43 :: md43) ++ accD42
  have hinvD43 : LpPreludeInv accD43 := hinvD42.append (fd43 :: md43)
  have hlenD43 : accD43.length = 91 := by simp [accD43, hld43, hlenD42]
  have hD43_to_Inv : ∀ idx < 64, idxGetG accD43 idx = idxGetG accInv idx := fun idx hi => by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42) ++ (fd41 :: md41)) ++ accInv := by
      simp [accD43, accD42, accD41, List.append_assoc]
    rw [hm, idxGetG_append _ accInv idx (by rw [hlenInv]; exact hi)]
  have hgetS_d43 : idxGetG accD43 34 = some sumX := by rw [hD43_to_Inv 34 (by omega), hInv_to_Del 34 (by omega)]; exact hgetS_Del
  have hgetDel_d43 : idxGetG accD43 49 = some deltaXY := by rw [hD43_to_Inv 49 (by omega), hInv_to_Del 49 (by omega)]; exact hgetDel
  have hget_inv1 : idxGetG accD43 62 = some finv1 := by
    rw [hD43_to_Inv 62 (by omega), show (62 : Nat) = accU2.length + [].length from by rw [hlenU2]; rfl]
    exact get_in_m_lp [finv2] [] accU2 finv1
  have hget_inv2 : idxGetG accD43 63 = some finv2 := by
    rw [hD43_to_Inv 63 (by omega), show (63 : Nat) = accU2.length + [finv1].length from by rw [hlenU2]; rfl]
    exact get_head_lp finv2 [finv1] accU2
  have hget_d41 : idxGetG accD43 72 = some fd41 := by
    have hm : accD43 = ((fd43 :: md43) ++ (fd42 :: md42)) ++ accD41 := by simp [accD43, accD42, List.append_assoc]
    rw [hm, idxGetG_append _ accD41 72 (by rw [hlenD41]; omega),
        show (72 : Nat) = accInv.length + md41.length from by rw [hlenInv, hld41]]
    exact get_head_lp fd41 md41 accInv
  have hget_d42 : idxGetG accD43 81 = some fd42 := by
    rw [show accD43 = (fd43 :: md43) ++ accD42 from rfl,
        idxGetG_append _ accD42 81 (by rw [hlenD42]; omega),
        show (81 : Nat) = accD41.length + md42.length from by rw [hlenD41, hld42]]
    exact get_head_lp fd42 md42 accD41
  have hget_d43 : idxGetG accD43 90 = some fd43 := by
    rw [show (90 : Nat) = accD42.length + md43.length from by rw [hlenD42, hld43]]
    exact get_head_lp fd43 md43 accD42
  -- bG: 30 nodes (91..120)
  have hgo : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 91 →
      idxGetG (m ++ accD43) idx = idxGetG accD43 idx := fun m idx hi =>
    idxGetG_append m accD43 idx (by rw [hlenD43]; exact hi)
  have hgx : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6) (k : Nat), k = 6 + j.val →
      idxGetG (m ++ accD43) k = some (fun x => x j * x j) := fun m j k hk => by
    subst hk; rw [hgo m (6 + j.val) (by omega)]; exact hinvD43.hx j
  have hgy : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (j : Fin 6) (k : Nat), k = j.val →
      idxGetG (m ++ accD43) k = some (fun x => x j) := fun m j k hk => by
    subst hk; rw [hgo m j.val (by omega)]; exact hinvD43.hy j
  set X1 : (Fin 6 → ℝ) → ℝ := fun x => x 0 * x 0
  set X2 : (Fin 6 → ℝ) → ℝ := fun x => x 1 * x 1
  set X3 : (Fin 6 → ℝ) → ℝ := fun x => x 2 * x 2
  set X4 : (Fin 6 → ℝ) → ℝ := fun x => x 3 * x 3
  set X5 : (Fin 6 → ℝ) → ℝ := fun x => x 4 * x 4
  set X6 : (Fin 6 → ℝ) → ℝ := fun x => x 5 * x 5
  obtain ⟨g0, h_g0⟩ := opaque_fn (fun x => X1 x * 3)
  obtain ⟨g1, h_g1⟩ := opaque_fn (fun x => X4 x * 3)
  obtain ⟨g2, h_g2⟩ := opaque_fn (fun x => sumX x - g0 x)
  obtain ⟨g3, h_g3⟩ := opaque_fn (fun x => g2 x - g1 x)
  obtain ⟨g4, h_g4⟩ := opaque_fn (fun x => 0 - g3 x)
  obtain ⟨g5, h_g5⟩ := opaque_fn (fun x => X2 x + X6 x)
  obtain ⟨g6, h_g6⟩ := opaque_fn (fun x => g5 x - X1 x)
  obtain ⟨g7, h_g7⟩ := opaque_fn (fun x => g6 x * finv1 x)
  obtain ⟨g8, h_g8⟩ := opaque_fn (fun x => X3 x + X5 x)
  obtain ⟨g9, h_g9⟩ := opaque_fn (fun x => g8 x - X1 x)
  obtain ⟨g10, h_g10⟩ := opaque_fn (fun x => g9 x * finv2 x)
  obtain ⟨g11, h_g11⟩ := opaque_fn (fun x => g7 x + g10 x)
  obtain ⟨g12, h_g12⟩ := opaque_fn (fun x => fd41 x * g11 x)
  obtain ⟨g13, h_g13⟩ := opaque_fn (fun x => g4 x + g12 x)
  obtain ⟨g14, h_g14⟩ := opaque_fn (fun x => (x 1)⁻¹)
  obtain ⟨g15, h_g15⟩ := opaque_fn (fun x => x 0 * g14 x)
  obtain ⟨g16, h_g16⟩ := opaque_fn (fun x => X2 x - X3 x)
  obtain ⟨g17, h_g17⟩ := opaque_fn (fun x => g16 x + X4 x)
  obtain ⟨g18, h_g18⟩ := opaque_fn (fun x => 0 - g17 x)
  obtain ⟨g19, h_g19⟩ := opaque_fn (fun x => fd42 x * g7 x)
  obtain ⟨g20, h_g20⟩ := opaque_fn (fun x => g18 x + g19 x)
  obtain ⟨g21, h_g21⟩ := opaque_fn (fun x => g15 x * g20 x)
  obtain ⟨g22, h_g22⟩ := opaque_fn (fun x => (x 2)⁻¹)
  obtain ⟨g23, h_g23⟩ := opaque_fn (fun x => x 0 * g22 x)
  obtain ⟨g24, h_g24⟩ := opaque_fn (fun x => X3 x - X2 x)
  obtain ⟨g25, h_g25⟩ := opaque_fn (fun x => g24 x + X4 x)
  obtain ⟨g26, h_g26⟩ := opaque_fn (fun x => 0 - g25 x)
  obtain ⟨g27, h_g27⟩ := opaque_fn (fun x => fd43 x * g10 x)
  obtain ⟨g28, h_g28⟩ := opaque_fn (fun x => g26 x + g27 x)
  obtain ⟨g29, h_g29⟩ := opaque_fn (fun x => g23 x * g28 x)
  set mG : List ((Fin 6 → ℝ) → ℝ) :=
    [g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14,
     g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0]
  have hfG : FoldI evalLpFunI
      [mk2 4 6 15, mk2 4 9 15, mk2 3 34 91, mk2 3 93 92, mk2 3 12 94,
       mk2 2 7 11, mk2 3 96 6, mk2 4 97 62,
       mk2 2 8 10, mk2 3 99 6, mk2 4 100 63,
       mk2 2 98 101, mk2 4 72 102, mk2 2 95 103,
       mk2 5 1 0, mk2 4 0 105, mk2 3 7 8, mk2 2 107 9, mk2 3 12 108,
       mk2 4 81 98, mk2 2 109 110, mk2 4 106 111,
       mk2 5 2 0, mk2 4 0 113, mk2 3 8 7, mk2 2 115 9, mk2 3 12 116,
       mk2 4 90 101, mk2 2 117 118, mk2 4 114 119] accD43 = some (mG ++ accD43) := by
    have step : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ accD43) (91 + q.length) = some f := fun f p q _ hm => by
      rw [← hlenD43]; exact get_in_m_lp p q accD43 f hm
    have hd : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) → idxGetG (m ++ accD43) (91 + q.length) = some f := fun f q _ hm => by
      rw [← hlenD43]; exact get_head_lp f q accD43 hm
    have c0 : evalLpFunI accD43 (mk2 4 6 15) = some g0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show idxGetG accD43 6 = some X1 from hinvD43.hx 0, hinvD43.hc3, h_g0]
    have c1 : evalLpFunI ([g0] ++ accD43) (mk2 4 9 15) = some g1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ 3 9 rfl, hgo _ 15 (by omega), hinvD43.hc3, h_g1]
    have c2 : evalLpFunI ([g1, g0] ++ accD43) (mk2 3 34 91) = some g2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 34 (by omega), hgetS_d43, show (91 : Nat) = 91 + [].length from rfl, step g0 [g1] [], h_g2]
    have c3 : evalLpFunI ([g2, g1, g0] ++ accD43) (mk2 3 93 92) = some g3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (93 : Nat) = 91 + [g1, g0].length from rfl, hd g2 _, show (92 : Nat) = 91 + [g0].length from rfl, step g1 [g2] [g0], h_g3]
    have c4 : evalLpFunI ([g3, g2, g1, g0] ++ accD43) (mk2 3 12 94) = some g4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show (94 : Nat) = 91 + [g2, g1, g0].length from rfl, hd g3 _, h_g4]
    have c5 : evalLpFunI ([g4, g3, g2, g1, g0] ++ accD43) (mk2 2 7 11) = some g5 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ 1 7 rfl, hgx _ 5 11 rfl, h_g5]
    have c6 : evalLpFunI ([g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 96 6) = some g6 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (96 : Nat) = 91 + [g4, g3, g2, g1, g0].length from rfl, hd g5 _, hgx _ 0 6 rfl, h_g6]
    have c7 : evalLpFunI ([g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 97 62) = some g7 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (97 : Nat) = 91 + [g5, g4, g3, g2, g1, g0].length from rfl, hd g6 _, hgo _ 62 (by omega), hget_inv1, h_g7]
    have c8 : evalLpFunI ([g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 8 10) = some g8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ 2 8 rfl, hgx _ 4 10 rfl, h_g8]
    have c9 : evalLpFunI ([g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 99 6) = some g9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (99 : Nat) = 91 + [g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g8 _, hgx _ 0 6 rfl, h_g9]
    have c10 : evalLpFunI ([g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 100 63) = some g10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (100 : Nat) = 91 + [g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g9 _, hgo _ 63 (by omega), hget_inv2, h_g10]
    have c11 : evalLpFunI ([g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 98 101) = some g11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (98 : Nat) = 91 + [g6, g5, g4, g3, g2, g1, g0].length from rfl, step g7 [g10, g9, g8] _, show (101 : Nat) = 91 + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g10 _, h_g11]
    have c12 : evalLpFunI ([g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 72 102) = some g12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 72 (by omega), hget_d41, show (102 : Nat) = 91 + [g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g11 _, h_g12]
    have c13 : evalLpFunI ([g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 95 103) = some g13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (95 : Nat) = 91 + [g3, g2, g1, g0].length from rfl, step g4 [g12, g11, g10, g9, g8, g7, g6, g5] _, show (103 : Nat) = 91 + [g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g12 _, h_g13]
    have c14 : evalLpFunI ([g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 5 1 0) = some g14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ 1 1 rfl, h_g14]
    have c15 : evalLpFunI ([g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 0 105) = some g15 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ 0 0 rfl, show (105 : Nat) = 91 + [g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g14 _, h_g15]
    have c16 : evalLpFunI ([g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 7 8) = some g16 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ 1 7 rfl, hgx _ 2 8 rfl, h_g16]
    have c17 : evalLpFunI ([g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 107 9) = some g17 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (107 : Nat) = 91 + [g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g16 _, hgx _ 3 9 rfl, h_g17]
    have c18 : evalLpFunI ([g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 12 108) = some g18 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show (108 : Nat) = 91 + [g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g17 _, h_g18]
    have c19 : evalLpFunI ([g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 81 98) = some g19 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 81 (by omega), hget_d42, show (98 : Nat) = 91 + [g6, g5, g4, g3, g2, g1, g0].length from rfl, step g7 [g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8] _, h_g19]
    have c20 : evalLpFunI ([g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 109 110) = some g20 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (109 : Nat) = 91 + [g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g18 [g19] _, show (110 : Nat) = 91 + [g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g19 _, h_g20]
    have c21 : evalLpFunI ([g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 106 111) = some g21 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (106 : Nat) = 91 + [g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g15 [g20, g19, g18, g17, g16] _, show (111 : Nat) = 91 + [g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g20 _, h_g21]
    have c22 : evalLpFunI ([g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 5 2 0) = some g22 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ 2 2 rfl, h_g22]
    have c23 : evalLpFunI ([g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 0 113) = some g23 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgy _ 0 0 rfl, show (113 : Nat) = 91 + [g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g22 _, h_g23]
    have c24 : evalLpFunI ([g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 8 7) = some g24 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgx _ 2 8 rfl, hgx _ 1 7 rfl, h_g24]
    have c25 : evalLpFunI ([g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 115 9) = some g25 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (115 : Nat) = 91 + [g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g24 _, hgx _ 3 9 rfl, h_g25]
    have c26 : evalLpFunI ([g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 3 12 116) = some g26 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 12 (by omega), hinvD43.hc0, show (116 : Nat) = 91 + [g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g25 _, h_g26]
    have c27 : evalLpFunI ([g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 90 101) = some g27 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hgo _ 90 (by omega), hget_d43, show (101 : Nat) = 91 + [g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g10 [g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11] _, h_g27]
    have c28 : evalLpFunI ([g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 2 117 118) = some g28 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (117 : Nat) = 91 + [g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g26 [g27] _, show (118 : Nat) = 91 + [g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g27 _, h_g28]
    have c29 : evalLpFunI ([g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0] ++ accD43) (mk2 4 114 119) = some g29 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (114 : Nat) = 91 + [g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, step g23 [g28, g27, g26, g25, g24] _, show (119 : Nat) = 91 + [g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from rfl, hd g28 _, h_g29]
    exact fold_cons_eq c0 (fold_cons_eq c1 (fold_cons_eq c2 (fold_cons_eq c3 (fold_cons_eq c4
      (fold_cons_eq c5 (fold_cons_eq c6 (fold_cons_eq c7 (fold_cons_eq c8 (fold_cons_eq c9
      (fold_cons_eq c10 (fold_cons_eq c11 (fold_cons_eq c12 (fold_cons_eq c13 (fold_cons_eq c14
      (fold_cons_eq c15 (fold_cons_eq c16 (fold_cons_eq c17 (fold_cons_eq c18 (fold_cons_eq c19
      (fold_cons_eq c20 (fold_cons_eq c21 (fold_cons_eq c22 (fold_cons_eq c23 (fold_cons_eq c24
      (fold_cons_eq c25 (fold_cons_eq c26 (fold_cons_eq c27 (fold_cons_eq c28 (fold_cons_eq c29 rfl)))))))))))))))))))))))))))))
  set accG := mG ++ accD43
  have hinvG : LpPreludeInv accG := hinvD43.append mG
  have hlenG : accG.length = 121 := by simp [accG, mG, hlenD43]
  -- br1 (121..123), br2 (124..126), br3 (127..129)
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock 0 accG hinvG
  rw [hlenG] at hfr1
  set accR1 := ((fun x => rho (x 0)) :: mr1) ++ accG
  have hinvR1 : LpPreludeInv accR1 := hinvG.append ((fun x => rho (x 0)) :: mr1)
  have hlenR1 : accR1.length = 124 := by simp [accR1, hlr1, hlenG]
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock 1 accR1 hinvR1
  rw [hlenR1] at hfr2
  set accR2 := ((fun x => rho (x 1)) :: mr2) ++ accR1
  have hinvR2 : LpPreludeInv accR2 := hinvR1.append ((fun x => rho (x 1)) :: mr2)
  have hlenR2 : accR2.length = 127 := by simp [accR2, hlr2, hlenR1]
  obtain ⟨mr3, hfr3, hlr3⟩ := fold_rhoBlock 2 accR2 hinvR2
  rw [hlenR2] at hfr3
  set accR3 := ((fun x => rho (x 2)) :: mr3) ++ accR2
  have hinvR3 : LpPreludeInv accR3 := hinvR2.append ((fun x => rho (x 2)) :: mr3)
  have hlenR3 : accR3.length = 130 := by simp [accR3, hlr3, hlenR2]
  -- ba (130, 131)
  set faC : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ aDih : ℝ)
  set fe1 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 0) + (qrToQ aDih : ℝ)
  have hget_r1 : idxGetG accR3 123 = some (fun x => rho (x 0)) := by
    have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2)) ++ accR1 := by simp [accR3, accR2, List.append_assoc]
    rw [hm, idxGetG_append _ accR1 123 (by rw [hlenR1]; omega),
        show (123 : Nat) = accG.length + mr1.length from by rw [hlenG, hlr1]]
    exact get_head_lp _ mr1 accG
  have hget_r2 : idxGetG accR3 126 = some (fun x => rho (x 1)) := by
    rw [show accR3 = ((fun x => rho (x 2)) :: mr3) ++ accR2 from rfl,
        idxGetG_append _ accR2 126 (by rw [hlenR2]; omega),
        show (126 : Nat) = accR1.length + mr2.length from by rw [hlenR1, hlr2]]
    exact get_head_lp _ mr2 accR1
  have hget_r3 : idxGetG accR3 129 = some (fun x => rho (x 2)) := by
    rw [show (129 : Nat) = accR2.length + mr3.length from by rw [hlenR2, hlr3]]
    exact get_head_lp _ mr3 accR2
  have hfba : FoldI evalLpFunI [mkc aDih, mk2 2 123 130] accR3 = some (fe1 :: faC :: accR3) := by
    refine fold_cons_eq rfl (fold_cons_eq ?_ rfl)
    simp only [evalLpFunI, evalLpFun, mk2]
    rw [idxGetG_cons_old _ _ _ (by rw [hlenR3]; omega), hget_r1,
        show (130 : Nat) = accR3.length from hlenR3.symm, idxGetG_cons_top _ accR3]
    rfl
  set accA := fe1 :: faC :: accR3
  have hinvA : LpPreludeInv accA := hinvR3.append [fe1, faC]
  have hlenA : accA.length = 132 := by simp [accA, hlenR3]
  have hA_to_R3 : ∀ idx < 130, idxGetG accA idx = idxGetG accR3 idx := fun idx hi =>
    idxGetG_append [fe1, faC] accR3 idx (by rw [hlenR3]; exact hi)
  have hR3_to_G : ∀ idx < 121, idxGetG accR3 idx = idxGetG accG idx := fun idx hi => by
    have hm : accR3 = (((fun x => rho (x 2)) :: mr3) ++ ((fun x => rho (x 1)) :: mr2) ++
        ((fun x => rho (x 0)) :: mr1)) ++ accG := by simp [accR3, accR2, accR1, List.append_assoc]
    rw [hm, idxGetG_append _ accG idx (by rw [hlenG]; exact hi)]
  have hget_fe1 : idxGetG accA 131 = some fe1 := by
    rw [show (131 : Nat) = accR3.length + [faC].length from by rw [hlenR3]; rfl]
    exact get_head_lp fe1 [faC] accR3
  have hget_g13 : idxGetG accA 104 = some g13 := by
    rw [hA_to_R3 104 (by omega), hR3_to_G 104 (by omega),
        show (104 : Nat) = accD43.length + [g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hlenD43]; rfl]
    exact get_in_m_lp [g29, g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14] _ accD43 g13
  have hget_g21 : idxGetG accA 112 = some g21 := by
    rw [hA_to_R3 112 (by omega), hR3_to_G 112 (by omega),
        show (112 : Nat) = accD43.length + [g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hlenD43]; rfl]
    exact get_in_m_lp [g29, g28, g27, g26, g25, g24, g23, g22] _ accD43 g21
  have hget_g29 : idxGetG accA 120 = some g29 := by
    rw [hA_to_R3 120 (by omega), hR3_to_G 120 (by omega),
        show (120 : Nat) = accD43.length + [g28, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g17, g16, g15, g14, g13, g12, g11, g10, g9, g8, g7, g6, g5, g4, g3, g2, g1, g0].length from by rw [hlenD43]; rfl]
    exact get_head_lp g29 _ accD43
  have hget_r2A : idxGetG accA 126 = some (fun x => rho (x 1)) := by rw [hA_to_R3 126 (by omega)]; exact hget_r2
  have hget_r3A : idxGetG accA 129 = some (fun x => rho (x 2)) := by rw [hA_to_R3 129 (by omega)]; exact hget_r3
  have hget_DelA : idxGetG accA 49 = some deltaXY := by rw [hA_to_R3 49 (by omega), hR3_to_G 49 (by omega), hgo mG 49 (by omega)]; exact hgetDel_d43
  have hget_d41A : idxGetG accA 72 = some fd41 := by rw [hA_to_R3 72 (by omega), hR3_to_G 72 (by omega), hgo mG 72 (by omega)]; exact hget_d41
  -- bFin: 21 nodes (132..152)
  have hAo : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 132 →
      idxGetG (m ++ accA) idx = idxGetG accA idx := fun m idx hi =>
    idxGetG_append m accA idx (by rw [hlenA]; exact hi)
  obtain ⟨f0, h_f0⟩ := opaque_fn (fun x => fe1 x * g13 x)
  obtain ⟨f1, h_f1⟩ := opaque_fn (fun x => rho (x 1) * g21 x)
  obtain ⟨f2, h_f2⟩ := opaque_fn (fun x => f0 x + f1 x)
  obtain ⟨f3, h_f3⟩ := opaque_fn (fun x => rho (x 2) * g29 x)
  obtain ⟨f4, h_f4⟩ := opaque_fn (fun x => f2 x + f3 x)
  obtain ⟨f5, h_f5⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c0 : ℝ))
  obtain ⟨f6, h_f6⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c1 : ℝ))
  obtain ⟨f7, h_f7⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c2 : ℝ))
  obtain ⟨f8, h_f8⟩ := opaque_fn (fun x => deltaXY x * f7 x)
  obtain ⟨f9, h_f9⟩ := opaque_fn (fun x => f6 x - f8 x)
  obtain ⟨f10, h_f10⟩ := opaque_fn (fun x => deltaXY x * f9 x)
  obtain ⟨f11, h_f11⟩ := opaque_fn (fun x => f5 x + f10 x)
  obtain ⟨f12, h_f12⟩ := opaque_fn (fun x => f4 x + f11 x)
  obtain ⟨f13, h_f13⟩ := opaque_fn (fun x => x 0 * 2)
  obtain ⟨f14, h_f14⟩ := opaque_fn (fun x => (f13 x)⁻¹)
  obtain ⟨f15, h_f15⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cSlope : ℝ))
  obtain ⟨f16, h_f16⟩ := opaque_fn (fun x => ((25 / 13 : ℝ) * const1) * f15 x)
  obtain ⟨f17, h_f17⟩ := opaque_fn (fun x => 0 - fd41 x)
  obtain ⟨f18, h_f18⟩ := opaque_fn (fun x => f17 x * f16 x)
  obtain ⟨f19, h_f19⟩ := opaque_fn (fun x => f18 x * f14 x)
  obtain ⟨f20, h_f20⟩ := opaque_fn (fun x => f12 x + f19 x)
  set mF : List ((Fin 6 → ℝ) → ℝ) :=
    [f20, f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0]
  have hfF : FoldI evalLpFunI
      [mk2 4 131 104, mk2 4 126 112, mk2 2 132 133,
       mk2 4 129 120, mk2 2 134 135,
       mkc c0, mkc c1, mkc c2,
       mk2 4 49 139, mk2 3 138 140,
       mk2 4 49 141, mk2 2 137 142,
       mk2 2 136 143,
       mk2 4 0 14, mk2 5 145 0,
       mkc cSlope, mk2 4 22 147,
       mk2 3 12 72,
       mk2 4 149 148, mk2 4 150 146,
       mk2 2 144 151] accA = some (mF ++ accA) := by
    have step : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ accA) (132 + q.length) = some f := fun f p q _ hm => by
      rw [← hlenA]; exact get_in_m_lp p q accA f hm
    have hd : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
        (hm : m = f :: q := by rfl) → idxGetG (m ++ accA) (132 + q.length) = some f := fun f q _ hm => by
      rw [← hlenA]; exact get_head_lp f q accA hm
    have d0 : evalLpFunI accA (mk2 4 131 104) = some f0 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hget_fe1, hget_g13, h_f0]
    have d1 : evalLpFunI ([f0] ++ accA) (mk2 4 126 112) = some f1 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hAo _ 126 (by omega), hget_r2A, hAo _ 112 (by omega), hget_g21, h_f1]
    have d2 : evalLpFunI ([f1, f0] ++ accA) (mk2 2 132 133) = some f2 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (132 : Nat) = 132 + [].length from rfl, step f0 [f1] [], show (133 : Nat) = 132 + [f0].length from rfl, hd f1 _, h_f2]
    have d3 : evalLpFunI ([f2, f1, f0] ++ accA) (mk2 4 129 120) = some f3 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hAo _ 129 (by omega), hget_r3A, hAo _ 120 (by omega), hget_g29, h_f3]
    have d4 : evalLpFunI ([f3, f2, f1, f0] ++ accA) (mk2 2 134 135) = some f4 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (134 : Nat) = 132 + [f1, f0].length from rfl, step f2 [f3] _, show (135 : Nat) = 132 + [f2, f1, f0].length from rfl, hd f3 _, h_f4]
    have d5 : evalLpFunI ([f4, f3, f2, f1, f0] ++ accA) (mkc c0) = some f5 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def] at h_f5 ⊢; rw [h_f5]
    have d6 : evalLpFunI ([f5, f4, f3, f2, f1, f0] ++ accA) (mkc c1) = some f6 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def] at h_f6 ⊢; rw [h_f6]
    have d7 : evalLpFunI ([f6, f5, f4, f3, f2, f1, f0] ++ accA) (mkc c2) = some f7 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def] at h_f7 ⊢; rw [h_f7]
    have d8 : evalLpFunI ([f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 4 49 139) = some f8 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hAo _ 49 (by omega), hget_DelA, show (139 : Nat) = 132 + [f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f7 _, h_f8]
    have d9 : evalLpFunI ([f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 3 138 140) = some f9 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (138 : Nat) = 132 + [f5, f4, f3, f2, f1, f0].length from rfl, step f6 [f8, f7] _, show (140 : Nat) = 132 + [f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f8 _, h_f9]
    have d10 : evalLpFunI ([f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 4 49 141) = some f10 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hAo _ 49 (by omega), hget_DelA, show (141 : Nat) = 132 + [f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f9 _, h_f10]
    have d11 : evalLpFunI ([f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 2 137 142) = some f11 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (137 : Nat) = 132 + [f4, f3, f2, f1, f0].length from rfl, step f5 [f10, f9, f8, f7, f6] _, show (142 : Nat) = 132 + [f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f10 _, h_f11]
    have d12 : evalLpFunI ([f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 2 136 143) = some f12 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (136 : Nat) = 132 + [f3, f2, f1, f0].length from rfl, step f4 [f11, f10, f9, f8, f7, f6, f5] _, show (143 : Nat) = 132 + [f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f11 _, h_f12]
    have d13 : evalLpFunI ([f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 4 0 14) = some f13 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hAo _ 0 (by omega), show idxGetG accA 0 = some (fun x => x 0) from hinvA.hy 0, hAo _ 14 (by omega), hinvA.hc2, h_f13]
    have d14 : evalLpFunI ([f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 5 145 0) = some f14 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (145 : Nat) = 132 + [f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f13 _, h_f14]
    have d15 : evalLpFunI ([f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mkc cSlope) = some f15 := by simp only [evalLpFunI, evalLpFun, mkc, qrToQ_def] at h_f15 ⊢; rw [h_f15]
    have d16 : evalLpFunI ([f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 4 22 147) = some f16 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hAo _ 22 (by omega), hinvA.hRhoSlope, show (147 : Nat) = 132 + [f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f15 _, h_f16]
    have d17 : evalLpFunI ([f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 3 12 72) = some f17 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [hAo _ 12 (by omega), hinvA.hc0, hAo _ 72 (by omega), hget_d41A, h_f17]
    have d18 : evalLpFunI ([f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 4 149 148) = some f18 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (149 : Nat) = 132 + [f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f17 _, show (148 : Nat) = 132 + [f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, step f16 [f17] _, h_f18]
    have d19 : evalLpFunI ([f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 4 150 146) = some f19 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (150 : Nat) = 132 + [f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f18 _, show (146 : Nat) = 132 + [f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, step f14 [f18, f17, f16, f15] _, h_f19]
    have d20 : evalLpFunI ([f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA) (mk2 2 144 151) = some f20 := by simp only [evalLpFunI, evalLpFun, mk2]; rw [show (144 : Nat) = 132 + [f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, step f12 [f19, f18, f17, f16, f15, f14, f13] _, show (151 : Nat) = 132 + [f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0].length from rfl, hd f19 _, h_f20]
    exact fold_cons_eq d0 (fold_cons_eq d1 (fold_cons_eq d2 (fold_cons_eq d3 (fold_cons_eq d4
      (fold_cons_eq d5 (fold_cons_eq d6 (fold_cons_eq d7 (fold_cons_eq d8 (fold_cons_eq d9
      (fold_cons_eq d10 (fold_cons_eq d11 (fold_cons_eq d12 (fold_cons_eq d13 (fold_cons_eq d14
      (fold_cons_eq d15 (fold_cons_eq d16 (fold_cons_eq d17 (fold_cons_eq d18 (fold_cons_eq d19 (fold_cons_eq d20 rfl))))))))))))))))))))
  have hfull : FoldI evalLpFunI (Shards.mkD1AlgQuadNodes aDih c0 c1 c2 cSlope) [] =
      some (f20 :: ([f19, f18, f17, f16, f15, f14, f13, f12, f11, f10, f9, f8, f7, f6, f5, f4, f3, f2, f1, f0] ++ accA)) := by
    unfold Shards.mkD1AlgQuadNodes
    exact fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain hfold0 hfH) hfDel) hfu1) hfu2) hfinv)
      hfd41) hfd42) hfd43) hfG) hfr1) hfr2) hfr3) hfba) hfF
  refine ⟨f20, _, hfull, fun x => ?_⟩
  have hg13_eq : g13 x = -(-2 * (x 0 * x 0) + x 1 * x 1 + x 2 * x 2 - 2 * (x 3 * x 3) + x 4 * x 4 + x 5 * x 5) +
      fd41 x * ((x 1 * x 1 + x 5 * x 5 - x 0 * x 0) * finv1 x + (x 2 * x 2 + x 4 * x 4 - x 0 * x 0) * finv2 x) := by
    simp only [h_g13, h_g12, h_g11, h_g10, h_g9, h_g8, h_g7, h_g6, h_g5, h_g4, h_g3, h_g2, h_g1, h_g0,
      X1, X2, X3, X4, X5, X6, sumX]; ring
  have hg21_eq : g21 x = (x 0 * (x 1)⁻¹) * (-(x 1 * x 1 - x 2 * x 2 + x 3 * x 3) +
      fd42 x * ((x 1 * x 1 + x 5 * x 5 - x 0 * x 0) * finv1 x)) := by
    simp only [h_g21, h_g20, h_g19, h_g18, h_g17, h_g16, h_g15, h_g14, h_g7, h_g6, h_g5,
      X1, X2, X3, X4, X6]; ring
  have hg29_eq : g29 x = (x 0 * (x 2)⁻¹) * (-(x 2 * x 2 - x 1 * x 1 + x 3 * x 3) +
      fd43 x * ((x 2 * x 2 + x 4 * x 4 - x 0 * x 0) * finv2 x)) := by
    simp only [h_g29, h_g28, h_g27, h_g26, h_g25, h_g24, h_g23, h_g22, h_g10, h_g9, h_g8,
      X1, X2, X3, X4, X5]; ring
  simp only [h_f20, h_f19, h_f18, h_f17, h_f16, h_f15, h_f14, h_f13, h_f12, h_f11, h_f10,
    h_f9, h_f8, h_f7, h_f6, h_f5, h_f4, h_f3, h_f2, h_f1, h_f0,
    hg13_eq, hg21_eq, hg29_eq, fe1, fd41, fd42, fd43, finv1, finv2, fu1, fu2]

theorem d1_pos_260 {y1 y2 y3 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (h32 : y3 ≤ y2) :
    0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 := by
  have hΔ_ge : 133 ≤ deltaY y1 y2 y3 (63 / 25) y5 y6 := deltaY_ge_133_260 h1 h2 h3 h5 h6
  have hΔ_le : deltaY y1 y2 y3 (63 / 25) y5 y6 ≤ 513 := deltaY_le_513_260 h1 h2 h3 h5 h6
  have hΔ_pos : 0 < deltaY y1 y2 y3 (63 / 25) y5 y6 := by linarith
  have hsD_pos : 0 < Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := Real.sqrt_pos.mpr hΔ_pos
  have hsD_ge : (1153 / 100 : ℝ) ≤ Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hΔ_pos)]; norm_num; linarith
  have hsD_quad := sqrt_ge_quad_133_513 hΔ_ge hΔ_le
  -- Evaluate the 0-sqrt 0-atan FlatJet56 d1Pin certificate
  let qa : OxI.QR := ⟨7573, 9999⟩
  let q0 : OxI.QR := ⟨3009, 999⟩
  let q1 : OxI.QR := ⟨2439, 99999⟩
  let q2 : OxI.QR := ⟨1389, 99999999⟩
  let qs : OxI.QR := ⟨24, 24⟩
  let Fd1 : (Fin 6 → ℝ) → ℝ := fun x =>
    let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
    let x4 := x 3 * x 3; let x5 := x 4 * x 4; let x6 := x 5 * x 5
    let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
    let d41 := deltaX4 x1 x2 x3 x4 x5 x6
    let d42 := deltaX4 x2 x3 x1 x5 x6 x4
    let d43 := deltaX4 x3 x1 x2 x6 x4 x5
    let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) +
      d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
    let g2 := (x 0 * (x 1)⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
    let g3 := (x 0 * (x 2)⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
    ((rho (x 0) + (qrToQ qa : ℝ)) * g1 + rho (x 1) * g2 + rho (x 2) * g3) +
      ((qrToQ q0 : ℝ) + deltaXY x * ((qrToQ q1 : ℝ) - deltaXY x * (qrToQ q2 : ℝ))) +
      (0 - d41) * (((25 / 13 : ℝ) * const1) * (qrToQ qs : ℝ)) * (x 0 * 2)⁻¹
  have htok : simTreeTagOk (fun _ _ => true) Shards.tree_W5b_2608321088x_d1Pin = true := by decide +kernel
  have hcert := checkSimTreeFlat56_sound_v_m Shards.dags_W5b_2608321088x_d1Pin [Fd1]
    (fun _ _ => true) none Shards.box_W5b_2608321088x_d1Pin rfl
    (fun idx mk F hmk hF => by
      rcases idx with _ | idx
      · simp only [Shards.dags_W5b_2608321088x_d1Pin, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF
        refine ⟨vocab_mkD1AlgQuadAdapter qa q0 q1 q2 qs, fun b _ _ _ _ _ _ _ _ => ?_⟩
        obtain ⟨ff, fs, hf, hff⟩ := fold_mkD1AlgQuadNodes qa q0 q1 q2 qs
        exact ⟨ff, fs, hf, fun x _ => hff x⟩
      · simp [Shards.dags_W5b_2608321088x_d1Pin] at hmk)
    Shards.tree_W5b_2608321088x_d1Pin [(2, 1)] Shards.box_W5b_2608321088x_d1Pin
    (fun _ h => h) htok Shards.cert_W5b_2608321088x_d1Pin (vec6 y1 y2 y3 (63 / 25) y5 y6)
    (by intro i; fin_cases i <;> simp only [tBox, Shards.box_W5b_2608321088x_d1Pin, vec6, qrToQ_def] <;>
        norm_num <;> first | exact h1 | exact h2 | exact h3 | exact h5 | exact h6)
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h32) trivial
  obtain ⟨F, hF, hFpos⟩ := hcert
  simp only [List.mem_singleton] at hF; subst hF
  -- Bound t0 = -d41 / (2*y1*sqrt(Delta)) <= 7/20
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := (63 / 25 : ℝ) * (63 / 25); set x5 := y5 * y5; set x6 := y6 * y6
  set d41 := deltaX4 x1 x2 x3 x4 x5 x6
  have hx1 := sq_mem_252_m h1; have hx2 := sq_mem_252_m h2; have hx3 := sq_mem_252_m h3
  have hx5 := sq_mem_252_m h5; have hx6 := sq_mem_252_m h6
  have hnd41_ub : -d41 ≤ (7 / 20 : ℝ) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) := by
    set u2 := x2 - 4; set u3 := x3 - 4; set u5 := x5 - 4; set u6 := x6 - 4
    have hu2 : 0 ≤ u2 ∧ u2 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu3 : 0 ≤ u3 ∧ u3 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu5 : 0 ≤ u5 ∧ u5 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hu6 : 0 ≤ u6 ∧ u6 ≤ 1469 / 625 := ⟨by linarith, by linarith⟩
    have hcr : (u2 - u6) * (u3 - u5) ≤ x1 * (u2 + u3 + u5 + u6) := by
      have hsq1 : (u2 - u6) ^ 2 ≤ (1469 / 625 : ℝ) * (u2 + u6) := by nlinarith
      have hsq2 : (u3 - u5) ^ 2 ≤ (1469 / 625 : ℝ) * (u3 + u5) := by nlinarith
      nlinarith [sq_nonneg ((u2 - u6) - (u3 - u5))]
    have hid : -d41 = (u2 - u6) * (u3 - u5) + x1 * (x1 + 2 * (3969 / 625) - 16 - (u2 + u3 + u5 + u6)) := by
      simp only [d41, deltaX4, x4, u2, u3, u5, u6]; ring
    have h1' : -d41 ≤ x1 * (x1 - 2062 / 625) := by linarith
    have h2' : x1 * (x1 - 2062 / 625) ≤ y1 * ((63 / 25 : ℝ) * (3969 / 625 - 2062 / 625)) := by
      have : x1 ≤ y1 * (63 / 25) := by simp only [x1]; nlinarith
      nlinarith
    have h3' : (7 / 20 : ℝ) * (2 * y1 * (1153 / 100)) ≤ (7 / 20 : ℝ) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) := by
      nlinarith
    linarith
  set t0 := (-d41) * (2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6))⁻¹
  have hy1_pos : (0 : ℝ) < y1 := by linarith
  have hden_pos : 0 < 2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) :=
    mul_pos (mul_pos (by norm_num) hy1_pos) hsD_pos
  have ht0_le : t0 ≤ 7 / 20 := by
    simp only [t0]; rw [← div_eq_mul_inv, div_le_iff₀ hden_pos]; exact hnd41_ub
  have hatan := atan_ge_96_sub ht0_le
  have hdih : dihY y1 y2 y3 (63 / 25) y5 y6 = Real.pi / 2 + Real.arctan t0 := by
    have hsq : Real.sqrt (4 * (y1 * y1) * deltaX (y1 * y1) (y2 * y2) (y3 * y3) ((63 / 25) * (63 / 25)) (y5 * y5) (y6 * y6)) =
        2 * y1 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
      unfold deltaY
      rw [Real.sqrt_mul (by nlinarith : (0 : ℝ) ≤ 4 * (y1 * y1)),
          show (4 : ℝ) * (y1 * y1) = (2 * y1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    rw [Kepler.Nli.Engines.OxCompact.dihY_eq_atn hy1_pos hΔ_pos, hsq]
  -- Bounds on rhoSlope and pi
  have hrho : (2699687 / 8000000 : ℝ) ≤ (25 / 13 : ℝ) * const1 := by
    have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
    push_cast at hm1; linarith
  have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by
    have hm := Kepler.Nli.Engines.OxCompact.pi_bounds_real.1
    push_cast at hm; linarith
  have hc_ge : (528 / 1000 : ℝ) ≤ (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) := by nlinarith
  have hq_pos : 0 ≤ 57 / 10 + (231 / 5000 : ℝ) * deltaY y1 y2 y3 (63 / 25) y5 y6 -
      (263 / 10000000 : ℝ) * (deltaY y1 y2 y3 (63 / 25) y5 y6) ^ 2 := by nlinarith
  have hterm1 : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
      ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) ≤
      (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    have hstepA : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
        ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) ≤
        (528 / 1000 : ℝ) * (57 / 10 + (231 / 5000 : ℝ) * deltaY y1 y2 y3 (63 / 25) y5 y6 -
          (263 / 10000000 : ℝ) * (deltaY y1 y2 y3 (63 / 25) y5 y6) ^ 2) := by
      nlinarith [sq_nonneg (deltaY y1 y2 y3 (63 / 25) y5 y6)]
    have hstepB : (528 / 1000 : ℝ) * (57 / 10 + (231 / 5000 : ℝ) * deltaY y1 y2 y3 (63 / 25) y5 y6 -
          (263 / 10000000 : ℝ) * (deltaY y1 y2 y3 (63 / 25) y5 y6) ^ 2) ≤
        (528 / 1000 : ℝ) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by nlinarith
    have hstepC : (528 / 1000 : ℝ) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) ≤
        (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) :=
      mul_le_mul_of_nonneg_right hc_ge (le_of_lt hsD_pos)
    linarith
  have hqa : (qrToQ qa : ℝ) = 7573 / 10000 := by norm_num [qa, qrToQ_def]
  have hq0 : (qrToQ q0 : ℝ) = 3009 / 1000 := by norm_num [q0, qrToQ_def]
  have hq1 : (qrToQ q1 : ℝ) = 2439 / 100000 := by norm_num [q1, qrToQ_def]
  have hq2 : (qrToQ q2 : ℝ) = 1389 / 100000000 := by norm_num [q2, qrToQ_def]
  have hqs : (qrToQ qs : ℝ) = 24 / 25 := by norm_num [qs, qrToQ_def]
  have hmul : 0 < dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
    have hsD_ne : Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) ≠ 0 := ne_of_gt hsD_pos
    have ht0_mul : t0 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) = (0 - d41) * (y1 * 2)⁻¹ := by
      simp only [t0]; field_simp [hsD_ne, (by linarith : y1 ≠ 0)]; ring
    have hdih_lb : (3009 / 1000 : ℝ) + deltaY y1 y2 y3 (63 / 25) y5 y6 *
          ((2439 / 100000 : ℝ) - deltaY y1 y2 y3 (63 / 25) y5 y6 * (1389 / 100000000 : ℝ)) +
          (0 - d41) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) * (y1 * 2)⁻¹ ≤
        dihY y1 y2 y3 (63 / 25) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) := by
      rw [hdih]
      have hA : ((Real.pi / 2 - 6 / 1000) + (24 / 25 : ℝ) * t0) * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) ≤
          (Real.pi / 2 + Real.arctan t0) * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (le_of_lt hsD_pos))
      have hrew : ((Real.pi / 2 - 6 / 1000) + (24 / 25 : ℝ) * t0) * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) =
          (Real.pi / 2 - 6 / 1000) * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) +
          (0 - d41) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) * (y1 * 2)⁻¹ := by
        have h1' : (24 / 25 : ℝ) * t0 * (((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) =
            (t0 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6)) * (((25 / 13 : ℝ) * const1) * (24 / 25 : ℝ)) := by ring
        rw [add_mul, h1', ht0_mul]; ring
      linarith
    have hdd : dirtyDerivSlot 0 (7573 / 10000) y1 y2 y3 (63 / 25) y5 y6 * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) =
        dihY y1 y2 y3 (63 / 25) y5 y6 * ((25 / 13 : ℝ) * const1) * Real.sqrt (deltaY y1 y2 y3 (63 / 25) y5 y6) +
        (let u126 := upsX x1 x2 x6; let u135 := upsX x1 x3 x5
         let d42 := deltaX4 x2 x3 x1 x5 x6 x4
         let d43 := deltaX4 x3 x1 x2 x6 x4 x5
         let g1 := -(-2 * x1 + x2 + x3 - 2 * x4 + x5 + x6) +
           d41 * ((x2 + x6 - x1) * u126⁻¹ + (x3 + x5 - x1) * u135⁻¹)
         let g2 := (y1 * y2⁻¹) * (-(x2 - x3 + x4) + d42 * ((x2 + x6 - x1) * u126⁻¹))
         let g3 := (y1 * y3⁻¹) * (-(x3 - x2 + x4) + d43 * ((x3 + x5 - x1) * u135⁻¹))
         (rho y1 + 7573 / 10000) * g1 + rho y2 * g2 + rho y3 * g3) := by
      simp only [dirtyDerivSlot, Fin.val_zero, dirtyDerivCore, x1, x2, x3, x4, x5, x6, d41]
      rw [add_mul, inv_mul_cancel_right₀ hsD_ne]
    rw [hdd]
    simp only [Fd1, vec6, deltaXY, hqa, hq0, hq1, hq2, hqs] at hFpos
    dsimp only [x1, x2, x3, x4, x5, x6, d41, deltaY] at hdih_lb ⊢
    linarith [hFpos, hdih_lb]
  exact pos_of_mul_pos_left hmul (le_of_lt hsD_pos)


end Kepler.Nli.Tier1Diet.W64b5b
