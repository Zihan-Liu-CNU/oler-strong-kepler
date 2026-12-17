/-
  Kepler.Text.Local.PentHexDirect.CertSoundFolds56B

  Compositional `FoldI evalLpFunI` Soundness & Multi-DAG `Flat56` Specs for the
  4 New Zero-Mathlib `Flat56` DAG Builders in `CertCore56`:
  1. `mkLinearNodes56` (25 fixed nodes — linear guards for disjunctive trees),
  2. `mkDihRatioPolyNodes` (71 fixed nodes — `5T1_az_ratio` & `5T1_mid_dih_ratio`),
  3. `lin3DDeltaPrefix` & `mkLin3DDeltaNodes` (66/68 fixed nodes — `6T1_EarInfeas`,
     `6T1_Mid_delta` corners, `5T1_L20D1/D2`, `5T1_FlatB2`),
  4. `lin3DDihBlock` & `mkLin3DDirectTaumNodes` (ALL `5T1_Ear1`, `5T1_Ear2`, `6T1_Ear`,
     `6T1_Mid` buckets; handles BOTH `0 < deltaY` with tag shifts AND `deltaY ≤ 0` -> `π/2`
     so multi-DAG certs are unconditionally valid on the entire root box!).

  Trust: zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `LocalAuto*` imports.
-/
module

public import Kepler.Text.Local.PentHexDirect.CertSoundFolds56A

@[expose] public section

namespace Kepler.Text.Local.PentHexDirect

open Kepler.Text
open Kepler.Text.TaylorSecond.NLI6 (idxGetG nthOptG)
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ FoldI fold_append idxGetG_append
  idxGetG_cons_old idxGetG_cons_top fold_cons_eq fold_append_chain sumX deltaXY)
open Kepler.Nli.Engines.OxCompact (mk2 mkc mks mk7)
open Kepler.OxIslandBridge (tNNode tQR)
open Kepler.Nli.Engines.LpCompact

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 1200000

/-! ## 1. Pure Linear DAG (`mkLinearNodes56`) -/

noncomputable def linearTarget56 (c0 c1 c2 c3 c4 c5 c6 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  c0 + c1 * x 0 + c2 * x 1 + c3 * x 2 + c4 * x 3 + c5 * x 4 + c6 * x 5

theorem fold_mkLinearNodes56 (c0 c1 c2 c3 c4 c5 c6 : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkLinearNodes56 c0 c1 c2 c3 c4 c5 c6) [] = some (ff :: fs) ∧
      (∀ x, ff x = linearTarget56 (qrToQ c0 : ℝ) (qrToQ c1 : ℝ) (qrToQ c2 : ℝ)
        (qrToQ c3 : ℝ) (qrToQ c4 : ℝ) (qrToQ c5 : ℝ) (qrToQ c6 : ℝ) x) := by
  obtain ⟨k0, hk0⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0)
  obtain ⟨k1, hk1⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1)
  obtain ⟨k2, hk2⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 2)
  obtain ⟨k3, hk3⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 3)
  obtain ⟨k4, hk4⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 4)
  obtain ⟨k5, hk5⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 5)
  obtain ⟨k6, hk6⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c0 : ℝ))
  obtain ⟨k7, hk7⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c1 : ℝ))
  obtain ⟨k8, hk8⟩ := opaque_fn (fun x => k7 x * k0 x)
  obtain ⟨k9, hk9⟩ := opaque_fn (fun x => k6 x + k8 x)
  obtain ⟨k10, hk10⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c2 : ℝ))
  obtain ⟨k11, hk11⟩ := opaque_fn (fun x => k10 x * k1 x)
  obtain ⟨k12, hk12⟩ := opaque_fn (fun x => k9 x + k11 x)
  obtain ⟨k13, hk13⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c3 : ℝ))
  obtain ⟨k14, hk14⟩ := opaque_fn (fun x => k13 x * k2 x)
  obtain ⟨k15, hk15⟩ := opaque_fn (fun x => k12 x + k14 x)
  obtain ⟨k16, hk16⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c4 : ℝ))
  obtain ⟨k17, hk17⟩ := opaque_fn (fun x => k16 x * k3 x)
  obtain ⟨k18, hk18⟩ := opaque_fn (fun x => k15 x + k17 x)
  obtain ⟨k19, hk19⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c5 : ℝ))
  obtain ⟨k20, hk20⟩ := opaque_fn (fun x => k19 x * k4 x)
  obtain ⟨k21, hk21⟩ := opaque_fn (fun x => k18 x + k20 x)
  obtain ⟨k22, hk22⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c6 : ℝ))
  obtain ⟨k23, hk23⟩ := opaque_fn (fun x => k22 x * k5 x)
  obtain ⟨k24, hk24⟩ := opaque_fn (fun x => k21 x + k23 x)
  have e0 : evalLpFunI [] (mk2 1 0 0) = some k0 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2, dif_pos (show 0 < 6 by omega)]; rw [hk0]; rfl
  have e1 : evalLpFunI [k0] (mk2 1 1 0) = some k1 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2, dif_pos (show 1 < 6 by omega)]; rw [hk1]; rfl
  have e2 : evalLpFunI [k1, k0] (mk2 1 2 0) = some k2 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2, dif_pos (show 2 < 6 by omega)]; rw [hk2]; rfl
  have e3 : evalLpFunI [k2, k1, k0] (mk2 1 3 0) = some k3 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2, dif_pos (show 3 < 6 by omega)]; rw [hk3]; rfl
  have e4 : evalLpFunI [k3, k2, k1, k0] (mk2 1 4 0) = some k4 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2, dif_pos (show 4 < 6 by omega)]; rw [hk4]; rfl
  have e5 : evalLpFunI [k4, k3, k2, k1, k0] (mk2 1 5 0) = some k5 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2, dif_pos (show 5 < 6 by omega)]; rw [hk5]; rfl
  have e6 : evalLpFunI [k5, k4, k3, k2, k1, k0] (mkc c0) = some k6 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk6]
  have e7 : evalLpFunI [k6, k5, k4, k3, k2, k1, k0] (mkc c1) = some k7 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk7]
  have e8 : evalLpFunI [k7, k6, k5, k4, k3, k2, k1, k0] (mk2 4 7 0) = some k8 := by rw [hk8]; rfl
  have e9 : evalLpFunI [k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 2 6 8) = some k9 := by rw [hk9]; rfl
  have e10 : evalLpFunI [k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mkc c2) = some k10 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk10]
  have e11 : evalLpFunI [k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 4 10 1) = some k11 := by rw [hk11]; rfl
  have e12 : evalLpFunI [k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 2 9 11) = some k12 := by rw [hk12]; rfl
  have e13 : evalLpFunI [k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mkc c3) = some k13 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk13]
  have e14 : evalLpFunI [k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 4 13 2) = some k14 := by rw [hk14]; rfl
  have e15 : evalLpFunI [k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 2 12 14) = some k15 := by rw [hk15]; rfl
  have e16 : evalLpFunI [k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mkc c4) = some k16 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk16]
  have e17 : evalLpFunI [k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 4 16 3) = some k17 := by rw [hk17]; rfl
  have e18 : evalLpFunI [k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 2 15 17) = some k18 := by rw [hk18]; rfl
  have e19 : evalLpFunI [k18, k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mkc c5) = some k19 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk19]
  have e20 : evalLpFunI [k19, k18, k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 4 19 4) = some k20 := by rw [hk20]; rfl
  have e21 : evalLpFunI [k20, k19, k18, k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 2 18 20) = some k21 := by rw [hk21]; rfl
  have e22 : evalLpFunI [k21, k20, k19, k18, k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mkc c6) = some k22 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk22]
  have e23 : evalLpFunI [k22, k21, k20, k19, k18, k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 4 22 5) = some k23 := by rw [hk23]; rfl
  have e24 : evalLpFunI [k23, k22, k21, k20, k19, k18, k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0] (mk2 2 21 23) = some k24 := by rw [hk24]; rfl
  refine ⟨k24, [k23, k22, k21, k20, k19, k18, k17, k16, k15, k14, k13, k12, k11, k10, k9, k8, k7, k6, k5, k4, k3, k2, k1, k0], ?_, fun x => ?_⟩
  · unfold mkLinearNodes56
    exact fold_cons_eq e0 (fold_cons_eq e1 (fold_cons_eq e2 (fold_cons_eq e3 (fold_cons_eq e4
      (fold_cons_eq e5 (fold_cons_eq e6 (fold_cons_eq e7 (fold_cons_eq e8 (fold_cons_eq e9
      (fold_cons_eq e10 (fold_cons_eq e11 (fold_cons_eq e12 (fold_cons_eq e13 (fold_cons_eq e14
      (fold_cons_eq e15 (fold_cons_eq e16 (fold_cons_eq e17 (fold_cons_eq e18 (fold_cons_eq e19
      (fold_cons_eq e20 (fold_cons_eq e21 (fold_cons_eq e22 (fold_cons_eq e23 (fold_cons_eq e24 rfl))))))))))))))))))))))))
  · simp only [hk24, hk23, hk22, hk21, hk20, hk19, hk18, hk17, hk16, hk15, hk14, hk13, hk12, hk11,
      hk10, hk9, hk8, hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0, linearTarget56]

theorem linear_spec_56 (root : CBox6) (c0 c1 c2 c3 c4 c5 c6 : OxI.QR) :
    Flat56DagSpec root (mkPhLinear c0 c1 c2 c3 c4 c5 c6)
      (linearTarget56 (qrToQ c0 : ℝ) (qrToQ c1 : ℝ) (qrToQ c2 : ℝ)
        (qrToQ c3 : ℝ) (qrToQ c4 : ℝ) (qrToQ c5 : ℝ) (qrToQ c6 : ℝ)) := by
  refine ⟨fun _ _ nd h => ?_, fun _ _ _ => ?_⟩
  · unfold mkPhLinear mkLinearNodes56 at h
    simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold mkPhLinear
    obtain ⟨ff, fs, hf, heq⟩ := fold_mkLinearNodes56 c0 c1 c2 c3 c4 c5 c6
    exact ⟨ff, fs, hf, fun y _ => heq y⟩

/-! ## 2. Pure Polynomial Dihedral-Ratio DAG (`mkDihRatioPolyNodes`) -/

noncomputable def dihRatioPolyTarget56 (rSq : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) ^ 2 -
    4 * rSq * (x 0 * x 0) * deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem fold_mkDihRatioPolyNodes (rSq : OxI.QR) :
    ∃ ff fs, FoldI evalLpFunI (mkDihRatioPolyNodes rSq) [] = some (ff :: fs) ∧
      (∀ x, ff x = dihRatioPolyTarget56 (qrToQ rSq : ℝ) x) := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
      idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hl0]; exact hi)
  have hd0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ acc0) (24 + q.length) = some f :=
    fun f q _ hm => by rw [← hl0]; exact get_head_lp f q acc0 hm
  have st0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc0) (24 + q.length) = some f :=
    fun f p q _ hm => by rw [← hl0]; exact get_in_m_lp p q acc0 f hm
  have hx0 : idxGetG acc0 6 = some (fun x => x 0 * x 0) := hinv0.hx 0
  have hx1 : idxGetG acc0 7 = some (fun x => x 1 * x 1) := hinv0.hx 1
  have hx2 : idxGetG acc0 8 = some (fun x => x 2 * x 2) := hinv0.hx 2
  have hx3 : idxGetG acc0 9 = some (fun x => x 3 * x 3) := hinv0.hx 3
  have hx4 : idxGetG acc0 10 = some (fun x => x 4 * x 4) := hinv0.hx 4
  have hx5 : idxGetG acc0 11 = some (fun x => x 5 * x 5) := hinv0.hx 5
  -- Part 1: nodes 24..46
  obtain ⟨k24, hk24⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 * x 1 + x 2 * x 2)
  obtain ⟨k25, hk25⟩ := opaque_fn (fun x => k24 x - x 0 * x 0)
  obtain ⟨k26, hk26⟩ := opaque_fn (fun x => k25 x - x 3 * x 3)
  obtain ⟨k27, hk27⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 4 * x 4 + x 5 * x 5)
  obtain ⟨k28, hk28⟩ := opaque_fn (fun x => k26 x + k27 x)
  obtain ⟨k29, hk29⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * x 0 - x 1 * x 1)
  obtain ⟨k30, hk30⟩ := opaque_fn (fun x => k29 x + x 2 * x 2)
  obtain ⟨k31, hk31⟩ := opaque_fn (fun x => k30 x + x 3 * x 3)
  obtain ⟨k32, hk32⟩ := opaque_fn (fun x => k31 x - x 4 * x 4)
  obtain ⟨k33, hk33⟩ := opaque_fn (fun x => k32 x + x 5 * x 5)
  obtain ⟨k34, hk34⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * x 0 + x 1 * x 1)
  obtain ⟨k35, hk35⟩ := opaque_fn (fun x => k34 x - x 2 * x 2)
  obtain ⟨k36, hk36⟩ := opaque_fn (fun x => k35 x + x 3 * x 3)
  obtain ⟨k37, hk37⟩ := opaque_fn (fun x => k36 x + x 4 * x 4)
  obtain ⟨k38, hk38⟩ := opaque_fn (fun x => k37 x - x 5 * x 5)
  obtain ⟨k39, hk39⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 0 * x 0) * (x 3 * x 3))
  obtain ⟨k40, hk40⟩ := opaque_fn (fun x => k39 x * k28 x)
  obtain ⟨k41, hk41⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 1 * x 1) * (x 4 * x 4))
  obtain ⟨k42, hk42⟩ := opaque_fn (fun x => k41 x * k33 x)
  obtain ⟨k43, hk43⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 2 * x 2) * (x 5 * x 5))
  obtain ⟨k44, hk44⟩ := opaque_fn (fun x => k43 x * k38 x)
  obtain ⟨k45, hk45⟩ := opaque_fn (fun x => k40 x + k42 x)
  obtain ⟨k46, hk46⟩ := opaque_fn (fun x => k45 x + k44 x)
  have s24 : evalLpFunI acc0 (mk2 2 7 8) = some k24 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hx1, hx2, hk24]
  have s25 : evalLpFunI ([k24] ++ acc0) (mk2 3 24 6) = some k25 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (24:Nat)=24+[].length from rfl, hd0 k24 _, go0 _ 6 (by omega), hx0, hk25]
  have s26 : evalLpFunI ([k25, k24] ++ acc0) (mk2 3 25 9) = some k26 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (25:Nat)=24+[k24].length from rfl, hd0 k25 _, go0 _ 9 (by omega), hx3, hk26]
  have s27 : evalLpFunI ([k26, k25, k24] ++ acc0) (mk2 2 10 11) = some k27 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 10 (by omega), hx4, go0 _ 11 (by omega), hx5, hk27]
  have s28 : evalLpFunI ([k27, k26, k25, k24] ++ acc0) (mk2 2 26 27) = some k28 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (26:Nat)=24+[k25,k24].length from rfl, st0 k26 [k27] _, show (27:Nat)=24+[k26,k25,k24].length from rfl, hd0 k27 _, hk28]
  have s29 : evalLpFunI ([k28, k27, k26, k25, k24] ++ acc0) (mk2 3 6 7) = some k29 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 6 (by omega), hx0, go0 _ 7 (by omega), hx1, hk29]
  have s30 : evalLpFunI ([k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 29 8) = some k30 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (29:Nat)=24+[k28,k27,k26,k25,k24].length from rfl, hd0 k29 _, go0 _ 8 (by omega), hx2, hk30]
  have s31 : evalLpFunI ([k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 30 9) = some k31 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (30:Nat)=24+[k29,k28,k27,k26,k25,k24].length from rfl, hd0 k30 _, go0 _ 9 (by omega), hx3, hk31]
  have s32 : evalLpFunI ([k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 3 31 10) = some k32 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (31:Nat)=24+[k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k31 _, go0 _ 10 (by omega), hx4, hk32]
  have s33 : evalLpFunI ([k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 32 11) = some k33 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (32:Nat)=24+[k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k32 _, go0 _ 11 (by omega), hx5, hk33]
  have s34 : evalLpFunI ([k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 6 7) = some k34 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 6 (by omega), hx0, go0 _ 7 (by omega), hx1, hk34]
  have s35 : evalLpFunI ([k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 3 34 8) = some k35 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (34:Nat)=24+[k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k34 _, go0 _ 8 (by omega), hx2, hk35]
  have s36 : evalLpFunI ([k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 35 9) = some k36 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (35:Nat)=24+[k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k35 _, go0 _ 9 (by omega), hx3, hk36]
  have s37 : evalLpFunI ([k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 36 10) = some k37 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (36:Nat)=24+[k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k36 _, go0 _ 10 (by omega), hx4, hk37]
  have s38 : evalLpFunI ([k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 3 37 11) = some k38 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (37:Nat)=24+[k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k37 _, go0 _ 11 (by omega), hx5, hk38]
  have s39 : evalLpFunI ([k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 6 9) = some k39 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 6 (by omega), hx0, go0 _ 9 (by omega), hx3, hk39]
  have s40 : evalLpFunI ([k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 39 28) = some k40 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (39:Nat)=24+[k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k39 _, show (28:Nat)=24+[k27,k26,k25,k24].length from rfl, st0 k28 [k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29] _, hk40]
  have s41 : evalLpFunI ([k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 7 10) = some k41 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 7 (by omega), hx1, go0 _ 10 (by omega), hx4, hk41]
  have s42 : evalLpFunI ([k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 41 33) = some k42 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (41:Nat)=24+[k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k41 _, show (33:Nat)=24+[k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k33 [k41,k40,k39,k38,k37,k36,k35,k34] _, hk42]
  have s43 : evalLpFunI ([k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 8 11) = some k43 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 8 (by omega), hx2, go0 _ 11 (by omega), hx5, hk43]
  have s44 : evalLpFunI ([k43, k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 43 38) = some k44 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (43:Nat)=24+[k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k43 _, show (38:Nat)=24+[k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k38 [k43,k42,k41,k40,k39] _, hk44]
  have s45 : evalLpFunI ([k44, k43, k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 40 42) = some k45 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (40:Nat)=24+[k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k40 [k44,k43,k42,k41] _, show (42:Nat)=24+[k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k42 [k44,k43] _, hk45]
  have s46 : evalLpFunI ([k45, k44, k43, k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 45 44) = some k46 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (45:Nat)=24+[k44,k43,k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k45 _, show (44:Nat)=24+[k43,k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k44 [k45] _, hk46]
  set m1 : List ((Fin 6 → ℝ) → ℝ) := [k46, k45, k44, k43, k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24]
  set acc1 := m1 ++ acc0
  have hl1 : acc1.length = 47 := by simp [acc1, m1, hl0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append m1
  have hf1 : FoldI evalLpFunI
      [mk2 2 7 8, mk2 3 24 6, mk2 3 25 9, mk2 2 10 11, mk2 2 26 27,
       mk2 3 6 7, mk2 2 29 8, mk2 2 30 9, mk2 3 31 10, mk2 2 32 11,
       mk2 2 6 7, mk2 3 34 8, mk2 2 35 9, mk2 2 36 10, mk2 3 37 11,
       mk2 4 6 9, mk2 4 39 28, mk2 4 7 10, mk2 4 41 33, mk2 4 8 11, mk2 4 43 38,
       mk2 2 40 42, mk2 2 45 44] acc0 = some acc1 :=
    fold_cons_eq s24 (fold_cons_eq s25 (fold_cons_eq s26 (fold_cons_eq s27 (fold_cons_eq s28
      (fold_cons_eq s29 (fold_cons_eq s30 (fold_cons_eq s31 (fold_cons_eq s32 (fold_cons_eq s33
      (fold_cons_eq s34 (fold_cons_eq s35 (fold_cons_eq s36 (fold_cons_eq s37 (fold_cons_eq s38
      (fold_cons_eq s39 (fold_cons_eq s40 (fold_cons_eq s41 (fold_cons_eq s42 (fold_cons_eq s43
      (fold_cons_eq s44 (fold_cons_eq s45 (fold_cons_eq s46 rfl))))))))))))))))))))))
  -- Key lookups in acc1
  have hg28 : idxGetG acc1 28 = some k28 := by rw [show (28:Nat) = 24 + [k27,k26,k25,k24].length from rfl]; exact st0 k28 [k46,k45,k44,k43,k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29] _
  have hg39 : idxGetG acc1 39 = some k39 := by rw [show (39:Nat) = 24 + [k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact st0 k39 [k46,k45,k44,k43,k42,k41,k40] _
  have hg41 : idxGetG acc1 41 = some k41 := by rw [show (41:Nat) = 24 + [k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact st0 k41 [k46,k45,k44,k43,k42] _
  have hg43 : idxGetG acc1 43 = some k43 := by rw [show (43:Nat) = 24 + [k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact st0 k43 [k46,k45,k44] _
  have hg46 : idxGetG acc1 46 = some k46 := by rw [show (46:Nat) = 24 + [k45,k44,k43,k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact hd0 k46 _
  -- Part 2: nodes 47..70
  have go1 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 47 →
      idxGetG (m ++ acc1) idx = idxGetG acc1 idx := fun m idx hi => idxGetG_append m acc1 idx (by rw [hl1]; exact hi)
  have hd1 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ acc1) (47 + q.length) = some f :=
    fun f q _ hm => by rw [← hl1]; exact get_head_lp f q acc1 hm
  have st1 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc1) (47 + q.length) = some f :=
    fun f p q _ hm => by rw [← hl1]; exact get_in_m_lp p q acc1 f hm
  have h1x0 : idxGetG acc1 6 = some (fun x => x 0 * x 0) := hinv1.hx 0
  have h1x1 : idxGetG acc1 7 = some (fun x => x 1 * x 1) := hinv1.hx 1
  have h1x2 : idxGetG acc1 8 = some (fun x => x 2 * x 2) := hinv1.hx 2
  have h1x3 : idxGetG acc1 9 = some (fun x => x 3 * x 3) := hinv1.hx 3
  have h1x4 : idxGetG acc1 10 = some (fun x => x 4 * x 4) := hinv1.hx 4
  have h1x5 : idxGetG acc1 11 = some (fun x => x 5 * x 5) := hinv1.hx 5
  obtain ⟨k47, hk47⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 1 * x 1) * (x 2 * x 2))
  obtain ⟨k48, hk48⟩ := opaque_fn (fun x => k47 x * (x 3 * x 3))
  obtain ⟨k49, hk49⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 0 * x 0) * (x 2 * x 2))
  obtain ⟨k50, hk50⟩ := opaque_fn (fun x => k49 x * (x 4 * x 4))
  obtain ⟨k51, hk51⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 0 * x 0) * (x 1 * x 1))
  obtain ⟨k52, hk52⟩ := opaque_fn (fun x => k51 x * (x 5 * x 5))
  obtain ⟨k53, hk53⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 4 * x 4) * (x 5 * x 5))
  obtain ⟨k54, hk54⟩ := opaque_fn (fun x => (x 3 * x 3) * k53 x)
  obtain ⟨k55, hk55⟩ := opaque_fn (fun x => k48 x + k50 x)
  obtain ⟨k56, hk56⟩ := opaque_fn (fun x => k52 x + k54 x)
  obtain ⟨k57, hk57⟩ := opaque_fn (fun x => k55 x + k56 x)
  obtain ⟨k58, hk58⟩ := opaque_fn (fun x => k46 x - k57 x)
  obtain ⟨k59, hk59⟩ := opaque_fn (fun x => (x 0 * x 0) * k28 x)
  obtain ⟨k60, hk60⟩ := opaque_fn (fun x => k59 x - k39 x)
  obtain ⟨k61, hk61⟩ := opaque_fn (fun x => k60 x - k47 x)
  obtain ⟨k62, hk62⟩ := opaque_fn (fun x => k61 x + k41 x)
  obtain ⟨k63, hk63⟩ := opaque_fn (fun x => k62 x + k43 x)
  obtain ⟨k64, hk64⟩ := opaque_fn (fun x => k63 x - k53 x)
  obtain ⟨k65, hk65⟩ := opaque_fn (fun x => k64 x * k64 x)
  obtain ⟨k66, hk66⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ rSq : ℝ))
  obtain ⟨k67, hk67⟩ := opaque_fn (fun x => k66 x * 4)
  obtain ⟨k68, hk68⟩ := opaque_fn (fun x => k67 x * (x 0 * x 0))
  obtain ⟨k69, hk69⟩ := opaque_fn (fun x => k68 x * k58 x)
  obtain ⟨k70, hk70⟩ := opaque_fn (fun x => k65 x - k69 x)
  have s47 : evalLpFunI acc1 (mk2 4 7 8) = some k47 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [h1x1, h1x2, hk47]
  have s48 : evalLpFunI ([k47] ++ acc1) (mk2 4 47 9) = some k48 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (47:Nat)=47+[].length from rfl, hd1 k47 _, go1 _ 9 (by omega), h1x3, hk48]
  have s49 : evalLpFunI ([k48, k47] ++ acc1) (mk2 4 6 8) = some k49 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 6 (by omega), h1x0, go1 _ 8 (by omega), h1x2, hk49]
  have s50 : evalLpFunI ([k49, k48, k47] ++ acc1) (mk2 4 49 10) = some k50 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (49:Nat)=47+[k48,k47].length from rfl, hd1 k49 _, go1 _ 10 (by omega), h1x4, hk50]
  have s51 : evalLpFunI ([k50, k49, k48, k47] ++ acc1) (mk2 4 6 7) = some k51 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 6 (by omega), h1x0, go1 _ 7 (by omega), h1x1, hk51]
  have s52 : evalLpFunI ([k51, k50, k49, k48, k47] ++ acc1) (mk2 4 51 11) = some k52 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (51:Nat)=47+[k50,k49,k48,k47].length from rfl, hd1 k51 _, go1 _ 11 (by omega), h1x5, hk52]
  have s53 : evalLpFunI ([k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 4 10 11) = some k53 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 10 (by omega), h1x4, go1 _ 11 (by omega), h1x5, hk53]
  have s54 : evalLpFunI ([k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 4 9 53) = some k54 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 9 (by omega), h1x3, show (53:Nat)=47+[k52,k51,k50,k49,k48,k47].length from rfl, hd1 k53 _, hk54]
  have s55 : evalLpFunI ([k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 2 48 50) = some k55 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (48:Nat)=47+[k47].length from rfl, st1 k48 [k54,k53,k52,k51,k50,k49] _, show (50:Nat)=47+[k49,k48,k47].length from rfl, st1 k50 [k54,k53,k52,k51] _, hk55]
  have s56 : evalLpFunI ([k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 2 52 54) = some k56 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (52:Nat)=47+[k51,k50,k49,k48,k47].length from rfl, st1 k52 [k55,k54,k53] _, show (54:Nat)=47+[k53,k52,k51,k50,k49,k48,k47].length from rfl, st1 k54 [k55] _, hk56]
  have s57 : evalLpFunI ([k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 2 55 56) = some k57 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (55:Nat)=47+[k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, st1 k55 [k56] _, show (56:Nat)=47+[k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k56 _, hk57]
  have s58 : evalLpFunI ([k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 3 46 57) = some k58 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 46 (by omega), hg46, show (57:Nat)=47+[k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k57 _, hk58]
  have s59 : evalLpFunI ([k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 4 6 28) = some k59 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 6 (by omega), h1x0, go1 _ 28 (by omega), hg28, hk59]
  have s60 : evalLpFunI ([k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 3 59 39) = some k60 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (59:Nat)=47+[k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k59 _, go1 _ 39 (by omega), hg39, hk60]
  have s61 : evalLpFunI ([k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 3 60 47) = some k61 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (60:Nat)=47+[k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k60 _, show (47:Nat)=47+[].length from rfl, st1 k47 [k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48] _, hk61]
  have s62 : evalLpFunI ([k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 2 61 41) = some k62 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (61:Nat)=47+[k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k61 _, go1 _ 41 (by omega), hg41, hk62]
  have s63 : evalLpFunI ([k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 2 62 43) = some k63 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (62:Nat)=47+[k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k62 _, go1 _ 43 (by omega), hg43, hk63]
  have s64 : evalLpFunI ([k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 3 63 53) = some k64 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (63:Nat)=47+[k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k63 _, show (53:Nat)=47+[k52,k51,k50,k49,k48,k47].length from rfl, st1 k53 [k63,k62,k61,k60,k59,k58,k57,k56,k55,k54] _, hk64]
  have s65 : evalLpFunI ([k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 4 64 64) = some k65 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (64:Nat)=47+[k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k64 _, hk65]
  have s66 : evalLpFunI ([k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mkc rSq) = some k66 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk66]
  have s67 : evalLpFunI ([k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 4 66 16) = some k67 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (66:Nat)=47+[k65,k64,k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k66 _, go1 _ 16 (by omega), hinv1.hc4, hk67]
  have s68 : evalLpFunI ([k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 4 67 6) = some k68 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (67:Nat)=47+[k66,k65,k64,k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k67 _, go1 _ 6 (by omega), h1x0, hk68]
  have s69 : evalLpFunI ([k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 4 68 58) = some k69 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (68:Nat)=47+[k67,k66,k65,k64,k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k68 _, show (58:Nat)=47+[k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, st1 k58 [k68,k67,k66,k65,k64,k63,k62,k61,k60,k59] _, hk69]
  have s70 : evalLpFunI ([k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) (mk2 3 65 69) = some k70 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (65:Nat)=47+[k64,k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, st1 k65 [k69,k68,k67,k66] _, show (69:Nat)=47+[k68,k67,k66,k65,k64,k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47].length from rfl, hd1 k69 _, hk70]
  have hf2 : FoldI evalLpFunI
      [mk2 4 7 8, mk2 4 47 9, mk2 4 6 8, mk2 4 49 10, mk2 4 6 7, mk2 4 51 11,
       mk2 4 10 11, mk2 4 9 53, mk2 2 48 50, mk2 2 52 54, mk2 2 55 56, mk2 3 46 57,
       mk2 4 6 28, mk2 3 59 39, mk2 3 60 47, mk2 2 61 41, mk2 2 62 43, mk2 3 63 53,
       mk2 4 64 64, mkc rSq, mk2 4 66 16, mk2 4 67 6, mk2 4 68 58, mk2 3 65 69] acc1 =
      some (k70 :: [k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1) :=
    fold_cons_eq s47 (fold_cons_eq s48 (fold_cons_eq s49 (fold_cons_eq s50 (fold_cons_eq s51
      (fold_cons_eq s52 (fold_cons_eq s53 (fold_cons_eq s54 (fold_cons_eq s55 (fold_cons_eq s56
      (fold_cons_eq s57 (fold_cons_eq s58 (fold_cons_eq s59 (fold_cons_eq s60 (fold_cons_eq s61
      (fold_cons_eq s62 (fold_cons_eq s63 (fold_cons_eq s64 (fold_cons_eq s65 (fold_cons_eq s66
      (fold_cons_eq s67 (fold_cons_eq s68 (fold_cons_eq s69 (fold_cons_eq s70 rfl)))))))))))))))))))))))
  refine ⟨k70, [k69, k68, k67, k66, k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47] ++ acc1, ?_, fun x => ?_⟩
  · have hall := fold_append_chain (fold_append_chain hf0 hf1) hf2
    unfold mkDihRatioPolyNodes; dsimp only
    simp only [List.append_assoc] at hall ⊢; exact hall
  · simp only [hk70, hk69, hk68, hk67, hk66, hk65, hk64, hk63, hk62, hk61, hk60, hk59, hk58, hk57,
      hk56, hk55, hk54, hk53, hk52, hk51, hk50, hk49, hk48, hk47, hk46, hk45, hk44, hk43, hk42,
      hk41, hk40, hk39, hk38, hk37, hk36, hk35, hk34, hk33, hk32, hk31, hk30, hk29, hk28, hk27,
      hk26, hk25, hk24, dihRatioPolyTarget56, deltaY, deltaX, deltaX4]
    ring

theorem dihRatioPoly_pos_flat56_56 (rSq : OxI.QR)
    (mk : Nat → List OxI.QR → List (OxI.NNode 6))
    (hmk : ∀ t s, mk t s = mkDihRatioPolyNodes rSq)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mk] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < dihRatioPolyTarget56 (qrToQ rSq : ℝ) x := by
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound mk (dihRatioPolyTarget56 (qrToQ rSq : ℝ)) none root
    (fun t s nd h => by
      rw [hmk] at h; unfold mkDihRatioPolyNodes at h; dsimp only at h
      rcases List.mem_append.mp h with h | h
      · exact vocab_lpPrelude nd h
      · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
    (fun t s _ => by
      rw [hmk]; obtain ⟨ff, fs, hf, heq⟩ := fold_mkDihRatioPolyNodes rSq
      exact ⟨ff, fs, hf, fun y _ => heq y⟩)
    symPairs tree hchk x hx hsym trivial

/-! ## 3. Shared 3D Linear-Curve `deltaX` Prefix & `mkLin3DDeltaNodes` -/

noncomputable def lin3Dd3 (d3_0 s3_0 s3_1 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  d3_0 + s3_0 * x 0 + s3_1 * (x 1 + x 2)

noncomputable def lin3Dd4 (d4_0 s4 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  d4_0 + s4 * (x 0 + x 2)

noncomputable def lin3Dd5 (d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  d5_0 + s5 * (x 0 + x 1)

noncomputable def lin3DDeltaVal (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  deltaY (x 0) (x 1) (x 2) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x)

noncomputable def lin3DSumX (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 +
    lin3Dd3 d3_0 s3_0 s3_1 x ^ 2 + lin3Dd4 d4_0 s4 x ^ 2 + lin3Dd5 d5_0 s5 x ^ 2

structure Lin3DPrefixInv (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ)
    (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  pre : LpPreludeInv acc
  hlen66 : 66 ≤ acc.length
  hd3 : idxGetG acc 31 = some (lin3Dd3 d3_0 s3_0 s3_1)
  hX3 : idxGetG acc 32 = some (fun x => lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x)
  hX4 : idxGetG acc 38 = some (fun x => lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x)
  hX5 : idxGetG acc 44 = some (fun x => lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x)
  hsum12 : idxGetG acc 45 = some (fun x => x 1 * x 1 + x 2 * x 2)
  hD : idxGetG acc 65 = some (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5)

private theorem fold_lin3DDeltaPrefix (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR) :
    ∃ acc, FoldI evalLpFunI (lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5) [] = some acc ∧
      acc.length = 66 ∧
      Lin3DPrefixInv (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) acc := by
  obtain ⟨acc0, hf0, hl0, hinv0⟩ := fold_lpPreludeNodes
  have go0 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 24 →
      idxGetG (m ++ acc0) idx = idxGetG acc0 idx := fun m idx hi => idxGetG_append m acc0 idx (by rw [hl0]; exact hi)
  have hd0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ acc0) (24 + q.length) = some f :=
    fun f q _ hm => by rw [← hl0]; exact get_head_lp f q acc0 hm
  have st0 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc0) (24 + q.length) = some f :=
    fun f p q _ hm => by rw [← hl0]; exact get_in_m_lp p q acc0 f hm
  have hy0 : idxGetG acc0 0 = some (fun x => x 0) := hinv0.hy 0
  have hy1 : idxGetG acc0 1 = some (fun x => x 1) := hinv0.hy 1
  have hy2 : idxGetG acc0 2 = some (fun x => x 2) := hinv0.hy 2
  -- bSides: nodes 24..44 (21 nodes)
  obtain ⟨k24, hk24⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ d3_0 : ℝ))
  obtain ⟨k25, hk25⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ s3_0 : ℝ))
  obtain ⟨k26, hk26⟩ := opaque_fn (fun x => k25 x * x 0)
  obtain ⟨k27, hk27⟩ := opaque_fn (fun x => k24 x + k26 x)
  obtain ⟨k28, hk28⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ s3_1 : ℝ))
  obtain ⟨k29, hk29⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 + x 2)
  obtain ⟨k30, hk30⟩ := opaque_fn (fun x => k28 x * k29 x)
  obtain ⟨k31, hk31⟩ := opaque_fn (fun x => k27 x + k30 x)
  obtain ⟨k32, hk32⟩ := opaque_fn (fun x => k31 x * k31 x)
  obtain ⟨k33, hk33⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ d4_0 : ℝ))
  obtain ⟨k34, hk34⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ s4 : ℝ))
  obtain ⟨k35, hk35⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 + x 2)
  obtain ⟨k36, hk36⟩ := opaque_fn (fun x => k34 x * k35 x)
  obtain ⟨k37, hk37⟩ := opaque_fn (fun x => k33 x + k36 x)
  obtain ⟨k38, hk38⟩ := opaque_fn (fun x => k37 x * k37 x)
  obtain ⟨k39, hk39⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ d5_0 : ℝ))
  obtain ⟨k40, hk40⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ s5 : ℝ))
  obtain ⟨k41, hk41⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 + x 1)
  obtain ⟨k42, hk42⟩ := opaque_fn (fun x => k40 x * k41 x)
  obtain ⟨k43, hk43⟩ := opaque_fn (fun x => k39 x + k42 x)
  obtain ⟨k44, hk44⟩ := opaque_fn (fun x => k43 x * k43 x)
  have s24 : evalLpFunI acc0 (mkc d3_0) = some k24 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk24]
  have s25 : evalLpFunI ([k24] ++ acc0) (mkc s3_0) = some k25 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk25]
  have s26 : evalLpFunI ([k25, k24] ++ acc0) (mk2 4 25 0) = some k26 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (25:Nat)=24+[k24].length from rfl, hd0 k25 _, go0 _ 0 (by omega), hy0, hk26]
  have s27 : evalLpFunI ([k26, k25, k24] ++ acc0) (mk2 2 24 26) = some k27 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (24:Nat)=24+[].length from rfl, st0 k24 [k26,k25] _, show (26:Nat)=24+[k25,k24].length from rfl, hd0 k26 _, hk27]
  have s28 : evalLpFunI ([k27, k26, k25, k24] ++ acc0) (mkc s3_1) = some k28 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk28]
  have s29 : evalLpFunI ([k28, k27, k26, k25, k24] ++ acc0) (mk2 2 1 2) = some k29 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 1 (by omega), hy1, go0 _ 2 (by omega), hy2, hk29]
  have s30 : evalLpFunI ([k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 28 29) = some k30 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (28:Nat)=24+[k27,k26,k25,k24].length from rfl, st0 k28 [k29] _, show (29:Nat)=24+[k28,k27,k26,k25,k24].length from rfl, hd0 k29 _, hk30]
  have s31 : evalLpFunI ([k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 27 30) = some k31 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (27:Nat)=24+[k26,k25,k24].length from rfl, st0 k27 [k30,k29,k28] _, show (30:Nat)=24+[k29,k28,k27,k26,k25,k24].length from rfl, hd0 k30 _, hk31]
  have s32 : evalLpFunI ([k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 31 31) = some k32 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (31:Nat)=24+[k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k31 _, hk32]
  have s33 : evalLpFunI ([k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mkc d4_0) = some k33 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk33]
  have s34 : evalLpFunI ([k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mkc s4) = some k34 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk34]
  have s35 : evalLpFunI ([k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 0 2) = some k35 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 2 (by omega), hy2, hk35]
  have s36 : evalLpFunI ([k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 34 35) = some k36 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (34:Nat)=24+[k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k34 [k35] _, show (35:Nat)=24+[k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k35 _, hk36]
  have s37 : evalLpFunI ([k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 33 36) = some k37 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (33:Nat)=24+[k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k33 [k36,k35,k34] _, show (36:Nat)=24+[k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k36 _, hk37]
  have s38 : evalLpFunI ([k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 37 37) = some k38 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (37:Nat)=24+[k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k37 _, hk38]
  have s39 : evalLpFunI ([k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mkc d5_0) = some k39 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk39]
  have s40 : evalLpFunI ([k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mkc s5) = some k40 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hk40]
  have s41 : evalLpFunI ([k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 0 1) = some k41 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go0 _ 0 (by omega), hy0, go0 _ 1 (by omega), hy1, hk41]
  have s42 : evalLpFunI ([k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 40 41) = some k42 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (40:Nat)=24+[k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k40 [k41] _, show (41:Nat)=24+[k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k41 _, hk42]
  have s43 : evalLpFunI ([k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 2 39 42) = some k43 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (39:Nat)=24+[k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, st0 k39 [k42,k41,k40] _, show (42:Nat)=24+[k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k42 _, hk43]
  have s44 : evalLpFunI ([k43, k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24] ++ acc0) (mk2 4 43 43) = some k44 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (43:Nat)=24+[k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl, hd0 k43 _, hk44]
  set m1 : List ((Fin 6 → ℝ) → ℝ) := [k44, k43, k42, k41, k40, k39, k38, k37, k36, k35, k34, k33, k32, k31, k30, k29, k28, k27, k26, k25, k24]
  set acc1 := m1 ++ acc0
  have hl1 : acc1.length = 45 := by simp [acc1, m1, hl0]
  have hinv1 : LpPreludeInv acc1 := hinv0.append m1
  have hf1 : FoldI evalLpFunI
      [mkc d3_0, mkc s3_0, mk2 4 25 0, mk2 2 24 26, mkc s3_1, mk2 2 1 2, mk2 4 28 29, mk2 2 27 30, mk2 4 31 31,
       mkc d4_0, mkc s4, mk2 2 0 2, mk2 4 34 35, mk2 2 33 36, mk2 4 37 37,
       mkc d5_0, mkc s5, mk2 2 0 1, mk2 4 40 41, mk2 2 39 42, mk2 4 43 43] acc0 = some acc1 :=
    fold_cons_eq s24 (fold_cons_eq s25 (fold_cons_eq s26 (fold_cons_eq s27 (fold_cons_eq s28
      (fold_cons_eq s29 (fold_cons_eq s30 (fold_cons_eq s31 (fold_cons_eq s32 (fold_cons_eq s33
      (fold_cons_eq s34 (fold_cons_eq s35 (fold_cons_eq s36 (fold_cons_eq s37 (fold_cons_eq s38
      (fold_cons_eq s39 (fold_cons_eq s40 (fold_cons_eq s41 (fold_cons_eq s42 (fold_cons_eq s43
      (fold_cons_eq s44 rfl))))))))))))))))))))
  have hg31 : idxGetG acc1 31 = some k31 := by rw [show (31:Nat)=24+[k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact st0 k31 [k44,k43,k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32] _
  have hg32 : idxGetG acc1 32 = some k32 := by rw [show (32:Nat)=24+[k31,k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact st0 k32 [k44,k43,k42,k41,k40,k39,k38,k37,k36,k35,k34,k33] _
  have hg38 : idxGetG acc1 38 = some k38 := by rw [show (38:Nat)=24+[k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact st0 k38 [k44,k43,k42,k41,k40,k39] _
  have hg44 : idxGetG acc1 44 = some k44 := by rw [show (44:Nat)=24+[k43,k42,k41,k40,k39,k38,k37,k36,k35,k34,k33,k32,k31,k30,k29,k28,k27,k26,k25,k24].length from rfl]; exact hd0 k44 _
  -- bDelta: nodes 45..65 (21 nodes)
  have go1 : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 45 →
      idxGetG (m ++ acc1) idx = idxGetG acc1 idx := fun m idx hi => idxGetG_append m acc1 idx (by rw [hl1]; exact hi)
  have hd1 : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ acc1) (45 + q.length) = some f :=
    fun f q _ hm => by rw [← hl1]; exact get_head_lp f q acc1 hm
  have st1 : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc1) (45 + q.length) = some f :=
    fun f p q _ hm => by rw [← hl1]; exact get_in_m_lp p q acc1 f hm
  have h1x0 : idxGetG acc1 6 = some (fun x => x 0 * x 0) := hinv1.hx 0
  have h1x1 : idxGetG acc1 7 = some (fun x => x 1 * x 1) := hinv1.hx 1
  have h1x2 : idxGetG acc1 8 = some (fun x => x 2 * x 2) := hinv1.hx 2
  obtain ⟨k45, hk45⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 1 * x 1 + x 2 * x 2)
  obtain ⟨k46, hk46⟩ := opaque_fn (fun x => k45 x - k32 x)
  obtain ⟨k47, hk47⟩ := opaque_fn (fun x => k46 x * k46 x)
  obtain ⟨k48, hk48⟩ := opaque_fn (fun x => (x 0 * x 0) * k47 x)
  obtain ⟨k49, hk49⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * x 0 + x 2 * x 2)
  obtain ⟨k50, hk50⟩ := opaque_fn (fun x => k49 x - k38 x)
  obtain ⟨k51, hk51⟩ := opaque_fn (fun x => k50 x * k50 x)
  obtain ⟨k52, hk52⟩ := opaque_fn (fun x => (x 1 * x 1) * k51 x)
  obtain ⟨k53, hk53⟩ := opaque_fn (fun x : Fin 6 → ℝ => x 0 * x 0 + x 1 * x 1)
  obtain ⟨k54, hk54⟩ := opaque_fn (fun x => k53 x - k44 x)
  obtain ⟨k55, hk55⟩ := opaque_fn (fun x => k54 x * k54 x)
  obtain ⟨k56, hk56⟩ := opaque_fn (fun x => (x 2 * x 2) * k55 x)
  obtain ⟨k57, hk57⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 0 * x 0) * 4)
  obtain ⟨k58, hk58⟩ := opaque_fn (fun x : Fin 6 → ℝ => (x 1 * x 1) * (x 2 * x 2))
  obtain ⟨k59, hk59⟩ := opaque_fn (fun x => k57 x * k58 x)
  obtain ⟨k60, hk60⟩ := opaque_fn (fun x => k46 x * k50 x)
  obtain ⟨k61, hk61⟩ := opaque_fn (fun x => k60 x * k54 x)
  obtain ⟨k62, hk62⟩ := opaque_fn (fun x => k59 x + k61 x)
  obtain ⟨k63, hk63⟩ := opaque_fn (fun x => k48 x + k52 x)
  obtain ⟨k64, hk64⟩ := opaque_fn (fun x => k63 x + k56 x)
  obtain ⟨k65, hk65⟩ := opaque_fn (fun x => k62 x - k64 x)
  have s45 : evalLpFunI acc1 (mk2 2 7 8) = some k45 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [h1x1, h1x2, hk45]
  have s46 : evalLpFunI ([k45] ++ acc1) (mk2 3 45 32) = some k46 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (45:Nat)=45+[].length from rfl, hd1 k45 _, go1 _ 32 (by omega), hg32, hk46]
  have s47 : evalLpFunI ([k46, k45] ++ acc1) (mk2 4 46 46) = some k47 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (46:Nat)=45+[k45].length from rfl, hd1 k46 _, hk47]
  have s48 : evalLpFunI ([k47, k46, k45] ++ acc1) (mk2 4 6 47) = some k48 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 6 (by omega), h1x0, show (47:Nat)=45+[k46,k45].length from rfl, hd1 k47 _, hk48]
  have s49 : evalLpFunI ([k48, k47, k46, k45] ++ acc1) (mk2 2 6 8) = some k49 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 6 (by omega), h1x0, go1 _ 8 (by omega), h1x2, hk49]
  have s50 : evalLpFunI ([k49, k48, k47, k46, k45] ++ acc1) (mk2 3 49 38) = some k50 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (49:Nat)=45+[k48,k47,k46,k45].length from rfl, hd1 k49 _, go1 _ 38 (by omega), hg38, hk50]
  have s51 : evalLpFunI ([k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 50 50) = some k51 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (50:Nat)=45+[k49,k48,k47,k46,k45].length from rfl, hd1 k50 _, hk51]
  have s52 : evalLpFunI ([k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 7 51) = some k52 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 7 (by omega), h1x1, show (51:Nat)=45+[k50,k49,k48,k47,k46,k45].length from rfl, hd1 k51 _, hk52]
  have s53 : evalLpFunI ([k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 2 6 7) = some k53 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 6 (by omega), h1x0, go1 _ 7 (by omega), h1x1, hk53]
  have s54 : evalLpFunI ([k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 3 53 44) = some k54 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (53:Nat)=45+[k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k53 _, go1 _ 44 (by omega), hg44, hk54]
  have s55 : evalLpFunI ([k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 54 54) = some k55 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (54:Nat)=45+[k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k54 _, hk55]
  have s56 : evalLpFunI ([k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 8 55) = some k56 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 8 (by omega), h1x2, show (55:Nat)=45+[k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k55 _, hk56]
  have s57 : evalLpFunI ([k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 6 16) = some k57 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 6 (by omega), h1x0, go1 _ 16 (by omega), hinv1.hc4, hk57]
  have s58 : evalLpFunI ([k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 7 8) = some k58 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [go1 _ 7 (by omega), h1x1, go1 _ 8 (by omega), h1x2, hk58]
  have s59 : evalLpFunI ([k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 57 58) = some k59 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (57:Nat)=45+[k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, st1 k57 [k58] _, show (58:Nat)=45+[k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k58 _, hk59]
  have s60 : evalLpFunI ([k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 46 50) = some k60 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (46:Nat)=45+[k45].length from rfl, st1 k46 [k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47] _, show (50:Nat)=45+[k49,k48,k47,k46,k45].length from rfl, st1 k50 [k59,k58,k57,k56,k55,k54,k53,k52,k51] _, hk60]
  have s61 : evalLpFunI ([k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 4 60 54) = some k61 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (60:Nat)=45+[k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k60 _, show (54:Nat)=45+[k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, st1 k54 [k60,k59,k58,k57,k56,k55] _, hk61]
  have s62 : evalLpFunI ([k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 2 59 61) = some k62 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (59:Nat)=45+[k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, st1 k59 [k61,k60] _, show (61:Nat)=45+[k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k61 _, hk62]
  have s63 : evalLpFunI ([k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 2 48 52) = some k63 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (48:Nat)=45+[k47,k46,k45].length from rfl, st1 k48 [k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49] _, show (52:Nat)=45+[k51,k50,k49,k48,k47,k46,k45].length from rfl, st1 k52 [k62,k61,k60,k59,k58,k57,k56,k55,k54,k53] _, hk63]
  have s64 : evalLpFunI ([k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 2 63 56) = some k64 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (63:Nat)=45+[k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k63 _, show (56:Nat)=45+[k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, st1 k56 [k63,k62,k61,k60,k59,k58,k57] _, hk64]
  have s65 : evalLpFunI ([k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45] ++ acc1) (mk2 3 62 64) = some k65 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (62:Nat)=45+[k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, st1 k62 [k64,k63] _, show (64:Nat)=45+[k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k64 _, hk65]
  set m2 : List ((Fin 6 → ℝ) → ℝ) := [k65, k64, k63, k62, k61, k60, k59, k58, k57, k56, k55, k54, k53, k52, k51, k50, k49, k48, k47, k46, k45]
  set acc2 := m2 ++ acc1
  have hf2 : FoldI evalLpFunI
      [mk2 2 7 8, mk2 3 45 32, mk2 4 46 46, mk2 4 6 47,
       mk2 2 6 8, mk2 3 49 38, mk2 4 50 50, mk2 4 7 51,
       mk2 2 6 7, mk2 3 53 44, mk2 4 54 54, mk2 4 8 55,
       mk2 4 6 16, mk2 4 7 8, mk2 4 57 58, mk2 4 46 50, mk2 4 60 54, mk2 2 59 61,
       mk2 2 48 52, mk2 2 63 56, mk2 3 62 64] acc1 = some acc2 :=
    fold_cons_eq s45 (fold_cons_eq s46 (fold_cons_eq s47 (fold_cons_eq s48 (fold_cons_eq s49
      (fold_cons_eq s50 (fold_cons_eq s51 (fold_cons_eq s52 (fold_cons_eq s53 (fold_cons_eq s54
      (fold_cons_eq s55 (fold_cons_eq s56 (fold_cons_eq s57 (fold_cons_eq s58 (fold_cons_eq s59
      (fold_cons_eq s60 (fold_cons_eq s61 (fold_cons_eq s62 (fold_cons_eq s63 (fold_cons_eq s64
      (fold_cons_eq s65 rfl))))))))))))))))))))
  have hk31_eq : k31 = lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) := funext fun x => by
    simp only [hk31, hk30, hk29, hk28, hk27, hk26, hk25, hk24, lin3Dd3]
  have hk32_eq : k32 = (fun x => lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x *
      lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x) := funext fun x => by
    simp only [hk32, hk31_eq]
  have hk37_eq : k37 = lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) := funext fun x => by
    simp only [hk37, hk36, hk35, hk34, hk33, lin3Dd4]
  have hk38_eq : k38 = (fun x => lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x *
      lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x) := funext fun x => by
    simp only [hk38, hk37_eq]
  have hk43_eq : k43 = lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) := funext fun x => by
    simp only [hk43, hk42, hk41, hk40, hk39, lin3Dd5]
  have hk44_eq : k44 = (fun x => lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x *
      lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x) := funext fun x => by
    simp only [hk44, hk43_eq]
  have hk65_eq : k65 = lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
      (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) := funext fun x => by
    simp only [hk65, hk64, hk63, hk62, hk61, hk60, hk59, hk58, hk57, hk56, hk55, hk54, hk53, hk52,
      hk51, hk50, hk49, hk48, hk47, hk46, hk45, hk32_eq, hk38_eq, hk44_eq, lin3DDeltaVal, deltaY, deltaX]
    ring
  refine ⟨acc2, ?_, by simp [acc2, m2, hl1], ?_⟩
  · have hall := fold_append_chain (fold_append_chain hf0 hf1) hf2
    unfold lin3DDeltaPrefix; dsimp only
    simp only [List.append_assoc] at hall ⊢; exact hall
  · refine ⟨hinv1.append m2, by simp [acc2, m2, hl1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [go1 m2 31 (by omega), hg31, hk31_eq]
    · rw [go1 m2 32 (by omega), hg32, hk32_eq]
    · rw [go1 m2 38 (by omega), hg38, hk38_eq]
    · rw [go1 m2 44 (by omega), hg44, hk44_eq]
    · rw [show (45:Nat)=45+[].length from rfl, st1 k45 [k65,k64,k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46] _, hk45]
    · rw [show (65:Nat)=45+[k64,k63,k62,k61,k60,k59,k58,k57,k56,k55,k54,k53,k52,k51,k50,k49,k48,k47,k46,k45].length from rfl, hd1 k65 _, hk65_eq]

private theorem vocab_lin3DDeltaPrefix (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : OxI.QR) :
    ∀ nd ∈ lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h
  unfold lin3DDeltaPrefix at h; dsimp only at h
  repeat' (first | rcases List.mem_append.mp h with h | h)
  · exact vocab_lpPrelude nd h
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

noncomputable def lin3DDeltaTarget (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : ℝ) (neg : Bool)
    (x : Fin 6 → ℝ) : ℝ :=
  if neg then cThr - lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
  else lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x - cThr

theorem fold_mkLin3DDeltaNodes (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : OxI.QR) (neg : Bool) :
    ∃ ff fs, FoldI evalLpFunI (mkLin3DDeltaNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg) [] = some (ff :: fs) ∧
      (∀ x, ff x = lin3DDeltaTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ cThr : ℝ) neg x) := by
  obtain ⟨acc, hf, hl, hinv⟩ := fold_lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  set cF : (Fin 6 → ℝ) → ℝ := fun _ => (qrToQ cThr : ℝ)
  have s66 : evalLpFunI acc (mkc cThr) = some cF := rfl
  have hget65 : idxGetG (cF :: acc) 65 = some (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ)
      (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)) := by
    rw [idxGetG_cons_old _ _ _ (by omega)]; exact hinv.hD
  have hget66 : idxGetG (cF :: acc) 66 = some cF := by rw [← hl]; exact idxGetG_cons_top cF acc
  cases neg with
  | false =>
    set fOut : (Fin 6 → ℝ) → ℝ := fun x =>
      lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x - cF x
    have s67 : evalLpFunI (cF :: acc) (mk2 3 65 66) = some fOut := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hget65, hget66]
    refine ⟨fOut, cF :: acc, ?_, fun x => rfl⟩
    unfold mkLin3DDeltaNodes
    exact fold_append_chain hf (fold_cons_eq s66 (fold_cons_eq s67 rfl))
  | true =>
    set fOut : (Fin 6 → ℝ) → ℝ := fun x =>
      cF x - lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x
    have s67 : evalLpFunI (cF :: acc) (mk2 3 66 65) = some fOut := by
      simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hget66, hget65]
    refine ⟨fOut, cF :: acc, ?_, fun x => rfl⟩
    unfold mkLin3DDeltaNodes
    exact fold_append_chain hf (fold_cons_eq s66 (fold_cons_eq s67 rfl))

theorem lin3DDelta_spec_56 (root : CBox6) (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : OxI.QR) (neg : Bool) :
    Flat56DagSpec root (mkPhLin3DDelta d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg)
      (lin3DDeltaTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ cThr : ℝ) neg) := by
  refine ⟨fun _ _ nd h => ?_, fun _ _ _ => ?_⟩
  · unfold mkPhLin3DDelta mkLin3DDeltaNodes at h
    rcases List.mem_append.mp h with h | h
    · exact vocab_lin3DDeltaPrefix _ _ _ _ _ _ _ nd h
    · simp only [mkc, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | h
      · simp
      · cases neg <;> (simp only [mk2, ↓reduceIte, Bool.false_eq_true] at h; subst h; simp)
  · unfold mkPhLin3DDelta
    obtain ⟨ff, fs, hf, heq⟩ := fold_mkLin3DDeltaNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg
    exact ⟨ff, fs, hf, fun y _ => heq y⟩

theorem lin3DDelta_pos_flat56_56 (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr : OxI.QR) (neg : Bool)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkPhLin3DDelta d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDeltaTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
        (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) (qrToQ cThr : ℝ) neg x := by
  intro x hx hsym
  have hsp := lin3DDelta_spec_56 root d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 cThr neg
  exact checkLpTreeFlat56_single_sound _ _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

/-! ## 4. Unified 3D Direct-`taum` DAG (`mkLin3DDirectTaumNodes`) -/

/-- Exact guarded target of `mkLin3DDirectTaumNodes`:
equals `taum(y0, y1, y2, d3, d4, d5) + c0 + cy0*y0 + cy1*y1 + cy2*y2 + c3*d3` whenever `0 < deltaY`,
and the tag-independent `π/2` fallback whenever `deltaY ≤ 0`! -/
noncomputable def lin3DDirectTaumTarget
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  let d3 := lin3Dd3 d3_0 s3_0 s3_1 x
  let d4 := lin3Dd4 d4_0 s4 x
  let d5 := lin3Dd5 d5_0 s5 x
  (if 0 < deltaY (x 0) (x 1) (x 2) d3 d4 d5 then
     taum (x 0) (x 1) (x 2) d3 d4 d5
   else
     (rho (x 0) + rho (x 1) + rho (x 2)) * (Real.pi / 2) - (Real.pi + sol0)) +
    c0 + cy0 * x 0 + cy1 * x 1 + cy2 * x 2 + c3 * d3

private structure Lin3DFullInv (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ)
    (acc : List ((Fin 6 → ℝ) → ℝ)) : Prop where
  pre : LpPreludeInv acc
  hlen72 : 72 ≤ acc.length
  hd3 : idxGetG acc 31 = some (lin3Dd3 d3_0 s3_0 s3_1)
  hX3 : idxGetG acc 32 = some (fun x => lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x)
  hX4 : idxGetG acc 38 = some (fun x => lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x)
  hX5 : idxGetG acc 44 = some (fun x => lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x)
  hS : idxGetG acc 70 = some (lin3DSumX d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5)
  h2SqrtD : idxGetG acc 71 = some (fun x => Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2)

private lemma Lin3DFullInv.append {d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ} {acc : List ((Fin 6 → ℝ) → ℝ)}
    (h : Lin3DFullInv d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 acc) (m : List ((Fin 6 → ℝ) → ℝ)) :
    Lin3DFullInv d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 (m ++ acc) := by
  have hl := h.hlen72
  refine ⟨h.pre.append m, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [idxGetG_append m acc 31 (by omega)]; exact h.hd3
  · rw [idxGetG_append m acc 32 (by omega)]; exact h.hX3
  · rw [idxGetG_append m acc 38 (by omega)]; exact h.hX4
  · rw [idxGetG_append m acc 44 (by omega)]; exact h.hX5
  · rw [idxGetG_append m acc 70 (by omega)]; exact h.hS
  · rw [idxGetG_append m acc 71 (by omega)]; exact h.h2SqrtD

private noncomputable def lin3DCycDih (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  if 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x then
    match k with
    | 0 => dihY (x 0) (x 1) (x 2) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x)
    | 1 => dihY (x 1) (x 2) (x 0) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x) (lin3Dd3 d3_0 s3_0 s3_1 x)
    | _ => dihY (x 2) (x 0) (x 1) (lin3Dd5 d5_0 s5 x) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x)
  else Real.pi / 2

noncomputable def lin3DCycDX4 (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ) (k : Nat) (x : Fin 6 → ℝ) : ℝ :=
  let X0 := x 0 * x 0; let X1 := x 1 * x 1; let X2 := x 2 * x 2
  let X3 := lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x
  let X4 := lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x
  let X5 := lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x
  match k with
  | 0 => deltaX4 X0 X1 X2 X3 X4 X5
  | 1 => deltaX4 X1 X2 X0 X4 X5 X3
  | _ => deltaX4 X2 X0 X1 X5 X3 X4

private theorem arctan_shift_lo_56 {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have harg : (t + 1) * (1 - t)⁻¹ = (t + 1) / (1 - t * 1) := by rw [div_eq_mul_inv]; congr 1; ring
  rw [harg, ← h]; ring

private theorem tagsOkEar56_parts_56 {sig : Nat} (h : tagsOkEar56 sig = true) :
    ((sig % 4 == 0) = true ∨ (sig % 4 == 2) = true) ∧
    (((sig / 4) % 4 == 0) = true ∨ ((sig / 4) % 4 == 1) = true) ∧
    (((sig / 16) % 4 == 0) = true ∨ ((sig / 16) % 4 == 1) = true) := by
  unfold tagsOkEar56 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, ?_⟩
  · have h1 := h.1.2; simp only [beq_iff_eq]; omega
  · have h2 := h.2; simp only [beq_iff_eq]; omega

private lemma arctan_shift_lo_zero :
    Real.pi / 4 + Real.arctan (((0 : ℝ) + 1) * (1 - 0)⁻¹) = Real.pi / 2 := by
  norm_num [Real.arctan_one]; ring

private lemma arctan_shift_hi_zero :
    3 * (Real.pi / 4) + Real.arctan (((0 : ℝ) - 1) * (0 + 1)⁻¹) = Real.pi / 2 := by
  norm_num [Real.arctan_neg, Real.arctan_one]; ring

private lemma arctan_shift_hi_3mul {t : ℝ} (ht : -1 < t) :
    3 * (Real.pi / 4) + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have := arctan_shift_hi ht; linarith

private theorem fold_lin3DDihBlock_56 {root : CBox6}
    {d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 : ℝ}
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (k : Nat) (hk : k < 3) (tag : Nat)
    (hlo : (tag == 1) = true → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x →
      -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) *
        (x ⟨k, by omega⟩ * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹ < 1)
    (hhi : (tag == 0) = false → (tag == 1) = false → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x →
      -1 < -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) *
        (x ⟨k, by omega⟩ * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹)
    (acc : List ((Fin 6 → ℝ) → ℝ)) (hinv : Lin3DFullInv d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 acc) :
    ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
      FoldI evalLpFunI (lin3DDihBlock k tag acc.length) acc = some (f_dih :: more ++ acc) ∧
      (f_dih :: more).length = (lin3DDihBlock k tag acc.length).length ∧
      (∀ x, (tBox root).mem x → f_dih x = lin3DCycDih d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) := by
  set base := acc.length
  have hbase : 72 ≤ base := hinv.hlen72
  have get_old : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 72 →
      idxGetG (m ++ acc) idx = idxGetG acc idx := fun m idx hi => idxGetG_append m acc idx (by omega)
  have hd_b : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ acc) (base + q.length) = some f :=
    fun f q _ hm => get_head_lp f q acc hm
  have st_b : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ acc) (base + q.length) = some f :=
    fun f p q _ hm => get_in_m_lp p q acc f hm
  -- Unify the 3 cyclic index tuples `(yIdx, x1, x2, x3, x4, x5, x6)`
  have hslot : ∀ (yIdx x1 x2 x3 x4 x5 x6 : Nat)
      (fy fX1 fX2 fX3 fX4 fX5 fX6 : (Fin 6 → ℝ) → ℝ),
      yIdx < 72 → x1 < 72 → x2 < 72 → x3 < 72 → x4 < 72 → x5 < 72 → x6 < 72 →
      idxGetG acc yIdx = some fy → idxGetG acc x1 = some fX1 → idxGetG acc x2 = some fX2 →
      idxGetG acc x3 = some fX3 → idxGetG acc x4 = some fX4 → idxGetG acc x5 = some fX5 →
      idxGetG acc x6 = some fX6 →
      (∀ x, fy x = x ⟨k, by omega⟩) →
      (∀ x, (fX5 x - fX3 x) * (fX2 x - fX6 x) +
        fX1 x * (lin3DSumX d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x - fX1 x * 2 - fX4 x * 3) =
        lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) →
      (∀ x, (tBox root).mem x → 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x →
        Real.pi / 2 + Real.arctan (-(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) *
          (fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹) =
        lin3DCycDih d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) →
      ∃ (f_dih : (Fin 6 → ℝ) → ℝ) (more : List ((Fin 6 → ℝ) → ℝ)),
        FoldI evalLpFunI
          ([mk2 3 x5 x3, mk2 3 x2 x6, mk2 4 base (base+1), mk2 4 x1 14, mk2 3 70 (base+3),
            mk2 4 x4 15, mk2 3 (base+4) (base+5), mk2 4 x1 (base+6), mk2 2 (base+2) (base+7),
            mk2 3 12 (base+8), mk2 4 yIdx 71, mk2 5 (base+10) 0, mk2 4 (base+9) (base+11)] ++
           if tag == 0 then [mk2 11 (base+12) 0, mk2 2 17 (base+13)]
           else if tag == 1 then [mk2 2 (base+12) 13, mk2 3 13 (base+12), mk2 5 (base+14) 0,
             mk2 4 (base+13) (base+15), mk2 11 (base+16) 0, mk2 2 18 (base+17)]
           else [mk2 3 (base+12) 13, mk2 2 (base+12) 13, mk2 5 (base+14) 0,
             mk2 4 (base+13) (base+15), mk2 11 (base+16) 0, mk2 4 15 18, mk2 2 (base+18) (base+17)]) acc =
          some (f_dih :: more ++ acc) ∧
        (f_dih :: more).length =
          ([mk2 3 x5 x3, mk2 3 x2 x6, mk2 4 base (base+1), mk2 4 x1 14, mk2 3 70 (base+3),
            mk2 4 x4 15, mk2 3 (base+4) (base+5), mk2 4 x1 (base+6), mk2 2 (base+2) (base+7),
            mk2 3 12 (base+8), mk2 4 yIdx 71, mk2 5 (base+10) 0, mk2 4 (base+9) (base+11)] ++
           if tag == 0 then [mk2 11 (base+12) 0, mk2 2 17 (base+13)]
           else if tag == 1 then [mk2 2 (base+12) 13, mk2 3 13 (base+12), mk2 5 (base+14) 0,
             mk2 4 (base+13) (base+15), mk2 11 (base+16) 0, mk2 2 18 (base+17)]
           else [mk2 3 (base+12) 13, mk2 2 (base+12) 13, mk2 5 (base+14) 0,
             mk2 4 (base+13) (base+15), mk2 11 (base+16) 0, mk2 4 15 18, mk2 2 (base+18) (base+17)]).length ∧
        (∀ x, (tBox root).mem x → f_dih x = lin3DCycDih d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) := by
    intro yIdx x1 x2 x3 x4 x5 x6 fy fX1 fX2 fX3 fX4 fX5 fX6
      hly hl1 hl2 hl3 hl4 hl5 hl6 hgy hg1 hg2 hg3 hg4 hg5 hg6 hfy_eq hdx4_eq hplain_pos
    set n0 : (Fin 6 → ℝ) → ℝ := fun x => fX5 x - fX3 x
    set n1 : (Fin 6 → ℝ) → ℝ := fun x => fX2 x - fX6 x
    set n2 : (Fin 6 → ℝ) → ℝ := fun x => n0 x * n1 x
    set n3 : (Fin 6 → ℝ) → ℝ := fun x => fX1 x * 2
    set n4 : (Fin 6 → ℝ) → ℝ := fun x => lin3DSumX d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x - n3 x
    set n5 : (Fin 6 → ℝ) → ℝ := fun x => fX4 x * 3
    set n6 : (Fin 6 → ℝ) → ℝ := fun x => n4 x - n5 x
    set n7 : (Fin 6 → ℝ) → ℝ := fun x => fX1 x * n6 x
    set n8 : (Fin 6 → ℝ) → ℝ := fun x => n2 x + n7 x
    set n9 : (Fin 6 → ℝ) → ℝ := fun x => 0 - n8 x
    set n10 : (Fin 6 → ℝ) → ℝ := fun x => fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2)
    set n11 : (Fin 6 → ℝ) → ℝ := fun x => (n10 x)⁻¹
    set n12 : (Fin 6 → ℝ) → ℝ := fun x => n9 x * n11 x
    set coreOut : List ((Fin 6 → ℝ) → ℝ) := [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0]
    have hcore : FoldI evalLpFunI
        [mk2 3 x5 x3, mk2 3 x2 x6, mk2 4 base (base+1), mk2 4 x1 14, mk2 3 70 (base+3),
         mk2 4 x4 15, mk2 3 (base+4) (base+5), mk2 4 x1 (base+6), mk2 2 (base+2) (base+7),
         mk2 3 12 (base+8), mk2 4 yIdx 71, mk2 5 (base+10) 0, mk2 4 (base+9) (base+11)] acc =
        some (coreOut ++ acc) := by
      have s0 : evalLpFunI acc (mk2 3 x5 x3) = some n0 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hg5, hg3]
      have s1 : evalLpFunI ([n0] ++ acc) (mk2 3 x2 x6) = some n1 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ x2 hl2, hg2, get_old _ x6 hl6, hg6]
      have s2 : evalLpFunI ([n1, n0] ++ acc) (mk2 4 base (base+1)) = some n2 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+1=base+[n0].length from rfl, hd_b n1 _, show base=base+[].length from rfl, st_b n0 [n1] _]
      have s3 : evalLpFunI ([n2, n1, n0] ++ acc) (mk2 4 x1 14) = some n3 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ x1 hl1, hg1, get_old _ 14 (by omega), hinv.pre.hc2]
      have s4 : evalLpFunI ([n3, n2, n1, n0] ++ acc) (mk2 3 70 (base+3)) = some n4 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ 70 (by omega), hinv.hS, show base+3=base+[n2,n1,n0].length from rfl, hd_b n3 _]
      have s5 : evalLpFunI ([n4, n3, n2, n1, n0] ++ acc) (mk2 4 x4 15) = some n5 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ x4 hl4, hg4, get_old _ 15 (by omega), hinv.pre.hc3]
      have s6 : evalLpFunI ([n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 (base+4) (base+5)) = some n6 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+4=base+[n3,n2,n1,n0].length from rfl, st_b n4 [n5] _, show base+5=base+[n4,n3,n2,n1,n0].length from rfl, hd_b n5 _]
      have s7 : evalLpFunI ([n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 x1 (base+6)) = some n7 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ x1 hl1, hg1, show base+6=base+[n5,n4,n3,n2,n1,n0].length from rfl, hd_b n6 _]
      have s8 : evalLpFunI ([n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 2 (base+2) (base+7)) = some n8 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+2=base+[n1,n0].length from rfl, st_b n2 [n7,n6,n5,n4,n3] _, show base+7=base+[n6,n5,n4,n3,n2,n1,n0].length from rfl, hd_b n7 _]
      have s9 : evalLpFunI ([n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 3 12 (base+8)) = some n9 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ 12 (by omega), hinv.pre.hc0, show base+8=base+[n7,n6,n5,n4,n3,n2,n1,n0].length from rfl, hd_b n8 _]
      have s10 : evalLpFunI ([n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 yIdx 71) = some n10 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ yIdx hly, hgy, get_old _ 71 (by omega), hinv.h2SqrtD]
      have s11 : evalLpFunI ([n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 5 (base+10) 0) = some n11 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+10=base+[n9,n8,n7,n6,n5,n4,n3,n2,n1,n0].length from rfl, hd_b n10 _]
      have s12 : evalLpFunI ([n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0] ++ acc) (mk2 4 (base+9) (base+11)) = some n12 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+9=base+[n8,n7,n6,n5,n4,n3,n2,n1,n0].length from rfl, st_b n9 [n11,n10] _, show base+11=base+[n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,n0].length from rfl, hd_b n11 _]
      exact fold_cons_eq s0 (fold_cons_eq s1 (fold_cons_eq s2 (fold_cons_eq s3 (fold_cons_eq s4
        (fold_cons_eq s5 (fold_cons_eq s6 (fold_cons_eq s7 (fold_cons_eq s8 (fold_cons_eq s9
        (fold_cons_eq s10 (fold_cons_eq s11 (fold_cons_eq s12 rfl))))))))))))
    have hn12_eq : ∀ x, n12 x = -(lin3DCycDX4 d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 k x) *
        (fy x * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2))⁻¹ := fun x => by
      simp only [n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0, zero_sub, hdx4_eq x]
    have hn12_zero : ∀ x, ¬(0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) → n12 x = 0 := fun x hle => by
      rw [hn12_eq x, Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle)]; simp
    have get_n12 : idxGetG (coreOut ++ acc) (base + 12) = some n12 := by
      rw [show base+12 = base+[n11,n10,n9,n8,n7,n6,n5,n4,n3,n2,n1,n0].length from rfl]; exact hd_b n12 _
    by_cases ht0 : (tag == 0) = true
    · simp only [ht0, ↓reduceIte, fold_append, hcore, Option.bind_some]
      set n13 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n12 x)
      set n14 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 2 + n13 x
      have s13 : evalLpFunI (coreOut ++ acc) (mk2 11 (base+12) 0) = some n13 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12]
      have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 17 (base+13)) = some n14 := by
        simp only [evalLpFunI, evalLpFun, tNNode, mk2]
        rw [get_old _ 17 (by omega), hinv.pre.hPi2, show base+13 = base+coreOut.length from by simp [coreOut], hd_b n13 coreOut]
      refine ⟨n14, n13 :: coreOut, fold_cons_eq s13 (fold_cons_eq s14 rfl), rfl, fun x hx => ?_⟩
      by_cases hD : 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
      · simp only [n14, n13, hn12_eq x]; exact hplain_pos x hx hD
      · simp only [n14, n13, hn12_zero x hD, Real.arctan_zero, add_zero, lin3DCycDih, if_neg hD]
    · have ht0f : (tag == 0) = false := Bool.eq_false_iff.mpr ht0
      simp only [ht0f, Bool.false_eq_true, ↓reduceIte]
      by_cases ht1 : (tag == 1) = true
      · simp only [ht1, ↓reduceIte, fold_append, hcore, Option.bind_some]
        set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
        set n14 : (Fin 6 → ℝ) → ℝ := fun x => 1 - n12 x
        set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
        set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
        set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
        set n18 : (Fin 6 → ℝ) → ℝ := fun x => Real.pi / 4 + n17 x
        have s13 : evalLpFunI (coreOut ++ acc) (mk2 2 (base+12) 13) = some n13 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.pre.hc1]
        have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 3 13 (base+12)) = some n14 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ 13 (by omega), hinv.pre.hc1, List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12]
        have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base+14) 0) = some n15 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+14 = base+(n13::coreOut).length from by simp [coreOut], hd_b n14 (n13::coreOut)]
        have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base+13) (base+15)) = some n16 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+13 = base+coreOut.length from by simp [coreOut], st_b n13 [n15,n14] coreOut, show base+15 = base+([n14,n13]++coreOut).length from by simp [coreOut], hd_b n15 ([n14,n13]++coreOut)]
        have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base+16) 0) = some n17 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+16 = base+([n15,n14,n13]++coreOut).length from by simp [coreOut], hd_b n16 ([n15,n14,n13]++coreOut)]
        have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 18 (base+17)) = some n18 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ 18 (by omega), hinv.pre.hPi4, show base+17 = base+([n16,n15,n14,n13]++coreOut).length from by simp [coreOut], hd_b n17 ([n16,n15,n14,n13]++coreOut)]
        refine ⟨n18, [n17, n16, n15, n14, n13] ++ coreOut,
          fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 rfl))))),
          rfl, fun x hx => ?_⟩
        by_cases hD : 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
        · have htlt : n12 x < 1 := by rw [hn12_eq x, hfy_eq x]; exact hlo ht1 x hx hD
          simp only [n18, n17, n16, n15, n14, n13]
          rw [arctan_shift_lo_56 htlt, hn12_eq x]; exact hplain_pos x hx hD
        · simp only [n18, n17, n16, n15, n14, n13, hn12_zero x hD, lin3DCycDih, if_neg hD]
          exact arctan_shift_lo_zero
      · have ht1f : (tag == 1) = false := Bool.eq_false_iff.mpr ht1
        simp only [ht1f, Bool.false_eq_true, ↓reduceIte, fold_append, hcore, Option.bind_some]
        set n13 : (Fin 6 → ℝ) → ℝ := fun x => n12 x - 1
        set n14 : (Fin 6 → ℝ) → ℝ := fun x => n12 x + 1
        set n15 : (Fin 6 → ℝ) → ℝ := fun x => (n14 x)⁻¹
        set n16 : (Fin 6 → ℝ) → ℝ := fun x => n13 x * n15 x
        set n17 : (Fin 6 → ℝ) → ℝ := fun x => Real.arctan (n16 x)
        set n18 : (Fin 6 → ℝ) → ℝ := fun _ => 3 * (Real.pi / 4)
        set n19 : (Fin 6 → ℝ) → ℝ := fun x => n18 x + n17 x
        have s13 : evalLpFunI (coreOut ++ acc) (mk2 3 (base+12) 13) = some n13 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_n12, get_old _ 13 (by omega), hinv.pre.hc1]
        have s14 : evalLpFunI ((n13 :: coreOut) ++ acc) (mk2 2 (base+12) 13) = some n14 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [List.cons_append, idxGetG_cons_old _ _ _ (by simp [coreOut, base]), get_n12, ← List.cons_append, get_old _ 13 (by omega), hinv.pre.hc1]
        have s15 : evalLpFunI (([n14, n13] ++ coreOut) ++ acc) (mk2 5 (base+14) 0) = some n15 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+14 = base+(n13::coreOut).length from by simp [coreOut], hd_b n14 (n13::coreOut)]
        have s16 : evalLpFunI (([n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 (base+13) (base+15)) = some n16 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+13 = base+coreOut.length from by simp [coreOut], st_b n13 [n15,n14] coreOut, show base+15 = base+([n14,n13]++coreOut).length from by simp [coreOut], hd_b n15 ([n14,n13]++coreOut)]
        have s17 : evalLpFunI (([n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 11 (base+16) 0) = some n17 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+16 = base+([n15,n14,n13]++coreOut).length from by simp [coreOut], hd_b n16 ([n15,n14,n13]++coreOut)]
        have s18 : evalLpFunI (([n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 4 15 18) = some n18 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [get_old _ 15 (by omega), hinv.pre.hc3, get_old _ 18 (by omega), hinv.pre.hPi4]
        have s19 : evalLpFunI (([n18, n17, n16, n15, n14, n13] ++ coreOut) ++ acc) (mk2 2 (base+18) (base+17)) = some n19 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show base+18 = base+([n17,n16,n15,n14,n13]++coreOut).length from by simp [coreOut], hd_b n18 ([n17,n16,n15,n14,n13]++coreOut), show base+17 = base+([n16,n15,n14,n13]++coreOut).length from by simp [coreOut], st_b n17 [n18] ([n16,n15,n14,n13]++coreOut)]
        refine ⟨n19, [n18, n17, n16, n15, n14, n13] ++ coreOut,
          fold_cons_eq s13 (fold_cons_eq s14 (fold_cons_eq s15 (fold_cons_eq s16 (fold_cons_eq s17 (fold_cons_eq s18 (fold_cons_eq s19 rfl)))))),
          rfl, fun x hx => ?_⟩
        by_cases hD : 0 < lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x
        · have htgt : -1 < n12 x := by rw [hn12_eq x, hfy_eq x]; exact hhi ht0f ht1f x hx hD
          simp only [n19, n18, n17, n16, n15, n14, n13]
          rw [arctan_shift_hi_3mul htgt, hn12_eq x]; exact hplain_pos x hx hD
        · simp only [n19, n18, n17, n16, n15, n14, n13, hn12_zero x hD, lin3DCycDih, if_neg hD]
          exact arctan_shift_hi_zero
  -- Instantiate for k = 0, 1, 2
  rcases k with _ | _ | _ | k
  · unfold lin3DDihBlock
    exact hslot 0 6 7 8 32 38 44 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hinv.pre.hy 0) (hinv.pre.hx 0) (hinv.pre.hx 1) (hinv.pre.hx 2) hinv.hX3 hinv.hX4 hinv.hX5
      (fun _ => rfl)
      (fun x => by simp only [lin3DCycDX4, lin3DSumX, deltaX4]; ring)
      (fun x hx hD => by
        simp only [lin3DCycDih, if_pos hD, lin3DCycDX4]
        have hy0 : 0 < x 0 := hpos x hx 0
        rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy0 hD]
        have hsq : x 0 * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2) =
            Real.sqrt (4 * (x 0 * x 0) * lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) := by
          rw [sqrt_4_mul_sq_mul_5 hy0]; ring
        rw [hsq]; rfl)
  · unfold lin3DDihBlock
    exact hslot 1 7 8 6 38 44 32 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hinv.pre.hy 1) (hinv.pre.hx 1) (hinv.pre.hx 2) (hinv.pre.hx 0) hinv.hX4 hinv.hX5 hinv.hX3
      (fun _ => rfl)
      (fun x => by simp only [lin3DCycDX4, lin3DSumX, deltaX4]; ring)
      (fun x hx hD => by
        simp only [lin3DCycDih, if_pos hD, lin3DCycDX4]
        have hy1 : 0 < x 1 := hpos x hx 1
        have hDrot : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0)
            (lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x)
            (lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x) =
            lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x := by unfold lin3DDeltaVal deltaY deltaX; ring
        have hD1 : 0 < deltaY (x 1) (x 2) (x 0) (lin3Dd4 d4_0 s4 x) (lin3Dd5 d5_0 s5 x) (lin3Dd3 d3_0 s3_0 s3_1 x) := by
          unfold deltaY; rw [hDrot]; exact hD
        rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy1 hD1, hDrot]
        have hsq : x 1 * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2) =
            Real.sqrt (4 * (x 1 * x 1) * lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) := by
          rw [sqrt_4_mul_sq_mul_5 hy1]; ring
        rw [hsq])
  · unfold lin3DDihBlock
    exact hslot 2 8 6 7 44 32 38 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hinv.pre.hy 2) (hinv.pre.hx 2) (hinv.pre.hx 0) (hinv.pre.hx 1) hinv.hX5 hinv.hX3 hinv.hX4
      (fun _ => rfl)
      (fun x => by simp only [lin3DCycDX4, lin3DSumX, deltaX4]; ring)
      (fun x hx hD => by
        simp only [lin3DCycDih, if_pos hD, lin3DCycDX4]
        have hy2 : 0 < x 2 := hpos x hx 2
        have hDrot : deltaX (x 2 * x 2) (x 0 * x 0) (x 1 * x 1)
            (lin3Dd5 d5_0 s5 x * lin3Dd5 d5_0 s5 x) (lin3Dd3 d3_0 s3_0 s3_1 x * lin3Dd3 d3_0 s3_0 s3_1 x)
            (lin3Dd4 d4_0 s4 x * lin3Dd4 d4_0 s4 x) =
            lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x := by unfold lin3DDeltaVal deltaY deltaX; ring
        have hD2 : 0 < deltaY (x 2) (x 0) (x 1) (lin3Dd5 d5_0 s5 x) (lin3Dd3 d3_0 s3_0 s3_1 x) (lin3Dd4 d4_0 s4 x) := by
          unfold deltaY; rw [hDrot]; exact hD
        rw [Kepler.Text.OxAtanBridge.dihY_eq_atn hy2 hD2, hDrot]
        have hsq : x 2 * (Real.sqrt (lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) * 2) =
            Real.sqrt (4 * (x 2 * x 2) * lin3DDeltaVal d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 x) := by
          rw [sqrt_4_mul_sq_mul_5 hy2]; ring
        rw [hsq])
  · omega

private theorem vocab_lin3DDih (k tag base : Nat) :
    ∀ nd ∈ lin3DDihBlock k tag base, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h
  unfold lin3DDihBlock at h; dsimp only at h
  rcases List.mem_append.mp h with h | h
  · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · split_ifs at h
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · simp only [mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem vocab_mkLin3DDirectTaum
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (sig : Nat) (s0 s1 s2 s3 : OxI.QR) :
    ∀ nd ∈ mkLin3DDirectTaumNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 sig s0 s1 s2 s3,
      nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h
  unfold mkLin3DDirectTaumNodes at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · rcases List.mem_append.mp h with h | h
              · rcases List.mem_append.mp h with h | h
                · exact vocab_lin3DDeltaPrefix _ _ _ _ _ _ _ nd h
                · simp only [mks, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
                  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
              · exact vocab_lin3DDih _ _ _ nd h
            · exact vocab_lin3DDih _ _ _ nd h
          · exact vocab_lin3DDih _ _ _ nd h
        · exact vocab_rho _ _ nd h
      · exact vocab_rho _ _ nd h
    · exact vocab_rho _ _ nd h
  · simp only [mkc, mk2, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

private theorem fold_mkLin3DDirectTaumNodes_core {root : CBox6}
    (d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (sig : Nat) (s0 s1 s2 s3 : OxI.QR)
    (ht0_lo : (sig % 4 == 1) = true → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 0 x) *
        (x 0 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x) * 2))⁻¹ < 1)
    (ht0_hi : (sig % 4 == 0) = false → (sig % 4 == 1) = false → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x →
      -1 < -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 0 x) *
        (x 0 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x) * 2))⁻¹)
    (ht1_lo : ((sig / 4) % 4 == 1) = true → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 1 x) *
        (x 1 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x) * 2))⁻¹ < 1)
    (ht1_hi : ((sig / 4) % 4 == 0) = false → ((sig / 4) % 4 == 1) = false → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x →
      -1 < -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 1 x) *
        (x 1 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x) * 2))⁻¹)
    (ht2_lo : ((sig / 16) % 4 == 1) = true → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 2 x) *
        (x 2 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x) * 2))⁻¹ < 1)
    (ht2_hi : ((sig / 16) % 4 == 0) = false → ((sig / 16) % 4 == 1) = false → ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x →
      -1 < -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) 2 x) *
        (x 2 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x) * 2))⁻¹) :
    ∃ ff fs, FoldI evalLpFunI
        (mkLin3DDirectTaumNodes d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5 c0 cy0 cy1 cy2 c3 sig s0 s1 s2 s3) [] =
        some (ff :: fs) ∧
      (∀ x, (tBox root).mem x → ff x =
        lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ)
          (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ)
          (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ) x) := by
  obtain ⟨accP, hfP, hlP, hinvP⟩ := fold_lin3DDeltaPrefix d3_0 s3_0 s3_1 d4_0 s4 d5_0 s5
  have goP : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < 66 →
      idxGetG (m ++ accP) idx = idxGetG accP idx := fun m idx hi => idxGetG_append m accP idx (by rw [hlP]; exact hi)
  have hdP : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ accP) (66 + q.length) = some f :=
    fun f q _ hm => by rw [← hlP]; exact get_head_lp f q accP hm
  have stP : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ accP) (66 + q.length) = some f :=
    fun f p q _ hm => by rw [← hlP]; exact get_in_m_lp p q accP f hm
  -- bS: nodes 66..71
  set f66 : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x)
  set f67 : (Fin 6 → ℝ) → ℝ := fun x => (x 1 * x 1 + x 2 * x 2) + x 0 * x 0
  set f68 : (Fin 6 → ℝ) → ℝ := fun x =>
    lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x * lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x +
    lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x * lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x
  set f69 : (Fin 6 → ℝ) → ℝ := fun x => f68 x +
    lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x * lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x
  set f70 : (Fin 6 → ℝ) → ℝ := fun x => f67 x + f69 x
  set f71 : (Fin 6 → ℝ) → ℝ := fun x => f66 x * 2
  have hxP0 : idxGetG accP 6 = some (fun x => x 0 * x 0) := hinvP.pre.hx 0
  have e66 : evalLpFunI accP (mks 65 s0 s1 s2 s3) = some f66 := by simp only [evalLpFunI, evalLpFun, tNNode, mks]; rw [hinvP.hD]
  have e67 : evalLpFunI ([f66] ++ accP) (mk2 2 45 6) = some f67 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goP _ 45 (by omega), hinvP.hsum12, goP _ 6 (by omega), hxP0]
  have e68 : evalLpFunI ([f67, f66] ++ accP) (mk2 2 32 38) = some f68 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goP _ 32 (by omega), hinvP.hX3, goP _ 38 (by omega), hinvP.hX4]
  have e69 : evalLpFunI ([f68, f67, f66] ++ accP) (mk2 2 68 44) = some f69 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (68:Nat)=66+[f67,f66].length from rfl, hdP f68 _, goP _ 44 (by omega), hinvP.hX5]
  have e70 : evalLpFunI ([f69, f68, f67, f66] ++ accP) (mk2 2 67 69) = some f70 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (67:Nat)=66+[f66].length from rfl, stP f67 [f69,f68] _, show (69:Nat)=66+[f68,f67,f66].length from rfl, hdP f69 _]
  have e71 : evalLpFunI ([f70, f69, f68, f67, f66] ++ accP) (mk2 4 66 14) = some f71 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show (66:Nat)=66+[].length from rfl, stP f66 [f70,f69,f68,f67] _, goP _ 14 (by omega), hinvP.pre.hc2]
  set mS : List ((Fin 6 → ℝ) → ℝ) := [f71, f70, f69, f68, f67, f66]
  set accS := mS ++ accP
  have hlS : accS.length = 72 := by simp [accS, mS, hlP]
  have hfS : FoldI evalLpFunI [mks 65 s0 s1 s2 s3, mk2 2 45 6, mk2 2 32 38, mk2 2 68 44, mk2 2 67 69, mk2 4 66 14] accP = some accS :=
    fold_cons_eq e66 (fold_cons_eq e67 (fold_cons_eq e68 (fold_cons_eq e69 (fold_cons_eq e70 (fold_cons_eq e71 rfl)))))
  have hf70_eq : f70 = lin3DSumX (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) :=
    funext fun x => by simp only [f70, f69, f68, f67, lin3DSumX]; ring
  have hinvS : Lin3DFullInv (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) accS := by
    refine ⟨hinvP.pre.append mS, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [goP mS 31 (by omega)]; exact hinvP.hd3
    · rw [goP mS 32 (by omega)]; exact hinvP.hX3
    · rw [goP mS 38 (by omega)]; exact hinvP.hX4
    · rw [goP mS 44 (by omega)]; exact hinvP.hX5
    · rw [show (70:Nat)=66+[f69,f68,f67,f66].length from rfl, stP f70 [f71] _, hf70_eq]
    · rw [show (71:Nat)=66+[f70,f69,f68,f67,f66].length from rfl, hdP f71 _]
  -- 3 dihedral blocks
  set t0 := sig % 4; set t1 := (sig / 4) % 4; set t2 := (sig / 16) % 4
  set b0 := 72
  set b1 := b0 + (lin3DDihBlock 0 t0 b0).length
  set b2 := b1 + (lin3DDihBlock 1 t1 b1).length
  set br := b2 + (lin3DDihBlock 2 t2 b2).length
  obtain ⟨fd0, md0, hfd0, hld0, hfd0_eq⟩ := fold_lin3DDihBlock_56 hpos 0 (by omega) t0 ht0_lo ht0_hi accS hinvS
  rw [hlS] at hfd0 hld0
  set accD0 := (fd0 :: md0) ++ accS
  have hinvD0 := hinvS.append (fd0 :: md0)
  have hlD0 : accD0.length = b1 := by simp only [accD0, List.length_append, hld0, hlS, b1, b0]; omega
  obtain ⟨fd1, md1, hfd1, hld1, hfd1_eq⟩ := fold_lin3DDihBlock_56 hpos 1 (by omega) t1 ht1_lo ht1_hi accD0 hinvD0
  rw [hlD0] at hfd1 hld1
  set accD1 := (fd1 :: md1) ++ accD0
  have hinvD1 := hinvD0.append (fd1 :: md1)
  have hlD1 : accD1.length = b2 := by simp only [accD1, List.length_append, hld1, hlD0, b2]; omega
  obtain ⟨fd2, md2, hfd2, hld2, hfd2_eq⟩ := fold_lin3DDihBlock_56 hpos 2 (by omega) t2 ht2_lo ht2_hi accD1 hinvD1
  rw [hlD1] at hfd2 hld2
  set accD2 := (fd2 :: md2) ++ accD1
  have hinvD2 := hinvD1.append (fd2 :: md2)
  have hlD2 : accD2.length = br := by simp only [accD2, List.length_append, hld2, hlD1, br]; omega
  -- 3 rho blocks
  obtain ⟨mr0, hfr0, hlr0⟩ := fold_rhoBlock_pre 0 accD2 hinvD2.pre
  rw [hlD2] at hfr0
  set fr0 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 0)
  set accR0 := (fr0 :: mr0) ++ accD2
  have hinvR0 := hinvD2.append (fr0 :: mr0)
  have hlR0 : accR0.length = br + 3 := by simp [accR0, hlr0, hlD2]; omega
  obtain ⟨mr1, hfr1, hlr1⟩ := fold_rhoBlock_pre 1 accR0 hinvR0.pre
  rw [hlR0] at hfr1
  set fr1 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 1)
  set accR1 := (fr1 :: mr1) ++ accR0
  have hinvR1 := hinvR0.append (fr1 :: mr1)
  have hlR1 : accR1.length = br + 6 := by simp [accR1, hlr1, hlR0]; omega
  obtain ⟨mr2, hfr2, hlr2⟩ := fold_rhoBlock_pre 2 accR1 hinvR1.pre
  rw [hlR1] at hfr2
  set fr2 : (Fin 6 → ℝ) → ℝ := fun x => rho (x 2)
  set accR2 := (fr2 :: mr2) ++ accR1
  have hinvR2 := hinvR1.append (fr2 :: mr2)
  set bt := br + 9
  have hlR2 : accR2.length = bt := by simp only [accR2, List.length_append, List.length_cons, hlr2, hlR1, bt]; omega
  -- Lookups in accR2
  have hget_d0 : idxGetG accR2 (b0 + (lin3DDihBlock 0 t0 b0).length - 1) = some fd0 := by
    have hm : accR2 = ((fr2 :: mr2) ++ (fr1 :: mr1) ++ (fr0 :: mr0) ++ (fd2 :: md2) ++ (fd1 :: md1)) ++ accD0 := by
      simp [accR2, accR1, accR0, accD2, accD1, List.append_assoc]
    rw [hm, idxGetG_append _ accD0 _ (by rw [hlD0]; simp only [List.length_cons] at hld0; omega)]
    rw [show b0 + (lin3DDihBlock 0 t0 b0).length - 1 = accS.length + md0.length by rw [hlS]; simp only [List.length_cons] at hld0; omega]
    exact get_head_lp fd0 md0 accS
  have hget_d1 : idxGetG accR2 (b1 + (lin3DDihBlock 1 t1 b1).length - 1) = some fd1 := by
    have hm : accR2 = ((fr2 :: mr2) ++ (fr1 :: mr1) ++ (fr0 :: mr0) ++ (fd2 :: md2)) ++ accD1 := by
      simp [accR2, accR1, accR0, accD2, List.append_assoc]
    rw [hm, idxGetG_append _ accD1 _ (by rw [hlD1]; simp only [List.length_cons] at hld1; omega)]
    rw [show b1 + (lin3DDihBlock 1 t1 b1).length - 1 = accD0.length + md1.length by rw [hlD0]; simp only [List.length_cons] at hld1; omega]
    exact get_head_lp fd1 md1 accD0
  have hget_d2 : idxGetG accR2 (b2 + (lin3DDihBlock 2 t2 b2).length - 1) = some fd2 := by
    have hm : accR2 = ((fr2 :: mr2) ++ (fr1 :: mr1) ++ (fr0 :: mr0)) ++ accD2 := by
      simp [accR2, accR1, accR0, List.append_assoc]
    rw [hm, idxGetG_append _ accD2 _ (by rw [hlD2]; simp only [List.length_cons] at hld2; omega)]
    rw [show b2 + (lin3DDihBlock 2 t2 b2).length - 1 = accD1.length + md2.length by rw [hlD1]; simp only [List.length_cons] at hld2; omega]
    exact get_head_lp fd2 md2 accD1
  have hget_r0 : idxGetG accR2 (br + 2) = some fr0 := by
    have hm : accR2 = ((fr2 :: mr2) ++ (fr1 :: mr1)) ++ accR0 := by simp [accR2, accR1, List.append_assoc]
    rw [hm, idxGetG_append _ accR0 _ (by rw [hlR0]; omega), show br + 2 = accD2.length + mr0.length by rw [hlD2, hlr0]]
    exact get_head_lp fr0 mr0 accD2
  have hget_r1 : idxGetG accR2 (br + 5) = some fr1 := by
    rw [show accR2 = (fr2 :: mr2) ++ accR1 from rfl, idxGetG_append _ accR1 _ (by rw [hlR1]; omega),
        show br + 5 = accR0.length + mr1.length by rw [hlR0, hlr1]]
    exact get_head_lp fr1 mr1 accR0
  have hget_r2 : idxGetG accR2 (br + 8) = some fr2 := by
    rw [show br + 8 = accR1.length + mr2.length by rw [hlR1, hlr2]]
    exact get_head_lp fr2 mr2 accR1
  -- bTail: 21 nodes (bt..bt+20)
  have goR : ∀ (m : List ((Fin 6 → ℝ) → ℝ)) (idx : Nat), idx < bt →
      idxGetG (m ++ accR2) idx = idxGetG accR2 idx := fun m idx hi => idxGetG_append m accR2 idx (by rw [hlR2]; exact hi)
  have hdR : ∀ (f : (Fin 6 → ℝ) → ℝ) (q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = f :: q := by rfl) → idxGetG (m ++ accR2) (bt + q.length) = some f :=
    fun f q _ hm => by rw [← hlR2]; exact get_head_lp f q accR2 hm
  have stR : ∀ (f : (Fin 6 → ℝ) → ℝ) (p q : List ((Fin 6 → ℝ) → ℝ)) {m : List ((Fin 6 → ℝ) → ℝ)},
      (hm : m = p ++ f :: q := by rfl) → idxGetG (m ++ accR2) (bt + q.length) = some f :=
    fun f p q _ hm => by rw [← hlR2]; exact get_in_m_lp p q accR2 f hm
  have h72bt : 72 ≤ bt := by simp [bt, br, b2, b1, b0]; omega
  have hd0_lt : b0 + (lin3DDihBlock 0 t0 b0).length - 1 < bt := by simp only [List.length_cons] at hld0; simp [bt, br, b2, b1, b0]; omega
  have hd1_lt : b1 + (lin3DDihBlock 1 t1 b1).length - 1 < bt := by simp only [List.length_cons] at hld1; simp [bt, br, b2, b1, b0]; omega
  have hd2_lt : b2 + (lin3DDihBlock 2 t2 b2).length - 1 < bt := by simp only [List.length_cons] at hld2; simp [bt, br]; omega
  have hyR0 : idxGetG accR2 0 = some (fun x => x 0) := hinvR2.pre.hy 0
  have hyR1 : idxGetG accR2 1 = some (fun x => x 1) := hinvR2.pre.hy 1
  have hyR2 : idxGetG accR2 2 = some (fun x => x 2) := hinvR2.pre.hy 2
  obtain ⟨u0, hu0⟩ := opaque_fn (fun x => fr0 x * fd0 x)
  obtain ⟨u1, hu1⟩ := opaque_fn (fun x => fr1 x * fd1 x)
  obtain ⟨u2, hu2⟩ := opaque_fn (fun x => fr2 x * fd2 x)
  obtain ⟨u3, hu3⟩ := opaque_fn (fun x => u0 x + u1 x)
  obtain ⟨u4, hu4⟩ := opaque_fn (fun x => u3 x + u2 x)
  obtain ⟨u5, hu5⟩ := opaque_fn (fun _ : Fin 6 → ℝ => Real.pi + sol0)
  obtain ⟨u6, hu6⟩ := opaque_fn (fun x => u4 x - u5 x)
  obtain ⟨u7, hu7⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c0 : ℝ))
  obtain ⟨u8, hu8⟩ := opaque_fn (fun x => u6 x + u7 x)
  obtain ⟨u9, hu9⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cy0 : ℝ))
  obtain ⟨u10, hu10⟩ := opaque_fn (fun x => u9 x * x 0)
  obtain ⟨u11, hu11⟩ := opaque_fn (fun x => u8 x + u10 x)
  obtain ⟨u12, hu12⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cy1 : ℝ))
  obtain ⟨u13, hu13⟩ := opaque_fn (fun x => u12 x * x 1)
  obtain ⟨u14, hu14⟩ := opaque_fn (fun x => u11 x + u13 x)
  obtain ⟨u15, hu15⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ cy2 : ℝ))
  obtain ⟨u16, hu16⟩ := opaque_fn (fun x => u15 x * x 2)
  obtain ⟨u17, hu17⟩ := opaque_fn (fun x => u14 x + u16 x)
  obtain ⟨u18, hu18⟩ := opaque_fn (fun _ : Fin 6 → ℝ => (qrToQ c3 : ℝ))
  obtain ⟨u19, hu19⟩ := opaque_fn (fun x => u18 x * lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x)
  obtain ⟨u20, hu20⟩ := opaque_fn (fun x => u17 x + u19 x)
  have r0 : evalLpFunI accR2 (mk2 4 (br+2) (b0 + (lin3DDihBlock 0 t0 b0).length - 1)) = some u0 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [hget_r0, hget_d0, hu0]
  have r1 : evalLpFunI ([u0] ++ accR2) (mk2 4 (br+5) (b1 + (lin3DDihBlock 1 t1 b1).length - 1)) = some u1 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goR _ (br+5) (by omega), hget_r1, goR _ _ hd1_lt, hget_d1, hu1]
  have r2 : evalLpFunI ([u1, u0] ++ accR2) (mk2 4 (br+8) (b2 + (lin3DDihBlock 2 t2 b2).length - 1)) = some u2 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goR _ (br+8) (by omega), hget_r2, goR _ _ hd2_lt, hget_d2, hu2]
  have r3 : evalLpFunI ([u2, u1, u0] ++ accR2) (mk2 2 bt (bt+1)) = some u3 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+1=bt+[u0].length from rfl, stR u1 [u2] _, show bt=bt+[].length from rfl, stR u0 [u2,u1] _, hu3]
  have r4 : evalLpFunI ([u3, u2, u1, u0] ++ accR2) (mk2 2 (bt+3) (bt+2)) = some u4 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+3=bt+[u2,u1,u0].length from rfl, hdR u3 _, show bt+2=bt+[u1,u0].length from rfl, stR u2 [u3] _, hu4]
  have r5 : evalLpFunI ([u4, u3, u2, u1, u0] ++ accR2) (mk2 2 19 20) = some u5 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [goR _ 19 (by omega), hinvR2.pre.hPi, goR _ 20 (by omega), hinvR2.pre.hSol0, hu5]
  have r6 : evalLpFunI ([u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 3 (bt+4) (bt+5)) = some u6 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+4=bt+[u3,u2,u1,u0].length from rfl, stR u4 [u5] _, show bt+5=bt+[u4,u3,u2,u1,u0].length from rfl, hdR u5 _, hu6]
  have r7 : evalLpFunI ([u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mkc c0) = some u7 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu7]
  have r8 : evalLpFunI ([u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 2 (bt+6) (bt+7)) = some u8 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+6=bt+[u5,u4,u3,u2,u1,u0].length from rfl, stR u6 [u7] _, show bt+7=bt+[u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u7 _, hu8]
  have r9 : evalLpFunI ([u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mkc cy0) = some u9 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu9]
  have r10 : evalLpFunI ([u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 4 (bt+9) 0) = some u10 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+9=bt+[u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u9 _, goR _ 0 (by omega), hyR0, hu10]
  have r11 : evalLpFunI ([u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 2 (bt+8) (bt+10)) = some u11 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+8=bt+[u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, stR u8 [u10,u9] _, show bt+10=bt+[u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u10 _, hu11]
  have r12 : evalLpFunI ([u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mkc cy1) = some u12 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu12]
  have r13 : evalLpFunI ([u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 4 (bt+12) 1) = some u13 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+12=bt+[u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u12 _, goR _ 1 (by omega), hyR1, hu13]
  have r14 : evalLpFunI ([u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 2 (bt+11) (bt+13)) = some u14 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+11=bt+[u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, stR u11 [u13,u12] _, show bt+13=bt+[u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u13 _, hu14]
  have r15 : evalLpFunI ([u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mkc cy2) = some u15 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu15]
  have r16 : evalLpFunI ([u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 4 (bt+15) 2) = some u16 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+15=bt+[u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u15 _, goR _ 2 (by omega), hyR2, hu16]
  have r17 : evalLpFunI ([u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 2 (bt+14) (bt+16)) = some u17 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+14=bt+[u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, stR u14 [u16,u15] _, show bt+16=bt+[u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u16 _, hu17]
  have r18 : evalLpFunI ([u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mkc c3) = some u18 := by simp only [evalLpFunI, evalLpFun, tNNode, mkc]; rw [hu18]
  have r19 : evalLpFunI ([u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 4 (bt+18) 31) = some u19 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+18=bt+[u17,u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u18 _, goR _ 31 (by omega), hinvR2.hd3, hu19]
  have r20 : evalLpFunI ([u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) (mk2 2 (bt+17) (bt+19)) = some u20 := by simp only [evalLpFunI, evalLpFun, tNNode, mk2]; rw [show bt+17=bt+[u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, stR u17 [u19,u18] _, show bt+19=bt+[u18,u17,u16,u15,u14,u13,u12,u11,u10,u9,u8,u7,u6,u5,u4,u3,u2,u1,u0].length from rfl, hdR u19 _, hu20]
  have hfTail : FoldI evalLpFunI
      [mk2 4 (br+2) (b0 + (lin3DDihBlock 0 t0 b0).length - 1),
       mk2 4 (br+5) (b1 + (lin3DDihBlock 1 t1 b1).length - 1),
       mk2 4 (br+8) (b2 + (lin3DDihBlock 2 t2 b2).length - 1),
       mk2 2 bt (bt+1), mk2 2 (bt+3) (bt+2), mk2 2 19 20, mk2 3 (bt+4) (bt+5),
       mkc c0, mk2 2 (bt+6) (bt+7),
       mkc cy0, mk2 4 (bt+9) 0, mk2 2 (bt+8) (bt+10),
       mkc cy1, mk2 4 (bt+12) 1, mk2 2 (bt+11) (bt+13),
       mkc cy2, mk2 4 (bt+15) 2, mk2 2 (bt+14) (bt+16),
       mkc c3, mk2 4 (bt+18) 31, mk2 2 (bt+17) (bt+19)] accR2 =
      some (u20 :: [u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2) :=
    fold_cons_eq r0 (fold_cons_eq r1 (fold_cons_eq r2 (fold_cons_eq r3 (fold_cons_eq r4
      (fold_cons_eq r5 (fold_cons_eq r6 (fold_cons_eq r7 (fold_cons_eq r8 (fold_cons_eq r9
      (fold_cons_eq r10 (fold_cons_eq r11 (fold_cons_eq r12 (fold_cons_eq r13 (fold_cons_eq r14
      (fold_cons_eq r15 (fold_cons_eq r16 (fold_cons_eq r17 (fold_cons_eq r18 (fold_cons_eq r19
      (fold_cons_eq r20 rfl))))))))))))))))))))
  refine ⟨u20, [u19, u18, u17, u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0] ++ accR2, ?_, fun x hx => ?_⟩
  · have hall := fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain
      (fold_append_chain (fold_append_chain (fold_append_chain (fold_append_chain hfP hfS)
        hfd0) hfd1) hfd2) hfr0) hfr1) hfr2) hfTail
    unfold mkLin3DDirectTaumNodes; dsimp only
    simp only [List.append_assoc] at hall ⊢; exact hall
  · simp only [hu20, hu19, hu18, hu17, hu16, hu15, hu14, hu13, hu12, hu11, hu10, hu9, hu8, hu7,
      hu6, hu5, hu4, hu3, hu2, hu1, hu0, fr0, fr1, fr2, hfd0_eq x hx, hfd1_eq x hx, hfd2_eq x hx,
      lin3DDirectTaumTarget, lin3DCycDih, lin3DDeltaVal]
    by_cases hD : 0 < deltaY (x 0) (x 1) (x 2) (lin3Dd3 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) x)
        (lin3Dd4 (qrToQ d4_0 : ℝ) (qrToQ s4 : ℝ) x) (lin3Dd5 (qrToQ d5_0 : ℝ) (qrToQ s5 : ℝ) x)
    · simp only [if_pos hD, taum_eq_rho_dihY]
    · simp only [if_neg hD]; ring

/-- `Flat56DagSpec` for `mkPhEarLin3Taum` (`tagsOkEar56`): requires ONLY ear-sign shift inequalities
on `0 < deltaY` (which hold AUTOMATICALLY whenever `y0, y1, y2 ∈ [2, 2.52]` and `d3 ≥ 3.01`!). -/
theorem earLin3Taum_spec_56 (root : CBox6)
    (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hsh0 : ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -1 < -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 0 x) *
        (x 0 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹)
    (hsh1 : ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 1 x) *
        (x 1 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1)
    (hsh2 : ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 2 x) *
        (x 2 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1) :
    Flat56DagSpec root (mkPhEarLin3Taum d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3)
      (lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0
        (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ)) := by
  have hq2 : (qrToQ (mkQ 2 1) : ℝ) = 2 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  have hq0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  refine ⟨fun tags sqrts nd h => ?_, fun tags sqrts hne => ?_⟩
  · unfold mkPhEarLin3Taum at h
    split_ifs at h with htag
    · match sqrts with
      | [s0, s1, s2, s3] => exact vocab_mkLin3DDirectTaum _ _ _ _ _ _ _ _ _ _ _ _ tags s0 s1 s2 s3 nd h
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
    · simp at h
  · unfold mkPhEarLin3Taum at hne ⊢
    split_ifs at hne ⊢ with htag
    · match sqrts with
      | [s0, s1, s2, s3] =>
        obtain ⟨ht0_ok, ht1_ok, ht2_ok⟩ := tagsOkEar56_parts_56 htag
        have hcore := fold_mkLin3DDirectTaumNodes_core d3_0 s3_0 s3_1 (mkQ 2 1) (mkQ 0 1) (mkQ 2 1) (mkQ 0 1)
          c0 cy0 cy1 cy2 c3 hpos tags s0 s1 s2 s3
          (fun h1 => by exfalso; rcases ht0_ok with h | h <;> (simp only [beq_iff_eq] at h h1; omega))
          (fun _ _ x hx hD => by rw [hq2, hq0] at hD ⊢; exact hsh0 x hx hD)
          (fun _ x hx hD => by rw [hq2, hq0] at hD ⊢; exact hsh1 x hx hD)
          (fun h0 h1 => by exfalso; rcases ht1_ok with ha | hb <;> simp_all)
          (fun _ x hx hD => by rw [hq2, hq0] at hD ⊢; exact hsh2 x hx hD)
          (fun h0 h1 => by exfalso; rcases ht2_ok with ha | hb <;> simp_all)
        obtain ⟨ff, fs, hf, heq⟩ := hcore
        exact ⟨ff, fs, hf, fun y hy => by rw [heq y hy, hq2, hq0]⟩
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
    · simp at hne

/-- `Flat56DagSpec` for `mkPh6T1Mid` (`tagsOkZero`: ZERO shift preconditions!). -/
theorem mid6T1_pos_flat56_56 (b0 b1 b2 : Nat) (cGoal : OxI.QR)
    (root : CBox6) (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hchk : checkLpTreeFlat56 [mkPh6T1Mid b0 b1 b2 cGoal] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDirectTaumTarget
        (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ)
        (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
        (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ)
        (qrToQ cGoal : ℝ) 0 0 0 0 x := by
  have hq0 : (qrToQ (mkQ 0 1) : ℝ) = 0 := by norm_num [mkQ, qrToQ, Kepler.Text.TaylorSecond.Wt0Jet.QR.toQ]
  intro x hx hsym
  refine checkLpTreeFlat56_single_sound (mkPh6T1Mid b0 b1 b2 cGoal)
    (lin3DDirectTaumTarget
      (qrToQ (bk6Spec b0).2.1 : ℝ) 0 (qrToQ (bk6Spec b0).2.2 : ℝ)
      (qrToQ (bk6Spec b1).2.1 : ℝ) (qrToQ (bk6Spec b1).2.2 : ℝ)
      (qrToQ (bk6Spec b2).2.1 : ℝ) (qrToQ (bk6Spec b2).2.2 : ℝ)
      (qrToQ cGoal : ℝ) 0 0 0 0) none root
    (fun tags sqrts nd h => by
      unfold mkPh6T1Mid at h
      split_ifs at h with htag
      · match sqrts with
        | [s0, s1, s2, s3] => exact vocab_mkLin3DDirectTaum _ _ _ _ _ _ _ _ _ _ _ _ 0 s0 s1 s2 s3 nd h
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h
      · simp at h)
    (fun tags sqrts hne => by
      unfold mkPh6T1Mid at hne ⊢
      split_ifs at hne ⊢ with htag
      · match sqrts with
        | [s0, s1, s2, s3] =>
          have hcore := fold_mkLin3DDirectTaumNodes_core
            (bk6Spec b0).2.1 (mkQ 0 1) (bk6Spec b0).2.2
            (bk6Spec b1).2.1 (bk6Spec b1).2.2
            (bk6Spec b2).2.1 (bk6Spec b2).2.2
            cGoal (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) (mkQ 0 1) hpos 0 s0 s1 s2 s3
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
            (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          obtain ⟨ff, fs, hf, heq⟩ := hcore
          exact ⟨ff, fs, hf, fun y hy => by rw [heq y hy, hq0]⟩
        | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hne
      · simp at hne)
    symPairs tree hchk x hx hsym trivial

/-- Single-DAG convenience wrapper for `mkPhEarLin3Taum`. -/
theorem earLin3Taum_pos_flat56_56 (root : CBox6)
    (d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 : OxI.QR)
    (hpos : ∀ x, (tBox root).mem x → ∀ i : Fin 3, 0 < x ⟨i.val, by omega⟩)
    (hsh0 : ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -1 < -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 0 x) *
        (x 0 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹)
    (hsh1 : ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 1 x) *
        (x 1 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1)
    (hsh2 : ∀ x, (tBox root).mem x →
      0 < lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x →
      -(lin3DCycDX4 (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 2 x) *
        (x 2 * (Real.sqrt (lin3DDeltaVal (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0 x) * 2))⁻¹ < 1)
    (symPairs : List (Fin 6 × Fin 6)) (tree : LpTreeL2Plus)
    (hchk : checkLpTreeFlat56 [mkPhEarLin3Taum d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3] none symPairs root tree = true) :
    ∀ x, (tBox root).mem x → (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < lin3DDirectTaumTarget (qrToQ d3_0 : ℝ) (qrToQ s3_0 : ℝ) (qrToQ s3_1 : ℝ) 2 0 2 0
        (qrToQ c0 : ℝ) (qrToQ cy0 : ℝ) (qrToQ cy1 : ℝ) (qrToQ cy2 : ℝ) (qrToQ c3 : ℝ) x := by
  intro x hx hsym
  have hsp := earLin3Taum_spec_56 root d3_0 s3_0 s3_1 c0 cy0 cy1 cy2 c3 hpos hsh0 hsh1 hsh2
  exact checkLpTreeFlat56_single_sound _ _ none root hsp.1 hsp.2 symPairs tree hchk x hx hsym trivial

end Kepler.Text.Local.PentHexDirect
