/-
Kepler.Nli.Tier1Diet.W64b5b.W5bClose — Wave W5b Drop-In Replacements (279 MiB / 65k LOC / 264 files → ~29.6 MiB!).

Exports exact-type drop-in replacements (True Standard Three, zero `sorryAx`, zero `native_decide`)
matching `Kepler.Assembly.lpIneqProp "<id>"` (defeq to `CertifiedIneqHolds "<id>"`):
1. `nliLp_8293089898` (`lpIneqStatement_099`)
2. `nliLp_2513405547` (`lpIneqStatement_100`)
3. `nliLp_6404645741` (`lpIneqStatement_101`)
4. `nliLp_1968758929` (`lpIneqStatement_102`)
5. `nliLp_6723997360` (`lpIneqStatement_103`)
6. `nliLp_2608321088x` (`lpIneqStatement_108`)
7. `nliLp_3508342905` (`lpIneqStatement_111`)

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/
module

public import Kepler.Nli.Certs.Tier1Diet.W64b5b.LpExtSound
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Lp829Spherical
public import Kepler.Nli.Engines.FlatJet56.Sound
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_SharedD4
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_8293089898
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_2513405547
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_6404645741
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_1968758929
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_6723997360
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_2608321088x
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Shards.W5b_3508342905
public import Kepler.LP.StaticBridge.LpIneqProps
public import Kepler.Nli.Certs.Slim.DeltaXCorners
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.Lp232Concave
public import Kepler.Nli.Certs.Tier1Diet.W64b5b.W5b2608Mono

@[expose] public section

namespace Kepler.Nli.Tier1Diet.W64b5b

open Kepler.Text
open Kepler.Nli.Kc
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrToQ_def vec6 FoldI deltaXY boxValidB)
open Kepler.Assembly (x1DeltaY delta4SquaredY)
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.FlatJet56
open Kepler.Nli.Slim.DeltaXCorners (deltaX_pos_of_allCornersDeltaXZ)

set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 8000000

private theorem checkSimTreeFlat56_sound_v
    (mkDags : List (Nat → List OxI.QR → List (OxI.NNode 6)))
    (Fs : List ((Fin 6 → ℝ) → ℝ))
    (tagOk : Nat → Nat → Bool)
    (guard : Option LpGuard)
    (root : CBox6)
    (hlen : mkDags.length = Fs.length)
    (hspec : ∀ (idx : Nat) (mk : Nat → List OxI.QR → List (OxI.NNode 6)) (F : (Fin 6 → ℝ) → ℝ),
      mkDags[idx]? = some mk → Fs[idx]? = some F →
      (∀ tags sqrts nd, nd ∈ mk tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
      (∀ (b : CBox6) (hv : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : FlatJet6),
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

/-! ## 1. Shared Adapter Vocabulary Lemmas -/

private theorem vocab_mkCleanDerivAdapter (slot : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (tags : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkCleanDerivAdapter slot negate aDih tags sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold mkCleanDerivAdapter mkCleanDerivNodes at h
  repeat' (first | rcases List.mem_append.mp h with h | h)
  · exact vocab_lpPrelude nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_xrr _ _ _ _ nd h
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · exact vocab_rho _ _ nd h
  · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp
  · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · cases negate
    · simp at h
    · simp only [↓reduceIte, Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons,
        List.not_mem_nil, or_false] at h
      subst h; simp

private theorem vocab_mkDirtyDerivAdapter (kDirty : Fin 3) (negate : Bool) (aDih : OxI.QR)
    (tag : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkDirtyDerivAdapter kDirty negate aDih tag sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold mkDirtyDerivAdapter at h
  match sqrts with
  | [s0, s1, s2, s3] =>
    unfold mkDirtyDerivNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
    · exact vocab_lpDih _ _ _ nd h
    · simp only [Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h; simp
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
    · simp only [Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (rcases h with rfl | h; simp)
    · cases negate
      · simp at h
      · simp only [↓reduceIte, Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons,
          List.not_mem_nil, or_false] at h
        subst h; simp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h

private theorem vocab_mkEulerTaumAdapter (aDih c0 : OxI.QR) (cy : Fin 6 → OxI.QR)
    (sig : Nat) (sqrts : List OxI.QR) :
    ∀ nd ∈ mkEulerTaumAdapter aDih c0 cy sig sqrts, nd.op ≤ 7 ∨ nd.op = 11 := by
  intro nd h; unfold mkEulerTaumAdapter at h
  match sqrts with
  | [s0, s1, s2, s3] =>
    unfold mkEulerTaumNodes at h
    repeat' (first | rcases List.mem_append.mp h with h | h)
    · exact vocab_lpPrelude nd h
    · exact vocab_lpDelta s0 s1 s2 s3 24 nd h
    · simp only [Kepler.Nli.Engines.OxCompact.mk2, List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (rcases h with rfl | h; simp)
    · exact vocab_lpDih _ _ _ nd h
    · exact vocab_lpDih _ _ _ nd h
    · exact vocab_lpDih _ _ _ nd h
    · simp only [Kepler.Nli.Engines.OxCompact.mkc, Kepler.Nli.Engines.OxCompact.mk2,
        List.mem_cons, List.not_mem_nil, or_false] at h
      repeat' (rcases h with rfl | h; simp)
    · exact vocab_appendAffine cy 6 0 _ _ rfl nd h
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at h

/-! ## 2. Analytic Box Helpers (`upsX`, `deltaX4`, `scoutTaum` Collapse) -/

private theorem upsX_heron (a b c : ℝ) :
    upsX (a * a) (b * b) (c * c) = (a + b + c) * (a + b - c) * (a - b + c) * (-a + b + c) := by
  unfold upsX; ring

private theorem upsX_pos_tri {a b c : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (hc : 71 / 50 ≤ c ∧ c ≤ 39 / 10) :
    0 < upsX (a * a) (b * b) (c * c) := by
  rw [upsX_heron]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < a + b - c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < -a + b + c := by linarith
  positivity

private theorem sq_mem_252 {z : ℝ} (h : 2 ≤ z ∧ z ≤ 63 / 25) :
    4 ≤ z * z ∧ z * z ≤ 3969 / 625 :=
  ⟨by nlinarith, by nlinarith⟩

private theorem sq_mem_39 {z : ℝ} (h : 301 / 100 ≤ z ∧ z ≤ 39 / 10) :
    90601 / 10000 ≤ z * z ∧ z * z ≤ 1521 / 100 :=
  ⟨by nlinarith, by nlinarith⟩

private theorem deltaX4_pos_829 {x1 x2 x3 t x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625) (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625) (ht : 2 ≤ t ∧ t ≤ 3969 / 625)
    (h5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 1521 / 100) (h6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    0 < deltaX4 x1 x2 x3 t x5 x6 := by
  have hdecomp : deltaX4 x1 x2 x3 t x5 x6 =
      deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6
      + (x1 + x5 - x3) * (x2 - 4)
      + (x1 + x6 - 4) * (x3 - 4)
      + (x1 + 4 - x6) * (x5 - 90601 / 10000)
      + 2 * x1 * (3969 / 625 - t) := by
    unfold deltaX4; ring
  have hbase : 0 < deltaX4 x1 4 4 (3969 / 625) (90601 / 10000) x6 := by
    unfold deltaX4
    nlinarith only [h1.1, h1.2, h6.1, h6.2,
      mul_nonneg (by linarith only [h1.1] : (0 : ℝ) ≤ x1 - 4) (by linarith only [h1.2] : (0 : ℝ) ≤ 3969 / 625 - x1),
      mul_nonneg (by linarith only [h6.1] : (0 : ℝ) ≤ x6 - 4) (by linarith only [h1.1] : (0 : ℝ) ≤ x1 - 4),
      mul_nonneg (by linarith only [h6.2] : (0 : ℝ) ≤ 3969 / 625 - x6) (by linarith only [h1.2] : (0 : ℝ) ≤ 3969 / 625 - x1),
      mul_nonneg (by linarith only [h6.1] : (0 : ℝ) ≤ x6 - 4) (by linarith only [h1.2] : (0 : ℝ) ≤ 3969 / 625 - x1),
      mul_nonneg (by linarith only [h6.2] : (0 : ℝ) ≤ 3969 / 625 - x6) (by linarith only [h1.1] : (0 : ℝ) ≤ x1 - 4)]
  have ht1 : 0 ≤ (x1 + x5 - x3) * (x2 - 4) := mul_nonneg (by linarith) (by linarith)
  have ht2 : 0 ≤ (x1 + x6 - 4) * (x3 - 4) := mul_nonneg (by linarith) (by linarith)
  have ht3 : 0 ≤ (x1 + 4 - x6) * (x5 - 90601 / 10000) := mul_nonneg (by linarith) (by linarith)
  have ht4 : 0 ≤ 2 * x1 * (3969 / 625 - t) := mul_nonneg (by linarith) (by linarith)
  linarith

private theorem deltaX4_2_pos_829_y42 {x1 x2 x3 x5 x6 : ℝ}
    (h1 : 4 ≤ x1 ∧ x1 ≤ 3969 / 625) (h2 : 4 ≤ x2 ∧ x2 ≤ 3969 / 625)
    (h3 : 4 ≤ x3 ∧ x3 ≤ 3969 / 625) (h5 : 90601 / 10000 ≤ x5 ∧ x5 ≤ 1521 / 100)
    (h6 : 4 ≤ x6 ∧ x6 ≤ 3969 / 625) :
    0 < deltaX4 x3 x1 x2 x6 4 x5 := by
  have heq : deltaX4 x3 x1 x2 x6 4 x5 =
      x3 * (x1 + x2 + 4 + x5 - 2 * x6 - x3) + (x5 - x1) * (x2 - 4) := by
    unfold deltaX4; ring
  have h1' : 0 < x1 + x2 + 4 + x5 - 2 * x6 - x3 := by linarith
  have h2' : 0 ≤ (x5 - x1) * (x2 - 4) := mul_nonneg (by linarith) (by linarith)
  rw [heq]; nlinarith only [h3.1, h1', h2']

private theorem deltaX_concave_seg {x1 x2 x3 a b t x5 x6 : ℝ}
    (hx1 : 0 < x1) (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 < deltaX x1 x2 x3 a x5 x6) (hb : 0 < deltaX x1 x2 x3 b x5 x6) :
    0 < deltaX x1 x2 x3 t x5 x6 := by
  rcases eq_or_lt_of_le (le_trans hat htb) with rfl | hab
  · have : t = a := le_antisymm htb hat; rwa [this]
  · have hid : (b - a) * deltaX x1 x2 x3 t x5 x6 =
        (b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6
        + (b - a) * x1 * (t - a) * (b - t) := by
      unfold deltaX; ring
    have h1 : 0 ≤ (b - a) * x1 * (t - a) * (b - t) := by
      have hba : 0 ≤ (b - a) * x1 := mul_nonneg (by linarith only [hab]) (le_of_lt hx1)
      have htb' : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith only [hat]) (by linarith only [htb])
      nlinarith only [hba, htb']
    have h2 : 0 < (b - t) * deltaX x1 x2 x3 a x5 x6 + (t - a) * deltaX x1 x2 x3 b x5 x6 := by
      rcases eq_or_lt_of_le hat with rfl | hgt
      · nlinarith only [hab, ha]
      · have h2a : 0 ≤ (b - t) * deltaX x1 x2 x3 a x5 x6 := mul_nonneg (by linarith only [htb]) (le_of_lt ha)
        nlinarith only [h2a, hgt, hb]
    nlinarith only [hid, h1, h2, hab]

/-- Global `hr2` and `hr3` conditions for `fold_mkScoutTaumNodes` on `b829_5d` for any `cTan ≥ 833/1000`. -/
private theorem scout_hr2_hr3 {cTan : ℝ} (hc : 833 / 1000 ≤ cTan)
    {x : Fin 6 → ℝ}
    (h1 : 2 ≤ x 0 ∧ x 0 ≤ 63 / 25) (h2 : 2 ≤ x 1 ∧ x 1 ≤ 63 / 25)
    (h3 : 2 ≤ x 2 ∧ x 2 ≤ 63 / 25) (h5 : 301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10)
    (h6 : 2 ≤ x 5 ∧ x 5 ≤ 63 / 25) :
    let x1 := x 0 * x 0; let x2 := x 1 * x 1; let x3 := x 2 * x 2
    let x5 := x 4 * x 4; let x6 := x 5 * x 5
    let p135 := x1 + x3 - x5; let p126 := x1 + x2 - x6
    let s126 := Real.sqrt (4 * x1 * x2 - p126 * p126)
    let s135 := Real.sqrt (4 * x1 * x3 - p135 * p135)
    (0 < 2 * Real.sqrt cTan * (x 0 * x 1) * s135) ∧
    (0 < 2 * Real.sqrt cTan * (x 0 * x 2) * s126) ∧
    (Real.sqrt (1 + cTan) * (p135 * s126) - p126 * s135 < 2 * Real.sqrt cTan * (x 0 * x 1) * s135) ∧
    (0 < (Real.sqrt (1 + cTan) * (p126 * s135) - p135 * s126) + 2 * Real.sqrt cTan * (x 0 * x 2) * s126) := by
  intro x1 x2 x3 x5 x6 p135 p126 s126 s135
  have hx1 := sq_mem_252 h1; have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hx5 := sq_mem_39 h5; have hx6 := sq_mem_252 h6
  have hx0p : 0 < x 0 := by linarith [h1.1]
  have hx1p : 0 < x 1 := by linarith [h2.1]
  have hx2p : 0 < x 2 := by linarith [h3.1]
  have hu126 : 0 < 4 * x1 * x2 - p126 * p126 := by
    have := upsX_pos_tri h1 h2 (c := x 5) ⟨by linarith [h6.1], by linarith [h6.2]⟩
    have heq : 4 * x1 * x2 - p126 * p126 = upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) := by
      simp only [x1, x2, x6, p126, upsX]; ring
    linarith
  have hu135 : 0 < 4 * x1 * x3 - p135 * p135 := by
    have := upsX_pos_tri h1 h3 (c := x 4) ⟨by linarith [h5.1], h5.2⟩
    have heq : 4 * x1 * x3 - p135 * p135 = upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by
      simp only [x1, x3, x5, p135, upsX]; ring
    linarith
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hsc : 0 < Real.sqrt cTan := Real.sqrt_pos.mpr (by linarith)
  have hscp1 : 0 < Real.sqrt (1 + cTan) := Real.sqrt_pos.mpr (by linarith)
  have hp126 : 0 < p126 := by simp only [p126]; linarith
  have hp135_hi : p135 ≤ 365 / 100 := by simp only [p135]; linarith
  have hsc_lo : (9 / 10 : ℝ) < Real.sqrt cTan := by
    have hsq : (9 / 10 : ℝ) ^ 2 < cTan := by norm_num; linarith
    have h1' := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (9 / 10) ^ 2) hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 10)] at h1'
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · -- hr2: scp1 * p135 * s126 < (p126 + 2 * sc * y1 * y2) * s135
    by_cases hp : p135 ≤ 0
    · have hL : Real.sqrt (1 + cTan) * (p135 * s126) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hscp1) (mul_nonpos_of_nonpos_of_nonneg hp (le_of_lt hs126))
      have hR : 0 < p126 * s135 + 2 * Real.sqrt cTan * (x 0 * x 1) * s135 := by positivity
      linarith
    · push_neg at hp
      have hu135_big : (49 : ℝ) < 4 * x1 * x3 - p135 * p135 := by nlinarith only [hx1.1, hx3.1, hp, hp135_hi]
      have hs135_gt7 : (7 : ℝ) < s135 := by
        have h1' := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 7 ^ 2) (by linarith only [hu135_big] : (7 : ℝ) ^ 2 < 4 * x1 * x3 - p135 * p135)
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)] at h1'
      have hs126_le : s126 ≤ 2 * (x 0 * x 1) := by
        have hsq : 4 * x1 * x2 - p126 * p126 ≤ (2 * (x 0 * x 1)) ^ 2 := by
          simp only [x1, x2]; nlinarith only [sq_nonneg p126]
        have h1' := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by nlinarith only [h1.1, h2.1])] at h1'
      have hratio : (365 / 100 : ℝ) * Real.sqrt (1 + cTan) < 7 * Real.sqrt cTan := by
        have hsq : ((365 / 100 : ℝ) * Real.sqrt (1 + cTan)) ^ 2 < (7 * Real.sqrt cTan) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hc]), Real.sq_sqrt (by linarith only [hc])]
          nlinarith only [hc]
        nlinarith only [hsq, hscp1, hsc]
      have h12 : Real.sqrt (1 + cTan) * (p135 * s126) ≤
          ((365 / 100 : ℝ) * Real.sqrt (1 + cTan)) * (2 * (x 0 * x 1)) := by
        have hp' : p135 * s126 ≤ (365 / 100 : ℝ) * (2 * (x 0 * x 1)) :=
          mul_le_mul hp135_hi hs126_le (le_of_lt hs126) (by norm_num)
        nlinarith only [hp', hscp1]
      have h23 : ((365 / 100 : ℝ) * Real.sqrt (1 + cTan)) * (2 * (x 0 * x 1)) <
          (7 * Real.sqrt cTan) * (2 * (x 0 * x 1)) :=
        mul_lt_mul_of_pos_right hratio (by nlinarith only [h1.1, h2.1])
      have h34 : (7 * Real.sqrt cTan) * (2 * (x 0 * x 1)) <
          2 * Real.sqrt cTan * (x 0 * x 1) * s135 := by
        have hpos_t : 0 < 2 * Real.sqrt cTan * (x 0 * x 1) := by positivity
        nlinarith only [hpos_t, hs135_gt7]
      have h45 : 0 < p126 * s135 := by positivity
      linarith only [h12, h23, h34, h45]
  · -- hr3: 0 < scp1 * p126 * s135 + (2 * sc * y1 * y3 - p135) * s126
    have hpos1 : 0 < Real.sqrt (1 + cTan) * (p126 * s135) := by positivity
    have hx02 : (4 : ℝ) ≤ x 0 * x 2 := by nlinarith only [h1.1, h3.1]
    have hpos2 : 0 < 2 * Real.sqrt cTan * (x 0 * x 2) - p135 := by nlinarith only [hsc_lo, hp135_hi, hx02]
    have hpos3 : 0 < (2 * Real.sqrt cTan * (x 0 * x 2) - p135) * s126 := mul_pos hpos2 hs126
    linarith only [hpos1, hpos3]

private theorem scout_id2 (x1 x2 x3 x5 x6 : ℝ) :
    2 * x1 * deltaX4 x2 x3 x1 x5 x6 0 + (x1 + x2 - x6) * deltaX4 x1 x2 x3 0 x5 x6 =
      upsX x1 x2 x6 * (x1 + x3 - x5) := by
  unfold deltaX4 upsX; ring

private theorem scout_id3 (x1 x2 x3 x5 x6 : ℝ) :
    2 * x1 * deltaX4 x3 x1 x2 x6 0 x5 + (x1 + x3 - x5) * deltaX4 x1 x2 x3 0 x5 x6 =
      upsX x1 x3 x5 * (x1 + x2 - x6) := by
  unfold deltaX4 upsX; ring

/-- Exact 5D hypersurface collapse: at `y4s = √x4s`, `taum y1 y2 y3 y4s y5 y6 - cTau = scoutTaumVal cTan cTau`. -/
private theorem taum_at_x4s_eq_scout {cTan cTau y1 y2 y3 y4s y5 y6 : ℝ}
    (hc : 0 < cTan)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4s : 0 < y4s)
    (hu126 : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6))
    (hu135 : 0 < upsX (y1 * y1) (y3 * y3) (y5 * y5))
    (hx4s_eq : y4s * y4s =
      (deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) 0 (y5 * y5) (y6 * y6) -
        Real.sqrt (upsX (y1 * y1) (y2 * y2) (y6 * y6) * upsX (y1 * y1) (y3 * y3) (y5 * y5) / (cTan + 1))) /
      (2 * (y1 * y1))) :
    taum y1 y2 y3 y4s y5 y6 - cTau = scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6) := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4s := y4s * y4s; set x5 := y5 * y5; set x6 := y6 * y6
  set u126 := upsX x1 x2 x6; set u135 := upsX x1 x3 x5
  set s126 := Real.sqrt u126; set s135 := Real.sqrt u135
  set sc := Real.sqrt cTan; set scp1 := Real.sqrt (1 + cTan)
  set d4s := Real.sqrt (u126 * u135 / (cTan + 1))
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hs126 : 0 < s126 := Real.sqrt_pos.mpr hu126
  have hs135 : 0 < s135 := Real.sqrt_pos.mpr hu135
  have hsc : 0 < sc := Real.sqrt_pos.mpr hc
  have hscp1 : 0 < scp1 := Real.sqrt_pos.mpr (by linarith)
  have hd4s : 0 < d4s := Real.sqrt_pos.mpr (by positivity)
  have h2x1x4s : 2 * x1 * x4s = deltaX4 x1 x2 x3 0 x5 x6 - d4s := by
    rw [hx4s_eq]; field_simp [ne_of_gt hx1]
  have hd4_at : deltaX4 x1 x2 x3 x4s x5 x6 = d4s := by
    have haff : deltaX4 x1 x2 x3 x4s x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4s := by
      unfold deltaX4; ring
    linarith
  have hd4s_sq : d4s ^ 2 = u126 * u135 / (cTan + 1) := Real.sq_sqrt (by positivity)
  have hd4s_split : d4s = s126 * s135 / scp1 := by
    have h1 : u126 * u135 / (cTan + 1) = (s126 * s135 / scp1) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hu126), Real.sq_sqrt (le_of_lt hu135),
          Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + cTan)]
      ring
    show Real.sqrt (u126 * u135 / (cTan + 1)) = s126 * s135 / scp1
    rw [h1, Real.sqrt_sq (by positivity)]
  have h4x1D : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 = cTan * d4s ^ 2 := by
    have hdisc : 4 * x1 * deltaX x1 x2 x3 x4s x5 x6 + deltaX4 x1 x2 x3 x4s x5 x6 ^ 2 = u126 * u135 := by
      simp only [u126, u135, deltaX, deltaX4, upsX]; ring
    rw [hd4_at] at hdisc
    have hU : u126 * u135 = (cTan + 1) * d4s ^ 2 := by
      rw [hd4s_sq]; field_simp [ne_of_gt (show 0 < cTan + 1 by linarith)]
    linarith
  have hs4x1D : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4s x5 x6) = sc * d4s := by
    rw [h4x1D, show cTan * d4s ^ 2 = (sc * d4s) ^ 2 by rw [mul_pow, Real.sq_sqrt (le_of_lt hc)],
        Real.sqrt_sq (by positivity)]
  have hs4x2D : Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4s) = (y2 / y1) * sc * d4s := by
    have hsym : deltaX x2 x3 x1 x5 x6 x4s = deltaX x1 x2 x3 x4s x5 x6 := by unfold deltaX; ring
    rw [hsym]
    have heq : 4 * x2 * deltaX x1 x2 x3 x4s x5 x6 = ((y2 / y1) * sc * d4s) ^ 2 := by
      have hsc2 : sc ^ 2 = cTan := Real.sq_sqrt (le_of_lt hc)
      have hx1ne : x1 ≠ 0 := ne_of_gt hx1
      have hD : deltaX x1 x2 x3 x4s x5 x6 = cTan * d4s ^ 2 / (4 * x1) := by
        rw [eq_div_iff (by positivity : (4 * x1 : ℝ) ≠ 0)]; linarith
      rw [hD, show x1 = y1 * y1 from rfl, show x2 = y2 * y2 from rfl]
      field_simp [ne_of_gt hy1]; rw [← hsc2]
    rw [heq, Real.sqrt_sq (by positivity)]
  have hs4x3D : Real.sqrt (4 * x3 * deltaX x3 x1 x2 x6 x4s x5) = (y3 / y1) * sc * d4s := by
    have hsym : deltaX x3 x1 x2 x6 x4s x5 = deltaX x1 x2 x3 x4s x5 x6 := by unfold deltaX; ring
    rw [hsym]
    have heq : 4 * x3 * deltaX x1 x2 x3 x4s x5 x6 = ((y3 / y1) * sc * d4s) ^ 2 := by
      have hsc2 : sc ^ 2 = cTan := Real.sq_sqrt (le_of_lt hc)
      have hD : deltaX x1 x2 x3 x4s x5 x6 = cTan * d4s ^ 2 / (4 * x1) := by
        rw [eq_div_iff (by positivity : (4 * x1 : ℝ) ≠ 0)]; linarith
      rw [hD, show x1 = y1 * y1 from rfl, show x3 = y3 * y3 from rfl]
      field_simp [ne_of_gt hy1]; rw [← hsc2]
    rw [heq, Real.sqrt_sq (by positivity)]
  have hatn2 : ∀ a b : ℝ, 0 < a → atn2 a b = Real.arctan (b / a) := by
    intro a b ha; unfold atn2
    by_cases h1 : |b| < a
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : 0 < b
      · rw [if_pos h2, show a / b = (b / a)⁻¹ by field_simp [ne_of_gt ha, ne_of_gt h2],
            Real.arctan_inv_of_pos (div_pos h2 ha)]; ring
      · rw [if_neg h2]
        have hbne : b ≠ 0 := by intro h0; subst h0; simp at h1; linarith
        have h3 : b < 0 := lt_of_le_of_ne (not_lt.mp h2) hbne
        rw [if_pos h3]
        have hba : 0 < -(b / a) := by rw [← neg_div]; exact div_pos (neg_pos.mpr h3) ha
        have hinv : a / b = -((-(b / a))⁻¹) := by field_simp [ne_of_gt ha, hbne]
        rw [hinv, Real.arctan_neg, Real.arctan_inv_of_pos hba, Real.arctan_neg]; ring
  -- 1. dih1 = arctan(sc)
  have hdih1 : dihY y1 y2 y3 y4s y5 y6 = Real.arctan sc := by
    unfold dihY dihXf
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4s x5 x6)) (-deltaX4 x1 x2 x3 x4s x5 x6) = Real.arctan sc
    rw [hd4_at, hs4x1D, hatn2 _ _ (mul_pos hsc hd4s)]
    have harg : -d4s / (sc * d4s) = -(sc⁻¹) := by field_simp [ne_of_gt hd4s, ne_of_gt hsc]
    rw [harg, Real.arctan_neg, Real.arctan_inv_of_pos hsc]; ring
  -- 2. Factorized -2*x1*d5(x4s) and -2*x1*d6(x4s)
  set p126 := x1 + x2 - x6
  set p135 := x1 + x3 - x5
  have hd5_fac : -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) =
      (d4s / s135) * (p126 * s135 - scp1 * (p135 * s126)) := by
    have haff : deltaX4 x2 x3 x1 x5 x6 x4s = deltaX4 x2 x3 x1 x5 x6 0 + p126 * x4s := by
      unfold deltaX4; simp only [p126]; ring
    rw [haff]
    have h2 : 2 * x1 * (deltaX4 x2 x3 x1 x5 x6 0 + p126 * x4s) = u126 * p135 - p126 * d4s := by
      have hs := scout_id2 x1 x2 x3 x5 x6
      linear_combination hs + p126 * h2x1x4s
    rw [h2, hd4s_split]
    have hs126_2 : s126 * s126 = u126 := Real.mul_self_sqrt (le_of_lt hu126)
    field_simp [ne_of_gt hs135, ne_of_gt hscp1]
    rw [← hs126_2]; ring
  have hd6_fac : -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) =
      (d4s / s126) * (p135 * s126 - scp1 * (p126 * s135)) := by
    have haff : deltaX4 x3 x1 x2 x6 x4s x5 = deltaX4 x3 x1 x2 x6 0 x5 + p135 * x4s := by
      unfold deltaX4; simp only [p135]; ring
    rw [haff]
    have h2 : 2 * x1 * (deltaX4 x3 x1 x2 x6 0 x5 + p135 * x4s) = u135 * p126 - p135 * d4s := by
      have hs := scout_id3 x1 x2 x3 x5 x6
      linear_combination hs + p135 * h2x1x4s
    rw [h2, hd4s_split]
    have hs135_2 : s135 * s135 = u135 := Real.mul_self_sqrt (le_of_lt hu135)
    field_simp [ne_of_gt hs126, ne_of_gt hscp1]
    rw [← hs135_2]; ring
  have hdih2 : dihY y2 y3 y1 y5 y6 y4s =
      Real.pi / 2 - Real.arctan ((scp1 * (p135 * s126) - p126 * s135) / ((2 * sc) * (y1 * y2) * s135)) := by
    unfold dihY dihXf
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x2 * deltaX x2 x3 x1 x5 x6 x4s)) (-deltaX4 x2 x3 x1 x5 x6 x4s) = _
    rw [hs4x2D, hatn2 _ _ (by positivity)]
    have h1 : -deltaX4 x2 x3 x1 x5 x6 x4s = -(2 * x1 * deltaX4 x2 x3 x1 x5 x6 x4s) / (2 * x1) := by
      field_simp [ne_of_gt hx1]
    rw [h1, hd5_fac]
    have harg : (d4s / s135 * (p126 * s135 - scp1 * (p135 * s126)) / (2 * (y1 * y1))) / (y2 / y1 * sc * d4s) =
        -((scp1 * (p135 * s126) - p126 * s135) / (2 * sc * (y1 * y2) * s135)) := by
      field_simp [ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hsc, ne_of_gt hd4s, ne_of_gt hs135]; ring
    rw [show x1 = y1 * y1 from rfl, harg, Real.arctan_neg]; ring
  have hdih3 : dihY y3 y1 y2 y6 y4s y5 =
      Real.pi / 2 - Real.arctan ((scp1 * (p126 * s135) - p135 * s126) / ((2 * sc) * (y1 * y3) * s126)) := by
    unfold dihY dihXf
    change Real.pi / 2 + atn2 (Real.sqrt (4 * x3 * deltaX x3 x1 x2 x6 x4s x5)) (-deltaX4 x3 x1 x2 x6 x4s x5) = _
    rw [hs4x3D, hatn2 _ _ (by positivity)]
    have h1 : -deltaX4 x3 x1 x2 x6 x4s x5 = -(2 * x1 * deltaX4 x3 x1 x2 x6 x4s x5) / (2 * x1) := by
      field_simp [ne_of_gt hx1]
    rw [h1, hd6_fac]
    have harg : (d4s / s126 * (p135 * s126 - scp1 * (p126 * s135)) / (2 * (y1 * y1))) / (y3 / y1 * sc * d4s) =
        -((scp1 * (p126 * s135) - p135 * s126) / (2 * sc * (y1 * y3) * s126)) := by
      field_simp [ne_of_gt hy1, ne_of_gt hy3, ne_of_gt hsc, ne_of_gt hd4s, ne_of_gt hs126]; ring
    rw [show x1 = y1 * y1 from rfl, harg, Real.arctan_neg]; ring
  have hu126_eq : 4 * x1 * x2 - p126 * p126 = u126 := by simp only [u126, p126, upsX]; ring
  have hu135_eq : 4 * x1 * x3 - p135 * p135 = u135 := by simp only [u135, p135, upsX]; ring
  rw [taum_eq_rhoDih, hdih1, hdih2, hdih3]
  unfold scoutTaumVal
  dsimp only [vec6, sc, scp1, s126, s135, p126, p135]
  rw [← hu126_eq, ← hu135_eq]

/-! ## 3. Shared `d(taum)/dy4 > 0` on `[2, 2.52]^3 × [1.42, 2.52] × [3.01, 3.9] × [2, 2.52]` -/

private theorem shared_d4Ext_pos :
    ∀ x, (tBox Shards.box_W5b_SharedD4_d4Ext).mem x →
      0 < cleanDerivTarget 0 false 0 x := by
  have htag : simTreeTagOk (fun _ _ => true) Shards.tree_W5b_SharedD4_d4Ext = true := by
    decide +kernel
  have hsound := checkSimTreeFlat56_sound_v Shards.dags_W5b_SharedD4_d4Ext
    [cleanDerivTarget 0 false 0] (fun _ _ => true) none Shards.box_W5b_SharedD4_d4Ext
    rfl ?_ Shards.tree_W5b_SharedD4_d4Ext [] Shards.box_W5b_SharedD4_d4Ext
    (fun _ h => h) htag Shards.cert_W5b_SharedD4_d4Ext
  · intro x hx
    obtain ⟨F, hF, hpos⟩ := hsound x hx (by simp) trivial
    simp only [List.mem_singleton] at hF; subst hF; exact hpos
  · intro idx mk F hmk hF
    rcases idx with _ | idx
    · simp only [Shards.dags_W5b_SharedD4_d4Ext, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
      subst hmk; subst hF
      refine ⟨vocab_mkCleanDerivAdapter 0 false ⟨0, 0⟩, fun b _ _ _ _ hsub _ _ _ => ?_⟩
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivNodes 0 false ⟨0, 0⟩
      refine ⟨ff, fs, hf, fun x hx => ?_⟩
      have hx' := hsub x hx
      have hpos : ∀ i : Fin 6, 0 < x i := fun i => by
        have hi := (hx' i).1
        match i with
        | 0 | 1 | 2 | 3 | 4 | 5 =>
          simp only [tBox, Shards.box_W5b_SharedD4_d4Ext, vec6, qrToQ_def] at hi
          norm_num at hi; linarith
      have h0 : (qrToQ (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrToQ_def]
      rw [hff x hpos, h0]
    · simp [Shards.dags_W5b_SharedD4_d4Ext] at hmk

/-! ## 4. Shared `LP829Family` 5-Whale Closer (`8293089898`, `2513405547`, `6404645741`, `1968758929`, `6723997360`) -/

private theorem close_lp829_core
    {cTan cTau : ℝ} (hc833 : 833 / 1000 ≤ cTan)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25)
    (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hbranch : cTan * delta4SquaredY y1 y2 y3 y4 y5 y6 ≤ 4 * x1DeltaY y1 y2 y3 y4 y5 y6)
    (hx4lb : 0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 y5 y6))
    (hdisj :
      0 < x4StarGtVal (1 / (1 + cTan)) (3969 / 625) (vec6 y1 y2 y3 2 y5 y6) ∨
      (0 < deltaXY (vec6 y1 y2 y3 2 y5 y6) ∧ 0 < taum y1 y2 y3 2 y5 y6 - cTau) ∨
      0 < scoutTaumVal cTan cTau (vec6 y1 y2 y3 2 y5 y6)) :
    taum y1 y2 y3 y4 y5 y6 > cTau := by
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  have hx1b := sq_mem_252 hb1; have hx2b := sq_mem_252 hb2; have hx3b := sq_mem_252 hb3
  have hx4b := sq_mem_252 hb4; have hx5b := sq_mem_39 hb5; have hx6b := sq_mem_252 hb6
  have hy1 : 0 < y1 := by linarith [hb1.1]
  have hy2 : 0 < y2 := by linarith [hb2.1]
  have hy3 : 0 < y3 := by linarith [hb3.1]
  have hx1 : 0 < x1 := mul_pos hy1 hy1
  have hu126 : 0 < upsX x1 x2 x6 := upsX_pos_tri hb1 hb2 ⟨by linarith [hb6.1], by linarith [hb6.2]⟩
  have hu135 : 0 < upsX x1 x3 x5 := upsX_pos_tri hb1 hb3 ⟨by linarith [hb5.1], hb5.2⟩
  set U := upsX x1 x2 x6 * upsX x1 x3 x5
  set d4s := Real.sqrt (U / (cTan + 1))
  set x4s := (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1)
  have hU : 0 < U := mul_pos hu126 hu135
  have hd4s : 0 < d4s := Real.sqrt_pos.mpr (by positivity)
  have hd4s_sq : d4s ^ 2 = U / (cTan + 1) := Real.sq_sqrt (by positivity)
  have hd4_x4 : 0 < deltaX4 x1 x2 x3 x4 x5 x6 :=
    deltaX4_pos_829 hx1b hx2b hx3b ⟨by linarith [hx4b.1], hx4b.2⟩ hx5b hx6b
  have hdisc_x4 : 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 = U := by
    simp only [U, deltaX, deltaX4, upsX]; ring
  have hbranch' : cTan * deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by
    unfold x1DeltaY delta4SquaredY yOfX x1DeltaX delta4SquaredX at hbranch
    simpa only [x1, x2, x3, x4, x5, x6, pow_two, mul_assoc] using hbranch
  have hx4s_le_x4 : x4s ≤ x4 := by
    have hle_sq : deltaX4 x1 x2 x3 x4 x5 x6 ^ 2 ≤ d4s ^ 2 := by
      rw [hd4s_sq, le_div_iff₀ (by linarith : (0 : ℝ) < cTan + 1)]; linarith
    have hd4le : deltaX4 x1 x2 x3 x4 x5 x6 ≤ d4s := by nlinarith only [hle_sq, hd4_x4, hd4s]
    have haff : deltaX4 x1 x2 x3 x4 x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * x4 := by
      unfold deltaX4; ring
    rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl,
        div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x1)]
    linarith only [hd4le, haff]
  have hx4_delta_pos : 0 < deltaX x1 x2 x3 x4 x5 x6 := by
    have hpos4d : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by nlinarith only [hbranch', hc833, sq_pos_of_pos hd4_x4]
    nlinarith only [hpos4d, hx1]
  have hgt_of_x4StarGt : ∀ lb : ℝ, 0 < x4StarGtVal (1 / (1 + cTan)) lb (vec6 y1 y2 y3 2 y5 y6) →
      lb < x4s := by
    intro lb hgt
    unfold x4StarGtVal at hgt
    simp only [vec6] at hgt
    have hu126_eq : 4 * (y1 * y1) * (y2 * y2) - (y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y2 * y2 - y6 * y6) = upsX x1 x2 x6 := by
      simp only [x1, x2, x6, upsX]; ring
    have hu135_eq : 4 * (y1 * y1) * (y3 * y3) - (y1 * y1 + y3 * y3 - y5 * y5) * (y1 * y1 + y3 * y3 - y5 * y5) = upsX x1 x3 x5 := by
      simp only [x1, x3, x5, upsX]; ring
    have hlin_eq : 2 * (y1 * y1) * (y2 * y2 + y3 * y3 - lb) -
        (y1 * y1 + y2 * y2 - y6 * y6) * (y1 * y1 + y3 * y3 - y5 * y5) =
        deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * lb := by
      simp only [x1, x2, x3, x5, x6, deltaX4]; ring
    have hsqrt_eq : Real.sqrt (upsX x1 x2 x6) * Real.sqrt (upsX x1 x3 x5) * Real.sqrt (1 / (1 + cTan)) = d4s := by
      rw [← Real.sqrt_mul (le_of_lt hu126), ← Real.sqrt_mul (mul_nonneg (le_of_lt hu126) (le_of_lt hu135))]
      show Real.sqrt (U * (1 / (1 + cTan))) = Real.sqrt (U / (cTan + 1))
      congr 1; ring
    rw [hu126_eq, hu135_eq, hlin_eq, hsqrt_eq] at hgt
    rw [show x4s = (deltaX4 x1 x2 x3 0 x5 x6 - d4s) / (2 * x1) from rfl,
        lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * x1)]
    linarith
  rcases hdisj with hgtMax | ⟨hd2, htaum2⟩ | hscout
  · -- Disjunct 0: x4* > 3969/625 ≥ x4 (contradiction!)
    have hgt := hgt_of_x4StarGt (3969 / 625) hgtMax
    linarith [hx4b.2]
  · -- Disjunct 1: y4 = 2 closure (6404645741); concavity of deltaX in x4 pins y4 ↓ 2!
    have hmono := taumCombo_monoOn_y4 0 y1 y2 y3 2 y4 y5 y6 hy1 hy2 hy3 (by norm_num) hb4.1
      (fun c hc => by
        have hc2 : 2 ≤ c ∧ c ≤ 63 / 25 := ⟨hc.1, le_trans hc.2 hb4.2⟩
        have hcc : 4 ≤ c * c ∧ c * c ≤ x4 := ⟨by nlinarith only [hc.1], by nlinarith only [hc.1, hc.2, show x4 = y4 * y4 from rfl]⟩
        have hd4_2 : 0 < deltaX x1 x2 x3 4 x5 x6 := by
          unfold deltaXY at hd2; simp only [vec6] at hd2
          simpa only [x1, x2, x3, x5, x6, show (2 : ℝ) * 2 = 4 by norm_num] using hd2
        exact ⟨deltaX_concave_seg hx1 hcc.1 hcc.2 hd4_2 hx4_delta_pos,
               upsX_pos_tri hb2 hb3 ⟨by linarith [hc2.1], by linarith [hc2.2]⟩⟩)
      (fun c hc => by
        have hm : (tBox Shards.box_W5b_SharedD4_d4Ext).mem (vec6 y1 y2 y3 c y5 y6) := by
          intro i; fin_cases i <;>
            simp only [tBox, Shards.box_W5b_SharedD4_d4Ext, vec6, qrToQ_def] <;>
            norm_num <;> try (constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hc.1, hc.2, hb4.2, hb5.1, hb5.2, hb6.1, hb6.2])
        simpa [cleanDerivTarget, vec6] using shared_d4Ext_pos _ hm)
    have hle := hmono ⟨le_rfl, hb4.1⟩ ⟨hb4.1, le_rfl⟩ hb4.1
    simp only [zero_mul, add_zero] at hle
    linarith
  · -- Disjunct 2: scoutTaumVal > 0 at y4s = √x4s ∈ (71/50, y4]
    have hx4s_gt : 5041 / 2500 < x4s := hgt_of_x4StarGt (5041 / 2500) hx4lb
    set y4s := Real.sqrt x4s
    have hy4s_lo : 71 / 50 < y4s := by
      have h1' := Real.sqrt_lt_sqrt (y := x4s) (by norm_num : (0 : ℝ) ≤ (71 / 50) ^ 2) (by norm_num; exact hx4s_gt)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 71 / 50)] at h1'
    have hy4s_le : y4s ≤ y4 := by
      have h1' := Real.sqrt_le_sqrt hx4s_le_x4
      rwa [show x4 = y4 ^ 2 by simp only [x4]; ring, Real.sqrt_sq (by linarith [hb4.1])] at h1'
    have hy4s_pos : 0 < y4s := by linarith
    have hy4s_sq : y4s * y4s = x4s := Real.mul_self_sqrt (by linarith)
    have hmono := taumCombo_monoOn_y4 0 y1 y2 y3 y4s y4 y5 y6 hy1 hy2 hy3 hy4s_pos hy4s_le
      (fun c hc => by
        have hc_box : 71 / 50 ≤ c ∧ c ≤ 63 / 25 := ⟨by linarith [hc.1], by linarith [hc.2, hb4.2]⟩
        have ht_box : 2 ≤ c * c ∧ c * c ≤ 3969 / 625 := ⟨by nlinarith only [hc_box.1], by nlinarith only [hc_box.1, hc_box.2]⟩
        have hcc_ge : x4s ≤ c * c := by rw [← hy4s_sq]; nlinarith only [hc.1, hy4s_pos]
        have hd4_c_pos : 0 < deltaX4 x1 x2 x3 (c * c) x5 x6 :=
          deltaX4_pos_829 hx1b hx2b hx3b ht_box hx5b hx6b
        have hd4_c_le : deltaX4 x1 x2 x3 (c * c) x5 x6 ≤ d4s := by
          have haff : deltaX4 x1 x2 x3 (c * c) x5 x6 = deltaX4 x1 x2 x3 0 x5 x6 - 2 * x1 * (c * c) := by
            unfold deltaX4; ring
          have hmul : deltaX4 x1 x2 x3 0 x5 x6 - d4s ≤ 2 * x1 * (c * c) := by
            have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x1)).mp hcc_ge; linarith
          linarith
        have hdisc_c : 4 * x1 * deltaX x1 x2 x3 (c * c) x5 x6 + deltaX4 x1 x2 x3 (c * c) x5 x6 ^ 2 = U := by
          simp only [U, deltaX, deltaX4, upsX]; ring
        have hd4_sq_le : deltaX4 x1 x2 x3 (c * c) x5 x6 ^ 2 ≤ d4s ^ 2 := by nlinarith only [hd4_c_pos, hd4_c_le]
        have hU_gt : d4s ^ 2 < U := by
          rw [hd4s_sq, div_lt_iff₀ (by linarith only [hc833] : (0 : ℝ) < cTan + 1)]; nlinarith only [hU, hc833]
        have hdel : 0 < deltaY y1 y2 y3 c y5 y6 := by
          unfold deltaY; change 0 < deltaX x1 x2 x3 (c * c) x5 x6; nlinarith only [hdisc_c, hd4_sq_le, hU_gt, hx1]
        exact ⟨hdel, upsX_pos_tri hb2 hb3 ⟨hc_box.1, by linarith [hc_box.2]⟩⟩)
      (fun c hc => by
        have hm : (tBox Shards.box_W5b_SharedD4_d4Ext).mem (vec6 y1 y2 y3 c y5 y6) := by
          intro i; fin_cases i <;>
            simp only [tBox, Shards.box_W5b_SharedD4_d4Ext, vec6, qrToQ_def] <;>
            norm_num <;> try (constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hc.1, hc.2, hb4.2, hb5.1, hb5.2, hb6.1, hb6.2])
        simpa [cleanDerivTarget, vec6] using shared_d4Ext_pos _ hm)
    have hle := hmono ⟨le_rfl, hy4s_le⟩ ⟨hy4s_le, le_rfl⟩ hy4s_le
    simp only [zero_mul, add_zero] at hle
    have hcol := taum_at_x4s_eq_scout (cTau := cTau) (by linarith) hy1 hy2 hy3 hy4s_pos hu126 hu135 hy4s_sq
    linarith

private theorem scout_tagOk_spec (cTan cTau : OxI.QR) (dih1Mode : Nat) (root : CBox6)
    (hc833 : 833 / 1000 ≤ (qrToQ cTan : ℝ))
    (hbox : ∀ x, (tBox root).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25)) :
    (∀ tags sqrts nd, nd ∈ mkScoutTaumNodes cTan cTau dih1Mode tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ (b : CBox6) (_ : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : FlatJet6),
      (∀ x, (tBox b).mem x → (tBox root).mem x) →
      (decide (tags % 4 = 0 ∨ tags % 4 = 2) && decide ((tags / 4) % 4 = 0 ∨ (tags / 4) % 4 = 1)) = true →
      pEvalRootFlat56 (mkFlatBox56 b) (mkScoutTaumNodes cTan cTau dih1Mode tags sqrts) = some r →
      mkScoutTaumNodes cTan cTau dih1Mode tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkScoutTaumNodes cTan cTau dih1Mode tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox b).mem x → ff x = scoutTaumVal (qrToQ cTan : ℝ) (qrToQ cTau : ℝ) x)) := by
  refine ⟨vocab_mkScoutTaumNodes cTan cTau dih1Mode, fun b _ tags sqrts _ hsub htok _ hne => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
  have hb_b := fun x hx => hbox x (hsub x hx)
  exact fold_mkScoutTaumNodes (root := b) cTan cTau dih1Mode tags sqrts (by linarith) htok.1 htok.2
    (fun x hx => let ⟨h1, h2, h3, h5, h6⟩ := hb_b x hx; (scout_hr2_hr3 hc833 h1 h2 h3 h5 h6).1)
    (fun x hx => let ⟨h1, h2, h3, h5, h6⟩ := hb_b x hx; (scout_hr2_hr3 hc833 h1 h2 h3 h5 h6).2.1)
    (fun x hx => let ⟨h1, h2, h3, h5, h6⟩ := hb_b x hx; (scout_hr2_hr3 hc833 h1 h2 h3 h5 h6).2.2.1)
    (fun x hx => let ⟨h1, h2, h3, h5, h6⟩ := hb_b x hx; (scout_hr2_hr3 hc833 h1 h2 h3 h5 h6).2.2.2)
    hne

private theorem x4StarGt_spec (inv1pCtan lbSq : OxI.QR) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkX4StarGtNodes inv1pCtan lbSq tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ (b : CBox6) (_ : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : FlatJet6),
      (∀ x, (tBox b).mem x → (tBox root).mem x) →
      true = true →
      pEvalRootFlat56 (mkFlatBox56 b) (mkX4StarGtNodes inv1pCtan lbSq tags sqrts) = some r →
      mkX4StarGtNodes inv1pCtan lbSq tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkX4StarGtNodes inv1pCtan lbSq tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox b).mem x → ff x = x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ lbSq : ℝ) x)) :=
  ⟨vocab_mkX4StarGtNodes inv1pCtan lbSq, fun b _ tags sqrts _ _ _ _ hne => by
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkX4StarGtNodes inv1pCtan lbSq tags sqrts hne
    exact ⟨ff, fs, hf, fun x _ => hff x⟩⟩

private theorem mem_b829_5d_of {y1 y2 y3 y5 y6 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    ∀ (box : CBox6),
      box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩,
             vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨39, 9⟩ ⟨63, 24⟩⟩ →
      (tBox box).mem (vec6 y1 y2 y3 2 y5 y6) := by
  intro box hbox; subst hbox; intro i
  fin_cases i <;> simp only [tBox, vec6, qrToQ_def] <;> norm_num <;>
    first | exact hb1 | exact hb2 | exact hb3 | exact hb5 | exact hb6

private theorem b829_5d_bounds {box : CBox6}
    (hbox : box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩,
                   vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨39, 9⟩ ⟨63, 24⟩⟩) :
    ∀ x, (tBox box).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
  subst hbox; intro x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h4 := hx 4; have h5 := hx 5
  simp only [tBox, vec6, qrToQ_def] at h0 h1 h2 h4 h5
  norm_num at h0 h1 h2 h4 h5
  exact ⟨h0, h1, h2, h4, h5⟩

private theorem x4StarLt_spec (inv1pCtan ubSq : OxI.QR) (root : CBox6) :
    (∀ tags sqrts nd, nd ∈ mkX4StarLtNodes inv1pCtan ubSq tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
    (∀ (b : CBox6) (_ : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : FlatJet6),
      (∀ x, (tBox b).mem x → (tBox root).mem x) →
      true = true →
      pEvalRootFlat56 (mkFlatBox56 b) (mkX4StarLtNodes inv1pCtan ubSq tags sqrts) = some r →
      mkX4StarLtNodes inv1pCtan ubSq tags sqrts ≠ [] →
      ∃ ff fs, FoldI evalLpFunI (mkX4StarLtNodes inv1pCtan ubSq tags sqrts) [] = some (ff :: fs) ∧
        (∀ x, (tBox b).mem x → ff x = -x4StarGtVal (qrToQ inv1pCtan : ℝ) (qrToQ ubSq : ℝ) x)) :=
  ⟨vocab_mkX4StarLtNodes inv1pCtan ubSq, fun b _ tags sqrts _ _ _ _ hne => by
    obtain ⟨ff, fs, hf, hff⟩ := fold_mkX4StarLtNodes inv1pCtan ubSq tags sqrts hne
    exact ⟨ff, fs, hf, fun x _ => hff x⟩⟩

private theorem mem_b829_3d_of {y1 y2 y3 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) :
    ∀ (box : CBox6),
      box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩,
             vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩⟩ →
      (tBox box).mem (vec6 y1 y2 y3 2 (301 / 100) 2) := by
  intro box hbox; subst hbox; intro i
  fin_cases i <;> simp only [tBox, vec6, qrToQ_def] <;> norm_num <;>
    first | exact hb1 | exact hb2 | exact hb3

private theorem b829_3d_bounds {box : CBox6}
    (hbox : box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩,
                   vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩⟩) :
    ∀ x, (tBox box).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
  subst hbox; intro x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h4 := hx 4; have h5 := hx 5
  simp only [tBox, vec6, qrToQ_def] at h0 h1 h2 h4 h5
  norm_num at h0 h1 h2 h4 h5
  exact ⟨h0, h1, h2, ⟨h4.1, by linarith⟩, ⟨h5.1, by linarith⟩⟩

private theorem mem_b829_4d_of {y1 y2 y3 y5 : ℝ}
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10) :
    ∀ (box : CBox6),
      box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩,
             vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨39, 9⟩ ⟨2, 0⟩⟩ →
      (tBox box).mem (vec6 y1 y2 y3 2 y5 2) := by
  intro box hbox; subst hbox; intro i
  fin_cases i <;> simp only [tBox, vec6, qrToQ_def] <;> norm_num <;>
    first | exact hb1 | exact hb2 | exact hb3 | exact hb5

private theorem b829_4d_bounds {box : CBox6}
    (hbox : box = ⟨vec6 ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨2, 0⟩ ⟨301, 99⟩ ⟨2, 0⟩,
                   vec6 ⟨63, 24⟩ ⟨63, 24⟩ ⟨63, 24⟩ ⟨2, 0⟩ ⟨39, 9⟩ ⟨2, 0⟩⟩) :
    ∀ x, (tBox box).mem x →
      (2 ≤ x 0 ∧ x 0 ≤ 63 / 25) ∧ (2 ≤ x 1 ∧ x 1 ≤ 63 / 25) ∧ (2 ≤ x 2 ∧ x 2 ≤ 63 / 25) ∧
      (301 / 100 ≤ x 4 ∧ x 4 ≤ 39 / 10) ∧ (2 ≤ x 5 ∧ x 5 ≤ 63 / 25) := by
  subst hbox; intro x hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h4 := hx 4; have h5 := hx 5
  simp only [tBox, vec6, qrToQ_def] at h0 h1 h2 h4 h5
  norm_num at h0 h1 h2 h4 h5
  exact ⟨h0, h1, h2, h4, ⟨h5.1, by linarith⟩⟩

/-- Shared 5D lower bound `5041/2500 < x4*(cTan)` for ALL 5 `LP829` siblings (`cTan ≥ 833/1000`),
certified once by `W5b_8293089898_x4StarLb` and lifted via `x4StarGtVal_mono_cTan`. -/
private theorem lp829_shared_x4lb {cTan y1 y2 y3 y5 y6 : ℝ} (hc : 833 / 1000 ≤ cTan)
    (hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10)
    (hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < x4StarGtVal (1 / (1 + cTan)) (5041 / 2500) (vec6 y1 y2 y3 2 y5 y6) := by
  have hmem := mem_b829_5d_of hb1 hb2 hb3 hb5 hb6 Shards.box_W5b_8293089898_x4StarLb rfl
  have htok : simTreeTagOk (fun _ _ => true) Shards.tree_W5b_8293089898_x4StarLb = true := by decide +kernel
  have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_8293089898_x4StarLb
    [x4StarGtVal (qrToQ (⟨1000, 1832⟩ : OxI.QR) : ℝ) (qrToQ (⟨5041, 2499⟩ : OxI.QR) : ℝ)]
    (fun _ _ => true) none Shards.box_W5b_8293089898_x4StarLb rfl
    (fun idx mk F hmk hF => by
      rcases idx with _ | idx
      · simp only [Shards.dags_W5b_8293089898_x4StarLb, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
        subst hmk; subst hF; exact x4StarGt_spec _ _ _
      · simp [Shards.dags_W5b_8293089898_x4StarLb] at hmk)
    Shards.tree_W5b_8293089898_x4StarLb [] Shards.box_W5b_8293089898_x4StarLb
    (fun _ h => h) htok Shards.cert_W5b_8293089898_x4StarLb _ hmem (by simp) trivial
  obtain ⟨F, hF, hpos⟩ := hs; simp only [List.mem_singleton] at hF; subst hF
  have hq1 : (qrToQ (⟨1000, 1832⟩ : OxI.QR) : ℝ) = 1 / (1 + 833 / 1000) := by norm_num [qrToQ_def]
  have hq2 : (qrToQ (⟨5041, 2499⟩ : OxI.QR) : ℝ) = 5041 / 2500 := by norm_num [qrToQ_def]
  rw [hq1, hq2] at hpos
  exact x4StarGtVal_mono_cTan (by norm_num) hc hpos

/-! ### Wave W5b Theorem 1/7: `nliLp_8293089898` (`lpIneqStatement_099`, 0-leaf spherical collapse + 3D `scout3d`) -/

theorem lpStmt_8293089898 : Kepler.Assembly.lpIneqStatement_099 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hlt : 4 * x1DeltaY y1 y2 y3 y4 y5 y6 < (0.833 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6
  · exact Or.inl hlt
  · right
    push_neg at hlt
    have hmem3 := mem_b829_3d_of hb1 hb2 hb3 Shards.box_W5b_8293089898_scout3d rfl
    have hscout3 : 0 < scoutTaumVal (833 / 1000) (-13 / 500) (vec6 y1 y2 y3 2 (301 / 100) 2) := by
      let tagFn : Nat → Nat → Bool := fun _ t =>
        decide (t % 4 = 0 ∨ t % 4 = 2) && decide ((t / 4) % 4 = 0 ∨ (t / 4) % 4 = 1)
      have htok : simTreeTagOk tagFn Shards.tree_W5b_8293089898_scout3d = true := by decide +kernel
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_8293089898_scout3d
        [scoutTaumVal (qrToQ (⟨833, 999⟩ : OxI.QR) : ℝ) (qrToQ (⟨-13, 499⟩ : OxI.QR) : ℝ)]
        tagFn none Shards.box_W5b_8293089898_scout3d rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | idx
          · simp only [Shards.dags_W5b_8293089898_scout3d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            exact scout_tagOk_spec _ _ _ _ (by norm_num [qrToQ_def]) (b829_3d_bounds rfl)
          · simp [Shards.dags_W5b_8293089898_scout3d] at hmk)
        Shards.tree_W5b_8293089898_scout3d [] Shards.box_W5b_8293089898_scout3d
        (fun _ h => h) htok Shards.cert_W5b_8293089898_scout3d _ hmem3 (by simp) trivial
      obtain ⟨F, hF, hpos⟩ := hs; simp only [List.mem_singleton] at hF; subst hF
      have hq1 : (qrToQ (⟨833, 999⟩ : OxI.QR) : ℝ) = 833 / 1000 := by norm_num [qrToQ_def]
      have hq2 : (qrToQ (⟨-13, 499⟩ : OxI.QR) : ℝ) = -13 / 500 := by norm_num [qrToQ_def]
      rwa [hq1, hq2] at hpos
    have hscout := lt_of_lt_of_le hscout3 (scoutTaumVal_ge_3d (by norm_num) hb1 hb2 hb3 hb5 hb6
      (fun t5 t6 ht5 ht6 => lp829_shared_x4lb le_rfl hb1 hb2 hb3 ht5 ht6))
    have hres := close_lp829_core (cTan := 833 / 1000) (cTau := -13 / 500) le_rfl
      hb1 hb2 hb3 hb4 hb5 hb6 (by norm_num at hlt ⊢; exact hlt)
      (lp829_shared_x4lb le_rfl hb1 hb2 hb3 hb5 hb6) (Or.inr (Or.inr hscout))
    norm_num at hres ⊢; linarith

theorem nliLp_8293089898 : Kepler.Assembly.lpIneqProp "8293089898" := by
  unfold Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "8293089898" ∈ Kepler.Assembly.lpIneqIds)]
  exact lpStmt_8293089898

/-! ### Wave W5b Theorem 2/7: `nliLp_2513405547` (`lpIneqStatement_100`, 0-leaf spherical collapse + 3D `scout3d`) -/

theorem lpStmt_2513405547 : Kepler.Assembly.lpIneqStatement_100 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hlt : 4 * x1DeltaY y1 y2 y3 y4 y5 y6 < (6.8158 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6
  · exact Or.inl hlt
  · right
    push_neg at hlt
    have hmem3 := mem_b829_3d_of hb1 hb2 hb3 Shards.box_W5b_2513405547_scout3d rfl
    have hscout3 : 0 < scoutTaumVal (34079 / 5000) (79 / 250) (vec6 y1 y2 y3 2 (301 / 100) 2) := by
      let tagFn : Nat → Nat → Bool := fun _ t =>
        decide (t % 4 = 0 ∨ t % 4 = 2) && decide ((t / 4) % 4 = 0 ∨ (t / 4) % 4 = 1)
      have htok : simTreeTagOk tagFn Shards.tree_W5b_2513405547_scout3d = true := by decide +kernel
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_2513405547_scout3d
        [scoutTaumVal (qrToQ (⟨34079, 4999⟩ : OxI.QR) : ℝ) (qrToQ (⟨79, 249⟩ : OxI.QR) : ℝ)]
        tagFn none Shards.box_W5b_2513405547_scout3d rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | idx
          · simp only [Shards.dags_W5b_2513405547_scout3d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            exact scout_tagOk_spec _ _ _ _ (by norm_num [qrToQ_def]) (b829_3d_bounds rfl)
          · simp [Shards.dags_W5b_2513405547_scout3d] at hmk)
        Shards.tree_W5b_2513405547_scout3d [] Shards.box_W5b_2513405547_scout3d
        (fun _ h => h) htok Shards.cert_W5b_2513405547_scout3d _ hmem3 (by simp) trivial
      obtain ⟨F, hF, hpos⟩ := hs; simp only [List.mem_singleton] at hF; subst hF
      have hq1 : (qrToQ (⟨34079, 4999⟩ : OxI.QR) : ℝ) = 34079 / 5000 := by norm_num [qrToQ_def]
      have hq2 : (qrToQ (⟨79, 249⟩ : OxI.QR) : ℝ) = 79 / 250 := by norm_num [qrToQ_def]
      rwa [hq1, hq2] at hpos
    have hscout := lt_of_lt_of_le hscout3 (scoutTaumVal_ge_3d (by norm_num) hb1 hb2 hb3 hb5 hb6
      (fun t5 t6 ht5 ht6 => lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 ht5 ht6))
    have hres := close_lp829_core (cTan := 34079 / 5000) (cTau := 79 / 250) (by norm_num)
      hb1 hb2 hb3 hb4 hb5 hb6 (by norm_num at hlt ⊢; exact hlt)
      (lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 hb5 hb6) (Or.inr (Or.inr hscout))
    norm_num at hres ⊢; linarith

theorem nliLp_2513405547 : Kepler.Assembly.lpIneqProp "2513405547" := by
  unfold Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "2513405547" ∈ Kepler.Assembly.lpIneqIds)]
  exact lpStmt_2513405547

/-! ### Wave W5b Theorem 3/7: `nliLp_6404645741` (`lpIneqStatement_101`, IVT + spherical collapse + 3D/4D) -/

theorem lpStmt_6404645741 : Kepler.Assembly.lpIneqStatement_101 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hlt : 4 * x1DeltaY y1 y2 y3 y4 y5 y6 < (1.914 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6
  · exact Or.inl hlt
  · right
    push_neg at hlt
    -- 1. 3D slice at (y5=301/100, y6=2): x4* < 4 ∨ scoutTaum > 0
    have hscout3d : 0 < -x4StarGtVal (1 / (1 + 957 / 500)) 4 (vec6 y1 y2 y3 2 (301 / 100) 2) ∨
        0 < scoutTaumVal (957 / 500) (31 / 200) (vec6 y1 y2 y3 2 (301 / 100) 2) := by
      let tagFn : Nat → Nat → Bool := fun idx t =>
        if idx = 0 then true
        else decide (t % 4 = 0 ∨ t % 4 = 2) && decide ((t / 4) % 4 = 0 ∨ (t / 4) % 4 = 1)
      have htok : simTreeTagOk tagFn Shards.tree_W5b_6404645741_scout3d = true := by decide +kernel
      have hmem3 := mem_b829_3d_of hb1 hb2 hb3 Shards.box_W5b_6404645741_scout3d rfl
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_6404645741_scout3d
        [fun x => -x4StarGtVal (qrToQ (⟨500, 1456⟩ : OxI.QR) : ℝ) (qrToQ (⟨4, 0⟩ : OxI.QR) : ℝ) x,
         scoutTaumVal (qrToQ (⟨957, 499⟩ : OxI.QR) : ℝ) (qrToQ (⟨31, 199⟩ : OxI.QR) : ℝ)]
        tagFn none Shards.box_W5b_6404645741_scout3d rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | _ | idx
          · simp only [Shards.dags_W5b_6404645741_scout3d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF; exact x4StarLt_spec _ _ _
          · simp only [Shards.dags_W5b_6404645741_scout3d, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            exact scout_tagOk_spec _ _ _ _ (by norm_num [qrToQ_def]) (b829_3d_bounds rfl)
          · simp [Shards.dags_W5b_6404645741_scout3d] at hmk)
        Shards.tree_W5b_6404645741_scout3d [] Shards.box_W5b_6404645741_scout3d
        (fun _ h => h) htok Shards.cert_W5b_6404645741_scout3d _ hmem3 (by simp) trivial
      obtain ⟨F, hF, hpos⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · left
        have hq1 : (qrToQ (⟨500, 1456⟩ : OxI.QR) : ℝ) = 1 / (1 + 957 / 500) := by norm_num [qrToQ_def]
        have hq2 : (qrToQ (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by norm_num [qrToQ_def]
        simpa only [hq1, hq2] using hpos
      · right
        have hq1 : (qrToQ (⟨957, 499⟩ : OxI.QR) : ℝ) = 957 / 500 := by norm_num [qrToQ_def]
        have hq2 : (qrToQ (⟨31, 199⟩ : OxI.QR) : ℝ) = 31 / 200 := by norm_num [qrToQ_def]
        rwa [hq1, hq2] at hpos
    -- 2. 4D slice at (y4=2, y6=2): x4* > 4 ∨ (deltaXY > 0 ∧ taum - 31/200 > 0)
    have hy42_4d : ∀ t5, (301 / 100 ≤ t5 ∧ t5 ≤ 39 / 10) →
        0 < x4StarGtVal (1 / (1 + 957 / 500)) 4 (vec6 y1 y2 y3 2 t5 2) ∨
        (0 < deltaXY (vec6 y1 y2 y3 2 t5 2) ∧ 0 < taum y1 y2 y3 2 t5 2 - 31 / 200) := by
      let F1 : (Fin 6 → ℝ) → ℝ := fun x =>
        if 0 < deltaXY x then eulerTaumTarget 0 (-31 / 200) (fun _ => 0) x else 0
      let tagFn : Nat → Nat → Bool := fun idx t =>
        if idx = 0 then true
        else decide (t % 4 ≤ 1) && decide ((t / 4) % 4 = 0) && decide ((t / 16) % 4 ≤ 1)
      have htok : simTreeTagOk tagFn Shards.tree_W5b_6404645741_y42_4d = true := by decide +kernel
      have hsound := checkSimTreeFlat56_sound_v Shards.dags_W5b_6404645741_y42_4d
        [x4StarGtVal (qrToQ (⟨500, 1456⟩ : OxI.QR) : ℝ) (qrToQ (⟨4, 0⟩ : OxI.QR) : ℝ), F1]
        tagFn none Shards.box_W5b_6404645741_y42_4d rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | _ | idx
          · simp only [Shards.dags_W5b_6404645741_y42_4d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF; exact x4StarGt_spec _ _ _
          · simp only [Shards.dags_W5b_6404645741_y42_4d, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            refine ⟨vocab_mkEulerTaumAdapter _ _ _, fun b hv tags sqrts r hsub htok1 heval hne => ?_⟩
            simp only [tagFn, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htok1
            unfold mkEulerTaumAdapter at heval hne ⊢
            match sqrts with
            | [s0, s1, s2, s3] =>
              dsimp only at heval hne ⊢
              have hdel : ∀ x, (tBox b).mem x → 0 < deltaXY x := by
                have hsplit : mkEulerTaumNodes ⟨0, 0⟩ ⟨-31, 199⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3 =
                    lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++
                    (mkEulerTaumNodes ⟨0, 0⟩ ⟨-31, 199⟩ (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3).drop 51 := by
                  unfold mkEulerTaumNodes; simp [lpPreludeNodes, lpDeltaBlock, List.append_assoc]
                rw [hsplit] at heval
                exact pEvalRootFlat56_lpDelta_pos hv heval
              obtain ⟨ff, fs, hf, hff⟩ := fold_mkEulerTaumNodes_pt ⟨0, 0⟩ ⟨-31, 199⟩
                (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3
              refine ⟨ff, fs, hf, fun x hx => ?_⟩
              have hxr := hsub x hx
              have ⟨hx1, hx2, hx3, hx5, hx6⟩ := b829_4d_bounds rfl x hxr
              have hx4 : x 3 = 2 := by
                have h3 := hxr 3; simp only [tBox, Shards.box_W5b_6404645741_y42_4d, vec6, qrToQ_def] at h3
                norm_num at h3; linarith
              have hd := hdel x hx
              have hpos : ∀ i : Fin 6, 0 < x i := fun i => by
                match i with | 0 => linarith [hx1.1] | 1 => linarith [hx2.1] | 2 => linarith [hx3.1] | 3 => linarith [hx4] | 4 => linarith [hx5.1] | 5 => linarith [hx6.1]
              have hea : 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
                unfold twoEulerAY; rw [hx4]
                have s1 := sq_mem_252 hx1; have s2 := sq_mem_252 hx2; have s3 := sq_mem_252 hx3
                have s5 := sq_mem_39 hx5; have s6 := sq_mem_252 hx6
                have h12 : (4 : ℝ) ≤ x 1 * x 2 := by nlinarith only [hx2.1, hx3.1]
                have h012 : (8 : ℝ) ≤ x 0 * (x 1 * x 2) := by nlinarith only [hx1.1, h12]
                have ht1 : (4 : ℝ) ≤ x 1 * x 1 + x 2 * x 2 - 2 * 2 := by linarith only [s2.1, s3.1]
                have ht2 : -(721 / 100 : ℝ) ≤ x 0 * x 0 + x 2 * x 2 - x 4 * x 4 := by linarith only [s1.1, s3.1, s5.2]
                have ht3 : (164 / 100 : ℝ) ≤ x 0 * x 0 + x 1 * x 1 - x 5 * x 5 := by linarith only [s1.1, s2.1, s6.2]
                nlinarith only [hx1.1, hx1.2, hx2.1, hx2.2, hx3.1, hx3.2, h012, ht1, ht2, ht3]
              have ht0 : cycDihTan 0 x < 1 := by
                have hcyc : cycDihTan 0 x = -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
                    (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
                rw [hcyc]
                have hd4 : 0 < deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) :=
                  deltaX4_pos_829 (sq_mem_252 hx1) (sq_mem_252 hx2) (sq_mem_252 hx3)
                    (by rw [hx4]; norm_num) (sq_mem_39 hx5) (sq_mem_252 hx6)
                have hden : 0 < x 0 * (Real.sqrt (deltaXY x) * 2) := by
                  have hx0p : 0 < x 0 := hpos 0; positivity
                have hneg : -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
                    (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 0 :=
                  mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr hden)
                linarith
              have ht2 : cycDihTan 2 x < 1 := by
                have hcyc : cycDihTan 2 x = -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
                    (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
                rw [hcyc]
                have hd4 : 0 < deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) := by
                  rw [hx4, show (2 : ℝ) * 2 = 4 by norm_num]
                  exact deltaX4_2_pos_829_y42 (sq_mem_252 hx1) (sq_mem_252 hx2) (sq_mem_252 hx3) (sq_mem_39 hx5) (sq_mem_252 hx6)
                have hden : 0 < x 2 * (Real.sqrt (deltaXY x) * 2) := by
                  have hx2p : 0 < x 2 := hpos 2; positivity
                have hneg : -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
                    (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 0 :=
                  mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr hden)
                linarith
              have heq := hff x hpos hd
                (upsX_pos_tri hx1 hx2 ⟨by linarith [hx6.1], by linarith [hx6.2]⟩)
                (upsX_pos_tri hx2 hx3 ⟨by linarith [hx4], by linarith [hx4]⟩)
                (upsX_pos_tri hx1 hx3 ⟨by linarith [hx5.1], hx5.2⟩)
                hea (fun _ => ht0) (fun h0 h1 => by omega)
                (fun h1 => by omega) (fun h0 _ => by omega)
                (fun _ => ht2) (fun h0 h1 => by omega)
              rw [heq]
              dsimp only [F1]; rw [if_pos hd]
              unfold eulerTaumTarget
              have hq0 : (qrToQ (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrToQ_def]
              have qc0 : (qrToQ (⟨-31, 199⟩ : OxI.QR) : ℝ) = -31 / 200 := by norm_num [qrToQ_def]
              have hcy : ∀ i : Fin 6, (qrToQ (vec6 (⟨0, 0⟩ : OxI.QR) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ i) : ℝ) = 0 := fun i => by
                fin_cases i <;> simp [vec6, hq0]
              simp only [hq0, qc0, hcy]
            | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne
          · simp [Shards.dags_W5b_6404645741_y42_4d] at hmk)
        Shards.tree_W5b_6404645741_y42_4d [] Shards.box_W5b_6404645741_y42_4d
        (fun _ h => h) htok Shards.cert_W5b_6404645741_y42_4d
      intro t5 ht5
      have hmem4 := mem_b829_4d_of hb1 hb2 hb3 ht5 Shards.box_W5b_6404645741_y42_4d rfl
      obtain ⟨F, hF, hpos⟩ := hsound _ hmem4 (by simp) trivial
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · left
        have hq1 : (qrToQ (⟨500, 1456⟩ : OxI.QR) : ℝ) = 1 / (1 + 957 / 500) := by norm_num [qrToQ_def]
        have hq2 : (qrToQ (⟨4, 0⟩ : OxI.QR) : ℝ) = 4 := by norm_num [qrToQ_def]
        rwa [hq1, hq2] at hpos
      · right
        dsimp only [F1] at hpos
        by_cases hd : 0 < deltaXY (vec6 y1 y2 y3 2 t5 2)
        · rw [if_pos hd] at hpos
          unfold eulerTaumTarget at hpos
          simp only [vec6, zero_mul, add_zero, mul_zero, Finset.sum_const_zero] at hpos
          exact ⟨hd, by linarith⟩
        · rw [if_neg hd] at hpos; linarith
    -- 3. 5D d(taum)/dy6 > 0 on y4 = 2
    have hd6y42 : ∀ t6, (2 ≤ t6 ∧ t6 ≤ 63 / 25) →
        0 < cleanDerivTarget 2 false 0 (vec6 y1 y2 y3 2 y5 t6) := by
      have htok : simTreeTagOk (fun _ _ => true) Shards.tree_W5b_6404645741_d6y42 = true := by decide +kernel
      have hsound := checkSimTreeFlat56_sound_v Shards.dags_W5b_6404645741_d6y42
        [cleanDerivTarget 2 false 0] (fun _ _ => true) none Shards.box_W5b_6404645741_d6y42 rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | idx
          · simp only [Shards.dags_W5b_6404645741_d6y42, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            refine ⟨vocab_mkCleanDerivAdapter 2 false ⟨0, 0⟩, fun b _ _ _ _ hsub _ _ _ => ?_⟩
            obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivNodes 2 false ⟨0, 0⟩
            refine ⟨ff, fs, hf, fun x hx => ?_⟩
            have hx' := hsub x hx
            have hpos : ∀ i : Fin 6, 0 < x i := fun i => by
              have hi := (hx' i).1
              match i with
              | 0 | 1 | 2 | 3 | 4 | 5 =>
                simp only [tBox, Shards.box_W5b_6404645741_d6y42, vec6, qrToQ_def] at hi
                norm_num at hi; linarith
            have h0 : (qrToQ (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrToQ_def]
            rw [hff x hpos, h0]
          · simp [Shards.dags_W5b_6404645741_d6y42] at hmk)
        Shards.tree_W5b_6404645741_d6y42 [] Shards.box_W5b_6404645741_d6y42
        (fun _ h => h) htok Shards.cert_W5b_6404645741_d6y42
      intro t6 ht6
      have hmem5 := mem_b829_5d_of hb1 hb2 hb3 hb5 ht6 Shards.box_W5b_6404645741_d6y42 rfl
      obtain ⟨F, hF, hpos⟩ := hsound _ hmem5 (by simp) trivial
      simp only [List.mem_singleton] at hF; subst hF; exact hpos
    -- 4. IVT + spherical collapse → close_lp829_core
    have hdisj_2 := lp6404_ivt_disj (cTan := 957 / 500) (cTau := 31 / 200) (by norm_num)
      hb1 hb2 hb3 hb5 hb6
      (fun {t5 t6} ht5 ht6 hzero =>
        taum_at_x4s_eq_scout (by norm_num) (by linarith [hb1.1]) (by linarith [hb2.1]) (by linarith [hb3.1])
          (by norm_num) (upsX_pos_tri hb1 hb2 ⟨by linarith [ht6.1], by linarith [ht6.2]⟩)
          (upsX_pos_tri hb1 hb3 ⟨by linarith [ht5.1], ht5.2⟩)
          (eq_x4s_of_x4StarGt_eq_zero (by norm_num) hb1 hb2 hb3 ht5 ht6 hzero))
      (fun t5 t6 ht5 ht6 => lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 ht5 ht6)
      hscout3d hy42_4d hd6y42
    have hres := close_lp829_core (cTan := 957 / 500) (cTau := 31 / 200) (by norm_num)
      hb1 hb2 hb3 hb4 hb5 hb6 (by norm_num at hlt ⊢; exact hlt)
      (lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 hb5 hb6) (Or.inr hdisj_2)
    norm_num at hres ⊢; linarith

theorem nliLp_6404645741 : Kepler.Assembly.lpIneqProp "6404645741" := by
  unfold Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "6404645741" ∈ Kepler.Assembly.lpIneqIds)]
  exact lpStmt_6404645741

/-! ### Wave W5b Theorem 4/7: `nliLp_1968758929` (`lpIneqStatement_102`, 0-leaf spherical collapse + 3D `scout3d`) -/

theorem lpStmt_1968758929 : Kepler.Assembly.lpIneqStatement_102 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hlt : 4 * x1DeltaY y1 y2 y3 y4 y5 y6 < (2.9 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6
  · exact Or.inl hlt
  · right
    push_neg at hlt
    have hmem3 := mem_b829_3d_of hb1 hb2 hb3 Shards.box_W5b_1968758929_scout3d rfl
    have hscout3 : 0 < scoutTaumVal (29 / 10) (21 / 100) (vec6 y1 y2 y3 2 (301 / 100) 2) := by
      let tagFn : Nat → Nat → Bool := fun _ t =>
        decide (t % 4 = 0 ∨ t % 4 = 2) && decide ((t / 4) % 4 = 0 ∨ (t / 4) % 4 = 1)
      have htok : simTreeTagOk tagFn Shards.tree_W5b_1968758929_scout3d = true := by decide +kernel
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_1968758929_scout3d
        [scoutTaumVal (qrToQ (⟨29, 9⟩ : OxI.QR) : ℝ) (qrToQ (⟨21, 99⟩ : OxI.QR) : ℝ)]
        tagFn none Shards.box_W5b_1968758929_scout3d rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | idx
          · simp only [Shards.dags_W5b_1968758929_scout3d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            exact scout_tagOk_spec _ _ _ _ (by norm_num [qrToQ_def]) (b829_3d_bounds rfl)
          · simp [Shards.dags_W5b_1968758929_scout3d] at hmk)
        Shards.tree_W5b_1968758929_scout3d [] Shards.box_W5b_1968758929_scout3d
        (fun _ h => h) htok Shards.cert_W5b_1968758929_scout3d _ hmem3 (by simp) trivial
      obtain ⟨F, hF, hpos⟩ := hs; simp only [List.mem_singleton] at hF; subst hF
      have hq1 : (qrToQ (⟨29, 9⟩ : OxI.QR) : ℝ) = 29 / 10 := by norm_num [qrToQ_def]
      have hq2 : (qrToQ (⟨21, 99⟩ : OxI.QR) : ℝ) = 21 / 100 := by norm_num [qrToQ_def]
      rwa [hq1, hq2] at hpos
    have hscout := lt_of_lt_of_le hscout3 (scoutTaumVal_ge_3d (by norm_num) hb1 hb2 hb3 hb5 hb6
      (fun t5 t6 ht5 ht6 => lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 ht5 ht6))
    have hres := close_lp829_core (cTan := 29 / 10) (cTau := 21 / 100) (by norm_num)
      hb1 hb2 hb3 hb4 hb5 hb6 (by norm_num at hlt ⊢; exact hlt)
      (lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 hb5 hb6) (Or.inr (Or.inr hscout))
    norm_num at hres ⊢; linarith

theorem nliLp_1968758929 : Kepler.Assembly.lpIneqProp "1968758929" := by
  unfold Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "1968758929" ∈ Kepler.Assembly.lpIneqIds)]
  exact lpStmt_1968758929

/-! ### Wave W5b Theorem 5/7: `nliLp_6723997360` (`lpIneqStatement_103`, 0-leaf spherical collapse + 3D `scout3d`) -/

theorem lpStmt_6723997360 : Kepler.Assembly.lpIneqStatement_103 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 2 ≤ y4 ∧ y4 ≤ 63 / 25 := ⟨h4.1, by linarith [h4.2, h2h0]⟩
  have hb5 : 301 / 100 ≤ y5 ∧ y5 ≤ 39 / 10 := by norm_num at h5 ⊢; exact h5
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases hlt : 4 * x1DeltaY y1 y2 y3 y4 y5 y6 < (4.05 : ℝ) * delta4SquaredY y1 y2 y3 y4 y5 y6
  · exact Or.inl hlt
  · right
    push_neg at hlt
    have hmem3 := mem_b829_3d_of hb1 hb2 hb3 Shards.box_W5b_6723997360_scout3d rfl
    have hscout3 : 0 < scoutTaumVal (81 / 20) (501 / 2000) (vec6 y1 y2 y3 2 (301 / 100) 2) := by
      let tagFn : Nat → Nat → Bool := fun _ t =>
        decide (t % 4 = 0 ∨ t % 4 = 2) && decide ((t / 4) % 4 = 0 ∨ (t / 4) % 4 = 1)
      have htok : simTreeTagOk tagFn Shards.tree_W5b_6723997360_scout3d = true := by decide +kernel
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_6723997360_scout3d
        [scoutTaumVal (qrToQ (⟨81, 19⟩ : OxI.QR) : ℝ) (qrToQ (⟨501, 1999⟩ : OxI.QR) : ℝ)]
        tagFn none Shards.box_W5b_6723997360_scout3d rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | idx
          · simp only [Shards.dags_W5b_6723997360_scout3d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            exact scout_tagOk_spec _ _ _ _ (by norm_num [qrToQ_def]) (b829_3d_bounds rfl)
          · simp [Shards.dags_W5b_6723997360_scout3d] at hmk)
        Shards.tree_W5b_6723997360_scout3d [] Shards.box_W5b_6723997360_scout3d
        (fun _ h => h) htok Shards.cert_W5b_6723997360_scout3d _ hmem3 (by simp) trivial
      obtain ⟨F, hF, hpos⟩ := hs; simp only [List.mem_singleton] at hF; subst hF
      have hq1 : (qrToQ (⟨81, 19⟩ : OxI.QR) : ℝ) = 81 / 20 := by norm_num [qrToQ_def]
      have hq2 : (qrToQ (⟨501, 1999⟩ : OxI.QR) : ℝ) = 501 / 2000 := by norm_num [qrToQ_def]
      rwa [hq1, hq2] at hpos
    have hscout := lt_of_lt_of_le hscout3 (scoutTaumVal_ge_3d (by norm_num) hb1 hb2 hb3 hb5 hb6
      (fun t5 t6 ht5 ht6 => lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 ht5 ht6))
    have hres := close_lp829_core (cTan := 81 / 20) (cTau := 501 / 2000) (by norm_num)
      hb1 hb2 hb3 hb4 hb5 hb6 (by norm_num at hlt ⊢; exact hlt)
      (lp829_shared_x4lb (by norm_num) hb1 hb2 hb3 hb5 hb6) (Or.inr (Or.inr hscout))
    norm_num at hres ⊢; linarith

theorem nliLp_6723997360 : Kepler.Assembly.lpIneqProp "6723997360" := by
  unfold Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "6723997360" ∈ Kepler.Assembly.lpIneqIds)]
  exact lpStmt_6723997360

/-! ## 5. Wave W5b Theorem 6/7: `nliLp_2608321088x` (`lpIneqStatement_108`) -/

private theorem upsX_gt30_252 {a b e : ℝ}
    (ha : 2 ≤ a ∧ a ≤ 63 / 25) (hb : 2 ≤ b ∧ b ≤ 63 / 25) (he : 2 ≤ e ∧ e ≤ 63 / 25) :
    (30 : ℝ) < upsX (a * a) (b * b) (e * e) := by
  rw [upsX_heron]
  have h1 : (96 / 10 : ℝ) < (a + b + e) * (a + b - e) := by
    have : (a + b + e) * (a + b - e) = (a + b) ^ 2 - e ^ 2 := by ring
    nlinarith
  have h2 : (37 / 10 : ℝ) < (a - b + e) * (-a + b + e) := by
    have : (a - b + e) * (-a + b + e) = e * e - (a - b) * (a - b) := by ring
    nlinarith
  have h3 : (96 / 10 : ℝ) * (37 / 10) < ((a + b + e) * (a + b - e)) * ((a - b + e) * (-a + b + e)) :=
    mul_lt_mul' (le_of_lt h1) h2 (by norm_num) (by linarith)
  linarith

private theorem deltaY_pos_260 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  have hx1 := sq_mem_252 h1; have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hx4 : 3969 / 625 ≤ y4 * y4 ∧ y4 * y4 ≤ 90601 / 10000 := ⟨by nlinarith, by nlinarith⟩
  have hx5 := sq_mem_252 h5; have hx6 := sq_mem_252 h6
  have hc : Kepler.Nli.Slim.DeltaXCorners.allCornersDeltaXZ
      40000 63504 40000 63504 40000 63504 63504 90601 40000 63504 40000 63504 = true := by
    decide +kernel
  unfold deltaY
  exact deltaX_pos_of_allCornersDeltaXZ
    10000 40000 63504 40000 63504 40000 63504 63504 90601 40000 63504 40000 63504
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩


theorem lpStmt_2608321088x : Kepler.Assembly.lpIneqStatement_108 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 63 / 25 ≤ y4 ∧ y4 ≤ 301 / 100 := by norm_num at h4 ⊢; exact h4
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  by_cases h23 : y2 < y3
  · exact Or.inr (Or.inr h23)
  · left
    have h32 : y3 ≤ y2 := not_lt.mp h23
    -- Step 1: d4Pin via cert_W5b_2608321088x_d4Pin
    have hd4Pin : ∀ c, 63 / 25 ≤ c → c ≤ 301 / 100 →
        0 < cleanDerivTarget 0 false (7573 / 10000) (vec6 y1 y2 y3 c y5 y6) := by
      intro c hc1 hc2
      have htok : simTreeTagOk (fun _ _ => true) Shards.tree_W5b_2608321088x_d4Pin = true := by decide +kernel
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_2608321088x_d4Pin
        [cleanDerivTarget 0 false (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ)]
        (fun _ _ => true) none Shards.box_W5b_2608321088x_d4Pin rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | idx
          · simp only [Shards.dags_W5b_2608321088x_d4Pin, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            refine ⟨vocab_mkCleanDerivAdapter 0 false ⟨7573, 9999⟩, fun b _ _ _ _ hsub _ _ _ => ?_⟩
            obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivNodes 0 false ⟨7573, 9999⟩
            refine ⟨ff, fs, hf, fun x hx => hff x (fun i => by
              have hi := (hsub x hx i).1
              match i with
              | 0 | 1 | 2 | 3 | 4 | 5 =>
                simp only [tBox, Shards.box_W5b_2608321088x_d4Pin, vec6, qrToQ_def] at hi
                norm_num at hi; linarith)⟩
          · simp [Shards.dags_W5b_2608321088x_d4Pin] at hmk)
        Shards.tree_W5b_2608321088x_d4Pin [(2, 1)] Shards.box_W5b_2608321088x_d4Pin
        (fun _ h => h) htok Shards.cert_W5b_2608321088x_d4Pin (vec6 y1 y2 y3 c y5 y6)
        (by intro i; fin_cases i <;> simp only [tBox, Shards.box_W5b_2608321088x_d4Pin, vec6, qrToQ_def] <;>
            norm_num <;> first | exact hb1 | exact hb2 | exact hb3 | exact ⟨hc1, hc2⟩ | exact hb5 | exact hb6)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h32) trivial
      obtain ⟨F, hF, hpos⟩ := hs; simp only [List.mem_singleton] at hF; subst hF
      have hq : (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) = 7573 / 10000 := by norm_num [qrToQ_def]
      rwa [hq] at hpos
    have hmono := taumCombo_monoOn_y4 (7573 / 10000) y1 y2 y3 (63 / 25) y4 y5 y6
      (by linarith [hb1.1]) (by linarith [hb2.1]) (by linarith [hb3.1]) (by norm_num) hb4.1
      (fun c hc => ⟨deltaY_pos_260 hb1 hb2 hb3 ⟨hc.1, le_trans hc.2 hb4.2⟩ hb5 hb6,
                    upsX_pos_tri hb2 hb3 ⟨by linarith [hc.1], by linarith [hc.2, hb4.2]⟩⟩)
      (fun c hc => by
        simpa [cleanDerivTarget, vec6] using hd4Pin c (le_of_lt hc.1) (le_trans (le_of_lt hc.2) hb4.2))
    have hstep1 := hmono ⟨le_rfl, hb4.1⟩ ⟨hb4.1, le_rfl⟩ hb4.1
    -- Step 2: Pin y1 ↓ 2 on y4 = 63/25 via 0-sqrt 0-atan d1Pin + taumCombo_monoOn_y1_alg
    have hmono1 := taumCombo_monoOn_y1_alg (7573 / 10000) 2 (63 / 25) y2 y3 (63 / 25) y5 y6
      (by linarith [hb2.1]) (by linarith [hb3.1]) (by norm_num)
      (fun c hc => ⟨deltaY_pos_260 hc hb2 hb3 (by norm_num) hb5 hb6,
        upsX_pos_tri hc hb2 ⟨by linarith [hb6.1], by linarith [hb6.2]⟩,
        upsX_pos_tri hc hb3 ⟨by linarith [hb5.1], by linarith [hb5.2]⟩⟩)
      (fun c hc => d1_pos_260 hc hb2 hb3 hb5 hb6 h32)
    have hstep2 := hmono1 ⟨le_rfl, by norm_num⟩ hb1 hb1.1
    -- Step 3: 4D closure at y1 = 2, y4 = 63/25 via cert_W5b_2608321088x_main4d
    let cy260 : Fin 6 → OxI.QR := vec6 ⟨0, 0⟩ ⟨27, 199⟩ ⟨23, 199⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩
    let tagFn : Nat → Nat → Bool := fun _ t =>
      decide (t % 4 = 0) && decide ((t / 4) % 4 ≤ 1) && decide ((t / 16) % 4 ≤ 1)
    have htok : simTreeTagOk tagFn Shards.tree_W5b_2608321088x_main4d = true := by decide +kernel
    have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_2608321088x_main4d
      [eulerTaumTarget (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) (qrToQ (⟨-18341, 9999⟩ : OxI.QR) : ℝ)
        (fun i => (qrToQ (cy260 i) : ℝ))]
      tagFn none Shards.box_W5b_2608321088x_main4d rfl
      (fun idx mk F hmk hF => by
        rcases idx with _ | idx
        · simp only [Shards.dags_W5b_2608321088x_main4d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
          subst hmk; subst hF
          refine ⟨vocab_mkEulerTaumAdapter _ _ _, fun b _ tags sqrts _ hsub htok1 _ hne => ?_⟩
          simp only [tagFn, Bool.and_eq_true, decide_eq_true_eq] at htok1
          unfold mkEulerTaumAdapter at hne ⊢
          match sqrts with
          | [s0, s1, s2, s3] =>
            obtain ⟨ff, fs, hf, hff⟩ := fold_mkEulerTaumNodes_pt ⟨7573, 9999⟩ ⟨-18341, 9999⟩ cy260 tags s0 s1 s2 s3
            refine ⟨ff, fs, hf, fun x hx => ?_⟩
            have hxr := hsub x hx
            have h0 := hxr 0; have h1' := hxr 1; have h2' := hxr 2; have h3' := hxr 3; have h4' := hxr 4; have h5' := hxr 5
            simp only [tBox, Shards.box_W5b_2608321088x_main4d, vec6, qrToQ_def] at h0 h1' h2' h3' h4' h5'
            norm_num at h0 h1' h2' h3' h4' h5'
            have h0b : 2 ≤ x 0 ∧ x 0 ≤ 63 / 25 := ⟨h0.1, by linarith⟩
            have hx3eq : x 3 = 63 / 25 := le_antisymm h3'.2 h3'.1
            have hd : 0 < deltaXY x := by
              unfold deltaXY; rw [hx3eq]
              exact deltaY_pos_260 h0b h1' h2' (by norm_num) h4' h5'
            have hpos : ∀ i : Fin 6, 0 < x i := fun i => by
              match i with | 0 => linarith [h0.1] | 1 => linarith [h1'.1] | 2 => linarith [h2'.1] | 3 => linarith [h3'.1] | 4 => linarith [h4'.1] | 5 => linarith [h5'.1]
            have hea : 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
              unfold twoEulerAY
              have s0 := sq_mem_252 h0b; have s1 := sq_mem_252 h1'; have s2 := sq_mem_252 h2'
              have s3 := sq_mem_252 ⟨by linarith [h3'.1], h3'.2⟩; have s4 := sq_mem_252 h4'; have s5 := sq_mem_252 h5'
              have h12 : (4 : ℝ) ≤ x 1 * x 2 := by nlinarith only [h1'.1, h2'.1]
              have h012 : (8 : ℝ) ≤ x 0 * (x 1 * x 2) := by nlinarith only [h0.1, h12]
              have ht1 : (0 : ℝ) < x 1 * x 1 + x 2 * x 2 - x 3 * x 3 := by linarith only [s1.1, s2.1, s3.2]
              have ht2 : (0 : ℝ) < x 0 * x 0 + x 2 * x 2 - x 4 * x 4 := by linarith only [s0.1, s2.1, s4.2]
              have ht3 : (0 : ℝ) < x 0 * x 0 + x 1 * x 1 - x 5 * x 5 := by linarith only [s0.1, s1.1, s5.2]
              nlinarith only [h0.1, h1'.1, h2'.1, h012, ht1, ht2, ht3]
            have htan_lt1 : ∀ (a b c d e : ℝ),
                (2 ≤ a ∧ a ≤ 63 / 25) → (2 ≤ b ∧ b ≤ 63 / 25) → (2 ≤ c ∧ c ≤ 63 / 25) →
                (2 ≤ d ∧ d ≤ 63 / 25) → (2 ≤ e ∧ e ≤ 63 / 25) →
                deltaX (a * a) (b * b) (c * c) (d * d) (e * e) ((63 / 25) * (63 / 25)) = deltaXY x →
                -(deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) ((63 / 25) * (63 / 25))) * (a * (Real.sqrt (deltaXY x) * 2))⁻¹ < 1 := by
              intro a b c d e ha hb hc hd' he hdeq
              have hden : 0 < a * (Real.sqrt (deltaXY x) * 2) := by
                have hap : 0 < a := by linarith [ha.1]
                positivity
              rw [← div_eq_mul_inv, div_lt_one hden]
              set d4 := deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) ((63 / 25) * (63 / 25))
              by_cases hd4n : 0 ≤ d4
              · linarith
              · push_neg at hd4n
                have sa := sq_mem_252 ha; have sb := sq_mem_252 hb; have sc := sq_mem_252 hc
                have sd := sq_mem_252 hd'; have se := sq_mem_252 he
                have hd4_lb : -12 < d4 := by
                  have h1'' : -6 ≤ (b * b - (63 / 25) * (63 / 25)) * (e * e - c * c) := by
                    nlinarith only [sb.1, sb.2, sc.1, sc.2, se.1, se.2, sq_nonneg ((b * b - (63 / 25) * (63 / 25)) + (e * e - c * c))]
                  have h2'' : -5 ≤ a * a * (b * b + c * c + e * e + (63 / 25) * (63 / 25) - 2 * (d * d) - a * a) := by
                    nlinarith only [sa.1, sa.2, sb.1, sc.1, sd.2, se.1]
                  have heqd4 : d4 = a * a * (b * b + c * c + e * e + (63 / 25) * (63 / 25) - 2 * (d * d) - a * a) +
                      (b * b - (63 / 25) * (63 / 25)) * (e * e - c * c) := by
                    simp only [d4, deltaX4]; ring
                  linarith only [h1'', h2'', heqd4]
                have hu1 := upsX_gt30_252 ha hb (e := 63 / 25) (by norm_num)
                have hu2 := upsX_gt30_252 ha hc he
                have hdisc : 4 * (a * a) * deltaXY x + d4 ^ 2 =
                    upsX (a * a) (b * b) ((63 / 25) * (63 / 25)) * upsX (a * a) (c * c) (e * e) := by
                  rw [← hdeq]; simp only [d4, deltaX, deltaX4, upsX]; ring
                have hsq_lt : (-d4) ^ 2 < (a * (Real.sqrt (deltaXY x) * 2)) ^ 2 := by
                  rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hd)]
                  nlinarith only [hdisc, hu1, hu2, hd4n, hd4_lb]
                nlinarith only [hsq_lt, hd4n, hden]
            exact hff x hpos hd
              (upsX_pos_tri h0b h1' ⟨by linarith [h5'.1], by linarith [h5'.2]⟩)
              (upsX_pos_tri h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩)
              (upsX_pos_tri h0b h2' ⟨by linarith [h4'.1], by linarith [h4'.2]⟩)
              hea (fun h => by omega) (fun h _ => by omega)
              (fun _ => by
                have hcyc : cycDihTan 1 x = -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
                    (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
                rw [hcyc, hx3eq]
                exact htan_lt1 _ _ _ _ _ h1' h2' h0b h4' h5' (by unfold deltaXY deltaX; rw [hx3eq]; ring))
              (fun h0' h1'' => by omega)
              (fun _ => by
                have hcyc : cycDihTan 2 x = -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
                    (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
                have hsym : deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
                    deltaX4 (x 2 * x 2) (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) (x 4 * x 4) ((63 / 25) * (63 / 25)) := by
                  rw [hx3eq]; unfold deltaX4; ring
                rw [hcyc, hsym]
                exact htan_lt1 _ _ _ _ _ h2' h1' h0b h5' h4' (by unfold deltaXY deltaX; rw [hx3eq]; ring))
              (fun h0' h1'' => by omega)
          | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne
        · simp [Shards.dags_W5b_2608321088x_main4d] at hmk)
      Shards.tree_W5b_2608321088x_main4d [(2, 1)] Shards.box_W5b_2608321088x_main4d
      (fun _ h => h) htok Shards.cert_W5b_2608321088x_main4d (vec6 2 y2 y3 (63 / 25) y5 y6)
      (by intro i; fin_cases i <;> simp only [tBox, Shards.box_W5b_2608321088x_main4d, vec6, qrToQ_def] <;>
          norm_num <;> first | exact hb2 | exact hb3 | exact hb5 | exact hb6)
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h32) trivial
    obtain ⟨F, hF, hpos⟩ := hs; simp only [List.mem_singleton] at hF; subst hF
    unfold eulerTaumTarget at hpos
    rw [Fin.sum_univ_six] at hpos
    simp only [vec6, cy260, qrToQ_def] at hpos
    norm_num at hpos ⊢
    linarith [hstep1, hstep2]

theorem nliLp_2608321088x : Kepler.Assembly.lpIneqProp "2608321088x" := by
  unfold Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "2608321088x" ∈ Kepler.Assembly.lpIneqIds)]
  exact lpStmt_2608321088x

/-! ## 6. Wave W5b Theorem 7/7: `nliLp_3508342905` (`lpIneqStatement_111`) -/

private theorem delta234_anti_y4 {y2 y3 t1 t2 : ℝ}
    (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25) (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25)
    (ht1 : 301 / 100 ≤ t1) (ht12 : t1 ≤ t2) (ht2 : t2 ≤ 84 / 25) :
    deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t2 * t2) 4 4 ≤
      deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t1 * t1) 4 4 := by
  have hx2 := sq_mem_252 h2; have hx3 := sq_mem_252 h3
  have hd : deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t1 * t1) 4 4 -
      deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t2 * t2) 4 4 =
      (t2 * t2 - t1 * t1) *
        (3969 / 625 * (t1 * t1 + t2 * t2) + 3969 / 625 * (3969 / 625) + y2 * y2 * y3 * y3 + 16
          - 3969 / 625 * (y2 * y2 + y3 * y3 + 8) - 4 * (y2 * y2 + y3 * y3)) := by
    unfold deltaX; ring
  have hdt : 0 ≤ t2 * t2 - t1 * t1 := by nlinarith
  have hfac : 0 ≤ 3969 / 625 * (t1 * t1 + t2 * t2) + 3969 / 625 * (3969 / 625) + y2 * y2 * y3 * y3 + 16
      - 3969 / 625 * (y2 * y2 + y3 * y3 + 8) - 4 * (y2 * y2 + y3 * y3) := by
    nlinarith [sq_nonneg (t1 - 301 / 100), sq_nonneg (t2 - 301 / 100)]
  have := mul_nonneg hdt hfac
  linarith

private theorem deltaY_pos_350 {y1 y2 y3 y4 y5 y6 : ℝ}
    (h1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25) (h2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25) (h4 : 301 / 100 ≤ y4 ∧ y4 ≤ 84 / 25)
    (h5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25) (h6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25)
    (hP : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4) :
    0 < deltaY y1 y2 y3 y4 y5 y6 := by
  linarith [lp232_deltaY_ge_98 h1 h2 h3 h4 h5 h6 hP]

private theorem lpStmt_3508342905_wing (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 ≤ y1 ∧ y1 ≤ 2 * h0) (h2 : 2 ≤ y2 ∧ y2 ≤ 2 * h0)
    (h3 : 2 ≤ y3 ∧ y3 ≤ 2 * h0) (h4 : (3.01 : ℝ) ≤ y4 ∧ y4 ≤ (3.36 : ℝ))
    (h5 : 2 ≤ y5 ∧ y5 ≤ 2 * h0) (h6 : 2 ≤ y6 ∧ y6 ≤ 2 * h0)
    (h23 : y2 ≤ y3) :
    ((((((taum y1 y2 y3 y4 y5 y6) - (0.07 : ℝ)) + ((0.7573 : ℝ) * (dihY y1 y2 y3 y4 y5 y6))) - (1.433 : ℝ)) > (0 : ℝ)) ∨
      ((yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) (4 : ℝ) (4 : ℝ)) y1 y2 y3 y4 y5 y6) < (98 : ℝ))) := by
  have h2h0 : (2 : ℝ) * h0 = 63 / 25 := by norm_num [h0]
  have hb1 : 2 ≤ y1 ∧ y1 ≤ 63 / 25 := ⟨h1.1, by linarith [h1.2, h2h0]⟩
  have hb2 : 2 ≤ y2 ∧ y2 ≤ 63 / 25 := ⟨h2.1, by linarith [h2.2, h2h0]⟩
  have hb3 : 2 ≤ y3 ∧ y3 ≤ 63 / 25 := ⟨h3.1, by linarith [h3.2, h2h0]⟩
  have hb4 : 301 / 100 ≤ y4 ∧ y4 ≤ 84 / 25 := by norm_num at h4 ⊢; exact h4
  have hb5 : 2 ≤ y5 ∧ y5 ≤ 63 / 25 := ⟨h5.1, by linarith [h5.2, h2h0]⟩
  have hb6 : 2 ≤ y6 ∧ y6 ≤ 63 / 25 := ⟨h6.1, by linarith [h6.2, h2h0]⟩
  have hPeq : yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y2 y3 y4 y5 y6 =
      deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := by
    unfold yOfX Kepler.Assembly.delta234X; rw [h2h0]; norm_num
  by_cases hPlt : deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 < 98
  · right; rwa [hPeq]
  · left
    have hPge : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) (y4 * y4) 4 4 := not_lt.mp hPlt
    have hP_seg : ∀ t, 301 / 100 ≤ t → t ≤ y4 →
        98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) (t * t) 4 4 :=
      fun t ht1 ht2 => le_trans hPge (delta234_anti_y4 hb2 hb3 ht1 ht2 hb4.2)
    have hd234_spec : ∀ (root : CBox6),
        (∀ tags sqrts nd, nd ∈ mkD234LtNodes ⟨98, 0⟩ tags sqrts → nd.op ≤ 7 ∨ nd.op = 11) ∧
        (∀ (b : CBox6) (_ : boxValidB b.lo b.hi = true) (tags : Nat) (sqrts : List OxI.QR) (r : FlatJet6),
          (∀ x, (tBox b).mem x → (tBox root).mem x) → true = true →
          pEvalRootFlat56 (mkFlatBox56 b) (mkD234LtNodes ⟨98, 0⟩ tags sqrts) = some r →
          mkD234LtNodes ⟨98, 0⟩ tags sqrts ≠ [] →
          ∃ ff fs, FoldI evalLpFunI (mkD234LtNodes ⟨98, 0⟩ tags sqrts) [] = some (ff :: fs) ∧
            (∀ x, (tBox b).mem x → ff x = 98 - deltaX (3969 / 625) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) 4 4)) := by
      intro root
      refine ⟨vocab_mkD234LtNodes ⟨98, 0⟩, fun b _ tags sqrts _ _ _ _ _ => ?_⟩
      obtain ⟨ff, fs, hf, hff⟩ := fold_mkD234LtNodes ⟨98, 0⟩ tags sqrts
      have h98 : (qrToQ (⟨98, 0⟩ : OxI.QR) : ℝ) = 98 := by norm_num [qrToQ_def]
      exact ⟨ff, fs, hf, fun x _ => by rw [hff x, h98]⟩
    -- Step 1: Pin y4 ↓ 301/100 via cert_W5b_3508342905_d4Pin + taumCombo_monoOn_y4
    have hd4Pin : ∀ c, 301 / 100 ≤ c → c ≤ y4 →
        0 < cleanDerivTarget 0 false (7573 / 10000) (vec6 y1 y2 y3 c y5 y6) := by
      intro c hc1 hc2
      have htok : simTreeTagOk (fun _ _ => true) Shards.tree_W5b_3508342905_d4Pin = true := by decide +kernel
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_3508342905_d4Pin
        [fun x => 98 - deltaX (3969 / 625) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) 4 4,
         cleanDerivTarget 0 false (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ)]
        (fun _ _ => true) none Shards.box_W5b_3508342905_d4Pin rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | _ | idx
          · simp only [Shards.dags_W5b_3508342905_d4Pin, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF; exact hd234_spec _
          · simp only [Shards.dags_W5b_3508342905_d4Pin, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            refine ⟨vocab_mkCleanDerivAdapter 0 false ⟨7573, 9999⟩, fun b _ _ _ _ hsub _ _ _ => ?_⟩
            obtain ⟨ff, fs, hf, hff⟩ := fold_mkCleanDerivNodes 0 false ⟨7573, 9999⟩
            refine ⟨ff, fs, hf, fun x hx => hff x (fun i => by
              have hi := (hsub x hx i).1
              match i with
              | 0 | 1 | 2 | 3 | 4 | 5 =>
                simp only [tBox, Shards.box_W5b_3508342905_d4Pin, vec6, qrToQ_def] at hi
                norm_num at hi; linarith)⟩
          · simp [Shards.dags_W5b_3508342905_d4Pin] at hmk)
        Shards.tree_W5b_3508342905_d4Pin [(1, 2)] Shards.box_W5b_3508342905_d4Pin
        (fun _ h => h) htok Shards.cert_W5b_3508342905_d4Pin (vec6 y1 y2 y3 c y5 y6)
        (by intro i; fin_cases i <;> simp only [tBox, Shards.box_W5b_3508342905_d4Pin, vec6, qrToQ_def] <;>
            norm_num <;> first | exact hb1 | exact hb2 | exact hb3 | exact ⟨hc1, le_trans hc2 hb4.2⟩ | exact hb5 | exact hb6)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial
      obtain ⟨F, hF, hpos⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · simp only [vec6] at hpos; linarith [hP_seg c hc1 hc2]
      · have hq : (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) = 7573 / 10000 := by norm_num [qrToQ_def]
        rwa [hq] at hpos
    have hmono4 := taumCombo_monoOn_y4 (7573 / 10000) y1 y2 y3 (301 / 100) y4 y5 y6
      (by linarith [hb1.1]) (by linarith [hb2.1]) (by linarith [hb3.1]) (by norm_num) hb4.1
      (fun c hc => ⟨deltaY_pos_350 hb1 hb2 hb3 ⟨hc.1, le_trans hc.2 hb4.2⟩ hb5 hb6 (hP_seg c hc.1 hc.2),
                    upsX_pos_tri hb2 hb3 ⟨by linarith [hc.1], by linarith [hc.2, hb4.2]⟩⟩)
      (fun c hc => by
        simpa [cleanDerivTarget, vec6] using hd4Pin c (le_of_lt hc.1) (le_of_lt hc.2))
    have hstep1 := hmono4 ⟨le_rfl, hb4.1⟩ ⟨hb4.1, le_rfl⟩ hb4.1
    -- Step 2: Pin y1 ↓ 2 on {y4 = 301/100} via cert_W5b_3508342905_d1Pin + taumCombo_monoOn_y1_alg
    have hP301 : 98 ≤ deltaX (3969 / 625) (y2 * y2) (y3 * y3) ((301 / 100) * (301 / 100)) 4 4 :=
      hP_seg (301 / 100) le_rfl hb4.1
    have hd1Pin : ∀ c, 2 ≤ c → c ≤ 63 / 25 →
        0 < dirtyDerivSlot 0 (7573 / 10000) c y2 y3 (301 / 100) y5 y6 := by
      intro c hc1 hc2
      let F1 : (Fin 6 → ℝ) → ℝ := fun x =>
        if 0 < deltaXY x then dirtyDerivTarget 0 false (7573 / 10000) x else 0
      let tagFn : Nat → Nat → Bool := fun idx t =>
        if idx = 0 then true else decide (t = 0 ∨ t ≥ 2)
      have htok : simTreeTagOk tagFn Shards.tree_W5b_3508342905_d1Pin = true := by decide +kernel
      have hs := checkSimTreeFlat56_sound_v Shards.dags_W5b_3508342905_d1Pin
        [fun x => 98 - deltaX (3969 / 625) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) 4 4, F1]
        tagFn none Shards.box_W5b_3508342905_d1Pin rfl
        (fun idx mk F hmk hF => by
          rcases idx with _ | _ | idx
          · simp only [Shards.dags_W5b_3508342905_d1Pin, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF; exact hd234_spec _
          · simp only [Shards.dags_W5b_3508342905_d1Pin, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
            subst hmk; subst hF
            refine ⟨vocab_mkDirtyDerivAdapter 0 false ⟨7573, 9999⟩, fun b hv tags sqrts r hsub htok1 heval hne => ?_⟩
            simp only [tagFn, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, decide_eq_true_eq] at htok1
            unfold mkDirtyDerivAdapter at heval hne ⊢
            match sqrts with
            | [s0, s1, s2, s3] =>
              dsimp only at heval hne ⊢
              have hdel : ∀ x, (tBox b).mem x → 0 < deltaXY x := by
                have hsplit : mkDirtyDerivNodes 0 false ⟨7573, 9999⟩ tags s0 s1 s2 s3 =
                    lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++
                    (mkDirtyDerivNodes 0 false ⟨7573, 9999⟩ tags s0 s1 s2 s3).drop 51 := by
                  unfold mkDirtyDerivNodes; simp [lpPreludeNodes, lpDeltaBlock, List.append_assoc]
                rw [hsplit] at heval
                exact pEvalRootFlat56_lpDelta_pos hv heval
              obtain ⟨ff, fs, hf, hff⟩ := fold_mkDirtyDeriv0_pt ⟨7573, 9999⟩ tags s0 s1 s2 s3
              refine ⟨ff, fs, hf, fun x hx => ?_⟩
              have hxr := hsub x hx
              have h0 := hxr 0; have h1' := hxr 1; have h2' := hxr 2; have h3' := hxr 3; have h4' := hxr 4; have h5' := hxr 5
              simp only [tBox, Shards.box_W5b_3508342905_d1Pin, vec6, qrToQ_def] at h0 h1' h2' h3' h4' h5'
              norm_num at h0 h1' h2' h3' h4' h5'
              have hd := hdel x hx
              have hpos : ∀ i : Fin 6, 0 < x i := fun i => by
                match i with | 0 => linarith [h0.1] | 1 => linarith [h1'.1] | 2 => linarith [h2'.1] | 3 => linarith [h3'.1] | 4 => linarith [h4'.1] | 5 => linarith [h5'.1]
              -- Prove `-1 < cycDihTan 0 x` (`d4_0 < sqrt(4 * x1 * deltaX)`):
              have ht0_gt : -1 < cycDihTan 0 x := by
                have hcyc : cycDihTan 0 x = -(deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)) *
                    (x 0 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
                rw [hcyc]
                have hden : 0 < x 0 * (Real.sqrt (deltaXY x) * 2) := by
                  have hx0p : 0 < x 0 := hpos 0
                  positivity
                rw [← div_eq_mul_inv, lt_div_iff₀ hden]
                set d4 := deltaX4 (x 0 * x 0) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) (x 4 * x 4) (x 5 * x 5)
                by_cases hd4p : d4 ≤ 0
                · linarith
                · push_neg at hd4p
                  have hx3eq : x 3 = 301 / 100 := le_antisymm h3'.2 h3'.1
                  have s0 := sq_mem_252 h0; have s1 := sq_mem_252 h1'; have s2 := sq_mem_252 h2'
                  have s4 := sq_mem_252 h4'; have s5 := sq_mem_252 h5'
                  have hd4_ub : d4 < 21 := by
                    have hbf : (x 1 * x 1 - x 5 * x 5) * (x 4 * x 4 - x 2 * x 2) ≤ 6 := by
                      nlinarith only [s1.1, s1.2, s2.1, s2.2, s4.1, s4.2, s5.1, s5.2,
                        sq_nonneg ((x 1 * x 1 - x 5 * x 5) - (x 4 * x 4 - x 2 * x 2))]
                    have ha : x 0 * x 0 * (x 1 * x 1 + x 2 * x 2 + x 4 * x 4 + x 5 * x 5 -
                        2 * (301 / 100 * (301 / 100)) - x 0 * x 0) ≤ 14 := by
                      nlinarith only [s0.1, s0.2, s1.2, s2.2, s4.2, s5.2]
                    have heqd4 : d4 = x 0 * x 0 * (x 1 * x 1 + x 2 * x 2 + x 4 * x 4 + x 5 * x 5 -
                        2 * (301 / 100 * (301 / 100)) - x 0 * x 0) +
                        (x 1 * x 1 - x 5 * x 5) * (x 4 * x 4 - x 2 * x 2) := by
                      simp only [d4, deltaX4, hx3eq]; ring
                    linarith only [hbf, ha, heqd4]
                  have hu1 := upsX_gt30_252 h0 h1' h5'
                  have hu2 := upsX_gt30_252 h0 h2' h4'
                  have hdisc : 4 * (x 0 * x 0) * deltaXY x + d4 ^ 2 =
                      upsX (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) * upsX (x 0 * x 0) (x 2 * x 2) (x 4 * x 4) := by
                    simp only [d4, deltaXY, deltaX, deltaX4, upsX]; ring
                  have hsq_lt : d4 ^ 2 < (x 0 * (Real.sqrt (deltaXY x) * 2)) ^ 2 := by
                    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hd)]
                    nlinarith only [hdisc, hu1, hu2, hd4p, hd4_ub]
                  nlinarith only [hsq_lt, hd4p, hden]
              have heq := hff x hpos hd (fun h1'' => by omega) (fun _ _ => ht0_gt)
              rw [heq]; dsimp only [F1]; rw [if_pos hd]
              have hq : (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) = 7573 / 10000 := by norm_num [qrToQ_def]
              rw [hq]
            | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne
          · simp [Shards.dags_W5b_3508342905_d1Pin] at hmk)
        Shards.tree_W5b_3508342905_d1Pin [(1, 2)] Shards.box_W5b_3508342905_d1Pin
        (fun _ h => h) htok Shards.cert_W5b_3508342905_d1Pin (vec6 c y2 y3 (301 / 100) y5 y6)
        (by intro i; fin_cases i <;> simp only [tBox, Shards.box_W5b_3508342905_d1Pin, vec6, qrToQ_def] <;>
            norm_num <;> first | exact ⟨hc1, hc2⟩ | exact hb2 | exact hb3 | exact hb5 | exact hb6)
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial
      obtain ⟨F, hF, hpos⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · simp only [vec6] at hpos; linarith
      · dsimp only [F1] at hpos
        by_cases hd : 0 < deltaXY (vec6 c y2 y3 (301 / 100) y5 y6)
        · rw [if_pos hd] at hpos; simpa [dirtyDerivTarget, vec6] using hpos
        · rw [if_neg hd] at hpos; linarith
    have hmono1 := taumCombo_monoOn_y1_alg (7573 / 10000) 2 y1 y2 y3 (301 / 100) y5 y6
      (by linarith [hb2.1]) (by linarith [hb3.1]) (by norm_num)
      (fun c hc =>
        let hc1 : 2 ≤ c ∧ c ≤ 63 / 25 := ⟨hc.1, le_trans hc.2 hb1.2⟩
        ⟨deltaY_pos_350 hc1 hb2 hb3 (by norm_num) hb5 hb6 hP301,
         upsX_pos_tri hc1 hb2 ⟨by linarith [hb6.1], by linarith [hb6.2]⟩,
         upsX_pos_tri hc1 hb3 ⟨by linarith [hb5.1], by linarith [hb5.2]⟩⟩)
      (fun c hc => hd1Pin c hc.1 (le_trans hc.2 hb1.2))
    have hstep2 := hmono1 ⟨le_rfl, hb1.1⟩ ⟨hb1.1, le_rfl⟩ hb1.1
    -- Step 3: 4D closure at {y1 = 2, y4 = 301/100} via cert_W5b_3508342905_main4d
    let F4d : (Fin 6 → ℝ) → ℝ := fun x =>
      if 0 < deltaXY x then eulerTaumTarget (7573 / 10000) (-1503 / 1000) (fun _ => 0) x else 0
    let tagFn4 : Nat → Nat → Bool := fun idx t =>
      if idx = 0 then true
      else decide (t % 4 = 0) && decide ((t / 4) % 4 ≤ 1) && decide ((t / 16) % 4 ≤ 1)
    have htok4 : simTreeTagOk tagFn4 Shards.tree_W5b_3508342905_main4d = true := by decide +kernel
    have hs4 := checkSimTreeFlat56_sound_v Shards.dags_W5b_3508342905_main4d
      [fun x => 98 - deltaX (3969 / 625) (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) 4 4, F4d]
      tagFn4 none Shards.box_W5b_3508342905_main4d rfl
      (fun idx mk F hmk hF => by
        rcases idx with _ | _ | idx
        · simp only [Shards.dags_W5b_3508342905_main4d, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
          subst hmk; subst hF; exact hd234_spec _
        · simp only [Shards.dags_W5b_3508342905_main4d, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk hF
          subst hmk; subst hF
          refine ⟨vocab_mkEulerTaumAdapter _ _ _, fun b hv tags sqrts r hsub htok1 heval hne => ?_⟩
          simp only [tagFn4, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at htok1
          unfold mkEulerTaumAdapter at heval hne ⊢
          match sqrts with
          | [s0, s1, s2, s3] =>
            dsimp only at heval hne ⊢
            have hdel : ∀ x, (tBox b).mem x → 0 < deltaXY x := by
              have hsplit : mkEulerTaumNodes ⟨7573, 9999⟩ ⟨-1503, 999⟩
                  (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3 =
                  lpPreludeNodes ++ lpDeltaBlock s0 s1 s2 s3 24 ++
                  (mkEulerTaumNodes ⟨7573, 9999⟩ ⟨-1503, 999⟩
                    (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3).drop 51 := by
                unfold mkEulerTaumNodes; simp [lpPreludeNodes, lpDeltaBlock, List.append_assoc]
              rw [hsplit] at heval
              exact pEvalRootFlat56_lpDelta_pos hv heval
            obtain ⟨ff, fs, hf, hff⟩ := fold_mkEulerTaumNodes_pt ⟨7573, 9999⟩ ⟨-1503, 999⟩
              (vec6 ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩) tags s0 s1 s2 s3
            refine ⟨ff, fs, hf, fun x hx => ?_⟩
            have hxr := hsub x hx
            have h0 := hxr 0; have h1' := hxr 1; have h2' := hxr 2; have h3' := hxr 3; have h4' := hxr 4; have h5' := hxr 5
            simp only [tBox, Shards.box_W5b_3508342905_main4d, vec6, qrToQ_def] at h0 h1' h2' h3' h4' h5'
            norm_num at h0 h1' h2' h3' h4' h5'
            have hx0eq : x 0 = 2 := le_antisymm h0.2 h0.1
            have hx3eq : x 3 = 301 / 100 := le_antisymm h3'.2 h3'.1
            have hd := hdel x hx
            have hpos : ∀ i : Fin 6, 0 < x i := fun i => by
              match i with | 0 => linarith [h0.1] | 1 => linarith [h1'.1] | 2 => linarith [h2'.1] | 3 => linarith [h3'.1] | 4 => linarith [h4'.1] | 5 => linarith [h5'.1]
            have hea : 0 < twoEulerAY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
              unfold twoEulerAY; rw [hx0eq, hx3eq]
              have s1 := sq_mem_252 h1'; have s2 := sq_mem_252 h2'
              have s4 := sq_mem_252 h4'; have s5 := sq_mem_252 h5'
              have h12 : (4 : ℝ) ≤ x 1 * x 2 := by nlinarith only [h1'.1, h2'.1]
              have ht1 : -(11 / 10 : ℝ) ≤ x 1 * x 1 + x 2 * x 2 - (301 / 100) * (301 / 100) := by linarith only [s1.1, s2.1]
              have ht2 : (0 : ℝ) < 2 * 2 + x 2 * x 2 - x 4 * x 4 := by linarith only [s2.1, s4.2]
              have ht3 : (0 : ℝ) < 2 * 2 + x 1 * x 1 - x 5 * x 5 := by linarith only [s1.1, s5.2]
              nlinarith only [h1'.1, h2'.1, h12, ht1, ht2, ht3]
            -- Both d4_1 > 0 and d4_2 > 0 on {y1 = 2, y4 = 301/100} (`min > 12.75`)
            have hd4_pos_sym : ∀ a b e f : ℝ,
                4 ≤ a ∧ a ≤ 3969 / 625 → 4 ≤ b ∧ b ≤ 3969 / 625 →
                4 ≤ e ∧ e ≤ 3969 / 625 → 4 ≤ f ∧ f ≤ 3969 / 625 →
                0 < deltaX4 a b 4 e f (90601 / 10000) := by
              intro a b e f ha hb he hf
              unfold deltaX4
              nlinarith only [ha.1, ha.2, hb.1, hb.2, he.1, he.2, hf.1, hf.2]
            have ht1 : cycDihTan 1 x < 1 := by
              have hcyc : cycDihTan 1 x = -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
                  (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
              rw [hcyc]
              have hd4 : 0 < deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) := by
                rw [hx0eq, hx3eq, show (2 : ℝ) * 2 = 4 by norm_num, show (301 / 100 : ℝ) * (301 / 100) = 90601 / 10000 by norm_num]
                exact hd4_pos_sym _ _ _ _ (sq_mem_252 h1') (sq_mem_252 h2') (sq_mem_252 h4') (sq_mem_252 h5')
              have hden : 0 < x 1 * (Real.sqrt (deltaXY x) * 2) := by
                have hx1p : 0 < x 1 := hpos 1; positivity
              have : -(deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3)) *
                  (x 1 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 0 :=
                mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr hden)
              linarith
            have ht2 : cycDihTan 2 x < 1 := by
              have hcyc : cycDihTan 2 x = -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
                  (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ := rfl
              rw [hcyc]
              have hd4 : 0 < deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) := by
                have hsym : deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4) =
                    deltaX4 (x 2 * x 2) (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) (x 4 * x 4) (x 3 * x 3) := by
                  unfold deltaX4; ring
                rw [hsym, hx0eq, hx3eq, show (2 : ℝ) * 2 = 4 by norm_num, show (301 / 100 : ℝ) * (301 / 100) = 90601 / 10000 by norm_num]
                exact hd4_pos_sym _ _ _ _ (sq_mem_252 h2') (sq_mem_252 h1') (sq_mem_252 h5') (sq_mem_252 h4')
              have hden : 0 < x 2 * (Real.sqrt (deltaXY x) * 2) := by
                have hx2p : 0 < x 2 := hpos 2; positivity
              have : -(deltaX4 (x 2 * x 2) (x 0 * x 0) (x 1 * x 1) (x 5 * x 5) (x 3 * x 3) (x 4 * x 4)) *
                  (x 2 * (Real.sqrt (deltaXY x) * 2))⁻¹ < 0 :=
                mul_neg_of_neg_of_pos (by linarith) (inv_pos.mpr hden)
              linarith
            have heq := hff x hpos hd
              (upsX_pos_tri ⟨h0.1, by linarith [h0.2]⟩ h1' ⟨by linarith [h5'.1], by linarith [h5'.2]⟩)
              (upsX_pos_tri h1' h2' ⟨by linarith [h3'.1], by linarith [h3'.2]⟩)
              (upsX_pos_tri ⟨h0.1, by linarith [h0.2]⟩ h2' ⟨by linarith [h4'.1], by linarith [h4'.2]⟩)
              hea (fun h => by omega) (fun h _ => by omega)
              (fun _ => ht1) (fun h0' h1'' => by omega)
              (fun _ => ht2) (fun h0' h1'' => by omega)
            rw [heq]; dsimp only [F4d]; rw [if_pos hd]
            unfold eulerTaumTarget
            have hq0 : (qrToQ (⟨0, 0⟩ : OxI.QR) : ℝ) = 0 := by norm_num [qrToQ_def]
            have qa : (qrToQ (⟨7573, 9999⟩ : OxI.QR) : ℝ) = 7573 / 10000 := by norm_num [qrToQ_def]
            have qc0 : (qrToQ (⟨-1503, 999⟩ : OxI.QR) : ℝ) = -1503 / 1000 := by norm_num [qrToQ_def]
            have hcy : ∀ i : Fin 6, (qrToQ (vec6 (⟨0, 0⟩ : OxI.QR) ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ ⟨0, 0⟩ i) : ℝ) = 0 := fun i => by
              fin_cases i <;> simp [vec6, hq0]
            simp only [qa, qc0, hcy]
          | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl hne
        · simp [Shards.dags_W5b_3508342905_main4d] at hmk)
      Shards.tree_W5b_3508342905_main4d [(1, 2)] Shards.box_W5b_3508342905_main4d
      (fun _ h => h) htok4 Shards.cert_W5b_3508342905_main4d (vec6 2 y2 y3 (301 / 100) y5 y6)
      (by intro i; fin_cases i <;> simp only [tBox, Shards.box_W5b_3508342905_main4d, vec6, qrToQ_def] <;>
          norm_num <;> first | exact hb2 | exact hb3 | exact hb5 | exact hb6)
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact h23) trivial
    obtain ⟨F, hF, hpos⟩ := hs4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · simp only [vec6] at hpos; linarith
    · dsimp only [F4d] at hpos
      by_cases hd : 0 < deltaXY (vec6 2 y2 y3 (301 / 100) y5 y6)
      · rw [if_pos hd] at hpos
        unfold eulerTaumTarget at hpos
        simp only [vec6, mul_zero, Finset.sum_const_zero, add_zero] at hpos
        norm_num at hpos ⊢; linarith [hstep1, hstep2]
      · rw [if_neg hd] at hpos; linarith

theorem lpStmt_3508342905 : Kepler.Assembly.lpIneqStatement_111 := by
  intro y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6
  by_cases h23 : y2 ≤ y3
  · exact lpStmt_3508342905_wing y1 y2 y3 y4 y5 y6 h1 h2 h3 h4 h5 h6 h23
  · have hsw := lpStmt_3508342905_wing y1 y3 y2 y4 y6 y5 h1 h3 h2 h4 h6 h5 (le_of_not_ge h23)
    rcases hsw with hL | hR
    · left
      have hwing := taumCombo_wing (7573 / 10000) y1 y2 y3 y4 y5 y6
      norm_num at hL ⊢; linarith
    · right
      have hPsw : yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y3 y2 y4 y6 y5 =
          yOfX (Kepler.Assembly.delta234X (((2 : ℝ) * h0) ^ (2 : ℕ)) 4 4) y1 y2 y3 y4 y5 y6 := by
        unfold yOfX Kepler.Assembly.delta234X deltaX; ring
      rwa [hPsw] at hR

theorem nliLp_3508342905 : Kepler.Assembly.lpIneqProp "3508342905" := by
  unfold Kepler.Assembly.lpIneqProp
  rw [if_pos (by decide : "3508342905" ∈ Kepler.Assembly.lpIneqIds)]
  exact lpStmt_3508342905

end Kepler.Nli.Tier1Diet.W64b5b
