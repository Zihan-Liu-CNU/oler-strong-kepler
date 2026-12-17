module

public import Kepler.Text.Defs

@[expose] public section

/-!
# Spatial Negation Symmetry (`hypermapOfFanNeg` & `contraveningNegative`)

Proves Flyspeck `ASFUTBF` (`ASFUTBF.hl:182-1007`): spatial reflection
`v ↦ -v` in `ℝ³` preserves `Contravening` (`contraveningNegative`) and
conjugates `hypermapOfFan` to `oppositeHypermap` (`hypermapOfFanNeg`).
-/

open Classical Metric Set
open Kepler.Geom Kepler.Text Kepler.Text.Fan Kepler.Graphs

namespace Kepler.Assembly

/-! ## 1. Negation Invariance of Packing, Annulus, `scriptL`, `ESTD`, and `ECTC` -/

private theorem negInjOn (V : Set V3) : Set.InjOn (fun v : V3 => -v) V :=
  fun _ _ _ _ h => by simpa using congrArg Neg.neg h

private theorem negInjPre (V : Set V3) :
    Set.InjOn (fun v : V3 => -v) ((fun v : V3 => -v) ⁻¹' ((fun v : V3 => -v) '' V)) :=
  fun _ _ _ _ h => by simpa using congrArg Neg.neg h

/-- HOL `packing_negative`（ASFUTBF.hl:127）。 -/
private theorem packingNegative {V : Set V3} (h : Packing V) :
    Packing ((fun v => -v) '' V) := by
  intro u hu v hv hlt
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨v', hv', rfl⟩ := hv
  rw [h v' hv' u' hu' (by simpa [dist_comm] using hlt)]

/-- HOL `ball_annulus_negative`（ASFUTBF.hl:139）：`ballAnnulus` 的 membership
只依赖范数，`‖-v‖ = ‖v‖`。 -/
private theorem ballAnnulusNegative {V : Set V3} (h : V ⊆ ballAnnulus) :
    ((fun v => -v) '' V) ⊆ ballAnnulus := by
  intro w hw
  obtain ⟨v, hv, rfl⟩ := hw
  have key : ∀ z : V3, z ∈ ballAnnulus ↔ -z ∈ ballAnnulus := by
    intro z
    simp only [ballAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
      dist_zero_right, norm_neg]
  exact (key v).mp (h hv)

/-- HOL `CARD_NEGATIVE`（ASFUTBF.hl:204；`InjOn.ncard_image` 一步）。 -/
private theorem cardNegative (V : Set V3) :
    ((fun v => -v) '' V).ncard = V.ncard :=
  (negInjOn V).ncard_image

/-- HOL `ESTD_NEG`（ASFUTBF.hl:210）：`ESTD` 的边条件 `dist ≤ 2*h0` 在
`dist (-u) (-w) = dist u w` 下不变。 -/
private theorem estdNegative (V : Set V3) :
    ESTD ((fun v => -v) '' V) = (fun e => Set.image (fun v : V3 => -v) e) '' (ESTD V) := by
  ext e
  constructor
  · rintro ⟨u, w, rfl, hu, hw, hne, hdist⟩
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨w', hw', rfl⟩ := hw
    refine ⟨{u', w'}, ⟨u', w', rfl, hu', hw', ?_, ?_⟩, ?_⟩
    · simpa using hne
    · simpa using hdist
    · simp
  · rintro ⟨e', he', rfl⟩
    obtain ⟨v, w, rfl, hv, hw, hne, hdist⟩ := he'
    refine ⟨-v, -w, by simp, ?_, ?_, ?_, ?_⟩
    · exact ⟨v, hv, rfl⟩
    · exact ⟨w, hw, rfl⟩
    · rintro hh
      exact hne (by simpa using hh)
    · simpa using hdist

/-- HOL `ECTC_NEG`（ASFUTBF.hl:240，同 `estdNegative`，边条件 `dist = 2`）。 -/
private theorem ectrNegative (V : Set V3) :
    ECTC ((fun v => -v) '' V) = (fun e => Set.image (fun v : V3 => -v) e) '' (ECTC V) := by
  ext e
  constructor
  · rintro ⟨u, w, rfl, hu, hw, hne, hdist⟩
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨w', hw', rfl⟩ := hw
    refine ⟨{u', w'}, ⟨u', w', rfl, hu', hw', ?_, ?_⟩, ?_⟩
    · simpa using hne
    · simpa using hdist
    · simp
  · rintro ⟨e', he', rfl⟩
    obtain ⟨v, w, rfl, hv, hw, hne, hdist⟩ := he'
    refine ⟨-v, -w, by simp, ?_, ?_, ?_, ?_⟩
    · exact ⟨v, hv, rfl⟩
    · exact ⟨w, hw, rfl⟩
    · rintro hh
      exact hne (by simpa using hh)
    · simpa using hdist

/-- HOL `scriptL_negative`（ASFUTBF.hl:182）：求和经 `Finset.sum_image` 沿
`v ↦ -v` 换元（`‖-v‖ = ‖v‖`；无限集分支两侧同为约定 0）。 -/
private theorem scriptLNegative (V : Set V3) :
    scriptL ((fun v => -v) '' V) = scriptL V := by
  by_cases hV : V.Finite
  · have him : ((fun v => -v) '' V).Finite := hV.image (fun v : V3 => -v)
    have hinj' : Set.InjOn (fun v : V3 => -v) (↑hV.toFinset : Set V3) := by
      rw [Set.Finite.coe_toFinset hV]
      exact negInjOn V
    rw [scriptL, dif_pos him, Set.Finite.toFinset_image (fun v : V3 => -v) hV him,
      Finset.sum_image (f := fun v : V3 => lmfun (‖v‖ / 2)) hinj']
    rw [scriptL, dif_pos hV]
    exact Finset.sum_congr rfl fun v _ => by simp only [norm_neg]
  · have hnot : ¬((fun v => -v) '' V).Finite := by
      rintro him
      exact hV (Set.Finite.subset (him.preimage (negInjPre V)) (Set.subset_preimage_image _ V))
    rw [scriptL, dif_neg hnot, scriptL, dif_neg hV]

/-- `contravening` 第 4 合取项（max 条件）的负号版，由 `scriptLNegative` 传递。 -/
private theorem scriptLMaxNegative (V : Set V3)
    (hmax : ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL V) :
    ∀ W : Set V3, Packing W → W ⊆ ballAnnulus → scriptL W ≤ scriptL ((fun v => -v) '' V) :=
  fun W hW hsub => by
    rw [scriptLNegative V]
    exact hmax W hW hsub

/-- `Pi` 级点积负号桥（分量法，`mirrorRep`/`on3Mirror` 的地基）。 -/
private theorem dotPi_neg_left (f g : Fin 3 → ℝ) : (-f) ⬝ᵥ g = -(f ⬝ᵥ g) := by
  simp [dotProduct, Pi.neg_apply, Finset.sum_neg_distrib]

private theorem dotPi_neg_right (f g : Fin 3 → ℝ) : f ⬝ᵥ (-g) = -(f ⬝ᵥ g) := by
  simp [dotProduct, Pi.neg_apply, Finset.sum_neg_distrib, mul_comm]

private theorem dotPi_neg_neg (f g : Fin 3 → ℝ) : (-f) ⬝ᵥ (-g) = f ⬝ᵥ g := by
  simp [dotProduct, Pi.neg_apply, neg_mul, mul_neg]

private theorem cross_neg_left (f g : Fin 3 → ℝ) :
    crossProduct (-f) g = -(crossProduct f g) := by
  funext i
  fin_cases i <;> simp [cross_apply, Pi.neg_apply] <;> ring

/-- 镜像标架 `(-e1, e2, -e3)` 保持标准正交 + 右手性。 -/
private theorem on3Mirror {e1 e2 e3 : V3} (he : Orthonormal3 e1 e2 e3) :
    Orthonormal3 (-e1) e2 (-e3) := by
  obtain ⟨h11, h22, h33, h12, h13, h23, hc⟩ := he
  refine ⟨?_, h22, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [WithLp.ofLp_neg]
    rw [dotPi_neg_neg, h11]
  · simp only [WithLp.ofLp_neg]
    rw [dotPi_neg_neg, h33]
  · simp only [WithLp.ofLp_neg]
    rw [dotPi_neg_left, h12, neg_zero]
  · simp only [WithLp.ofLp_neg]
    rw [dotPi_neg_neg, h13]
  · simp only [WithLp.ofLp_neg]
    rw [dotPi_neg_right, h23, neg_zero]
  · have h1 : (((-e1 : V3) : Fin 3 → ℝ)) = -(e1 : Fin 3 → ℝ) := by simp
    have h2 : (((-e3 : V3) : Fin 3 → ℝ)) = -(e3 : Fin 3 → ℝ) := by simp
    rw [h1, cross_neg_left, h2, dotPi_neg_left, dotPi_neg_right, neg_neg]
    exact hc

/-- 共线三点集取反稳定性（原点固定）：`{0,a,b}` ↔ `{0,-a,-b}`。 -/
private theorem collinear3_zero_neg {a b : V3} :
    Collinear3 0 a b ↔ Collinear3 0 (-a) (-b) := by
  by_cases ha : a = 0
  · subst ha
    simp only [neg_zero]
    exact ⟨fun _ => collinear3_of_eq rfl, fun _ => collinear3_of_eq rfl⟩
  · rw [collinear3_iff_smul ha, collinear3_iff_smul (by simpa using ha)]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hc' : (b : V3) = c • a := by simpa using hc
      rw [sub_zero, sub_zero, smul_neg, hc']
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hc' : (-b : V3) = c • (-a) := by simpa using hc
      rw [smul_neg] at hc'
      have h2 := congrArg Neg.neg hc'
      simpa using h2

/-- 镜像坐标传输：neg 取反把 `(cos β, sin β)` 分量变为 `(cos (-β), sin (-β))`。 -/
private theorem mirrorRep (e1 e2 u t : V3) (α β h : ℝ)
    (hrep : u - 0 = (α * Real.cos β) • (-e1) + (α * Real.sin β) • e2 + h • (t - 0)) :
    -u - 0 = (α * Real.cos (-β)) • e1 + (α * Real.sin (-β)) • e2 + h • (-t - 0) := by
  have hsub : (-u : V3) - 0 = -(u - 0) := by simp
  have key : (-u : V3) - 0
      = -((α * Real.cos β) • (-e1) + (α * Real.sin β) • e2 + h • (t - 0)) := by
    rw [hsub, hrep]
  rw [Real.cos_neg, Real.sin_neg, key]
  simp [neg_smul, smul_neg, mul_neg]
  abel


/-! ## 2. Azimuth Reflection Under Spatial Negation (`v ↦ -v`) -/

/-- HOL `AZIM_NEG`（YXIONXL2.hl:2014）的 AzimSpec 级形态：
`AzimSpec 0 v w2 w1 θ → AzimSpec 0 (-v) (-w1) (-w2) θ`。证明：解构源 spec
（高度 hh1/hh2 随交换对调），帧取镜像 `(-e1, e2, -e3)`（`on3Mirror` 保持
右手性），坐标恒等式 `mirrorRep` 传输，角度 `ψ' := -(ψ + θ)`。 -/
private theorem azimSpecNeg {v w1 w2 : V3} {θ : ℝ}
    (h1 : ¬ Collinear3 0 v w1) (h2 : ¬ Collinear3 0 v w2)
    (hsp : AzimSpec 0 v w2 w1 θ) : AzimSpec 0 (-v) (-w1) (-w2) θ := by
  obtain ⟨hb1, hb2, hh1, hh2, hbody⟩ := hsp
  refine ⟨hb1, hb2, hh2, hh1, fun e1 e2 e3 he hax hvn => ?_⟩
  have hdd : dist (-v) 0 = dist v 0 := by
    rw [dist_eq_norm, dist_eq_norm, sub_zero, sub_zero, norm_neg]
  have h2v : (-v - 0 : V3) = dist v 0 • e3 := hax.trans (congrArg (fun d : ℝ => d • e3) hdd)
  have h3v : (-((-v) - 0 : V3)) = -(dist v 0 • e3) := congrArg Neg.neg h2v
  have h1v : (v - 0 : V3) = -((-v) - 0) := by simp
  have haxv : (v - 0 : V3) = dist v 0 • (-e3) :=
    h1v.trans (h3v.trans (smul_neg (dist v 0) e3).symm)
  have hv0 : v ≠ 0 := fun he => hvn (by simpa using he)
  obtain ⟨ψ, rA, rB, hw2rep, hw1rep, hposA', hposB'⟩ :=
    hbody (-e1) e2 (-e3) (on3Mirror he) haxv hv0
  have key1 : (-w1 - 0 : V3) = (rB * Real.cos (-(ψ + θ))) • e1
      + (rB * Real.sin (-(ψ + θ))) • e2 + hh2 • ((-v) - 0) :=
    mirrorRep e1 e2 w1 v rB (ψ + θ) hh2 hw1rep
  have key2 : (-w2 - 0 : V3) = (rA * Real.cos (-(ψ + θ) + θ)) • e1
      + (rA * Real.sin (-(ψ + θ) + θ)) • e2 + hh1 • ((-v) - 0) := by
    have hring : (-(ψ + θ) + θ : ℝ) = -ψ := by ring
    have eqA : (rA * Real.cos (-(ψ + θ) + θ) : ℝ) = rA * Real.cos (-ψ) :=
      congrArg (fun x : ℝ => rA * Real.cos x) hring
    have eqB : (rA * Real.sin (-(ψ + θ) + θ) : ℝ) = rA * Real.sin (-ψ) :=
      congrArg (fun x : ℝ => rA * Real.sin x) hring
    have hb : (-w2 - 0 : V3) = (rA * Real.cos (-ψ)) • e1
        + (rA * Real.sin (-ψ)) • e2 + hh1 • ((-v) - 0) :=
      mirrorRep e1 e2 w2 v rA ψ hh1 hw2rep
    rw [eqA, eqB]
    exact hb
  exact ⟨-(ψ + θ), rB, rA, key1, key2, hposB', hposA'⟩

/-- HOL `AZIM_NEG`（YXIONXL2.hl:2014）的 azim 级形态（末两参换位形）：
`azim 0 (-v) (-w1) (-w2) = azim 0 v w2 w1`。
**elaborator 病理对策（2026-10-12 实战收口，AzimSpec 类目标公共解）**：
①Collinear3 侧条件必须经 `intro hc; have := collinear3_zero_neg.mp hc; simpa using this`
传输——term 端写法 `fun hc => h1 ((collinear3_zero_neg).mp hc)` 的返回类型检查要把
`-(-v) ≡ v` 交给裸 isDefEq，会无限下潜（200k 心跳不减）；`simpa` 用 `neg_neg` 改写，
绕开裸 defeq。②先 `obtain θ₀`（`azimSpec_exists`）把 spec 的 θ 槽换成不透明变元并
`rw` 目标，再 `exact azim_eq_of_spec`——θ 槽全程不含 azim 应用项，统一全走句法匹配，
无需 Classical.epsilon_spec。 -/
private theorem azimMirror {v w1 w2 : V3} (h1 : ¬ Collinear3 0 v w1) (h2 : ¬ Collinear3 0 v w2) :
    azim 0 (-v) (-w1) (-w2) = azim 0 v w2 w1 := by
  have hn1 : ¬ Collinear3 0 (-v) (-w1) := by
    intro hc
    refine h1 ?_
    have h2' := collinear3_zero_neg.mp hc
    simpa using h2'
  have hn2 : ¬ Collinear3 0 (-v) (-w2) := by
    intro hc
    refine h2 ?_
    have h2' := collinear3_zero_neg.mp hc
    simpa using h2'
  obtain ⟨θ₀, hθ₀spec⟩ := azimSpec_exists h2 h1
  have hθ₀eq : azim 0 v w2 w1 = θ₀ := azim_eq_of_spec h2 h1 hθ₀spec
  rw [hθ₀eq]
  exact azim_eq_of_spec hn1 hn2 (azimSpecNeg h1 h2 hθ₀spec)

/-! ## 3. Surroundedness Transfer Under Spatial Negation -/

/-- neg 的单射（V3）。 -/
private theorem negInj3 {a b : V3} (h : -a = -b) : a = b := by
  simpa using congrArg Neg.neg h

/-- 二元集的交换。 -/
private theorem pairSetComm (p q : V3) : ({p, q} : Set V3) = {q, p} := by
  ext r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- HOL `set_of_edge_neg`（ASFUTBF.hl 传输件）：`setOfEdge (-v) (-''V) (-''E)
= -''(setOfEdge v V E)`。 -/
private theorem setOfEdgeNegEq (v : V3) (V : Set V3) (E : Set (Set V3)) :
    setOfEdge (-v) ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E)
      = (fun u : V3 => -u) '' (setOfEdge v V E) := by
  ext u
  simp only [setOfEdge, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨e, he, hEq⟩, ⟨z, hzV, hzu⟩⟩
    have hEq' : (fun x : V3 => -x) '' e = {-v, u} := hEq
    have hzu' : z = -u := by simpa using congrArg Neg.neg hzu
    have hpair : e = {v, -u} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        have hx' : -x ∈ (fun y : V3 => -y) '' e := ⟨x, hx, rfl⟩
        rw [hEq'] at hx'
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
        rcases hx' with hxc | hxc
        · exact Or.inl (negInj3 hxc)
        · exact Or.inr (by simpa using congrArg Neg.neg hxc)
      · rintro (hxv | hxu)
        · have hmem : -v ∈ (fun y : V3 => -y) '' e := by rw [hEq']; simp
          obtain ⟨y, hy, hxy⟩ := hmem
          rw [hxv, ← negInj3 hxy]
          exact hy
        · have hmem : u ∈ (fun y : V3 => -y) '' e := by rw [hEq']; simp
          obtain ⟨y, hy, hxy⟩ := hmem
          have hy' : y = -u := by simpa using congrArg Neg.neg hxy
          rw [hxu, ← hy']
          exact hy
    refine ⟨-u, ⟨?_, ?_⟩, ?_⟩
    · rw [hpair] at he
      exact he
    · rw [← hzu']
      exact hzV
    · simp
  · rintro ⟨z, ⟨hzE, hzV⟩, rfl⟩
    exact ⟨⟨{v, z}, hzE, by simp⟩, ⟨z, hzV, rfl⟩⟩

/-- HOL `dart_of_fan_neg` 的前向形：镜像侧 dart 必为 `-''dartOfFan V E` 的像。 -/
private theorem dartOfFanNegMem {V : Set V3} {E : Set (Set V3)} (hgraph : Graph E)
    {d : V3 × V3}
    (hd : d ∈ dartOfFan ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E)) :
    ∃ a b : V3, d = (-a, -b) ∧ (a, b) ∈ dartOfFan V E := by
  have hpairEq : ∀ (x y : V3) (p : V3 × V3), p.1 = x → p.2 = y → p = (x, y) := by
    intro x y p hf hs
    obtain ⟨r, s⟩ := p
    have hf' : r = x := hf
    have hs' : s = y := hs
    rw [hf', hs']
  simp only [dartOfFan, dart1OfFan, Set.mem_union, Set.mem_setOf_eq] at hd
  rcases hd with ⟨hab, hdV, hsoe⟩ | hd1
  · rw [Set.mem_image] at hdV
    obtain ⟨v₀, hv₀V, hv₀d⟩ := hdV
    refine ⟨v₀, v₀, ?_, Or.inl ⟨rfl, hv₀V, ?_⟩⟩
    · have het : (d.1, d.2) = d := Prod.mk.eta
      rw [← het, show d.1 = -v₀ from hv₀d.symm, show d.2 = -v₀ from hab.symm.trans hv₀d.symm]
    · have h2 : setOfEdge (-v₀) ((fun u : V3 => -u) '' V)
          ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) = ∅ := by
        rw [show (-v₀ : V3) = d.1 from hv₀d]
        exact hsoe
      rw [setOfEdgeNegEq v₀ V E] at h2
      refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      have hxx : -x ∈ (fun y : V3 => -y) '' setOfEdge v₀ V E := ⟨x, hx, rfl⟩
      rw [h2] at hxx
      simp at hxx
  · obtain ⟨e, he, hEq⟩ := hd1
    obtain ⟨hfin, hcard⟩ := hgraph e he
    obtain ⟨u, w, huw, huwcard⟩ := Finset.card_eq_two.mp hcard
    have hEpair : e = {u, w} := by
      rw [← hfin.coe_toFinset, huwcard]
      simp
    rw [hEpair] at hEq
    have hEq' : (fun x : V3 => -x) '' {u, w} = {d.1, d.2} := hEq
    have hm1 : d.1 ∈ (fun x : V3 => -x) '' {u, w} := by rw [hEq']; simp
    have hm2 : d.2 ∈ (fun x : V3 => -x) '' {u, w} := by rw [hEq']; simp
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff] at hm1 hm2
    obtain ⟨y, hy, hxy⟩ := hm1
    obtain ⟨y', hy', hxy'⟩ := hm2
    have he' : {u, w} ∈ E := by rw [← hEpair]; exact he
    have h1 : d.1 = -u ∨ d.1 = -w := by
      rcases hy with hyy | hyy
      · rw [hyy] at hxy
        exact Or.inl hxy.symm
      · rw [hyy] at hxy
        exact Or.inr hxy.symm
    have h2 : d.2 = -u ∨ d.2 = -w := by
      rcases hy' with hyy | hyy
      · rw [hyy] at hxy'
        exact Or.inl hxy'.symm
      · rw [hyy] at hxy'
        exact Or.inr hxy'.symm
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · -- d.1 = d.2 = -u：与 u ≠ w 矛盾
      exfalso
      have hww : -w ∈ (fun x : V3 => -x) '' {u, w} := ⟨w, by simp, rfl⟩
      rw [hEq', h1, h2] at hww
      have h1' : -w = -u := by
        rcases Set.mem_insert_iff.mp hww with h | h
        · exact h
        · exact Set.mem_singleton_iff.mp h
      exact huw (negInj3 h1').symm
    · exact ⟨u, w, hpairEq _ _ d h1 h2, Or.inr he'⟩
    · have he'' : ({w, u} : Set V3) ∈ E := by
        rw [pairSetComm]
        exact he'
      exact ⟨w, u, hpairEq _ _ d h1 h2, Or.inr he''⟩
    · -- d.1 = d.2 = -w：矛盾
      exfalso
      have huu : -u ∈ (fun x : V3 => -x) '' {u, w} := ⟨u, by simp, rfl⟩
      rw [hEq', h1, h2] at huu
      have h2' : -u = -w := by
        rcases Set.mem_insert_iff.mp huu with h | h
        · exact h
        · exact Set.mem_singleton_iff.mp h
      exact huw (negInj3 h2')

/-- HOL `azim_dart`-负号链的核心：被包围 dart 界的镜像版（`azim_dart_neg` +
`AZIM_LT_PI_IMP_CARD_GT_1` + Localization.ivs_azim_cycle_elim 的合并体）。
前驱 z₀ 取 `INVERSE1_SIGMA_FAN`；σ' 的极小性经 `SIGMA_FAN` 逐点镜像夹出。 -/
private theorem azimDartNegLt {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E)
    (hfan' : FAN 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E))
    (hsur : surroundedNode V E v) (hd : (v, w) ∈ dart1OfFan V E) :
    azimDart ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v, -w) < Real.pi := by
  have he : {v, w} ∈ E := hd
  have hwv : v ≠ w := edge_ne_of_fan hfan he
  have hwE : w ∈ setOfEdge v V E := (properties_of_setOfEdge_fan 0 V E v w hfan).mp he
  have hbound : azimDart V E (v, w) < Real.pi :=
    hsur (v, w) ((Or.inr hd : (v, w) ∈ dartOfFan V E)) rfl
  unfold azimDart at hbound
  unfold Fan.azimFan at hbound
  rw [if_neg (show (v, w).1 ≠ (v, w).2 from fun h => hwv h)] at hbound
  by_cases hnc : 1 < (setOfEdge v V E).ncard
  · rw [if_pos hnc] at hbound
    have hivs := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
    have hz₀edge : {v, inverse1SigmaFan 0 V E v w} ∈ E := hivs.1 w he
    have hz₀mem : inverse1SigmaFan 0 V E v w ∈ setOfEdge v V E :=
      (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hz₀edge
    have hz₀sig : sigmaFan 0 V E v (inverse1SigmaFan 0 V E v w) = w := hivs.2.1 w he
    have hz₀w : inverse1SigmaFan 0 V E v w ≠ w := by
      intro hz
      have hne : setOfEdge v V E ≠ {w} := by
        intro hEq
        rw [hEq] at hnc
        simp at hnc
      have h2c := hz₀sig
      rw [hz] at h2c
      exact (SIGMA_FAN hne hfan hwE).2.1 h2c
    have hvz₀ : v ≠ inverse1SigmaFan 0 V E v w := edge_ne_of_fan hfan hz₀edge
    have hboundz : azimDart V E (v, inverse1SigmaFan 0 V E v w) < Real.pi :=
      hsur _ ((Or.inr hz₀edge : (v, _) ∈ dartOfFan V E)) rfl
    unfold azimDart at hboundz
    unfold Fan.azimFan at hboundz
    rw [if_neg (show (v, inverse1SigmaFan 0 V E v w).1
        ≠ (v, inverse1SigmaFan 0 V E v w).2 from fun h => hvz₀ h), if_pos hnc] at hboundz
    rw [hz₀sig] at hboundz
    have hmirr : azim 0 (-v) (-w) (-(inverse1SigmaFan 0 V E v w))
        = azim 0 v (inverse1SigmaFan 0 V E v w) w :=
      azimMirror (fan_not_collinear hfan he) (fan_not_collinear hfan hz₀edge)
    have hW' : -w ∈ setOfEdge (-v) ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) := by
      rw [setOfEdgeNegEq]
      exact ⟨w, hwE, rfl⟩
    have hZ' : -(inverse1SigmaFan 0 V E v w) ∈ setOfEdge (-v) ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) := by
      rw [setOfEdgeNegEq]
      exact ⟨inverse1SigmaFan 0 V E v w, hz₀mem, rfl⟩
    have hinj : Set.InjOn (fun u : V3 => -u) (setOfEdge v V E) :=
      fun a b _ _ h => negInj3 h
    have hnc' : 1 < (setOfEdge (-v) ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E)).ncard := by
      rw [setOfEdgeNegEq, hinj.ncard_image]
      exact hnc
    have hsne : setOfEdge (-v) ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) ≠ {-w} := by
      intro hEq
      rw [hEq] at hnc'
      simp at hnc'
    obtain ⟨hψ₁, -, hψ₃⟩ := SIGMA_FAN hsne hfan' hW'
    have hgoal : azimDart ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v, -w)
        = azim 0 (-v) (-w) (sigmaFan 0 ((fun u : V3 => -u) '' V)
            ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v) (-w)) := by
      unfold azimDart
      unfold Fan.azimFan
      rw [if_neg (show (-v, -w).1 ≠ (-v, -w).2 from fun h => hwv (negInj3 h))]
      try rw [if_pos hnc']
      try rw [if_pos hnc']
    rw [hgoal]
    have hmin := hψ₃ (-(inverse1SigmaFan 0 V E v w)) hZ' (fun h => hz₀w (negInj3 h))
    rw [hmirr] at hmin
    exact lt_of_le_of_lt hmin hboundz
  · rw [if_neg hnc] at hbound
    exfalso
    linarith [Real.pi_pos]

/-- `surroundedNode` 的镜像版（conjunct 6/7 的共同核心）。 -/
private theorem surroundedNodeImageNeg {V : Set V3} {E : Set (Set V3)} {v : V3} (hv : v ∈ V)
    (hfan : FAN 0 V E)
    (hfan' : FAN 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E))
    (hsur : surroundedNode V E v) :
    surroundedNode ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v) := by
  intro d hd hdu
  have hgraph : Graph E := hfan.2.1
  obtain ⟨a, b, hdab, hd₀⟩ := dartOfFanNegMem hgraph hd
  have ha : a = v := by
    refine negInj3 ?_
    have h1 : (-a : V3) = d.1 := by simp [hdab]
    exact h1.trans hdu
  rw [ha] at hdab hd₀
  rw [hdab]
  simp only [dartOfFan, dart1OfFan, Set.mem_union, Set.mem_setOf_eq] at hd₀
  rcases hd₀ with ⟨hab, hvb, hsoe⟩ | hd1
  · exfalso
    have hcontra : azimDart V E (v, v) < Real.pi :=
      hsur (v, v) ((Or.inl ⟨rfl, hvb, hsoe⟩ : (v, v) ∈ dartOfFan V E)) rfl
    unfold azimDart at hcontra
    rw [if_pos (rfl : (v, v).1 = (v, v).2)] at hcontra
    linarith [Real.pi_pos]
  · exact azimDartNegLt hfan hfan' hsur hd1

/-! ## 4. Hypermap Conjugation Under Negation (`hypermapOfFanNeg` & `contraveningNegative`) -/

/-- `hypermapOfFan` 的 dart 集（coe 后）= `dart1OfFan`。 -/
private theorem memDartsHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) (d : V3 × V3) :
    d ∈ (hypermapOfFan x V E hfan).darts ↔ d ∈ dart1OfFan V E := by
  have hcoe : (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) = dart1OfFan V E :=
    (finite_dart1_fan hfan).coe_toFinset
  constructor
  · intro hmem
    have h2 : d ∈ (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) :=
      Finset.mem_coe.mp hmem
    rw [hcoe] at h2
    exact h2
  · intro hmem
    have h2 : d ∈ (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) := by
      rw [hcoe]
      exact hmem
    exact Finset.mem_coe.mpr h2

private theorem evalEdgeHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).edgeMap d = (d.2, d.1) := by
  have hif : (hypermapOfFan x V E hfan).edgeMap d
      = if d ∈ dart1OfFan V E then eFanPair V E d else d := by
    have hs : ↑(hypermapOfFan x V E hfan).darts = dart1OfFan V E :=
      (finite_dart1_fan hfan).coe_toFinset
    have hset_e : Set.BijOn (eFanPair V E) (dart1OfFan V E) (dart1OfFan V E) :=
      ⟨fun d' hd' => eFanPair_mem_dart1 hd',
       fun a ha b hb heq => by
         have heq2 : eFanPair V E (eFanPair V E a) = eFanPair V E (eFanPair V E b) :=
           congrArg (eFanPair V E) heq
         rw [← eFanPair_sq a ha, heq2, eFanPair_sq b hb],
       fun y hy => ⟨eFanPair V E y, eFanPair_mem_dart1 hy, eFanPair_sq y hy⟩⟩
    have hmem : d ∈ (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) := by
      rw [hs]; exact hd
    show extendPerm (hypermapOfFan x V E hfan).darts (eFanPair V E)
        (bijOn_res hs hset_e) d = _
    rw [apply_extendPerm_of_mem hmem, if_pos hd]
  rw [hif, if_pos hd]
  rfl

private theorem evalNodeHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).nodeMap d = (d.1, sigmaFan x V E d.1 d.2) := by
  have hif : (hypermapOfFan x V E hfan).nodeMap d
      = if d ∈ dart1OfFan V E then nFanPair x V E d else d := by
    have hs : ↑(hypermapOfFan x V E hfan).darts = dart1OfFan V E :=
      (finite_dart1_fan hfan).coe_toFinset
    have hset_n : Set.BijOn (nFanPair x V E) (dart1OfFan V E) (dart1OfFan V E) :=
      ⟨fun d' hd' => nFanPair_mem_dart1 hfan hd',
       fun a ha b hb heq => mono_nFanPair hfan ha hb heq,
       fun y hy => sur_nFanPair hfan hy⟩
    have hmem : d ∈ (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) := by
      rw [hs]; exact hd
    show extendPerm (hypermapOfFan x V E hfan).darts (nFanPair x V E)
        (bijOn_res hs hset_n) d = _
    rw [apply_extendPerm_of_mem hmem, if_pos hd]
  rw [hif, if_pos hd]
  rfl

private theorem evalFaceHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap d
      = (d.2, inverse1SigmaFan x V E d.2 d.1) := by
  have hif : (hypermapOfFan x V E hfan).faceMap d
      = if d ∈ dart1OfFan V E then fFanPair x V E d else d := by
    have hs : ↑(hypermapOfFan x V E hfan).darts = dart1OfFan V E :=
      (finite_dart1_fan hfan).coe_toFinset
    have hset_f : Set.BijOn (fFanPair x V E) (dart1OfFan V E) (dart1OfFan V E) :=
      ⟨fun d' hd' => fFanPair_mem_dart1 hfan hd',
       fun a ha b hb heq => mono_fFanPair hfan ha hb heq,
       fun y hy => sur_fFanPair hfan hy⟩
    have hmem : d ∈ (↑(hypermapOfFan x V E hfan).darts : Set (V3 × V3)) := by
      rw [hs]; exact hd
    show extendPerm (hypermapOfFan x V E hfan).darts (fFanPair x V E)
        (bijOn_res hs hset_f) d = _
    rw [apply_extendPerm_of_mem hmem, if_pos hd]
  rw [hif, if_pos hd]
  show (d.2, inverseSigmaFan x V E d.2 d.1) = _
  rw [inverse_sigma_fan_eq_inverse1 hfan (v := d.2) (w := d.1)
    (by rw [pairSetComm]; exact hd)]

private theorem evalNodeSymmHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).nodeMap.symm d
      = (d.1, inverse1SigmaFan x V E d.1 d.2) := by
  rw [Equiv.symm_apply_eq]
  have hmem : (d.1, inverse1SigmaFan x V E d.1 d.2) ∈ dart1OfFan V E :=
    (INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1) hfan).1 d.2 hd
  rw [evalNodeHypermapOfFan hfan hmem]
  show d = (d.1, sigmaFan x V E d.1 (inverse1SigmaFan x V E d.1 d.2))
  exact Prod.ext rfl ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1)
    hfan).2.1 d.2 hd).symm

private theorem evalFaceSymmHypermapOfFan {x : V3} {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN x V E) {d : V3 × V3} (hd : d ∈ dart1OfFan V E) :
    (hypermapOfFan x V E hfan).faceMap.symm d
      = (sigmaFan x V E d.1 d.2, d.1) := by
  rw [Equiv.symm_apply_eq]
  have hsoe : d.2 ∈ setOfEdge d.1 V E :=
    (properties_of_setOfEdge_fan x V E d.1 d.2 hfan).mp hd
  have hsoe2 : sigmaFan x V E d.1 d.2 ∈ setOfEdge d.1 V E :=
    sigma_fan_in_setOfEdge hfan hsoe
  have hmem : (sigmaFan x V E d.1 d.2, d.1) ∈ dart1OfFan V E := by
    show ({(sigmaFan x V E d.1 d.2, d.1).1, (sigmaFan x V E d.1 d.2, d.1).2} : Set V3) ∈ E
    rw [pairSetComm]
    exact (properties_of_setOfEdge_fan x V E d.1 _ hfan).mpr hsoe2
  rw [evalFaceHypermapOfFan hfan hmem]
  show d = (d.1, inverse1SigmaFan x V E d.1 (sigmaFan x V E d.1 d.2))
  exact Prod.ext rfl ((INVERSE1_SIGMA_FAN (x := x) (V := V) (E := E) (v := d.1)
    hfan).2.2 d.2 hd).symm

/-- 前驱方位角极小性（descent 核心）：p = inv1_v w 最小化 `azim 0 v · w`。
坏集（方位角严格更小者）经 σ 映入自身且逐点严格递降，有限集中无严格递降
无限链（σ 单射 + 鸽笼导出周期点矛盾）。 -/
private theorem azimPredLe {V : Set V3} {E : Set (Set V3)} (hfan : FAN 0 V E)
    {v w : V3} (hw : ({v, w} : Set V3) ∈ E) :
    ∀ z : V3, z ∈ setOfEdge v V E → z ≠ w →
      azim 0 v (inverse1SigmaFan 0 V E v w) w ≤ azim 0 v z w := by
  classical
  set p : V3 := inverse1SigmaFan 0 V E v w with hpdef
  have hSw : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v w hfan).mp hw
  have hinv := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
  have hpE : {v, p} ∈ E := hinv.1 w hw
  have hSp : p ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hpE
  have hσp : sigmaFan 0 V E v p = w := hinv.2.1 w hw
  by_cases hpw : p = w
  · intro z _ _
    rw [hpw]
    have hn := azim_nonneg 0 v z w
    rw [azim_self 0 v w]
    exact hn
  · have hSne : ∀ y : V3, setOfEdge v V E ≠ {y} := by
      intro y hEq
      refine hpw ?_
      rw [hEq] at hSw hSp
      have h1 : w = y := Set.mem_singleton_iff.mp hSw
      have h2 : p = y := Set.mem_singleton_iff.mp hSp
      rw [h2, h1]
    have hpos : 0 < azim 0 v p w := by
      rcases lt_trichotomy (azim 0 v p w) 0 with hlt | heq | hgt
      · exact absurd hlt (by linarith [azim_nonneg 0 v p w])
      · exact absurd heq (by
          intro h0
          exact hpw (unique_azim0_point_fan hfan hpE hw h0))
      · exact hgt
    have hσmin : ∀ y ∈ setOfEdge v V E, ∀ z ∈ setOfEdge v V E, z ≠ y →
        azim 0 v y (sigmaFan 0 V E v y) ≤ azim 0 v y z := by
      intro y hy z hz hzy
      exact (SIGMA_FAN (hSne y) hfan hy).2.2 z hz hzy
    have hδ : ∀ y ∈ setOfEdge v V E, 0 < azim 0 v y (sigmaFan 0 V E v y) := by
      intro y hy
      have hyE : {v, y} ∈ E := (properties_of_setOfEdge_fan 0 V E v y hfan).mpr hy
      have hσyE : {v, sigmaFan 0 V E v y} ∈ E :=
        (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (sigma_fan_in_setOfEdge hfan hy)
      rcases lt_trichotomy (azim 0 v y (sigmaFan 0 V E v y)) 0 with hlt | heq | hgt
      · exact absurd hlt (by linarith [azim_nonneg 0 v y (sigmaFan 0 V E v y)])
      · exact absurd ((unique_azim0_point_fan hfan hyE hσyE heq).symm)
          ((SIGMA_FAN (hSne y) hfan hy).2.1)
      · exact hgt
    have hstep : ∀ y ∈ setOfEdge v V E, y ≠ w →
        azim 0 v y w = azim 0 v y (sigmaFan 0 V E v y) + azim 0 v (sigmaFan 0 V E v y) w := by
      intro y hy hyw
      exact sum2_azim_fan hfan ((properties_of_setOfEdge_fan 0 V E v y hfan).mpr hy)
        ((properties_of_setOfEdge_fan 0 V E v _ hfan).mpr (sigma_fan_in_setOfEdge hfan hy))
        hw (hσmin y hy w hSw hyw.symm)
    by_contra hcon
    push_neg at hcon
    obtain ⟨z₀, hz₀S, hz₀w, hz₀lt⟩ := hcon
    set T : Set V3 := {z | z ∈ setOfEdge v V E ∧ z ≠ w ∧ azim 0 v p w > azim 0 v z w} with hTdef
    have hTfin : T.Finite :=
      (remark_finite_fan1 v V E hfan.2.2.1.1).subset (fun z hz => hz.1)
    have hσT : ∀ z ∈ T, sigmaFan 0 V E v z ∈ T := by
      intro z hz
      have hσzS : sigmaFan 0 V E v z ∈ setOfEdge v V E := sigma_fan_in_setOfEdge hfan hz.1
      have hσzw : sigmaFan 0 V E v z ≠ w := by
        intro he
        have hzp : z = p := mono_sigma_fan hfan hz.1 hSp (he.trans hσp.symm)
        rw [hzp] at hz
        exact absurd hz.2.2 (lt_irrefl _)
      have hσlt : azim 0 v p w > azim 0 v (sigmaFan 0 V E v z) w := by
        have h1 := hstep z hz.1 hz.2.1
        have h2 := hδ z hz.1
        have h3 := hz.2.2
        linarith
      exact ⟨hσzS, hσzw, hσlt⟩
    have hchainS : ∀ k : ℕ, (sigmaFan 0 V E v)^[k] z₀ ∈ setOfEdge v V E := by
      intro k
      induction k with
      | zero => exact hz₀S
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact sigma_fan_in_setOfEdge hfan ih
    have hchainT : ∀ k : ℕ, (sigmaFan 0 V E v)^[k] z₀ ∈ T := by
      intro k
      induction k with
      | zero => exact ⟨hz₀S, hz₀w, hz₀lt⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact hσT _ ih
    have hdec : ∀ k : ℕ, azim 0 v ((sigmaFan 0 V E v)^[k] z₀) w
        > azim 0 v ((sigmaFan 0 V E v)^[k + 1] z₀) w := by
      intro k
      have h1 := hstep _ (hchainS k) (hchainT k).2.1
      have h2 := hδ _ (hchainS k)
      rw [Function.iterate_succ_apply' (sigmaFan 0 V E v) k z₀]
      linarith
    have hanti : ∀ (i j : ℕ), i < j →
        azim 0 v ((sigmaFan 0 V E v)^[j] z₀) w
          < azim 0 v ((sigmaFan 0 V E v)^[i] z₀) w := by
      intro i j
      induction j with
      | zero => intro hij; exact absurd hij (Nat.not_lt_zero i)
      | succ m ih =>
        intro hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
        · exact lt_trans (hdec m) (ih h)
        · rw [h]
          exact hdec m
    have hinj : ∀ (i j : ℕ), (sigmaFan 0 V E v)^[i] z₀ = (sigmaFan 0 V E v)^[j] z₀ →
        i = j := by
      intro i j heq
      rcases lt_trichotomy i j with h | h | h
      · exact absurd (hanti i j h) (by rw [heq]; exact lt_irrefl _)
      · exact h
      · exact absurd (hanti j i h) (by rw [heq]; exact lt_irrefl _)
    have hinjOn : Set.InjOn (fun k : ℕ => (sigmaFan 0 V E v)^[k] z₀)
        ((Finset.range (T.ncard + 1) : Finset ℕ) : Set ℕ) := by
      intro i _ j _ heq
      exact hinj i j heq
    have himg : ((fun k : ℕ => (sigmaFan 0 V E v)^[k] z₀) ''
          ((Finset.range (T.ncard + 1) : Finset ℕ) : Set ℕ)).ncard = T.ncard + 1 := by
      rw [hinjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
    have hsub : ((fun k : ℕ => (sigmaFan 0 V E v)^[k] z₀) ''
          ((Finset.range (T.ncard + 1) : Finset ℕ) : Set ℕ)) ⊆ T := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := hy
      exact hchainT k
    have hle := Set.ncard_le_ncard hsub hTfin
    rw [himg] at hle
    omega

/-- σ 的镜像共轭：`sigmaFan 0 (-''V) (-''E) (-v) (-w) = -(inv1_v w)`。
镜像侧 σ 的极小性经 `azimMirror` 回传为 z' = -σ' 的反向方位角极小性，与前驱的
极小性（`azimPredLe`）夹出方位角相等；`azim_compl` 换向后由
`unique_azim_point_fan` 闭合。 -/
private theorem sigmaFanNeg {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E)
    (hfan' : FAN 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E))
    (hw : ({v, w} : Set V3) ∈ E) :
    sigmaFan 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v) (-w)
      = -(inverse1SigmaFan 0 V E v w) := by
  classical
  set V' : Set V3 := (fun u : V3 => -u) '' V with hV'def
  set E' : Set (Set V3) := (fun e : Set V3 => (fun u : V3 => -u) '' e) '' E with hE'def
  set σ' : V3 := sigmaFan 0 V' E' (-v) (-w) with hσ'def
  have hSw : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v w hfan).mp hw
  have hinv := INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan
  have hpE : {v, inverse1SigmaFan 0 V E v w} ∈ E := hinv.1 w hw
  have hSp : inverse1SigmaFan 0 V E v w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v _ hfan).mp hpE
  have hS'mem : ∀ z : V3, z ∈ setOfEdge v V E → -z ∈ setOfEdge (-v) V' E' := by
    intro z hz
    rw [setOfEdgeNegEq v V E]
    exact ⟨z, hz, rfl⟩
  have hS'inv : ∀ q : V3, q ∈ setOfEdge (-v) V' E' → -q ∈ setOfEdge v V E := by
    intro q hq
    rw [setOfEdgeNegEq v V E] at hq
    obtain ⟨z, hz, hzq⟩ := hq
    rw [← hzq]
    simp only [neg_neg]
    exact hz
  by_cases hSing : setOfEdge v V E = ({w} : Set V3)
  · have hpw : inverse1SigmaFan 0 V E v w = w := by
      have h1 : inverse1SigmaFan 0 V E v w ∈ ({w} : Set V3) := hSing ▸ hSp
      exact Set.mem_singleton_iff.mp h1
    have hS'eq : setOfEdge (-v) V' E' = ({-w} : Set V3) := by
      rw [setOfEdgeNegEq v V E, hSing]
      ext u
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [Set.mem_singleton_iff.mp hz]
      · intro hu
        exact ⟨w, by simp, by simpa using hu.symm⟩
    have hσ'eq : sigmaFan 0 V' E' (-v) (-w) = -w := by
      rw [sigmaFan, if_pos hS'eq]
    rw [hpw, hσ'def, hσ'eq]
  · have hσw : sigmaFan 0 V E v w ≠ w := (SIGMA_FAN hSing hfan hSw).2.1
    have hwp : w ≠ inverse1SigmaFan 0 V E v w := by
      intro he
      have h2 : sigmaFan 0 V E v w = w := by rw [he, hinv.2.1 w hw]; exact he
      exact hσw h2
    have hne' : setOfEdge (-v) V' E' ≠ ({-w} : Set V3) := by
      intro heq
      refine hSing (Set.eq_singleton_iff_unique_mem.mpr ⟨hSw, fun u hu => ?_⟩)
      have hu2 : -u ∈ setOfEdge (-v) V' E' := hS'mem u hu
      rw [heq] at hu2
      have h3 : -u = -w := Set.mem_singleton_iff.mp hu2
      simpa using congrArg Neg.neg h3
    obtain ⟨h₁, h₂, h₃⟩ := SIGMA_FAN hne' hfan' (hS'mem w hSw)
    have hz'S : -σ' ∈ setOfEdge v V E := hS'inv σ' h₁
    have hz'w : -σ' ≠ w := by
      intro he
      refine h₂ ?_
      have h5 : -(-σ') = -w := congrArg Neg.neg he
      rw [neg_neg] at h5
      exact h5
    have hz'E : {v, -σ'} ∈ E :=
      (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hz'S
    have hncw : ¬ Collinear3 0 v w := fan_not_collinear hfan hw
    have hncz' : ¬ Collinear3 0 v (-σ') := fan_not_collinear hfan hz'E
    have hncp : ¬ Collinear3 0 v (inverse1SigmaFan 0 V E v w) := fan_not_collinear hfan hpE
    have hminz' : ∀ z ∈ setOfEdge v V E, z ≠ w →
        azim 0 v (-σ') w ≤ azim 0 v z w := by
      intro z hz hzw
      have hncz : ¬ Collinear3 0 v z := fan_not_collinear hfan
        ((properties_of_setOfEdge_fan 0 V E v z hfan).mpr hz)
      have hne2 : -z ≠ -w := fun hh => hzw (negInj3 hh)
      have hmin := h₃ (-z) (hS'mem z hz) hne2
      rw [hσ'def.symm, show σ' = -(-σ') from (neg_neg σ').symm,
        azimMirror hncw hncz', azimMirror hncw hncz] at hmin
      exact hmin
    have hminp := azimPredLe hfan hw
    have hEq : azim 0 v (-σ') w = azim 0 v (inverse1SigmaFan 0 V E v w) w :=
      le_antisymm (hminz' _ hSp hwp.symm) (hminp _ hz'S hz'w)
    have hnz' : azim 0 v (-σ') w ≠ 0 := by
      intro h0
      exact hz'w (unique_azim0_point_fan hfan hz'E hw h0)
    have hnp : azim 0 v (inverse1SigmaFan 0 V E v w) w ≠ 0 := by
      intro h0
      exact hwp (unique_azim0_point_fan hfan hpE hw h0).symm
    have hcom1 : azim 0 v w (-σ') = 2 * Real.pi - azim 0 v (-σ') w := by
      rw [azim_compl hncz' hncw, if_neg hnz']
    have hcom2 : azim 0 v w (inverse1SigmaFan 0 V E v w)
        = 2 * Real.pi - azim 0 v (inverse1SigmaFan 0 V E v w) w := by
      rw [azim_compl hncp hncw, if_neg hnp]
    have hkey : azim 0 v w (-σ') = azim 0 v w (inverse1SigmaFan 0 V E v w) := by
      rw [hcom1, hcom2, hEq]
    have hfinal := unique_azim_point_fan hfan hw hz'E hpE hkey
    have h8 : σ' = -(inverse1SigmaFan 0 V E v w) := by
      have h7 := congrArg Neg.neg hfinal
      rw [neg_neg] at h7
      exact h7
    rw [hσ'def]
    exact h8

/-- inv1 的镜像共轭：`inverse1SigmaFan 0 (-''V) (-''E) (-v) (-w) = -(σ_v w)`，
由 σ-共轭（`sigmaFanNeg`）+ 镜像 `mono_sigma_fan` 传递。 -/
private theorem inv1FanNeg {V : Set V3} {E : Set (Set V3)} {v w : V3}
    (hfan : FAN 0 V E)
    (hfan' : FAN 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E))
    (hw : ({v, w} : Set V3) ∈ E) :
    inverse1SigmaFan 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v) (-w)
      = -(sigmaFan 0 V E v w) := by
  classical
  have hSw : w ∈ setOfEdge v V E :=
    (properties_of_setOfEdge_fan 0 V E v w hfan).mp hw
  have hσS : sigmaFan 0 V E v w ∈ setOfEdge v V E := sigma_fan_in_setOfEdge hfan hSw
  have hσE : {v, sigmaFan 0 V E v w} ∈ E :=
    (properties_of_setOfEdge_fan 0 V E v _ hfan).mpr hσS
  have hE'vw : ({-v, -w} : Set V3) ∈ ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) :=
    ⟨{v, w}, hw, by simp⟩
  have hmem : -(sigmaFan 0 V E v w) ∈ setOfEdge (-v) ((fun u : V3 => -u) '' V)
      ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) := by
    rw [setOfEdgeNegEq]
    exact ⟨sigmaFan 0 V E v w, hσS, rfl⟩
  have hmem2 : inverse1SigmaFan 0 ((fun u : V3 => -u) '' V)
      ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v) (-w)
      ∈ setOfEdge (-v) ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) :=
    (properties_of_setOfEdge_fan 0 _ _ (-v) _ hfan').mp
      ((INVERSE1_SIGMA_FAN (x := 0) (V := _) (E := _) (v := -v) hfan').1 (-w) hE'vw)
  have hB : sigmaFan 0 ((fun u : V3 => -u) '' V)
      ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v)
        (-(sigmaFan 0 V E v w)) = -w := by
    rw [sigmaFanNeg hfan hfan' hσE,
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := E) (v := v) hfan).2.2 w hw]
  exact mono_sigma_fan hfan' hmem2 hmem
    (((INVERSE1_SIGMA_FAN (x := 0) (V := (fun u : V3 => -u) '' V)
      (E := (fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (v := -v)
      hfan').2.1 (-w) hE'vw).trans hB.symm)

/-- Graph 版边不等：边的两端相异（Graph 的 card = 2 约定）。 -/
private theorem edgeNeOfGraph {E : Set (Set V3)} (hG : Graph E) {v w : V3}
    (h : ({v, w} : Set V3) ∈ E) : v ≠ w := by
  intro hveq
  subst hveq
  obtain ⟨hf, hcard⟩ := hG _ h
  have h5 : hf.toFinset ⊆ ({v} : Finset V3) := by
    intro x hx
    have hx2 : x ∈ ({v, v} : Set V3) := (Set.Finite.mem_toFinset (a := x) hf).mp hx
    simpa using hx2
  have h6 : hf.toFinset.card ≤ 1 := by simpa using Finset.card_le_card h5
  omega

/-- 镜像边集隶属的往返：{v,w} ∈ E ↔ {-v,-w} ∈ (-'')E（v ≠ w）。 -/
private theorem memNegPairImageIff {v w : V3} {E : Set (Set V3)} (hne : v ≠ w) :
    ({-v, -w} : Set V3) ∈ ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E)
      ↔ ({v, w} : Set V3) ∈ E := by
  constructor
  · rintro ⟨e₀, he₀, hEq⟩
    have hEq' : (fun u : V3 => -u) '' e₀ = ({-v, -w} : Set V3) := hEq
    have hmemv : v ∈ e₀ := by
      have h1 : (-v : V3) ∈ (fun u : V3 => -u) '' e₀ := by rw [hEq']; simp
      obtain ⟨x, hx, hx'⟩ := h1
      have hx'' : -x = -v := hx'
      have hxv : x = v := negInj3 hx''
      rw [← hxv]
      exact hx
    have hmemw : w ∈ e₀ := by
      have h1 : (-w : V3) ∈ (fun u : V3 => -u) '' e₀ := by rw [hEq']; simp
      obtain ⟨x, hx, hx'⟩ := h1
      have hx'' : -x = -w := hx'
      have hxw : x = w := negInj3 hx''
      rw [← hxw]
      exact hx
    have hsub : e₀ ⊆ ({v, w} : Set V3) := by
      intro x hx
      have h1 : (-x : V3) ∈ (fun u : V3 => -u) '' e₀ := ⟨x, hx, rfl⟩
      rw [hEq'] at h1
      rcases Set.mem_insert_iff.mp h1 with hc | hc
      · exact Or.inl (negInj3 hc)
      · exact Or.inr (negInj3 hc)
    have heq : e₀ = ({v, w} : Set V3) :=
      Set.eq_of_subset_of_subset hsub
        (Set.insert_subset hmemv (Set.singleton_subset_iff.mpr hmemw))
    rw [← heq]
    exact he₀
  · intro he
    exact ⟨{v, w}, he, by simp⟩

/-- 镜像 dart 的对应拆解：镜像侧 dart 必为 (-v,-w) 且 {v,w} ∈ E。 -/
private theorem dartCorrNeg {V : Set V3} {E : Set (Set V3)}
    (hfan : FAN 0 V E)
    (hfan' : FAN 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E))
    {d : V3 × V3} (hd : d ∈ dart1OfFan ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E)) :
    ∃ v w : V3, d = (-v, -w) ∧ ({v, w} : Set V3) ∈ E ∧ v ≠ w := by
  obtain ⟨v, w, rfl⟩ : ∃ v w : V3, d = (-v, -w) := ⟨-d.1, -d.2, by simp⟩
  have hne : v ≠ w := by
    intro hc
    rw [hc] at hd
    exact edgeNeOfGraph hfan'.2.1 hd rfl
  exact ⟨v, w, rfl, (memNegPairImageIff hne).mp hd, hne⟩

/-- σ-共轭的 ESTD 形式（镜像 fan 的邻边集等式 `estdNegative` 运输）。 -/
private theorem sigmaFanNegESTD {V : Set V3} {E : Set (Set V3)}
    (hEeq : ESTD ((fun v : V3 => -v) '' V)
      = (fun e : Set V3 => (fun u : V3 => -u) '' e) '' E)
    (h1 : sigmaFan 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v) (-w)
      = -(inverse1SigmaFan 0 V E v w)) :
    sigmaFan 0 ((fun u : V3 => -u) '' V) (ESTD ((fun u : V3 => -u) '' V)) (-v) (-w)
      = -(inverse1SigmaFan 0 V E v w) := by
  rw [hEeq]
  exact h1

/-- inv1-共轭的 ESTD 形式（同上运输）。 -/
private theorem inv1FanNegESTD {V : Set V3} {E : Set (Set V3)}
    (hEeq : ESTD ((fun v : V3 => -v) '' V)
      = (fun e : Set V3 => (fun u : V3 => -u) '' e) '' E)
    (h1 : inverse1SigmaFan 0 ((fun u : V3 => -u) '' V)
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' E) (-v) (-w)
      = -(sigmaFan 0 V E v w)) :
    inverse1SigmaFan 0 ((fun u : V3 => -u) '' V)
        (ESTD ((fun u : V3 => -u) '' V)) (-v) (-w)
      = -(sigmaFan 0 V E v w) := by
  rw [hEeq]
  exact h1

/-- 同构映射：镜像 dart ↦ (原侧第一分量, 原侧前驱)。 -/
noncomputable def isoMapFanNeg (V : Set V3) (E : Set (Set V3)) :
    V3 × V3 → V3 × V3 :=
  fun d => (-d.1, inverse1SigmaFan 0 V E (-d.1) (-d.2))

private theorem isoMapFanNeg_neg {V : Set V3} {E : Set (Set V3)} {v w : V3} :
    isoMapFanNeg V E (-v, -w) = (v, inverse1SigmaFan 0 V E v w) := by
  simp only [isoMapFanNeg, neg_neg]

/-- 接口 → 真证明（2026-10-12 A5 填证 lane）：HOL `Asfutbf.hypermap_of_fan_neg`
（ASFUTBF.hl:1007）。陈述自 §2c 上段依依赖序移入本节（逐字冻结）。
证明 = 四层 kit 装配（见本节头注）：BijOn 三件（映入/单射/满射）+ 三映射交换
（edge 纯代数 / node 经 `sigmaFanNeg` / face 经 `inv1FanNeg`）。 -/
theorem hypermapOfFanNeg (V : Set V3) (hc : Contravening V) (hfan : FAN 0 V (ESTD V))
    (hfan' : FAN 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V))) :
    HypermapIso
      (hypermapOfFan 0 ((fun v => -v) '' V) (ESTD ((fun v => -v) '' V)) hfan')
      (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfan)) := by
  classical
  have hE'img : ESTD ((fun v : V3 => -v) '' V)
      = (fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ESTD V) := estdNegative V
  have hfanI0 : FAN 0 ((fun v : V3 => -v) '' V) (ESTD ((fun v : V3 => -v) '' V)) := hfan'
  rw [hE'img] at hfanI0
  have hfanI : FAN 0 ((fun v : V3 => -v) '' V)
      ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ESTD V)) := hfanI0
  refine ⟨isoMapFanNeg V (ESTD V), ?_, ?_⟩
  · -- BijOn (↑H'.darts) (↑H.darts)
    refine ⟨?_, ?_, ?_⟩
    · -- 映入
      intro d hd
      have hd1 : d ∈ dart1OfFan ((fun v : V3 => -v) '' V) (ESTD ((fun v => -v) '' V)) :=
        (memDartsHypermapOfFan hfan' d).mp hd
      rw [hE'img] at hd1
      obtain ⟨v, w, hdvw, hwE, hvw⟩ := dartCorrNeg hfan hfanI hd1
      rw [hdvw]
      refine (memDartsHypermapOfFan hfan (isoMapFanNeg V (ESTD V) (-v, -w))).mpr ?_
      rw [isoMapFanNeg_neg]
      exact (properties_of_setOfEdge_fan 0 V (ESTD V) v _ hfan).mpr
        ((properties_of_setOfEdge_fan 0 V (ESTD V) v _ hfan).mp
          ((INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).1 w hwE))
    · -- 单射
      intro a ha b hb heq
      obtain ⟨v₁, w₁, hav₁, hwE₁, -⟩ :=
        dartCorrNeg hfan hfanI (by
          have h := (memDartsHypermapOfFan hfan' a).mp ha
          rw [hE'img] at h
          exact h)
      obtain ⟨v₂, w₂, hav₂, hwE₂, -⟩ :=
        dartCorrNeg hfan hfanI (by
          have h := (memDartsHypermapOfFan hfan' b).mp hb
          rw [hE'img] at h
          exact h)
      rw [hav₁, hav₂, isoMapFanNeg_neg, isoMapFanNeg_neg] at heq
      have h11 : v₁ = v₂ := congrArg Prod.fst heq
      subst h11
      have h22 : inverse1SigmaFan 0 V (ESTD V) v₁ w₁
          = inverse1SigmaFan 0 V (ESTD V) v₁ w₂ := congrArg Prod.snd heq
      have hw₁w₂ : w₁ = w₂ := by
        rw [← (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v₁)
          hfan).2.1 w₁ hwE₁, h22,
          (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v₁)
          hfan).2.1 w₂ hwE₂]
      rw [hav₁, hav₂, hw₁w₂]
    · -- 满射
      intro y hy
      have hy1 : y ∈ dart1OfFan V (ESTD V) := (memDartsHypermapOfFan hfan y).mp hy
      refine ⟨(-y.1, -(sigmaFan 0 V (ESTD V) y.1 y.2)), ?_, ?_⟩
      · have hσE : {y.1, sigmaFan 0 V (ESTD V) y.1 y.2} ∈ ESTD V :=
          (properties_of_setOfEdge_fan 0 V (ESTD V) y.1 _ hfan).mpr
            (sigma_fan_in_setOfEdge hfan
              ((properties_of_setOfEdge_fan 0 V (ESTD V) y.1 y.2 hfan).mp hy1))
        have hm : (-y.1, -(sigmaFan 0 V (ESTD V) y.1 y.2))
            ∈ dart1OfFan ((fun v : V3 => -v) '' V)
              ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ESTD V)) :=
          ⟨{y.1, sigmaFan 0 V (ESTD V) y.1 y.2}, hσE, by simp⟩
        rw [← hE'img] at hm
        exact (memDartsHypermapOfFan hfan' _).mpr hm
      · show (-(-y.1),
          inverse1SigmaFan 0 V (ESTD V) (-(-y.1))
            (-(-(sigmaFan 0 V (ESTD V) y.1 y.2)))) = y
        simp only [neg_neg]
        exact Prod.ext rfl
          ((INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := y.1)
            hfan).2.2 y.2 hy1)
  · -- 三映射交换
    intro x hx
    have hd1 : x ∈ dart1OfFan ((fun v : V3 => -v) '' V) (ESTD ((fun v => -v) '' V)) :=
      (memDartsHypermapOfFan hfan' x).mp hx
    obtain ⟨v, w, hxvw, hwE, hvw⟩ := dartCorrNeg hfan hfanI (by
      have h := (memDartsHypermapOfFan hfan' x).mp hx
      rw [hE'img] at h
      exact h)
    rw [hxvw] at hd1
    have hpE : {v, inverse1SigmaFan 0 V (ESTD V) v w} ∈ ESTD V :=
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).1 w hwE
    have hpmem : inverse1SigmaFan 0 V (ESTD V) v w ∈ setOfEdge v V (ESTD V) :=
      (properties_of_setOfEdge_fan 0 V (ESTD V) v _ hfan).mp hpE
    have hσp : sigmaFan 0 V (ESTD V) v (inverse1SigmaFan 0 V (ESTD V) v w) = w :=
      (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := v) hfan).2.1 w hwE
    have hwE' : ({w, v} : Set V3) ∈ ESTD V := Set.pair_comm _ _ ▸ hwE
    have hσpE : {v, sigmaFan 0 V (ESTD V) v (inverse1SigmaFan 0 V (ESTD V) v w)}
        ∈ ESTD V :=
      (properties_of_setOfEdge_fan 0 V (ESTD V) v _ hfan).mpr
        (sigma_fan_in_setOfEdge hfan hpmem)
    have hL : (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfan)).edgeMap
        (v, inverse1SigmaFan 0 V (ESTD V) v w)
        = (hypermapOfFan 0 V (ESTD V) hfan).faceMap
            ((hypermapOfFan 0 V (ESTD V) hfan).nodeMap
              (v, inverse1SigmaFan 0 V (ESTD V) v w)) := rfl
    have hN : (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfan)).nodeMap
        (v, inverse1SigmaFan 0 V (ESTD V) v w)
        = (hypermapOfFan 0 V (ESTD V) hfan).nodeMap.symm
            (v, inverse1SigmaFan 0 V (ESTD V) v w) := rfl
    have hF : (oppositeHypermap (hypermapOfFan 0 V (ESTD V) hfan)).faceMap
        (v, inverse1SigmaFan 0 V (ESTD V) v w)
        = (hypermapOfFan 0 V (ESTD V) hfan).faceMap.symm
            (v, inverse1SigmaFan 0 V (ESTD V) v w) := rfl
    rw [hxvw]
    refine ⟨?_, ?_, ?_⟩
    · -- edge：两面皆化至 (w, inv1_w v)
      rw [evalEdgeHypermapOfFan hfan' hd1]
      rw [show isoMapFanNeg V (ESTD V) ((-v, -w).2, (-v, -w).1)
          = isoMapFanNeg V (ESTD V) (-w, -v) from rfl]
      rw [isoMapFanNeg_neg (v := v) (w := w), hL,
        evalNodeHypermapOfFan hfan (by exact hpE),
        evalFaceHypermapOfFan hfan (by exact hσpE), hσp,
        isoMapFanNeg_neg (v := w) (w := v)]
    · -- node：σ'-镜像共轭
      rw [isoMapFanNeg_neg (v := v) (w := w), evalNodeHypermapOfFan hfan' hd1,
        sigmaFanNegESTD hE'img (sigmaFanNeg hfan hfanI hwE),
        isoMapFanNeg_neg (v := v) (w := inverse1SigmaFan 0 V (ESTD V) v w), hN,
        evalNodeSymmHypermapOfFan hfan (by exact hpE)]
    · -- face：inv1'-镜像共轭
      rw [isoMapFanNeg_neg (v := v) (w := w), evalFaceHypermapOfFan hfan' hd1]
      simp only [neg_neg]
      rw [inv1FanNegESTD hE'img (inv1FanNeg hfan hfanI hwE'),
        isoMapFanNeg_neg (v := w) (w := sigmaFan 0 V (ESTD V) w v), hF,
        evalFaceSymmHypermapOfFan hfan (by exact hpE), hσp,
        (INVERSE1_SIGMA_FAN (x := 0) (V := V) (E := ESTD V) (v := w) hfan).2.2 v hwE']
/-- **接口 → 真证明（2026-10-12 A2 填证 lane）**：HOL
`Asfutbf.contravening_negative`（ASFUTBF.hl:699）。前五数据合取项由 §2c.5
私件直接装配；第 6/7 合取项（`surroundedNode` 镜像链）经 §2c.7 kit：
fan 结构三件（`contraveningFan` / `ContraFan.contraveningFanTl` 于负号像 /
`CTVTAQA` + `ECTC ⊆ ESTD` 得 ECTC-fan，即 HOL CKQOWSA/ESTD_FAN_NEG/
ECTC_FAN_NEG/UBHDEUU2 四步）+ `surroundedNodeImageNeg`（σ_neg = −σ-前驱，
`azimMirror` 夹出）。 -/
theorem contraveningNegative (V : Set V3) (hc : Contravening V) :
    Contravening ((fun v => -v) '' V) := by
  have hfanE : FAN 0 V (ESTD V) := contraveningFan V hc
  have hVne : V ≠ ∅ := by
    have hcard := hc.2.2.2.2.1
    rintro rfl
    simp at hcard
  have hV'ne : ((fun v : V3 => -v) '' V) ≠ ∅ := by
    intro hcon
    apply hVne
    refine Set.eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
    have hx' : -x ∈ ((fun v : V3 => -v) '' V) := ⟨x, hx, rfl⟩
    rw [hcon] at hx'
    simp at hx'
  have hESTD' : ESTD ((fun v : V3 => -v) '' V)
      = (fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ESTD V) := estdNegative V
  have hECTC' : ECTC ((fun v : V3 => -v) '' V)
      = (fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ECTC V) := ectrNegative V
  have hfanE'' : FAN 0 ((fun v : V3 => -v) '' V) (ESTD ((fun v : V3 => -v) '' V)) :=
    ContraFan.contraveningFanTl _ (packingNegative hc.1) (ballAnnulusNegative hc.2.1) hV'ne
  rw [hESTD'] at hfanE''
  have hECTCsub : ECTC V ⊆ ESTD V := by
    intro e he
    obtain ⟨u, w, rfl, hu, hw, hne, hdist⟩ := he
    exact ⟨u, w, rfl, hu, hw, hne, by rw [hdist]; norm_num [ContraFan.two_h0]⟩
  have hfanC : FAN 0 V (ECTC V) := CTVTAQA hfanE hECTCsub
  have hfanC' : FAN 0 ((fun v : V3 => -v) '' V)
      ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ECTC V)) := by
    have hsub : ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ECTC V)) ⊆
        ((fun e : Set V3 => (fun u : V3 => -u) '' e) '' (ESTD V)) := by
      intro e he
      obtain ⟨e₀, he₀, rfl⟩ := he
      exact ⟨e₀, hECTCsub he₀, rfl⟩
    exact CTVTAQA hfanE'' hsub
  refine ⟨packingNegative hc.1, ballAnnulusNegative hc.2.1, ?_, scriptLMaxNegative V hc.2.2.2.1,
    ?_, ?_, ?_⟩
  · rw [scriptLNegative V]
    exact hc.2.2.1
  · rw [cardNegative V]
    exact hc.2.2.2.2.1
  · intro u hu
    obtain ⟨v, hv, huv⟩ := hu
    have huv' : u = -v := by simpa using huv.symm
    subst huv'
    rw [hESTD']
    exact surroundedNodeImageNeg hv hfanE hfanE'' (hc.2.2.2.2.2.1 v hv)
  · intro u hu
    obtain ⟨v, hv, huv⟩ := hu
    have huv' : u = -v := by simpa using huv.symm
    subst huv'
    rcases hc.2.2.2.2.2.2 v hv with hs | hn2
    · left
      rw [hECTC']
      exact surroundedNodeImageNeg hv hfanC hfanC' hs
    · right
      rw [norm_neg]
      exact hn2


end Kepler.Assembly
