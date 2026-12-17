module

public import Kepler.Text.Local.TameLp.RestrictedCycle

@[expose] public section

/-!
# Restricted Hypermap `Dih2k` Structure (`DIH_K_HYP_E_PRIME`)

Dihedral hypermap structure on the restricted face-cycle fan `(vPrime, ePrime)`
ported from Flyspeck `LVDUCXU.hl` (`DIH_K_HYP_E_PRIME`):
* Orbit structure, predecessor formulas, and swap commutation on the restricted
  hypermap `H'`.
* `HasOrders` proofs for edge (order 2), node (order 2), and face (order `k`).
* Capstone `yk9_Dih2k : Dih2k (hypermapOfFan 0 vPrime ePrime hfan') f.ncard`.
-/

namespace Kepler.Text.TameLp

open Kepler.Geom
open Kepler.Text.Fan
open Classical

variable {V : Set V3} {E : Set (Set V3)} {x : V3}

/-! ## 1. Orbit Structure and `HasOrders` for the Restricted Hypermap `H'` -/

variable {V : Set V3} {E : Set (Set V3)}

/-- N′ 上 invFun(ext σ′) 的显式值 = σ′（σ′ 二元交换 + ext-on-N +
yk7_invFun_eq_of_apply 值形式）。 -/
private theorem yk8_invFun_eq_sigmaPrime (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (v : V3) (hv : v ∈ vPrime_p2 V f) (u : V3)
    (hu : u ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f)) :
    inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u
      = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u := by
  obtain ⟨hσne, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' v hv u hu
  have hperm := permutes_sigma_fan hfan' hu
  have hmem : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u
      ∈ setOfEdge v (vPrime_p2 V f) (ePrime_p2 E f) := sigma_fan_in_setOfEdge hfan' hu
  have hext : extensionSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v
      (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) v u) = u := by
    rw [extensionSigmaFan, if_neg (not_not.mpr hmem)]
    exact hσσ
  exact yk7_invFun_eq_of_apply hperm.1 hperm.2.1 hperm.2.2 hmem hu hext

/-- 受限 dart 的面 Map 值（dart1′ 上）。 -/
private theorem yk8_HfaceMap_val (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      = (d.2, inverseSigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.2 d.1) := by
  rw [yk2_apply_faceMap hfan' d, if_pos hd]
  rfl

/-- 受限 dart 的 node Map 值（dart1′ 上）。 -/
private theorem yk8_HnodeMap_val (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      = (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2) := by
  rw [yk2_apply_nodeMap hfan' d, if_pos hd]
  rfl

/-- **checkpoint 3 前置②**：受限 node Map 在面轨道上的像 = swap 像
（nodeMap(f d) = swap(f′⁻¹ d) 双向；单圈性 + 2 < ncard f）。 -/
private theorem yk8_nodePrime_image_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    (fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) '' f
      = (fun d : V3 × V3 => (d.2, d.1)) '' f := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have hbE : ({b.1, b.2} : Set V3) ∈ E := hb
    have hbf : (b.1, b.2) ∈ f := by
      have h0 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
      exact hf ▸ h0
    exact Set.mem_setOf_eq.mpr ⟨b.1, b.2, rfl, hbE, hbf⟩
  have hf' : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hf' ▸ hz, fun hz => hf'.symm ▸ hz⟩
  -- 面轨道 dart 落在 dart1′
  have hsub1 : ∀ d ∈ f, d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := fun d hd =>
    yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff' d).mp hd)
  have hfclosure : ∀ d ∈ f, (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d ∈ f := by
    intro d hd
    exact (hiff' _).mpr (yk2_faceOrbit_closure hfan' ((hiff' d).mp hd))
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun d hd => ?_)
    (Set.image_subset_iff.2 fun y hy => ?_)
  · -- ⊆：nodeMap d = swap(faceMap⁻¹ d)（前驱第一分量 = σ′ 后继）
    have hd1 := hsub1 d hd
    have hvN : d.2 ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) :=
      (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2 hfan').mp hd1
    have hvV : d.1 ∈ vPrime_p2 V f := ⟨(yk2_dart_fst_snd_mem_V hfan
      (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hd))).1, ⟨d.2, hf ▸ hd⟩⟩
    have hsym := yk8_symm_snd hfan' b hbb f hf' hd
    have hsym1 := hsub1 _ hsym.1
    have hfaceEq : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d) = d :=
      Equiv.apply_symm_apply _ _
    rw [yk8_HfaceMap_val hfan' (hsub1 _ hsym.1), hsym.2] at hfaceEq
    -- hfaceEq : (d.1, invFun-ext(σ′_{d.1}) (symm d).1) = d
    have hprod := congrArg Prod.snd hfaceEq
    -- invFun-ext(σ′_{d.1}) (symm d).1 = d.2
    have hzN : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1
        ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
      refine (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1 hfan').mp ?_
      have h2 : ({((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
            (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1,
            ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
              (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).2} : Set V3)
          ∈ ePrime_p2 E f := hsub1 _ hsym.1
      rw [Set.pair_comm, hsym.2] at h2
      exact h2
    have hvalZ := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' d.1 hvV
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1 hzN
    -- hprod 经右逆值化：σFan d.1 ((symm d).1) = d.2；与 σ′ 对合夹出 (symm d).1 = σFan d.1 d.2
    have hprod2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
        (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1) = d.2 := by
      rw [← hvalZ]; exact hprod
    have hswapd2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
        (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2) = d.2 :=
      (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvV d.2 hvN).2
    have hN1 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2
        ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := sigma_fan_in_setOfEdge hfan' hvN
    have hkey : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2
        = (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1) :=
      mono_sigma_fan hfan' hN1 hzN (hswapd2.trans hprod2.symm)
    refine ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d, hsym.1, ?_⟩
    show (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).2,
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm d).1)
        = (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
    rw [hsym.2, ← hkey, yk8_HnodeMap_val hfan' hd1]
  · -- ⊇：swap y = nodeMap(faceMap y)（σ′∘invFun-ext 右逆于 N′）
    have hy1 := hsub1 y hy
    have hyV : y.2 ∈ vPrime_p2 V f := by
      rw [hf]
      exact yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)
    have hyN : y.1 ∈ setOfEdge y.2 (vPrime_p2 V f) (ePrime_p2 E f) := by
      refine (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1 hfan').mp ?_
      rw [Set.pair_comm]
      exact hy1
    have hinv := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN
    have hσσ : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2
        (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1) = y.1 :=
      (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.2 hyV y.1 hyN).2
    have hcl := hfclosure y hy
    have hcl1 := hsub1 _ hcl
    have h2 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y
        = (y.2, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.2 y.1) := by
      rw [yk8_HfaceMap_val hfan' hy1, hinv]
    refine ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y, hcl, ?_⟩
    show (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y) = (y.2, y.1)
    rw [yk8_HnodeMap_val hfan' hcl1, h2, hσσ]

/-! ### 1b. Predecessors, Swap Commutation, and `Dih2k` Preparation -/

/-- 受限面轨道 dart 的前驱第一分量 = σ′ 后继（单圈性 + 2 < ncard f）。 -/
private theorem yk8_symm_fst_eq (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1
      = sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have hbE : ({b.1, b.2} : Set V3) ∈ E := hb
    have hbf : (b.1, b.2) ∈ f := by
      have h0 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
      exact hf ▸ h0
    exact Set.mem_setOf_eq.mpr ⟨b.1, b.2, rfl, hbE, hbf⟩
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hfe ▸ hz, fun hz => hfe.symm ▸ hz⟩
  have hy1 : y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff' y).mp hy)
  have hyV : y.2 ∈ vPrime_p2 V f := by
    rw [hf]
    exact yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)
  have hyN1 : y.2 ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) :=
    (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hvY : y.1 ∈ vPrime_p2 V f :=
    ⟨(yk2_dart_fst_snd_mem_V hfan (yk2_faceOrbit_subset_dart1 hfan b hb (hf ▸ hy))).1,
      ⟨y.2, hf ▸ hy⟩⟩
  have hsym1 : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y)
      ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    yk2_faceOrbit_subset_dart1 hfan' b hbb
      (yk2_faceOrbit_symm_closure hfan' ((hiff' y).mp hy))
  have hsy2 : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2 = y.1 :=
    (yk8_symm_snd hfan' b hbb f hfe hy).2
  have hzN : ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1
      ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
    refine (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1 hfan').mp ?_
    have h2 : ({((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1,
          ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
            (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2} : Set V3)
        ∈ ePrime_p2 E f := hsym1
    rw [hsy2, Set.pair_comm] at h2
    exact h2
  have hvalY := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1 hvY
    ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1 hzN
  have hfaceEq : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y) = y :=
    Equiv.apply_symm_apply _ _
  rw [yk8_HfaceMap_val hfan' hsym1, hsy2, hvalY] at hfaceEq
  -- hfaceEq : (y.1, σFan y.1 ((symm y).1)) = y
  have hsnd : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
      (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1) = y.2 :=
    congrArg Prod.snd hfaceEq
  have hswap2 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1
      (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2) = y.2 :=
    (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' y.1 hvY y.2 hyN1).2
  have hN1 : sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2
      ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) := sigma_fan_in_setOfEdge hfan' hyN1
  exact mono_sigma_fan hfan' hzN hN1 (hsnd.trans hswap2.symm)

/-- 交换关系（面轨道上）：faceMap′(swap y) = swap(faceMap′⁻¹ y)。 -/
private theorem yk8_comm_swap (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((fun z : V3 × V3 => (z.2, z.1)) y)
      = (fun z : V3 × V3 => (z.2, z.1))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y) := by
  have hy1 : y ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := by
    have h0 : y ∈ yk2_faceOrbit 0 V E hfan b := hf ▸ hy
    have h1 := yk2_face_dart_mem_ePrime hfan b hb h0
    rw [← hf] at h1
    exact h1
  have hswapd : ((fun z : V3 × V3 => (z.2, z.1)) y)
      ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := yk2_mem_dart1_pair_comm hy1
  have hyN1 : y.2 ∈ setOfEdge y.1 (vPrime_p2 V f) (ePrime_p2 E f) :=
    (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) y.1 y.2 hfan').mp hy1
  have hval := yk8_invFun_eq_sigmaPrime hfan hconf hV b hb f hf hk hfan' y.1
    (by
      rw [hf]
      exact yk2_face_fst_mem_vPrime hfan b hb (hf ▸ hy)) y.2 hyN1
  have hsfst := yk8_symm_fst_eq hfan hconf hV b hb f hf hk hfan' hy
  show (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((fun z : V3 × V3 => (z.2, z.1)) y)
      = (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2,
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).1)
  rw [yk8_HfaceMap_val hfan' hswapd,
    show ((fun z : V3 × V3 => (z.2, z.1)) y).2 = y.1 from rfl, hval,
    show ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm y).2 = y.1 from
      (yk8_symm_snd hfan' b
        (by
          have h1 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
          have h0 := yk2_face_dart_mem_ePrime hfan b hb h1
          exact hf ▸ h0) f
        (yk7_FF_eq_faceOrbit hfan b hb f hf).symm hy).2,
    hsfst]

/-! Bookkeeping steps closed in Section 2 below (`HasOrders` for edge, node, and face). -/

/-! ## 2. `Dih2k` Capstone Assembly (`DIH_K_HYP_E_PRIME`, `LVDUCXU.hl`:2086) -/

/-- 基 dart b 的落位簿记：b ∈ 受限 dart1、(b.1, b.2) ∈ f、b.1 ∈ vPrime、
b.2 ∈ 受限邻集（①② 的共同前置）。 -/
theorem yk9_base_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
      ∧ (b.1, b.2) ∈ f
      ∧ b.1 ∈ vPrime_p2 V f
      ∧ b.2 ∈ setOfEdge b.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbE : ({b.1, b.2} : Set V3) ∈ E := hb
  have hbf : (b.1, b.2) ∈ f := by
    have h0 : b ∈ yk2_faceOrbit 0 V E hfan b := mem_orbitMap_self _ _
    exact hf ▸ h0
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    Set.mem_setOf_eq.mpr ⟨b.1, b.2, rfl, hbE, hbf⟩
  have hbV := yk2_dart_fst_snd_mem_V hfan hb
  refine ⟨hbb, hbf, ⟨hbV.1, ⟨b.2, hbf⟩⟩, ?_⟩
  exact (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2 hfan').mp hbb

/-- 受限 dart 的两端落位：d ∈ dart1′ → d.1 ∈ vPrime ∧ d.2 ∈ setOfEdge d.1 V′ E′
（② 的 σ′-前提；第一支经面轨道两端簿记，第二支经 swap-分支）。 -/
private theorem yk9_dart1_ctx (hfan : FAN 0 V E)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    d.1 ∈ vPrime_p2 V f ∧ d.2 ∈ setOfEdge d.1 (vPrime_p2 V f) (ePrime_p2 E f) := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk9_base_ctx hfan b hb f hf hfan').1
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  refine ⟨?_, (properties_of_setOfEdge_fan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2
    hfan').mp hd⟩
  have hd2 : d ∈ f ∪ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
    rw [← hU]
    exact hd
  rcases hd2 with hdm | ⟨y, hy, hdy⟩
  · exact (yk2_dart_fst_snd_mem_V hfan' hd).1
  · rw [hf, ← hdy]
    exact yk2_face_snd_mem_vPrime hfan b hb (hf ▸ hy)

/-- 件① HasOrders edge 2：e′² = 1（edgeMap 对合）且 e′ ≠ 1（基 dart 非对角：
e′ b = (b.2, b.1) ≠ b 由单圈性对角-排除 yk8_fst_ne_snd）。 -/
private theorem yk9_edge_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (@Hypermap.edgeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) 2 := by
  obtain ⟨hbb, hbf, -, -⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨?_, ?_⟩
  · intro i h0i hik
    have hi : i = 1 := by omega
    rw [hi, pow_one]
    intro hcon
    have hap : (@Hypermap.edgeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = (b.2, b.1) := by
      rw [yk2_apply_edgeMap hfan' b, if_pos hbb]
      rfl
    have h1 : b = (b.2, b.1) := by
      rw [← hap, hcon]
      exact (Equiv.Perm.one_apply b).symm
    exact (yk8_fst_ne_snd hfan hconf hV b hb f hf hk b hbf)
      (congrArg Prod.snd h1.symm)
  · rw [pow_two]
    exact yk2_edgeMap_involutive hfan'

/-- 件② 主步：n′(n′ d) = d（d ∈ 受限 dart1；中间 dart 留域经
nodeMap_permutes 白给，两次 HnodeMap_val + σ′ 对合）。 -/
private theorem yk9_node_sq_apply (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {d : V3 × V3} (hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)) :
    (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = d := by
  have hN' := @Hypermap.nodeMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  have hdarts : d ∈ @Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') :=
    (yk2_mem_darts_iff hfan' d).mpr hd
  have hdn : (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk2_mem_darts_iff hfan' _).mp (PermutesOn.apply_mem hN' hdarts)
  obtain ⟨hvN, hdN⟩ := yk9_dart1_ctx hfan b hb f hf hfan' hd
  obtain ⟨-, hσσ⟩ := yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' d.1 hvN d.2 hdN
  rw [yk8_HnodeMap_val hfan' hdn, yk8_HnodeMap_val hfan' hd]
  show (d.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1
    (sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) d.1 d.2)) = d
  rw [hσσ]

/-- 件② HasOrders node 2：n′² = 1（平方件）且 n′ ≠ 1（n′ b =
(b.1, σ′ b.1 b.2) ≠ b ⟸ σ′ 非平凡）。 -/
private theorem yk9_node_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) 2 := by
  obtain ⟨hbb, -, hb1v, hb2N⟩ := yk9_base_ctx hfan b hb f hf hfan'
  refine ⟨?_, Equiv.Perm.ext fun d => ?_⟩
  · intro i h0i hik
    have hi : i = 1 := by omega
    rw [hi, pow_one]
    intro hcon
    have hap := yk8_HnodeMap_val hfan' hbb
    have h1 : b = (b.1, sigmaFan 0 (vPrime_p2 V f) (ePrime_p2 E f) b.1 b.2) := by
      rw [← hap, hcon]
      exact (Equiv.Perm.one_apply b).symm
    exact (yk8_sigmaPrime_swap hfan hconf hV b hb f hf hk hfan' b.1 hb1v b.2 hb2N).1
      (congrArg Prod.snd h1.symm)
  · show (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · exact yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan' hd
    · rw [yk2_apply_nodeMap hfan' d, if_neg hd]
      rw [yk2_apply_nodeMap hfan' d, if_neg hd]

/-- 抽象望远镜：sw∘fc = fc⁻¹∘sw 于 fc-封闭集 f 上时
sw(fc^j y) = fc⁻ʲ(sw y)（任意置换 fc 与映射 sw）。 -/
private theorem yk9_iterate_swap_abstract {α : Type*} [DecidableEq α]
    {fc : Equiv.Perm α} {f : Set α} {sw : α → α} {y : α}
    (hy : y ∈ f) (hcl : ∀ z ∈ f, fc z ∈ f)
    (hcomm : ∀ z ∈ f, sw (fc z) = fc.symm (sw z)) (j : ℕ) :
    sw ((fc ^ j) y) = (fc.symm ^ j) (sw y) := by
  have hmem : ∀ m : ℕ, (fc ^ m) y ∈ f := by
    intro m
    induction m with
    | zero => exact hy
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hcl _ ih
  induction j with
  | zero => simp
  | succ m ih =>
    calc sw ((fc ^ (m + 1)) y) = sw (fc ((fc ^ m) y)) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
      _ = fc.symm (sw ((fc ^ m) y)) := hcomm _ (hmem m)
      _ = (fc.symm ^ (m + 1)) (sw y) := by
          rw [pow_succ', Equiv.Perm.mul_apply, ih]

/-- ③ 主步（望远镜）：swap(fc^j y) = fc⁻ʲ(swap y)（y ∈ f；交换关系
yk8_comm_swap 在 fc z 处的换位形）。 -/
private theorem yk9_face_swap_iterate (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) (j : ℕ) :
    ((fun z : V3 × V3 => (z.2, z.1))
        (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) ^ j) y)
      = (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm ^ j)
        ((fun z : V3 × V3 => (z.2, z.1)) y))) := by
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f)
      (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hfe ▸ hz, fun hz => hfe.symm ▸ hz⟩
  have hcl : ∀ z ∈ f, (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z ∈ f := fun z hz =>
    (hiff' _).mpr (yk2_faceOrbit_closure hfan' ((hiff' z).mp hz))
  have hcomm : ∀ z ∈ f, ((fun t : V3 × V3 => (t.2, t.1))
        ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z))
      = (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm
        ((fun t : V3 × V3 => (t.2, t.1)) z) := by
    intro z hz
    have h1 := yk8_comm_swap hfan hconf hV b hb f hf hk hfan'
      (hcl z hz)
    apply Equiv.injective
    rw [h1, Equiv.apply_symm_apply]
    rw [show (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm
      ((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z) = z from
      Equiv.apply_symm_apply _ z]
  exact yk9_iterate_swap_abstract (fc := @Hypermap.faceMap (V3 × V3)
    (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) (f := f)
    (sw := fun z : V3 × V3 => (z.2, z.1)) hy hcl hcomm j

/-- 件③ 受限面轨道的 swap 像 = 反向轨道：orbit′(swap y) = swap″f（y ∈ f）。
⊆ 走 swap″f 的 fc-封闭性（交换关系 + yk8_symm_snd 前驱回 f）；
⊇ 走望远镜 + PermutesOn.orbitMap_symm。 -/
private theorem yk9_orbit_swap_image (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    {y : V3 × V3} (hy : y ∈ f) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((fun z : V3 × V3 => (z.2, z.1)) y)
      = (fun z : V3 × V3 => (z.2, z.1)) '' f := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hP := @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  refine Set.Subset.antisymm ?_ ?_
  · -- ⊆：swap″f fc-封闭 + swap y ∈ swap″f
    have hmem0 : ((fun z : V3 × V3 => (z.2, z.1)) y)
        ∈ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := ⟨y, hy, rfl⟩
    have hcl' : ∀ d ∈ ((fun z : V3 × V3 => (z.2, z.1)) '' f),
        (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
          ∈ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
      rintro d ⟨w, hw, rfl⟩
      have hs := yk8_symm_snd hfan' b hbb f hfe hw
      exact ⟨(@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm w, hs.1,
        (yk8_comm_swap hfan hconf hV b hb f hf hk hfan' hw).symm⟩
    intro z hz
    obtain ⟨n, hn⟩ := hz
    rw [← hn]
    exact yk2_orbit_subset_of_closed hmem0 hcl' n
  · -- ⊇：swap(fc^m y) = fc⁻ᵐ(swap y) ∈ orbit fc⁻¹ = orbit fc
    have h2 : y ∈ yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
      hfe ▸ hy
    have horbY : orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y = f := by
      have h3 : orbitMap (@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y
          = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
        orbitMap_eq_of_mem hP h2
      rw [← hfe] at h3
      exact h3
    have hsymm := PermutesOn.orbitMap_symm hP
      ((fun z : V3 × V3 => (z.2, z.1)) y)
    intro w hw
    obtain ⟨y', hy', hdy'⟩ := hw
    obtain ⟨m, hm⟩ : y' ∈ orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) y := by
      rw [horbY]
      exact hy'
    rw [← hdy', ← hm, yk9_face_swap_iterate hfan hconf hV b hb f hf hk hfan' hy m]
    rw [← hsymm]
    exact pow_apply_mem_orbitMap
      (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')).symm m
      ((fun z : V3 × V3 => (z.2, z.1)) y)

/-- 件④ HasOrders face k：f′^k = 1（d ∈ f 走 pow_ncard 于 orbit = f；
d ∈ swap″f 走 ③ + yk8_swap_image_ncard；d ∉ dart1′ 走恒等）且
f′^i ≠ 1（0 < i < k；orbitMap_pow_inj 于 orbit′ b = f）。 -/
private theorem yk9_face_hasOrders (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    HasOrders (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) f.ncard := by
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hP := @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  have horbb : orbitMap (@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = f := hfe.symm
  refine ⟨?_, Equiv.Perm.ext fun d => ?_⟩
  · intro i h0i hik hcon
    have hnc : i < (orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b).ncard := by
      rw [horbb]
      exact hik
    exact orbitMap_pow_inj hP (x := b) (a := 0) (b := i) h0i hnc
      (by rw [hcon]; simp)
  · show (((@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) ^ f.ncard) d) = d
    by_cases hd : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f)
    · have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
      have hdU : d ∈ f ∪ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
        rw [← hU]
        exact hd
      rcases hdU with hdm | ⟨y, hy, hdy⟩
      · have hdb : d ∈ orbitMap (@Hypermap.faceMap (V3 × V3)
            (fun a b' => instDecidableEqProd a b')
            (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b := by
          rw [horbb]
          exact hdm
        have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP d
        rwa [orbitMap_eq_of_mem hP hdb, horbb] at hpow
      · have hnc : (orbitMap (@Hypermap.faceMap (V3 × V3)
              (fun a b' => instDecidableEqProd a b')
              (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
              ((fun z : V3 × V3 => (z.2, z.1)) y)).ncard = f.ncard := by
          rw [yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy,
            yk8_swap_image_ncard]
        have hpow := PermutesOn.pow_ncard_orbitMap_apply_self hP
          ((fun z : V3 × V3 => (z.2, z.1)) y)
        rwa [hnc, hdy] at hpow
    · have h1 : (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d = d := by
        rw [yk2_apply_faceMap hfan' d, if_neg hd]
      have hrec : ∀ n : ℕ, ((@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) ^ n) d = d := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, h1, ih]
      exact hrec _

/-- 合取二 swap 侧：n′″swap″f = f（n′″f = swap″f 平方回卷经 n′² = 1）。 -/
private theorem yk9_nodePrime_image_swapImage (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)
      '' ((fun z : V3 × V3 => (z.2, z.1)) '' f)) = f := by
  have hbb : b ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk9_base_ctx hfan b hb f hf hfan').1
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hiff' : ∀ z : V3 × V3, z ∈ f ↔ z ∈ yk2_faceOrbit 0 (vPrime_p2 V f)
      (ePrime_p2 E f) hfan' b :=
    fun z => ⟨fun hz => hfe ▸ hz, fun hz => hfe.symm ▸ hz⟩
  have hsq : ∀ d ∈ f, (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
      ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = d := by
    intro d hd
    exact yk9_node_sq_apply hfan hconf hV b hb f hf hk hfan'
      (yk2_faceOrbit_subset_dart1 hfan' b hbb ((hiff' d).mp hd))
  have himg : ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)
      '' ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) '' f))
      = ((fun d : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)) '' f) :=
    Set.image_image _ _ _
  rw [← yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', himg]
  ext z
  constructor
  · rintro ⟨d, hd, hrfl⟩
    have hrfl' : (@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan'))
        ((@Hypermap.nodeMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d) = z := hrfl
    rw [← hrfl', hsq d hd]
    exact hd
  · intro hz
    exact ⟨z, hz, hsq z hz⟩

/-- 合取二：受限 dart 的 face-轨道 ∪ 其 node-像 = 全 dart 集（Dih2k 第二合取；
d ∈ f 支 yk8_nodePrime_image_swap + dart1 分解；d ∈ swap″f 支 ③ +
yk9_nodePrime_image_swapImage）。 -/
private theorem yk9_dih2k_union (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f))
    (d : V3 × V3) (hd : d ∈ @Hypermap.darts (V3 × V3)
      (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) :
    orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
      ∪ ((fun z : V3 × V3 => (@Hypermap.nodeMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) z)
        '' orbitMap (@Hypermap.faceMap (V3 × V3) (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d)
      = (↑(@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) : Set (V3 × V3)) := by
  have hfe : f = yk2_faceOrbit 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan' b :=
    (yk7_FF_eq_faceOrbit hfan b hb f hf).symm
  have hP := @Hypermap.faceMap_permutes (V3 × V3) (fun a b' => instDecidableEqProd a b')
    (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')
  have horbb : orbitMap (@Hypermap.faceMap (V3 × V3)
      (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b = f := hfe.symm
  have hU := yk2_dart1_ePrime_eq_union_swap hfan b hb f hf
  have hdarts : (↑(@Hypermap.darts (V3 × V3) (fun a b' => instDecidableEqProd a b')
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) : Set (V3 × V3))
      = dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) := yk2_darts_coe hfan'
  have hd1 : d ∈ dart1OfFan (vPrime_p2 V f) (ePrime_p2 E f) :=
    (yk2_mem_darts_iff hfan' d).mp hd
  by_cases hdm : d ∈ f
  · have hdb : d ∈ orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) b := by
      rw [horbb]
      exact hdm
    have horb : orbitMap (@Hypermap.faceMap (V3 × V3)
        (fun a b' => instDecidableEqProd a b')
        (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d = f := by
      rw [orbitMap_eq_of_mem hP hdb, horbb]
    rw [horb, yk8_nodePrime_image_swap hfan hconf hV b hb f hf hk hfan', hdarts, ← hU]
  · have hdU : d ∈ f ∪ ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
      rw [← hU]
      exact hd1
    rcases hdU with h2 | ⟨y, hy, hdy⟩
    · exact absurd h2 hdm
    · have horb : orbitMap (@Hypermap.faceMap (V3 × V3)
          (fun a b' => instDecidableEqProd a b')
          (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan')) d
          = ((fun z : V3 × V3 => (z.2, z.1)) '' f) := by
        rw [← hdy]
        exact yk9_orbit_swap_image hfan hconf hV b hb f hf hk hfan' hy
      rw [horb, yk9_nodePrime_image_swapImage hfan hconf hV b hb f hf hk hfan',
        Set.union_comm _ f, hdarts, ← hU]

/-- 帽石：checkpoint 3 · Dih2k（HOL DIH_K_HYP_E_PRIME；9j.4 NEEDS ①-④ 消账）。
card = 2k（yk8_Hdarts_card）+ 合取二（yk9_dih2k_union）+ HasOrders
face k（yk9_face_hasOrders）/ edge 2（yk9_edge_hasOrders）/
node 2（yk9_node_hasOrders）。 -/
theorem yk9_Dih2k (hfan : FAN 0 V E)
    (hconf : conformingFan 0 V E hfan) (hV : V.Finite)
    (b : V3 × V3) (hb : b ∈ dart1OfFan V E) (f : Set (V3 × V3))
    (hf : f = yk2_faceOrbit 0 V E hfan b) (hk : 2 < f.ncard)
    (hfan' : FAN 0 (vPrime_p2 V f) (ePrime_p2 E f)) :
    @Dih2k (V3 × V3) (fun a b => instDecidableEqProd a b)
      (hypermapOfFan 0 (vPrime_p2 V f) (ePrime_p2 E f) hfan') f.ncard := by
  refine ⟨yk8_Hdarts_card hfan hconf hV b hb f hf hk hfan', ?_, ?_, ?_, ?_⟩
  · intro d hd
    exact yk9_dih2k_union hfan hconf hV b hb f hf hk hfan' d hd
  · exact yk9_face_hasOrders hfan hconf hV b hb f hf hk hfan'
  · exact yk9_edge_hasOrders hfan hconf hV b hb f hf hk hfan'
  · exact yk9_node_hasOrders hfan hconf hV b hb f hf hk hfan'


end Kepler.Text.TameLp
