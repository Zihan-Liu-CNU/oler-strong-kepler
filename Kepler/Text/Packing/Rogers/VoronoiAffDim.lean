module

public import Kepler.Text.Packing.PackDefs.DuunhorOapvion
public import Kepler.Text.Packing.Voronoi.OmegaList
public import Kepler.Text.Fan.Polytope
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.NAry
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Set.Operations
public import Mathlib.Data.SetLike.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Kepler.Text.Packing.Rogers.VoronoiFacets
public import Kepler.Text.Packing.Rogers.RogersCover

@[expose] public section

/-!
# Rogers Simplices: Voronoi Affine Dimension `MHFTTZN1..4` and Base Angle Cases (`Rogers.hl`, Part 1C)

Port of Flyspeck `packing/Rogers.hl` (lines 4050–5365):
* Affine dimension of `barV` point sets and Voronoi lists (`MHFTTZN_lemma`,
  `MHFTTZN_lemma2`, `MHFTTZN1`, `MHFTTZN2`, `MHFTTZN3`, `MHFTTZN4`).
* Obtuse-angle arc/angle criteria and 1–2 point circumcenter base cases
  (`ARCV_GT_PI2`, `XYOFCGX_1`, `CIRCUMCENTER_2`, `XYOFCGX_2`, `ANGLE_GT_PI2`,
  `AZIM_COMPL_EXT`, `AZIM_EQ_SYM`).
-/

set_option maxHeartbeats 5000000

namespace Kepler.Text

open Kepler.Geom Set Classical EuclideanGeometry

/-- Dot product as ℝ-linear map (inline copy of the private `dotRight`). -/
private def p6dot (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' x y := by
    show a.ofLp ⬝ᵥ (x.ofLp + y.ofLp) = a.ofLp ⬝ᵥ x.ofLp + a.ofLp ⬝ᵥ y.ofLp
    exact dotProduct_add a.ofLp x.ofLp y.ofLp
  map_smul' r x := by
    show a.ofLp ⬝ᵥ (r • x.ofLp) = (RingHom.id ℝ) r • (a.ofLp ⬝ᵥ x.ofLp)
    rw [dotProduct_smul]
    simp

private theorem p6dot_apply (a x : V3) : p6dot a x = a ⬝ᵥ x := rfl

private theorem p6_dot_sub_r (a x y : V3) : (x - y) ⬝ᵥ a = x ⬝ᵥ a - y ⬝ᵥ a :=
  sub_dotProduct x.ofLp y.ofLp a.ofLp

private theorem p6_dot_sub_l (a x y : V3) : a ⬝ᵥ (x - y) = a ⬝ᵥ x - a ⬝ᵥ y :=
  dotProduct_sub a.ofLp x.ofLp y.ofLp

private theorem p6_dot_sub_l_vsub (a x y : V3) : a ⬝ᵥ (x -ᵥ y) = a ⬝ᵥ x - a ⬝ᵥ y :=
  p6_dot_sub_l a x y

private theorem p6_dot_add_l (a x y : V3) : a ⬝ᵥ (x + y) = a ⬝ᵥ x + a ⬝ᵥ y :=
  dotProduct_add a.ofLp x.ofLp y.ofLp

private theorem p6_dot_smul_l (a x : V3) (r : ℝ) : a ⬝ᵥ (r • x) = r * (a ⬝ᵥ x) := by
  show a.ofLp ⬝ᵥ (r • x.ofLp) = r * (a.ofLp ⬝ᵥ x.ofLp)
  rw [dotProduct_smul]; simp

private theorem p6_dot_smul_r (a x : V3) (r : ℝ) : (r • a) ⬝ᵥ x = r * (a ⬝ᵥ x) := by
  show (r • a).ofLp ⬝ᵥ x.ofLp = r * (a.ofLp ⬝ᵥ x.ofLp)
  rw [WithLp.ofLp_smul, dotProduct_comm, dotProduct_smul, dotProduct_comm]; simp

private theorem p6_dot_comm (a b : V3) : a ⬝ᵥ b = b ⬝ᵥ a :=
  dotProduct_comm a.ofLp b.ofLp

/-- Squared-distance expansion. -/
private theorem p6_dot_expand (x z : V3) :
    (x - z) ⬝ᵥ (x - z) = x ⬝ᵥ x - 2 * (x ⬝ᵥ z) + z ⬝ᵥ z := by
  have h1 : (x - z) ⬝ᵥ (x - z) = (x - z) ⬝ᵥ x - (x - z) ⬝ᵥ z :=
    dotProduct_sub (x - z).ofLp x.ofLp z.ofLp
  have h2 : (x - z) ⬝ᵥ x = x ⬝ᵥ x - z ⬝ᵥ x :=
    sub_dotProduct x.ofLp z.ofLp x.ofLp
  have h3 : (x - z) ⬝ᵥ z = x ⬝ᵥ z - z ⬝ᵥ z :=
    sub_dotProduct x.ofLp z.ofLp z.ofLp
  calc (x - z) ⬝ᵥ (x - z) = (x - z) ⬝ᵥ x - (x - z) ⬝ᵥ z := h1
    _ = (x ⬝ᵥ x - z ⬝ᵥ x) - (x ⬝ᵥ z - z ⬝ᵥ z) := by rw [h2, h3]
    _ = x ⬝ᵥ x - 2 * (x ⬝ᵥ z) + z ⬝ᵥ z := by rw [dotProduct_comm z x]; ring

/-- `bis u v` in hyperplane form (HOL `BIS_EQ_HYPERPLANE`). -/
private theorem p6_bis_dot (p q x : V3) :
    x ∈ bis p q ↔ 2 * ((q - p) ⬝ᵥ x) = q ⬝ᵥ q - p ⬝ᵥ p := by
  have hsq : dist x p ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ p) + p ⬝ᵥ p := by
    show ‖x - p‖ ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ p) + p ⬝ᵥ p
    rw [norm_sq_eq_dot]
    exact p6_dot_expand x p
  have hsq2 : dist x q ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ q) + q ⬝ᵥ q := by
    show ‖x - q‖ ^ 2 = x ⬝ᵥ x - 2 * (x ⬝ᵥ q) + q ⬝ᵥ q
    rw [norm_sq_eq_dot]
    exact p6_dot_expand x q
  have hsub : 2 * ((q - p) ⬝ᵥ x) = 2 * (x ⬝ᵥ q) - 2 * (x ⬝ᵥ p) := by
    rw [p6_dot_sub_r, dotProduct_comm q x, dotProduct_comm p x]
    ring
  constructor
  · intro h
    have hd : dist x p = dist x q := h
    have h2 : dist x p ^ 2 = dist x q ^ 2 := by rw [hd]
    rw [hsq, hsq2] at h2
    rw [hsub]
    linarith
  · intro h
    show dist x p = dist x q
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [hsq, hsq2]
    rw [hsub] at h
    linarith

/-- `bis u v` is affine (HOL `BIS_EQ_HYPERPLANE` + `AFFINE_HYPERPLANE`). -/
private theorem p6_bis_affspan (p q : V3) :
    (affineSpan ℝ (bis p q) : Set V3) = bis p q := by
  by_cases hpq : p = q
  · subst hpq
    have hb : bis p p = Set.univ := by
      ext x
      simp [bis]
    rw [hb, AffineSubspace.span_univ]
    rfl
  · have hcne : (2 : ℝ) • (q - p) ≠ 0 := by
      intro h0
      rcases smul_eq_zero.mp h0 with h2 | hqp
      · norm_num at h2
      · exact hpq (sub_eq_zero.mp hqp).symm
    have hcc : ((2 : ℝ) • (q - p)) ⬝ᵥ ((2 : ℝ) • (q - p)) ≠ 0 := by
      intro h
      have hz := dotProduct_self_eq_zero.1 h
      rw [WithLp.ofLp_eq_zero] at hz
      exact hcne hz
    have hcxdot : ∀ x : V3, ((2 : ℝ) • (q - p)) ⬝ᵥ x = 2 * ((q - p) ⬝ᵥ x) :=
      fun x => p6_dot_smul_r (q - p) x 2
    set c : V3 := (2 : ℝ) • (q - p) with hcdef
    set x0 : V3 := ((q ⬝ᵥ q - p ⬝ᵥ p) / (c ⬝ᵥ c)) • c with hx0def
    have hx0 : c ⬝ᵥ x0 = q ⬝ᵥ q - p ⬝ᵥ p := by
      have h1 : c ⬝ᵥ x0 = ((q ⬝ᵥ q - p ⬝ᵥ p) / (c ⬝ᵥ c)) * (c ⬝ᵥ c) :=
        p6_dot_smul_l c c ((q ⬝ᵥ q - p ⬝ᵥ p) / (c ⬝ᵥ c))
      rw [h1]
      exact div_mul_cancel₀ _ hcc
    have hmem : ∀ x : V3, x ∈ bis p q ↔
        x -ᵥ x0 ∈ LinearMap.ker (p6dot c) := by
      intro x
      rw [p6_bis_dot, LinearMap.mem_ker, p6dot_apply]
      constructor
      · intro h
        rw [p6_dot_sub_l_vsub, hx0, sub_eq_zero, hcxdot x]
        exact h
      · intro h
        rw [p6_dot_sub_l_vsub] at h
        rw [hx0] at h
        rw [sub_eq_zero] at h
        rw [hcxdot x] at h
        exact h
    have hW : bis p q = ↑(AffineSubspace.mk' x0 (LinearMap.ker (p6dot c))) := by
      ext x
      rw [hmem x, SetLike.mem_coe, AffineSubspace.mem_mk']
    rw [hW, AffineSubspace.affineSpan_coe]

/-- `affDim` of an affine hull (HOL `AFF_DIM_AFFINE_HULL`). -/
private theorem p6_affDim_affineSpan (s : Set V3) :
    affDim ((affineSpan ℝ s : Set V3)) = affDim s := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, affDim_empty, AffineSubspace.span_empty, AffineSubspace.bot_coe, affDim_empty]
  · have hne : s ≠ ∅ := Set.nonempty_iff_ne_empty.mp hs
    have hne2 : (affineSpan ℝ s : Set V3) ≠ ∅ := by
      intro h0
      exact hne (Set.subset_empty_iff.1 (h0 ▸ subset_affineSpan ℝ s))
    simp only [affDim, if_neg hne, if_neg hne2]
    rw [← AffineSubspace.direction_eq_vectorSpan (affineSpan ℝ s), direction_affineSpan]

/-- Equal affine dimension inside an affine set forces equal affine hulls
(HOL `AFF_DIM_EQ_AFFINE_HULL`). -/
private theorem p6_affspan_eq_of_dim (s t : Set V3) (hs : s.Nonempty) (hsub : s ⊆ t)
    (ht : (affineSpan ℝ t : Set V3) = t) (hd : affDim s = affDim t) :
    (affineSpan ℝ s : Set V3) = t := by
  have hle : affineSpan ℝ s ≤ affineSpan ℝ t := by
    refine affineSpan_le.2 ?_
    intro x hx
    have hxt : x ∈ t := hsub hx
    rw [← ht] at hxt
    exact hxt
  have hdirs : (affineSpan ℝ s).direction = (affineSpan ℝ t).direction := by
    rw [direction_affineSpan, direction_affineSpan]
    have hmono : vectorSpan ℝ s ≤ vectorSpan ℝ t := vectorSpan_mono (k := ℝ) hsub
    have hfr : Module.finrank ℝ (vectorSpan ℝ t) ≤ Module.finrank ℝ (vectorSpan ℝ s) := by
      have h1 := hd
      simp only [affDim, if_neg (Set.nonempty_iff_ne_empty.mp hs),
        if_neg (Set.nonempty_iff_ne_empty.mp (hs.mono hsub))] at h1
      exact (Nat.cast_injective h1).ge
    exact Submodule.eq_of_le_of_finrank_le hmono hfr
  have hnon : (affineSpan ℝ s : Set V3).Nonempty := by
    rcases hs with ⟨p0, hp0⟩
    exact ⟨p0, subset_affineSpan ℝ s hp0⟩
  have hEq : affineSpan ℝ s = affineSpan ℝ t :=
    AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirs hnon hle
  rw [hEq]
  exact ht

/-- Codimension-one slice: an affine set cut by a hyperplane it does not
fill, along a nonempty piece, loses one dimension (HOL
`AFF_DIM_AFFINE_INTER_HYPERPLANE` special case). Here the hyperplane is
given as `H` with an explicit nontrivial functional. -/
private theorem p6_affDim_inter_hyper (A H : Set V3) (c : V3) (d : ℝ)
    (hHmem : ∀ x : V3, x ∈ H ↔ c ⬝ᵥ x = d)
    (hcne : c ≠ 0)
    (hA : (affineSpan ℝ A : Set V3) = A) (hIntNe : (A ∩ H).Nonempty)
    (hnot : ¬ A ⊆ H) :
    affDim (A ∩ H) = affDim A - 1 := by
  classical
  have hIntNe' := hIntNe
  have hH : ∀ x : V3, x ∈ H ↔ c ⬝ᵥ x = (d : ℝ) := hHmem
  obtain ⟨p0, hp0A, hp0H⟩ := hIntNe
  have hp0H' : c ⬝ᵥ p0 = d := (hH p0).1 hp0H
  obtain ⟨z, hzA, hzH⟩ := Set.not_subset.mp hnot
  have hz' : c ⬝ᵥ z ≠ d := fun h => hzH ((hH z).2 h)
  have hfune : ∃ u ∈ vectorSpan ℝ A, c ⬝ᵥ u ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hthis : c ⬝ᵥ (z - p0) = 0 := hall _ (by
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨z, hzA, p0, hp0A, rfl⟩))
    have hsub0 : c ⬝ᵥ z - c ⬝ᵥ p0 = 0 := Eq.trans (p6_dot_sub_l c z p0).symm hthis
    have hz2 : c ⬝ᵥ z = c ⬝ᵥ p0 := by linarith
    rw [hz2] at hz'
    exact hz' hp0H'
  obtain ⟨u, huD, hu0⟩ := hfune
  set K : Submodule ℝ V3 := vectorSpan ℝ (A ∩ H) with hKdef
  have hKkerle : vectorSpan ℝ (A ∩ H) ≤ LinearMap.ker (p6dot c) := by
    rw [vectorSpan_def, Submodule.span_le]
    intro g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_vsub.1 hg
    rw [SetLike.mem_coe, LinearMap.mem_ker, p6dot_apply]
    exact Eq.trans (p6_dot_sub_l_vsub c x y)
      (by rw [(hH x).1 hx.2, (hH y).1 hy.2, sub_self])
  have hKle : K ≤ vectorSpan ℝ A := vectorSpan_mono (k := ℝ) Set.inter_subset_left
  have hkerD : ∀ w ∈ vectorSpan ℝ A, c ⬝ᵥ w = 0 → w ∈ K := by
    intro w hwD hw0
    have hp0aff : p0 ∈ (affineSpan ℝ A : Set V3) := subset_affineSpan ℝ A hp0A
    have hwdir : w ∈ (affineSpan ℝ A).direction := by
      rw [direction_affineSpan]; exact hwD
    have hmemA : w +ᵥ p0 ∈ (affineSpan ℝ A : Set V3) :=
      AffineSubspace.vadd_mem_of_mem_direction hwdir hp0aff
    have hmemH : c ⬝ᵥ (w +ᵥ p0) = d := by
      have h1 : (w +ᵥ p0 : V3) = p0 + w := by rw [vadd_eq_add, add_comm]
      have h2 : c ⬝ᵥ (w +ᵥ p0) = c ⬝ᵥ p0 + c ⬝ᵥ w := by rw [h1]; exact p6_dot_add_l c p0 w
      rw [h2, hp0H', hw0, add_zero]
    have hmem : w +ᵥ p0 ∈ A ∩ H :=
      ⟨hA ▸ hmemA, (hH _).2 hmemH⟩
    have hp0mem : p0 ∈ A ∩ H := ⟨hp0A, hp0H⟩
    rw [hKdef, vectorSpan_def]
    refine Submodule.subset_span (Set.mem_vsub.2 ⟨w +ᵥ p0, hmem, p0, hp0mem, ?_⟩)
    have hvsub : ((w +ᵥ p0 : V3) -ᵥ p0) = w := by simp
    exact hvsub
  have hsup : vectorSpan ℝ A = K ⊔ Submodule.span ℝ {u} := by
    have h1 : K ⊔ Submodule.span ℝ {u} ≤ vectorSpan ℝ A := by
      intro w hw
      rcases Submodule.mem_sup.1 hw with ⟨a, ha, b, hb, hab⟩
      have haD : a ∈ vectorSpan ℝ A := hKle ha
      have hbD : b ∈ vectorSpan ℝ A := by
        have hsb : Submodule.span ℝ {u} ≤ vectorSpan ℝ A := Submodule.span_le.2
          (Set.singleton_subset_iff.2 huD)
        exact hsb hb
      rw [← hab]
      exact add_mem haD hbD
    have h2 : vectorSpan ℝ A ≤ K ⊔ Submodule.span ℝ {u} := by
      intro w hwD
      by_cases hw0 : c ⬝ᵥ w = 0
      · exact Submodule.mem_sup.2 ⟨w, hkerD w hwD hw0, 0, Submodule.zero_mem _, by rw [add_zero]⟩
      · have hsm : (c ⬝ᵥ w / c ⬝ᵥ u) • u ∈ vectorSpan ℝ A := Submodule.smul_mem _ _ huD
        have hwm : w - (c ⬝ᵥ w / c ⬝ᵥ u) • u ∈ vectorSpan ℝ A :=
          add_mem hwD (neg_mem hsm)
        refine Submodule.mem_sup.2 ⟨w - (c ⬝ᵥ w / c ⬝ᵥ u) • u, hkerD _ hwm ?_,
          (c ⬝ᵥ w / c ⬝ᵥ u) • u, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, by
            rw [sub_add_cancel]⟩
        · calc c ⬝ᵥ (w - (c ⬝ᵥ w / c ⬝ᵥ u) • u)
              = c ⬝ᵥ w - c ⬝ᵥ ((c ⬝ᵥ w / c ⬝ᵥ u) • u) := p6_dot_sub_l c w _
            _ = c ⬝ᵥ w - (c ⬝ᵥ w / c ⬝ᵥ u) * (c ⬝ᵥ u) := by rw [p6_dot_smul_l]
            _ = 0 := by
                rw [div_mul_cancel₀ _ hu0]
                ring
    exact le_antisymm h2 h1
  have hinf : K ⊓ Submodule.span ℝ {u} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hwK : w ∈ K := (Submodule.mem_inf.1 hw).1
    have hwS := (Submodule.mem_inf.1 hw).2
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    have h1 : c ⬝ᵥ (s • u) = 0 := by
      have hk := hKkerle hwK
      rw [LinearMap.mem_ker, p6dot_apply] at hk
      exact hk
    rw [p6_dot_smul_l] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · rw [h]; simp
    · exact absurd h hu0
  have hune : u ≠ 0 := by
    intro h
    apply hu0
    rw [h]
    simp
  have hfr : Module.finrank ℝ K + 1 = Module.finrank ℝ (vectorSpan ℝ A) := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span ℝ {u})
    rw [hinf, finrank_bot] at h2
    have h3 : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := finrank_span_singleton hune
    rw [h3] at h2
    rw [hsup]
    omega
  rcases hIntNe' with ⟨q0, hq0⟩
  have hne' : A ∩ H ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨q0, hq0⟩
  have hneA' : A ≠ ∅ := fun h0 => hne' (by rw [h0]; simp)
  simp only [affDim, if_neg hne', if_neg hneA']
  rw [<- hKdef]
  have hfr'' : (Module.finrank ℝ K : ℤ) + 1
      = (Module.finrank ℝ (vectorSpan ℝ A) : ℤ) := by
    exact_mod_cast hfr
  linarith

/-- The affine hull of an affine set cut by the coe of an affine
subspace is that intersection. -/
private theorem p6_affspan_inter_coe (s : Set V3) (W : AffineSubspace ℝ V3)
    (hs : (affineSpan ℝ s : Set V3) = s) :
    (affineSpan ℝ (s ∩ (↑W : Set V3)) : Set V3) = s ∩ (↑W : Set V3) := by
  refine le_antisymm ?_ (subset_affineSpan ℝ _)
  intro x hx
  refine ⟨?_, ?_⟩
  · have h1 : (affineSpan ℝ (s ∩ (↑W : Set V3)) : AffineSubspace ℝ V3)
        ≤ affineSpan ℝ s := affineSpan_mono ℝ Set.inter_subset_left
    have hx1 : x ∈ (affineSpan ℝ s : Set V3) := (AffineSubspace.le_def _ _).mp h1 hx
    rw [hs] at hx1
    exact hx1
  · have h2 : (affineSpan ℝ (s ∩ (↑W : Set V3)) : AffineSubspace ℝ V3) ≤ W := by
      refine le_trans (affineSpan_mono ℝ Set.inter_subset_right) ?_
      exact (AffineSubspace.affineSpan_coe W).le
    exact (AffineSubspace.le_def _ _).mp h2 hx

/-- The hyperplane-intersection fact for a bisector (bridges `p6_bis_dot`
to `p6_affDim_inter_hyper`). -/
private theorem p6_affDim_inter_bis (A : Set V3) (p q : V3)
    (hA : (affineSpan ℝ A : Set V3) = A) (hIntNe : (A ∩ bis p q).Nonempty)
    (hnot : ¬ A ⊆ bis p q) :
    affDim (A ∩ bis p q) = affDim A - 1 := by
  have hcxdot : ∀ x : V3, ((2 : ℝ) • (q - p)) ⬝ᵥ x = 2 * ((q - p) ⬝ᵥ x) :=
    fun x => p6_dot_smul_r (q - p) x 2
  refine p6_affDim_inter_hyper A (bis p q) ((2 : ℝ) • (q - p))
    (q ⬝ᵥ q - p ⬝ᵥ p) (fun x => ?_) ?_ hA hIntNe hnot
  · rw [p6_bis_dot, hcxdot x]
  · intro h0
    apply hnot
    rw [(smul_eq_zero.mp h0).elim (fun h2 => absurd h2 (by norm_num))
      (fun hqp => sub_eq_zero.mp hqp)]
    intro x _
    exact rfl

/-- Rogers.hl:4053 `MHFTTZN_lemma`. -/
theorem MHFTTZN_lemma (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) =
      ⋂₀ {bis (hdV ul) u | u ∈ setOfList ul} := by

  revert ul
  induction k with
  | zero =>
    intro ul hbar
    have h1 := hbar.1
    have hVh : hdV ul ∈ V := BARV_SUBSET V 0 ul hbar (HD_IN_SET_OF_LIST ul (by omega))
    have hball : Metric.ball (hdV [hdV ul]) 1 ⊆ voronoiClosed V (hdV [hdV ul]) := by
      intro x hx w hw
      rcases eq_or_ne w (hdV [hdV ul]) with rfl | hne
      · exact le_refl _
      · have hge : 2 ≤ dist w (hdV [hdV ul]) := by
          by_contra hc
          exact hne ((packing_lt V).mp hP w (hdV [hdV ul]) hw hVh (not_le.1 hc))
        have hlt : dist x (hdV [hdV ul]) < 1 := Metric.mem_ball.1 hx
        have htri : dist w (hdV [hdV ul]) ≤ dist w x + dist x (hdV [hdV ul]) :=
          dist_triangle w x (hdV [hdV ul])
        have hcomm : dist w x = dist x w := dist_comm w x
        linarith
    have hLHS : (affineSpan ℝ (voronoiList V [hdV ul]) : Set V3) = Set.univ := by
      have htop := CONTAINS_BALL_AFFINE_HULL (voronoiClosed V (hdV ul)) (hdV ul) 1 one_pos hball
      rw [VORONOI_LIST_SING, htop, AffineSubspace.top_coe]
    have hRHS : (⋂₀ {bis (hdV [hdV ul]) u | u ∈ setOfList [hdV ul]} : Set V3) = Set.univ := by
      have hset : setOfList [hdV ul] = ({hdV ul} : Set V3) := by simp [setOfList]
      rw [hset]
      have himg : {bis (hdV [hdV ul]) u | u ∈ ({hdV ul} : Set V3)}
          = {bis (hdV [hdV ul]) (hdV ul)} := by
        ext T
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨u, rfl, rfl⟩
          rfl
        · intro h
          exact ⟨hdV ul, rfl, h.symm⟩
      rw [himg, Set.sInter_singleton]
      ext x
      simp [bis, hdV]
    rw [LENGTH_1_LEMMA ul h1, hLHS, hRHS]
  | succ k ih =>
    intro ul hbar
    have hkle : k + 1 ≤ 3 := BARV_IMP_K_LE_3 V ul (k + 1) hbar
    have hlen : ul.length = k + 1 + 1 := hbar.1
    have h2le : 2 ≤ ul.length := by omega
    have htr : truncateSimplex k ul = ul.dropLast := by
      have h := TRUNCATE_SIMPLEX_EQ_BUTLAST ul h2le
      rwa [show ul.length - 2 = k from by omega] at h
    have hbarv : barV V k (truncateSimplex k ul) :=
      TRUNCATE_SIMPLEX_BARV V k (k + 1) ul hbar (by omega)
    have hbarvl : barV V k ul.dropLast := htr ▸ hbarv
    have hhdv : hdV ul.dropLast = hdV ul := by
      rw [← htr]
      exact HD_TRUNCATE_SIMPLEX ul k (by omega)
    have ihvl := ih ul.dropLast hbarvl
    rw [hhdv] at ihvl
    have hlt : ul.length - 1 < ul.length := by omega
    have hlast : elV ul (ul.length - 1) ∈ setOfList ul := by
      have h1 : elV ul (ul.length - 1) = ul[ul.length - 1] :=
        List.getD_eq_getElem (l := ul) (0:V3) hlt
      have h2 : ul[ul.length - 1] ∈ ul := List.getElem_mem hlt
      rw [h1]
      exact h2
    have hlastV : elV ul (ul.length - 1) ∈ V := BARV_SUBSET V (k + 1) ul hbar hlast
    have happend : ul = ul.dropLast ++ [elV ul (ul.length - 1)] := by
      have hLE := LIST_EQ_TRUNCATE_SIMPLEX_APPEND_LAST ul h2le
      rw [show ul.length - 2 = k from by omega, htr] at hLE
      exact hLE
    have hdl1 : 1 ≤ ul.dropLast.length := by
      have hbl := LENGTH_BUTLAST ul (by omega)
      omega
    obtain ⟨h0, tl0, hcons0⟩ := LENGTH_IMP_CONS ul.dropLast hdl1
    have hh0 : h0 = hdV ul.dropLast := by rw [hcons0]; simp [hdV]
    have hB1 := VORONOI_LIST_INTER_BIS V ul.dropLast (elV ul (ul.length - 1)) h0 tl0
      (BARV_SUBSET V k ul.dropLast hbarvl) hlastV hcons0
    rw [hh0, hhdv] at hB1
    have hB1' : voronoiList V ul.dropLast ∩ bis (hdV ul) (elV ul (ul.length - 1))
        = voronoiList V ul := by
      rw [hB1]
      conv_rhs => rw [happend]
    have hsetsplit : setOfList ul
        = insert (elV ul (ul.length - 1)) (setOfList ul.dropLast) := by
      conv_lhs => rw [happend]
      ext x
      simp only [setOfList, Set.mem_setOf_eq, List.mem_append, List.mem_singleton,
        Set.mem_insert_iff]
      tauto
    have himg : {bis (hdV ul) u | u ∈ insert (elV ul (ul.length - 1)) (setOfList ul.dropLast)}
        = insert (bis (hdV ul) (elV ul (ul.length - 1)))
            {bis (hdV ul) u | u ∈ setOfList ul.dropLast} := by
      ext T
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨u, (rfl | hu), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, hu, rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact ⟨elV ul (ul.length - 1), Or.inl rfl, rfl⟩
        · exact ⟨u, Or.inr hu, rfl⟩
    set A0 := (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3) with hA0def
    rw [← hB1', hsetsplit, himg, Set.sInter_insert]
    by_cases hcase : A0 ⊆ bis (hdV ul) (elV ul (ul.length - 1))
    · have hveq : voronoiList V ul.dropLast ∩ bis (hdV ul) (elV ul (ul.length - 1))
          = voronoiList V ul.dropLast :=
        Set.inter_eq_self_of_subset_left (fun x hx => hcase (subset_affineSpan ℝ _ hx))
      have hsub2 : ⋂₀ {bis (hdV ul) u | u ∈ setOfList ul.dropLast}
          ⊆ bis (hdV ul) (elV ul (ul.length - 1)) := by
        intro x hx
        refine hcase ?_
        rw [ihvl]
        exact hx
      rw [hveq, ← hA0def, ihvl, Set.inter_comm, Set.inter_eq_self_of_subset_left hsub2]
    · have hsubA1 : voronoiList V ul.dropLast ∩ bis (hdV ul) (elV ul (ul.length - 1))
          ⊆ A0 ∩ bis (hdV ul) (elV ul (ul.length - 1)) :=
        Set.inter_subset_inter (fun x hx => subset_affineSpan ℝ _ hx) Subset.rfl
      have hvne : (voronoiList V ul).Nonempty := by
        by_contra h0
        have h0' : voronoiList V ul = ∅ := Set.not_nonempty_iff_eq_empty.mp h0
        have hdim := AFF_DIM_VORONOI_LIST V ul (k + 1) hbar
        rw [h0', affDim_empty] at hdim
        omega
      have hvne2 : (voronoiList V ul.dropLast
          ∩ bis (hdV ul) (elV ul (ul.length - 1))).Nonempty := by
        rw [← hB1'] at hvne
        exact hvne
      have hIntNe : (A0 ∩ bis (hdV ul) (elV ul (ul.length - 1))).Nonempty :=
        ⟨hvne2.choose, hsubA1 hvne2.choose_spec⟩
      have hAaff : (affineSpan ℝ A0 : Set V3) = A0 := by
        rw [hA0def, AffineSubspace.affineSpan_coe]
      have hdimA0 : affDim A0 = 3 - k := by
        rw [hA0def, p6_affDim_affineSpan]
        exact AFF_DIM_VORONOI_LIST V ul.dropLast k hbarvl
      have hdimA1 : affDim (A0 ∩ bis (hdV ul) (elV ul (ul.length - 1)))
          = affDim (voronoiList V ul) := by
        rw [p6_affDim_inter_bis A0 (hdV ul) (elV ul (ul.length - 1)) hAaff hIntNe hcase,
          hdimA0, AFF_DIM_VORONOI_LIST V ul (k + 1) hbar]
        omega
      refine (p6_affspan_eq_of_dim
        (voronoiList V ul.dropLast ∩ bis (hdV ul) (elV ul (ul.length - 1)))
        (A0 ∩ bis (hdV ul) (elV ul (ul.length - 1))) hvne2 hsubA1 ?_ ?_).trans ?_
      · rw [← p6_bis_affspan]
        exact p6_affspan_inter_coe A0
          (affineSpan ℝ (bis (hdV ul) (elV ul (ul.length - 1)))) hAaff
      · rw [hB1', AFF_DIM_VORONOI_LIST V ul (k + 1) hbar,
          p6_affDim_inter_bis A0 (hdV ul) (elV ul (ul.length - 1)) hAaff hIntNe hcase, hdimA0]
        omega
      · rw [ihvl, Set.inter_comm]


/-- HOL `AFF_DIM_LE_CARD` content (Mathlib side): for a nonempty finite set,
`affDim S + 1 ≤ Nat.card S`. -/
private theorem p6_affDim_le_card (S : Set V3) (hfin : S.Finite) (hne : S.Nonempty) :
    affDim S + 1 ≤ (Nat.card S : ℤ) := by
  haveI : Fintype ↥S := hfin.fintype
  haveI : Nonempty ↥S := ⟨hne.choose, hne.choose_spec⟩
  have hne' : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp hne
  have hrange : Set.range (fun x : ↥S => (x : V3)) = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact x.2
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  have h1 := finrank_vectorSpan_range_add_one_le (k := ℝ) (V := V3) (P := V3)
    (fun x : ↥S => (x : V3))
  rw [hrange] at h1
  have hdim : affDim S = (Module.finrank ℝ (vectorSpan ℝ S) : ℤ) := if_neg hne'
  rw [hdim]
  have h3 : (Nat.card S : ℤ) = ((Fintype.card ↥S : ℕ) : ℤ) := by
    rw [Nat.card_eq_fintype_card]
  omega

/-- HOL `AFFINE_INDEPENDENT_IFF_CARD` direction (Rogers.hl:4934 usage inside
`MHFTTZN3`): a finite set with `Nat.card S ≤ affDim S + 1` is affinely
independent. This is the `BARV_AFFINE_INDEPENDENT` unlock key for PA18 (via
`MHFTTZN1` + `BARV_IMP_LENGTH_EQ_CARD`). -/
theorem p6_affdep_of_dim (S : Set V3) (hfin : S.Finite)
    (h : (Nat.card S : ℤ) ≤ affDim S + 1) : ¬affineDependent S := by
  rw [affineDependent, not_not]
  rcases S.eq_empty_or_nonempty with hE | hne
  · have hsub : Subsingleton ↥S := by
      rw [hE]
      exact ⟨fun a b => absurd a.2 (Set.notMem_empty _)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · haveI : Fintype ↥S := hfin.fintype
    haveI : Nonempty ↥S := ⟨hne.choose, hne.choose_spec⟩
    have hcardpos : 0 < Nat.card S := Nat.card_pos
    have hdim : affDim S = (Module.finrank ℝ (vectorSpan ℝ S) : ℤ) :=
      if_neg (Set.nonempty_iff_ne_empty.mp hne)
    have hle : Nat.card S - 1 ≤ Module.finrank ℝ (vectorSpan ℝ S) := by
      rw [hdim] at h
      omega
    have hrange : Set.range (fun x : ↥S => (x : V3)) = S := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩; exact x.2
      · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
    have hpos : 0 < Fintype.card ↥S := Fintype.card_pos
    rw [affineIndependent_iff_le_finrank_vectorSpan ℝ (fun x : ↥S => (x : V3))
      (show Fintype.card ↥S = Nat.card S - 1 + 1 by
        rw [Nat.card_eq_fintype_card]; omega), hrange]
    exact hle

/-- Inserting a point outside the affine span raises the affine dimension
by one (HOL `AFF_DIM_INSERT` content). -/
private theorem p6_affDim_insert (S : Set V3) (y : V3) (hne : S.Nonempty)
    (hy : y ∉ (affineSpan ℝ S : Set V3)) :
    affDim (insert y S) = affDim S + 1 := by
  obtain ⟨y0, hy0⟩ := hne
  have hy0S : y0 ∈ (affineSpan ℝ S : Set V3) := subset_affineSpan ℝ S hy0
  set D := vectorSpan ℝ S with hD
  have mD : ∀ a ∈ S, ∀ b ∈ S, (a - b) ∈ D := by
    intro a ha b hb
    rw [hD, vectorSpan_def]
    exact Submodule.subset_span (Set.mem_vsub.2 ⟨a, ha, b, hb, rfl⟩)
  have hvec : vectorSpan ℝ (insert y S) = D ⊔ Submodule.span ℝ {y - y0} := by
    have hgen : (y - y0) ∈ vectorSpan ℝ (insert y S) := by
      rw [vectorSpan_def]
      exact Submodule.subset_span (Set.mem_vsub.2 ⟨y, Set.mem_insert _ _,
        y0, Set.mem_insert_of_mem _ hy0, rfl⟩)
    have hmono : vectorSpan ℝ S ≤ vectorSpan ℝ (insert y S) :=
      vectorSpan_mono (k := ℝ) (Set.subset_insert y S)
    have hsb : ∀ r ∈ Submodule.span ℝ {y - y0}, r ∈ vectorSpan ℝ (insert y S) := by
      intro r hm
      rw [Submodule.mem_span_singleton] at hm
      obtain ⟨s, rfl⟩ := hm
      exact Submodule.smul_mem _ s hgen
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      intro g hg
      obtain ⟨x, hx, x', hx', rfl⟩ := Set.mem_vsub.1 hg
      rw [SetLike.mem_coe]
      rcases Set.mem_insert_iff.1 hx with hxe | hx
      · rcases Set.mem_insert_iff.1 hx' with hxe' | hx'
        · rw [hxe, hxe', vsub_self]
          exact Submodule.zero_mem _
        · rw [hxe, vsub_eq_sub]
          have hv : (y - x' : V3) = (y - y0) + -(x' - y0) := by abel
          have hA : (x' - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_left (mD x' hx' y0 hy0)
          have hC : (y - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_right (Submodule.subset_span
              (Set.mem_singleton (y - y0)))
          rw [hv]
          exact Submodule.add_mem (D ⊔ Submodule.span ℝ {y - y0}) hC
            (Submodule.neg_mem (D ⊔ Submodule.span ℝ {y - y0}) hA)
      · rcases Set.mem_insert_iff.1 hx' with hxe' | hx'
        · rw [hxe', vsub_eq_sub]
          have hv : (x - y : V3) = (x - y0) + -(y - y0) := by abel
          have hA : (x - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_left (mD x hx y0 hy0)
          have hC : (y - y0 : V3) ∈ D ⊔ Submodule.span ℝ {y - y0} :=
            Submodule.mem_sup_right (Submodule.subset_span
              (Set.mem_singleton (y - y0)))
          rw [hv]
          exact Submodule.add_mem (D ⊔ Submodule.span ℝ {y - y0}) hA
            (Submodule.neg_mem (D ⊔ Submodule.span ℝ {y - y0}) hC)
        · exact Submodule.mem_sup_left (mD x hx x' hx')
    · intro w hw
      rcases Submodule.mem_sup.1 hw with ⟨a, ha, b, hb, hab⟩
      have haD : a ∈ vectorSpan ℝ (insert y S) := hmono ha
      have hbD : b ∈ vectorSpan ℝ (insert y S) := hsb b hb
      rw [← hab]
      exact add_mem haD hbD
  have hvD : y - y0 ∉ D := by
    intro h
    apply hy
    have hmem : (y - y0) +ᵥ y0 ∈ (affineSpan ℝ S : Set V3) :=
      AffineSubspace.vadd_mem_of_mem_direction
        (by rw [direction_affineSpan]; exact h) hy0S
    have h2 : (y - y0 : V3) +ᵥ y0 = y := by rw [vadd_eq_add]; abel
    rw [h2] at hmem
    exact hmem
  have hinf : D ⊓ Submodule.span ℝ {y - y0} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hwK : w ∈ D := (Submodule.mem_inf.1 hw).1
    have hwS := (Submodule.mem_inf.1 hw).2
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hwS
    have hs0 : s = 0 := by
      by_contra hs0
      have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0
      have h2 : (s⁻¹ • (s • (y - y0)) : V3) ∈ D := Submodule.smul_mem _ _ hwK
      rw [smul_smul, hinv, one_smul] at h2
      exact hvD h2
    rw [hs0, zero_smul]
  have hvyne : (y - y0 : V3) ≠ 0 := by
    intro h0
    rw [h0] at hvD
    exact hvD (Submodule.zero_mem D)
  have hfr : Module.finrank ℝ (vectorSpan ℝ (insert y S))
      = Module.finrank ℝ (vectorSpan ℝ S) + 1 := by
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span ℝ {y - y0})
    rw [hinf, finrank_bot] at h2
    have h3 : Module.finrank ℝ (Submodule.span ℝ {y - y0}) = 1 :=
      finrank_span_singleton hvyne
    rw [h3] at h2
    rw [hvec]
    omega
  have hneI : (insert y S).Nonempty := ⟨y0, Set.mem_insert_of_mem _ hy0⟩
  have hneI' : insert y S ≠ ∅ := Set.nonempty_iff_ne_empty.mp hneI
  simp only [affDim, if_neg hneI', if_neg (Set.nonempty_iff_ne_empty.mp ⟨y0, hy0⟩)]
  rw [hfr]
  omega

/-- Rogers.hl:4340 `MHFTTZN_lemma2`. -/
theorem MHFTTZN_lemma2 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    affDim (setOfList ul) = (k : ℤ) ∧
      ∀ u v : V3, u ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) →
        v ∈ (affineSpan ℝ (setOfList ul) : Set V3) →
          (u - circumcenter (setOfList ul)) ⬝ᵥ (v - circumcenter (setOfList ul)) = 0 := by
  revert ul
  induction k with
  | zero =>
    intro ul hbar
    have h1 := hbar.1
    rw [LENGTH_1_LEMMA ul h1]
    have hset : setOfList [hdV ul] = ({hdV ul} : Set V3) := by simp [setOfList]
    constructor
    · rw [hset, affDim_singleton]
      simp
    · intro u v hu hv
      have hcirc : circumcenter (setOfList [hdV ul]) = hdV [hdV ul] := by
        rw [hset]
        exact CIRCUMCENTER_1 (hdV ul)
      rw [hset] at hv
      have h2 : (affineSpan ℝ ({hdV ul} : Set V3) : Set V3) = {hdV ul} := by
        ext z
        simp [AffineSubspace.mem_affineSpan_singleton]
      rw [h2, Set.mem_singleton_iff] at hv
      rw [hcirc, hv, show ((hdV [hdV ul] : V3) = hdV ul) from rfl, sub_self,
        dotProduct_zero]
  | succ k ih =>
    intro ul hbar
    have hkle : k + 1 ≤ 3 := BARV_IMP_K_LE_3 V ul (k + 1) hbar
    have hlen : ul.length = k + 1 + 1 := hbar.1
    have h2le : 2 ≤ ul.length := by omega
    have htr : truncateSimplex k ul = ul.dropLast := by
      have h := TRUNCATE_SIMPLEX_EQ_BUTLAST ul h2le
      rwa [show ul.length - 2 = k from by omega] at h
    have hbarv : barV V k (truncateSimplex k ul) :=
      TRUNCATE_SIMPLEX_BARV V k (k + 1) ul hbar (by omega)
    have hbarvl : barV V k ul.dropLast := htr ▸ hbarv
    have hhdv : hdV ul.dropLast = hdV ul := by
      rw [← htr]
      exact HD_TRUNCATE_SIMPLEX ul k (by omega)
    have ihvl := ih ul.dropLast hbarvl
    have hlt : ul.length - 1 < ul.length := by omega
    have hlast : elV ul (ul.length - 1) ∈ setOfList ul := by
      have h1 : elV ul (ul.length - 1) = ul[ul.length - 1] :=
        List.getD_eq_getElem (l := ul) (0:V3) hlt
      have h2 : ul[ul.length - 1] ∈ ul := List.getElem_mem hlt
      rw [h1]
      exact h2
    have hlastV : elV ul (ul.length - 1) ∈ V := BARV_SUBSET V (k + 1) ul hbar hlast
    have happend : ul = ul.dropLast ++ [elV ul (ul.length - 1)] := by
      have hLE := LIST_EQ_TRUNCATE_SIMPLEX_APPEND_LAST ul h2le
      rw [show ul.length - 2 = k from by omega, htr] at hLE
      exact hLE
    have hsetsplit : setOfList ul
        = insert (elV ul (ul.length - 1)) (setOfList ul.dropLast) := by
      conv_lhs => rw [happend]
      ext x
      simp only [setOfList, Set.mem_setOf_eq, List.mem_append, List.mem_singleton,
        Set.mem_insert_iff]
      tauto
    have hsub : setOfList ul.dropLast ⊆ setOfList ul := by
      rw [hsetsplit]
      intro x hx
      exact Set.mem_insert_of_mem _ hx
    have hdl1 : 1 ≤ ul.dropLast.length := by
      have hbl := LENGTH_BUTLAST ul (by omega)
      omega
    have hneSvl : (setOfList ul.dropLast).Nonempty :=
      ⟨hdV ul.dropLast, HD_IN_SET_OF_LIST ul.dropLast hdl1⟩
    have hfinS : (setOfList ul).Finite := by
      have hE : (setOfList ul : Set V3) = (ul.toFinset : Set V3) := by
        ext x
        simp [setOfList]
      exact hE ▸ ul.toFinset.finite_toSet
    have hcardle : Nat.card (setOfList ul) ≤ k + 1 + 1 := by
      have hE : (setOfList ul : Set V3) = (ul.toFinset : Set V3) := by
        ext x
        simp [setOfList]
      have h2 : Nat.card (setOfList ul) = ul.toFinset.card := by
        rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
      rw [h2]
      exact (List.toFinset_card_le ul).trans (le_of_eq hlen)
    have hSne : (setOfList ul).Nonempty := ⟨hdV ul, HD_IN_SET_OF_LIST ul (by omega)⟩
    -- Part 1
    have hA1 : affDim (setOfList ul) = (k : ℤ) + 1 := by
      by_cases hge : (k : ℤ) + 1 ≤ affDim (setOfList ul)
      · have hle : affDim (setOfList ul) ≤ (k : ℤ) + 1 := by
          have h1 := p6_affDim_le_card (setOfList ul) hfinS hSne
          have h2 := hcardle
          omega
        omega
      · exfalso
        have hdimSle : affDim (setOfList ul) ≤ (k : ℤ) := by omega
        have hyin : elV ul (ul.length - 1)
            ∈ (affineSpan ℝ (setOfList ul.dropLast) : Set V3) := by
          by_contra hcon
          have hins := p6_affDim_insert (setOfList ul.dropLast) (elV ul (ul.length - 1))
            hneSvl hcon
          rw [← hsetsplit] at hins
          have hmono := affDim_mono hsub hneSvl
          have h1 := ihvl.1
          omega
        -- the algebra: hull vl ⊆ hull ul forces a dimension drop
        set A0 := (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3) with hA0def
        have hA0ih : A0 = ⋂₀ {bis (hdV ul) u | u ∈ setOfList ul.dropLast} := by
          have h := MHFTTZN_lemma V ul.dropLast k hP hbarvl
          rw [hhdv] at h
          exact h
        have hyA0 : elV ul (ul.length - 1) ∈
            (affineSpan ℝ (setOfList ul.dropLast) : Set V3) := hyin
        have hHDmem0 : hdV ul ∈ setOfList ul.dropLast := by
          rw [← hhdv]
          exact HD_IN_SET_OF_LIST ul.dropLast hdl1
        have hHDhull : hdV ul ∈ (affineSpan ℝ (setOfList ul.dropLast) : Set V3) :=
          subset_affineSpan ℝ (setOfList ul.dropLast) hHDmem0
        have hHDmem : hdV ul ∈ (affineSpan ℝ (setOfList ul.dropLast) : Set V3) :=
          hHDhull
        set y := elV ul (ul.length - 1) with hy
        set HD := hdV ul with hHDdef
        have hconst : ∀ p ∈ A0, (y - HD) ⬝ᵥ p = (y - HD) ⬝ᵥ circumcenter (setOfList ul.dropLast) := by
          intro p hp
          have h1 := ihvl.2 p y hp hyA0
          have h2 := ihvl.2 p HD hp hHDmem
          have h3 : (y - HD) ⬝ᵥ (p - circumcenter (setOfList ul.dropLast))
              = (y - HD) ⬝ᵥ p - (y - HD) ⬝ᵥ circumcenter (setOfList ul.dropLast) :=
            p6_dot_sub_l (y - HD) p _
          have h4 : (y - HD) ⬝ᵥ (p - circumcenter (setOfList ul.dropLast)) = 0 := by
            show (y - HD).ofLp ⬝ᵥ
              (p.ofLp - (circumcenter (setOfList ul.dropLast)).ofLp) = 0
            have h1' := h1
            have h2' := h2
            rw [WithLp.ofLp_sub, dotProduct_comm, sub_dotProduct, dotProduct_sub,
              dotProduct_sub] at h1'
            rw [WithLp.ofLp_sub, dotProduct_comm, sub_dotProduct, dotProduct_sub,
              dotProduct_sub] at h2'
            rw [WithLp.ofLp_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
            linarith
          linarith
        have hwne : (voronoiList V ul).Nonempty := by
          by_contra h0
          have h0' : voronoiList V ul = ∅ := Set.not_nonempty_iff_eq_empty.mp h0
          have hdim := AFF_DIM_VORONOI_LIST V ul (k + 1) hbar
          rw [h0', affDim_empty] at hdim
          omega
        have hsplitA1 : (affineSpan ℝ (voronoiList V ul) : Set V3)
            = A0 ∩ bis (hdV ul) y := by
          rw [MHFTTZN_lemma V ul (k + 1) hP hbar, hsetsplit]
          have himg2 : {bis (hdV ul) u
                | u ∈ insert (elV ul (ul.length - 1)) (setOfList ul.dropLast)}
              = insert (bis (hdV ul) (elV ul (ul.length - 1)))
                  {bis (hdV ul) u | u ∈ setOfList ul.dropLast} := by
            ext T
            simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_image]
            constructor
            · rintro ⟨u, (rfl | hu), rfl⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨u, hu, rfl⟩
            · rintro (rfl | ⟨u, hu, rfl⟩)
              · exact ⟨elV ul (ul.length - 1), Or.inl rfl, rfl⟩
              · exact ⟨u, Or.inr hu, rfl⟩
          rw [himg2, Set.sInter_insert, ← hA0ih, Set.inter_comm]
        have hwmem : hwne.choose ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) :=
          subset_affineSpan ℝ _ hwne.choose_spec
        have hw2 : hwne.choose ∈ A0 ∩ bis (hdV ul) y := by
          rw [← hsplitA1]
          exact hwmem
        have hwA0 : hwne.choose ∈ A0 := hw2.1
        have hwconst := hconst hwne.choose hwA0
        have hwbis : hwne.choose ∈ bis (hdV ul) y := hw2.2
        have hconstbis : 2 * ((y - HD) ⬝ᵥ hwne.choose) = y ⬝ᵥ y - HD ⬝ᵥ HD :=
          (p6_bis_dot (hdV ul) y hwne.choose).1 hwbis
        have hsubhull : (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3)
            ⊆ (affineSpan ℝ (voronoiList V ul) : Set V3) := by
          intro p hp
          have hpA0 : p ∈ A0 := hp
          have hpconst := hconst p hpA0
          have hdotp : 2 * ((y - HD) ⬝ᵥ p) = y ⬝ᵥ y - HD ⬝ᵥ HD := by
            rw [hpconst, ← hwconst, hconstbis]
          rw [hsplitA1]
          exact ⟨hpA0, (p6_bis_dot (hdV ul) y p).2 hdotp⟩
        have hd1 : affDim (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3) = 3 - k := by
          rw [p6_affDim_affineSpan]
          exact AFF_DIM_VORONOI_LIST V ul.dropLast k hbarvl
        have hd2 : affDim (affineSpan ℝ (voronoiList V ul) : Set V3) = 3 - (k + 1) := by
          rw [p6_affDim_affineSpan]
          exact AFF_DIM_VORONOI_LIST V ul (k + 1) hbar
        have hvnevl : (voronoiList V ul.dropLast).Nonempty := by
          by_contra h0
          have h0' : voronoiList V ul.dropLast = ∅ := Set.not_nonempty_iff_eq_empty.mp h0
          have hdim := AFF_DIM_VORONOI_LIST V ul.dropLast k hbarvl
          rw [h0', affDim_empty] at hdim
          omega
        have hsubdim : affDim (affineSpan ℝ (voronoiList V ul.dropLast) : Set V3)
            ≤ affDim (affineSpan ℝ (voronoiList V ul) : Set V3) := by
          refine affDim_mono hsubhull ⟨hvnevl.choose, ?_⟩
          rw [← hA0def]
          exact subset_affineSpan ℝ _ hvnevl.choose_spec
        omega
    -- Part 2
    refine ⟨hA1, ?_⟩
    intro u v hu hv
    have hcard : Nat.card (setOfList ul) = k + 1 + 1 := by
      have hcard_ge : (k + 1 + 1 : ℕ) ≤ Nat.card (setOfList ul) := by
        have h1 := p6_affDim_le_card (setOfList ul) hfinS hSne
        rw [hA1] at h1
        omega
      omega
    have hdep : ¬affineDependent (setOfList ul) :=
      p6_affdep_of_dim _ hfinS (by rw [hA1]; omega)
    have hHDmem : hdV ul ∈ setOfList ul := by
      apply hsub
      rw [← hhdv]
      exact HD_IN_SET_OF_LIST ul.dropLast hdl1
    set qc := circumcenter (setOfList ul) with hqc
    set HD := hdV ul with hHDdef
    have hqcHull : qc ∈ (affineSpan ℝ (setOfList ul) : Set V3) :=
      OAPVION1 (setOfList ul) (Set.nonempty_iff_ne_empty.mp hSne) hdep
    have hsplit2 : (affineSpan ℝ (voronoiList V ul) : Set V3)
        = ⋂₀ {bis (hdV ul) t | t ∈ setOfList ul} := MHFTTZN_lemma V ul (k + 1) hP hbar
    rw [hsplit2] at hu
    have key0 : ∀ y' ∈ setOfList ul, (u - qc) ⬝ᵥ (y' - HD) = 0 := by
      intro y' hy'
      have hubis : u ∈ bis (hdV ul) y' := hu (bis (hdV ul) y') ⟨y', hy', rfl⟩
      have hqdist1 := OAPVION2 (setOfList ul) hdep (hdV ul) hHDmem
      have hqdist2 := OAPVION2 (setOfList ul) hdep y' hy'
      have hqcbis : qc ∈ bis (hdV ul) y' := by
        show dist qc (hdV ul) = dist qc y'
        rw [← hqdist1, ← hqdist2]
      have h1 : 2 * ((y' - HD) ⬝ᵥ u) = y' ⬝ᵥ y' - HD ⬝ᵥ HD :=
        (p6_bis_dot (hdV ul) y' u).1 hubis
      have h2 : 2 * ((y' - HD) ⬝ᵥ qc) = y' ⬝ᵥ y' - HD ⬝ᵥ HD :=
        (p6_bis_dot (hdV ul) y' qc).1 hqcbis
      -- bridge the wrapped/distributed `ofLp` orientations explicitly
      have hc1 : u ⬝ᵥ (y' - HD) = (y' - HD) ⬝ᵥ u := p6_dot_comm u (y' - HD)
      have hc2 : qc ⬝ᵥ (y' - HD) = (y' - HD) ⬝ᵥ qc := p6_dot_comm qc (y' - HD)
      show (u - qc).ofLp ⬝ᵥ (y'.ofLp - HD.ofLp) = 0
      rw [WithLp.ofLp_sub, sub_dotProduct, hc1, hc2]
      linarith
    have hKle : vectorSpan ℝ (setOfList ul) ≤ LinearMap.ker (p6dot (u - qc)) := by
      rw [vectorSpan_def, Submodule.span_le]
      intro g hg
      obtain ⟨x, hx, y', hy', rfl⟩ := Set.mem_vsub.1 hg
      rw [SetLike.mem_coe, LinearMap.mem_ker, p6dot_apply]
      have hxe : (u - qc) ⬝ᵥ x = (u - qc) ⬝ᵥ HD := by
        have hk := key0 x hx
        have he : (u - qc) ⬝ᵥ (x - HD) = (u - qc) ⬝ᵥ x - (u - qc) ⬝ᵥ HD :=
          dotProduct_sub (u - qc).ofLp x.ofLp HD.ofLp
        rw [he] at hk
        linarith
      have hye : (u - qc) ⬝ᵥ y' = (u - qc) ⬝ᵥ HD := by
        have hk := key0 y' hy'
        have he : (u - qc) ⬝ᵥ (y' - HD) = (u - qc) ⬝ᵥ y' - (u - qc) ⬝ᵥ HD :=
          dotProduct_sub (u - qc).ofLp y'.ofLp HD.ofLp
        rw [he] at hk
        linarith
      rw [p6_dot_sub_l_vsub, hxe, hye, sub_self]
    have hvsp : (v - qc) ∈ vectorSpan ℝ (setOfList ul) := by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hv hqcHull
    have hz := hKle hvsp
    rw [LinearMap.mem_ker, p6dot_apply] at hz
    exact hz


/-- Rogers.hl:4862 `MHFTTZN1`. -/
theorem MHFTTZN1 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) : affDim (setOfList ul) = (k : ℤ) :=
  (MHFTTZN_lemma2 V ul k hP hbar).1

/-- Rogers.hl:4871 `MHFTTZN2`. -/
theorem MHFTTZN2 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    ∀ p : V3, p ∈ (affineSpan ℝ (voronoiList V ul) : Set V3) ↔
      ∀ u ∈ setOfList ul, p ∈ bis (hdV ul) u := by
  rw [MHFTTZN_lemma V ul k hP hbar]
  intro p
  simp only [Set.mem_sInter]
  constructor
  · intro hp u hu
    exact hp _ ⟨u, hu, rfl⟩
  · intro hp A hA
    obtain ⟨u, hu, rfl⟩ := hA
    exact hp u hu

/-- Rogers.hl:4881 `MHFTTZN3`. -/
theorem MHFTTZN3 (V : Set V3) (ul : List V3) (k : ℕ) (hP : Packing V)
    (hbar : barV V k ul) :
    (affineSpan ℝ (voronoiList V ul) : Set V3) ∩
      (affineSpan ℝ (setOfList ul) : Set V3) = {circumcenter (setOfList ul)} := by
  have hlen : ul.length = k + 1 := hbar.1
  have hulne : ul ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
  have hhd : hdV ul ∈ setOfList ul := by
    cases ul with
    | nil => exact absurd rfl hulne
    | cons a t => simp [setOfList, hdV]
  have hne : (setOfList ul).Nonempty := ⟨hdV ul, hhd⟩
  have hne' : setOfList ul ≠ ∅ := Set.nonempty_iff_ne_empty.mp hne
  have hE : (setOfList ul : Set V3) = (ul.toFinset : Set V3) := by
    ext x
    simp [setOfList]
  have hfinS : (setOfList ul).Finite := hE ▸ ul.toFinset.finite_toSet
  -- `CARD (set_of_list ul) = k + 1` (HOL:4922): `≤` via the list, `≥` via the dimension
  have hcard_le : Nat.card (setOfList ul) ≤ k + 1 := by
    have h2 : Nat.card (setOfList ul) = ul.toFinset.card := by
      rw [hE, Nat.card_coe_set_eq, ncard_coe_finset]
    rw [h2]
    exact (List.toFinset_card_le ul).trans (le_of_eq hlen)
  have hcard_ge : (k + 1 : ℕ) ≤ Nat.card (setOfList ul) := by
    have h1 := p6_affDim_le_card (setOfList ul) hfinS hne
    rw [MHFTTZN1 V ul k hP hbar] at h1
    omega
  have hcard : Nat.card (setOfList ul) = k + 1 := le_antisymm hcard_le hcard_ge
  have hdep : ¬affineDependent (setOfList ul) :=
    p6_affdep_of_dim _ hfinS (by rw [hcard, MHFTTZN1 V ul k hP hbar]; omega)
  -- `⊆`: orthogonality at `u := v := w` forces `w = circumcenter`
  ext w
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw1, hw2⟩
    have hkey := (MHFTTZN_lemma2 V ul k hP hbar).2 w w hw1 hw2
    have hzero : inner ℝ (w - circumcenter (setOfList ul))
        (w - circumcenter (setOfList ul)) = 0 := by
      rw [inner_eq_dot]
      exact hkey
    have hw0 : w - circumcenter (setOfList ul) = 0 := inner_self_eq_zero.mp hzero
    rw [sub_eq_zero] at hw0
    exact hw0
  · rintro rfl
    refine ⟨(MHFTTZN2 V ul k hP hbar _).mpr ?_, OAPVION1 _ hne' hdep⟩
    intro u hu
    have h1 := OAPVION2 (setOfList ul) hdep u hu
    have h2 := OAPVION2 (setOfList ul) hdep (hdV ul) hhd
    show dist (circumcenter (setOfList ul)) (hdV ul) = dist (circumcenter (setOfList ul)) u
    rw [← h1, ← h2]

/-- Rogers.hl:4985 `MHFTTZN4`. -/
theorem MHFTTZN4 (V : Set V3) (ul : List V3) (k : ℕ) (u v : V3) (hP : Packing V)
    (hbar : barV V k ul)
    (hu : u ∈ (affineSpan ℝ (voronoiList V ul) : Set V3))
    (hv : v ∈ (affineSpan ℝ (setOfList ul) : Set V3)) :
    (u - circumcenter (setOfList ul)) ⬝ᵥ (v - circumcenter (setOfList ul)) = 0 :=
  (MHFTTZN_lemma2 V ul k hP hbar).2 u v hu hv

/-! ### Private π/2–cosine bridge (HOL proves these inline; same content as
the `p7_*` helpers of PackingAuto7) -/

/-- For `a ∈ [0,π]`: `π/2 < a ↔ cos a < 0`. -/
private theorem p6_pi2_cos (a : ℝ) (h0 : 0 ≤ a) (hp : a ≤ Real.pi) :
    Real.pi / 2 < a ↔ Real.cos a < 0 := by
  constructor
  · intro h
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 2) (y := a)
      (by linarith [Real.pi_pos]) hp h
    rwa [Real.cos_pi_div_two] at h2
  · intro h
    by_contra hc
    have h2 : Real.cos (Real.pi / 2) ≤ Real.cos a :=
      Real.strictAntiOn_cos.antitoneOn (a := a) (b := Real.pi / 2) ⟨h0, hp⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    rw [Real.cos_pi_div_two] at h2
    exact absurd h (not_lt.mpr h2)

/-- Vector-level π/2 bridge (inner form). -/
private theorem p6_vec_pi2 (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ inner ℝ x y < 0 := by
  have hrange := p6_pi2_cos (InnerProductGeometry.angle x y)
    (InnerProductGeometry.angle_nonneg x y) (InnerProductGeometry.angle_le_pi x y)
  rw [hrange, InnerProductGeometry.cos_angle]
  by_cases hnorm : ‖(x : V3)‖ * ‖(y : V3)‖ = 0
  · rw [hnorm, div_zero]
    have hx0 : inner ℝ x y = 0 := by
      rcases mul_eq_zero.mp hnorm with hx | hy
      · rw [norm_eq_zero.mp hx]; exact inner_zero_left y
      · rw [norm_eq_zero.mp hy]; exact inner_zero_right x
    simp [hx0]
  · have hpos : (0:ℝ) < ‖(x : V3)‖ * ‖(y : V3)‖ :=
      mul_pos (norm_pos_iff.mpr fun hz => hnorm (by simp [hz]))
        (norm_pos_iff.mpr fun hz => hnorm (by simp [hz]))
    constructor
    · intro h
      have h2 := mul_lt_mul_of_pos_right h hpos
      rw [div_mul_cancel₀ _ (ne_of_gt hpos), zero_mul] at h2
      exact h2
    · intro h
      by_contra hc
      have hc' : 0 ≤ inner ℝ x y / (‖(x : V3)‖ * ‖(y : V3)‖) := le_of_not_gt hc
      have h2 := mul_nonneg hc' (le_of_lt hpos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)] at h2
      exact absurd h (not_lt.mpr h2)

/-- Vector-level π/2 bridge (dot form). -/
private theorem p6_vec_pi2_dot (x y : V3) :
    Real.pi / 2 < InnerProductGeometry.angle x y ↔ x ⬝ᵥ y < 0 := by
  rw [← inner_eq_dot x y]
  exact p6_vec_pi2 x y

/-- Rogers.hl:5003 `ARCV_GT_PI2`. -/
theorem ARCV_GT_PI2 (p u v : V3) :
    Real.pi / 2 < arcV p u v ↔ Real.cos (arcV p u v) < 0 := by
  have hden : 0 ≤ dist u p * dist v p := mul_nonneg dist_nonneg dist_nonneg
  have hcs : |(u - p) ⬝ᵥ (v - p)| ≤ dist u p * dist v p := by
    have h1 := norm_inner_le_norm (𝕜 := ℝ) (u - p) (v - p)
    rw [inner_eq_dot (u - p) (v - p), Real.norm_eq_abs, ← dist_eq_norm,
      ← dist_eq_norm] at h1
    exact h1
  rcases abs_le.mp hcs with ⟨hn1, hn2⟩
  set q : ℝ := (u - p) ⬝ᵥ (v - p) / (dist u p * dist v p) with hqdef
  have hq1 : -(1 : ℝ) ≤ q := by
    by_cases h0 : dist u p * dist v p = 0
    · rw [hqdef, h0, div_zero]
      norm_num
    · rw [hqdef, le_div_iff₀ (lt_of_le_of_ne hden (Ne.symm h0))]
      linarith
  have hq2 : q ≤ 1 := by
    by_cases h0 : dist u p * dist v p = 0
    · rw [hqdef, h0, div_zero]
      norm_num
    · rw [hqdef, div_le_iff₀ (lt_of_le_of_ne hden (Ne.symm h0))]
      linarith
  show Real.pi / 2 < Real.arccos q ↔ Real.cos (Real.arccos q) < 0
  rw [Real.cos_arccos hq1 hq2]
  have hkey : Real.pi / 2 < Real.arccos q ↔ Real.arccos (-q) < Real.pi / 2 := by
    rw [Real.arccos_neg]
    constructor <;> intro h <;> linarith
  exact hkey.trans ((Real.arccos_lt_pi_div_two (x := -q)).trans (by simp))

/-- `arcV` is symmetric in its last two arguments. -/
private theorem p6_arcV_comm (p u v : V3) : arcV p u v = arcV p v u := by
  unfold arcV
  simp only [WithLp.ofLp_sub]
  rw [dotProduct_comm, mul_comm]

/-- `arcV` expressed through Mathlib's real inner product (local copy of
`LocalAuto6.arcV_eq`, needed before that file can be imported). -/
private theorem p6_arcV_eq (u v w : V3) :
    arcV u v w = Real.arccos (inner ℝ (v - u) (w - u) / (dist v u * dist w u)) := by
  rw [arcV, ← inner_eq_dot]
  rfl

/-- Rogers.hl:5022 `XYOFCGX_lemma0`. -/
theorem XYOFCGX_lemma0 (V S : Set V3) (p w : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (hr : radV S < Real.sqrt 2)
    (hw : w ∈ V \ S) (hdw : dist p w ≤ radV S) (hcard : 1 < Nat.card S) :
    (∀ u ∈ S, Real.pi / 2 < arcV p w u) ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Real.pi / 2 < arcV p u v := by
  -- key geometry: two points at distance `< √2` from `a` and at distance `≥ 2`
  -- from each other subtend an obtuse angle at `a` (law of cosines).
  have key : ∀ a b c : V3, a ≠ b → a ≠ c → dist a b < Real.sqrt 2 →
      dist a c < Real.sqrt 2 → 2 ≤ dist b c → Real.cos (arcV a b c) < 0 := by
    intro a b c hab hac hdb hdc hbc
    have hid : 2 * ((b - a) ⬝ᵥ (c - a)) =
        dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2 := by
      have h := norm_sub_sq_real (b - a) (c - a)
      rw [inner_eq_dot] at h
      simp only [WithLp.ofLp_sub] at h ⊢
      have hsub : (b - a) - (c - a) = b - c := by abel
      rw [hsub] at h
      rw [dist_eq_norm, norm_sub_rev a b, dist_eq_norm, norm_sub_rev a c, dist_eq_norm]
      linarith
    have h1 : dist a b ^ 2 < 2 := by
      have hlt : |dist a b| < |Real.sqrt 2| := by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact hdb
      have := (sq_lt_sq).mpr hlt
      rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at this
    have h3 : dist a c ^ 2 < 2 := by
      have hlt : |dist a c| < |Real.sqrt 2| := by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (Real.sqrt_nonneg 2)]
        exact hdc
      have := (sq_lt_sq).mpr hlt
      rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at this
    have h4 : 4 ≤ dist b c ^ 2 := by
      have hle : |(2:ℝ)| ≤ |dist b c| := by
        rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg dist_nonneg]
        exact hbc
      have := (sq_le_sq).mpr hle
      norm_num at this ⊢
      exact this
    have hdot : (b - a) ⬝ᵥ (c - a) < 0 := by linarith [hid, h1, h3, h4]
    have hcs : |(b - a) ⬝ᵥ (c - a)| ≤ dist b a * dist c a := by
      have h := norm_inner_le_norm (𝕜 := ℝ) (b - a) (c - a)
      rw [inner_eq_dot, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm] at h
      exact h
    have hden : 0 < dist b a * dist c a :=
      mul_pos (dist_pos.mpr (Ne.symm hab)) (dist_pos.mpr (Ne.symm hac))
    rw [arcV]
    have hq1 : -(1:ℝ) ≤ ((b - a) ⬝ᵥ (c - a)) / (dist b a * dist c a) := by
      rw [le_div_iff₀ hden]
      nlinarith [(abs_le.mp hcs).1]
    have hq2 : ((b - a) ⬝ᵥ (c - a)) / (dist b a * dist c a) ≤ 1 := by
      rw [div_le_iff₀ hden]
      nlinarith [(abs_le.mp hcs).2]
    rw [Real.cos_arccos hq1 hq2]
    exact div_neg_of_neg_of_pos hdot hden
  have hSne : S.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h] at hcard
    simp at hcard
  have hp_ne (u : V3) (hu : u ∈ S) : p ≠ u := by
    rw [hp]
    exact CIRCUMCENTER_NOT_EQ S hS hcard u hu
  have hp_dist (u : V3) (hu : u ∈ S) : dist p u < Real.sqrt 2 := by
    rw [hp, ← OAPVION2 S hS u hu]
    exact hr
  have hpw : p ≠ w := by
    obtain ⟨u₀, hu₀⟩ := hSne
    intro hpeq
    have h1 : dist w u₀ < Real.sqrt 2 := by rw [← hpeq]; exact hp_dist u₀ hu₀
    have h2 : 2 ≤ dist w u₀ :=
      hV.dist_ge_two hw.1 (hSV hu₀) (by rintro rfl; exact hw.2 hu₀)
    have h3 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  constructor
  · intro u hu
    refine (ARCV_GT_PI2 p w u).mpr ?_
    rw [p6_arcV_comm p w u]
    exact key p u w (hp_ne u hu) hpw (hp_dist u hu) (lt_of_le_of_lt hdw hr)
      (hV.dist_ge_two (hSV hu) hw.1 (by rintro rfl; exact hw.2 hu))
  · intro u hu v hv huv
    exact (ARCV_GT_PI2 p u v).mpr
      (key p u v (hp_ne u hu) (hp_ne v hv) (hp_dist u hu) (hp_dist v hv)
        (hV.dist_ge_two (hSV hu) (hSV hv) huv))

/-- Rogers.hl:5180 `CARD_1_IMP_SING`. -/
theorem CARD_1_IMP_SING {α : Type*} (s : Set α) (h1 : s.Finite) (h2 : Nat.card s = 1) :
    ∃ x : α, s = {x} := by
  haveI := h1.fintype
  have hF : (h1.toFinset : Set α) = s := h1.coe_toFinset
  have hc : h1.toFinset.card = 1 := by
    have hct : h1.toFinset.card = Nat.card s := by
      rw [h1.card_toFinset, Nat.card_eq_fintype_card]
    omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
  refine ⟨x, ?_⟩
  rw [← hF, hx]
  simp

/-! ## Rogers.hl:5195-5365 — XYOFCGX pair comparisons, angle/azim identities -/

/-- Rogers.hl:5195 `XYOFCGX_1`. -/
theorem XYOFCGX_1 (V S : Set V3) (p : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (hr : radV S < Real.sqrt 2)
    (hcard : Nat.card S ≤ 1) :
    ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p := by
  intro u hu v hv
  have hfin : S.Finite :=
    finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp hS)
  have hpos : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨u, hu⟩, hfin⟩
  have hcard1 : Nat.card S = 1 := by omega
  obtain ⟨x, hx⟩ := CARD_1_IMP_SING S hfin hcard1
  have hux : u = x := by rw [hx] at hu; simpa using hu
  have hvx : v ≠ x := by
    intro h
    exact hv.2 (by rw [hx, h]; simp)
  rw [hp, hx, CIRCUMCENTER_1, hux, dist_self]
  exact dist_pos.mpr hvx

/-- Rogers.hl:5222 `CIRCUMCENTER_2`. (HOL `midpoint (a,b)`; Mathlib
`midpoint ℝ a b`.) -/
theorem CIRCUMCENTER_2 (a b : V3) : circumcenter {a, b} = midpoint ℝ a b := by
  rcases eq_or_ne a b with hab | hab
  · subst hab
    have hset : ({a, a} : Set V3) = {a} := by simp
    rw [hset, CIRCUMCENTER_1, midpoint_self]
  · have hmem_a : (a : V3) ∈ ({a, b} : Set V3) := by simp
    have hmem_b : (b : V3) ∈ ({a, b} : Set V3) := by simp
    have hsing : ({a, b} : Set V3) \ {a} = {b} := by
      ext z
      by_cases hz : z = a
      · subst hz; simp [hab]
      · by_cases hz2 : z = b
        · subst hz2; simp [hz]
        · simp [hz, hz2]
    have hsubne : (b - a) ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have key : AffineIndependent ℝ (fun x : ({a, b} : Set V3) => (x : V3)) := by
      rw [affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) hmem_a]
      rw [hsing, Set.image_singleton, vsub_eq_sub]
      rw [linearIndependent_unique_iff]
      exact hsubne
    have hma : (a : V3) ∈ ((affineSpan ℝ ({a, b} : Set V3) : Set V3)) :=
      SetLike.mem_coe.mpr (mem_affineSpan ℝ hmem_a)
    have hmb : (b : V3) ∈ ((affineSpan ℝ ({a, b} : Set V3) : Set V3)) :=
      SetLike.mem_coe.mpr (mem_affineSpan ℝ hmem_b)
    have hmid : (midpoint ℝ a b) ∈
        ((affineSpan ℝ ({a, b} : Set V3) : Set V3)) :=
      Convex.midpoint_mem (AffineSubspace.convex _) hma hmb
    refine OAPVION3_concl _ (not_not_intro key) _ hmid ⟨dist a b / 2, ?_⟩ |>.symm
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | rfl
    · rw [dist_midpoint_left, show ‖(2 : ℝ)‖⁻¹ = (1:ℝ) / 2 from by norm_num]; ring
    · rw [dist_midpoint_right, show ‖(2 : ℝ)‖⁻¹ = (1:ℝ) / 2 from by norm_num]; ring

/-- Rogers.hl:5243 `CARD_2_IMP_DOUBLE`. -/
theorem CARD_2_IMP_DOUBLE {α : Type*} (s : Set α) (h1 : s.Finite) (h2 : Nat.card s = 2) :
    ∃ a b : α, s = {a, b} ∧ a ≠ b := by
  haveI := h1.fintype
  have hF : (h1.toFinset : Set α) = s := h1.coe_toFinset
  have hc : h1.toFinset.card = 2 := by
    have hct : h1.toFinset.card = Nat.card s := by
      rw [h1.card_toFinset, Nat.card_eq_fintype_card]
    omega
  obtain ⟨x, y, hxy, hcard⟩ := Finset.card_eq_two.mp hc
  exact ⟨x, y, by rw [← hF, hcard]; simp, hxy⟩

/-- `b - midpoint a b = -(a - midpoint a b)`: the two endpoints of the
midpoint are opposite vectors from it. -/
private theorem p6_midpoint_sub (a b : V3) :
    b - midpoint ℝ a b = -(a - midpoint ℝ a b) := by
  rw [left_sub_midpoint, right_sub_midpoint, ← smul_neg, neg_sub]

/-- The angles from a point `v` to the two endpoints of a midpoint are
supplementary: `arcV m v b = π - arcV m v a`. -/
private theorem p6_arcV_midpoint (a b v : V3) :
    arcV (midpoint ℝ a b) v b = Real.pi - arcV (midpoint ℝ a b) v a := by
  set m := midpoint ℝ a b
  have hsub : b - m = -(a - m) := p6_midpoint_sub a b
  have hdist : dist b m = dist a m := by
    rw [dist_comm b, dist_comm a, dist_midpoint_left, dist_midpoint_right]
  rw [p6_arcV_eq, p6_arcV_eq]
  have harg : inner ℝ (v - m) (b - m) / (dist v m * dist b m) =
      -(inner ℝ (v - m) (a - m) / (dist v m * dist a m)) := by
    rw [hsub, hdist, inner_neg_right]
    ring
  rw [harg, Real.arccos_neg]

/-- Rogers.hl:5252 `XYOFCGX_2`. -/
theorem XYOFCGX_2 (V S : Set V3) (p : V3) (hV : Packing V) (hSV : S ⊆ V)
    (hS : ¬affineDependent S) (hp : p = circumcenter S) (hr : radV S < Real.sqrt 2)
    (hcard : Nat.card S = 2) :
    ∀ u ∈ S, ∀ v ∈ V \ S, dist v p > dist u p := by
  intro u hu v hv
  by_contra hcon
  have hle : dist v p ≤ dist u p := le_of_not_gt hcon
  have hurad : radV S = dist u p := by
    rw [hp, dist_comm]; exact OAPVION2 S hS u hu
  have hdv : dist p v ≤ radV S := by rw [dist_comm, hurad]; exact hle
  -- `v` also lies within the circumradius, so `XYOFCGX_lemma0` bounds the
  -- angles from `v` to every point of `S`.
  have h0 := (XYOFCGX_lemma0 V S p v hV hSV hS hp hr hv hdv (by omega)).1
  have hfin : S.Finite :=
    finite_set_of_fin_dim_affineIndependent (k := ℝ) (not_not.mp hS)
  obtain ⟨a, b, hSab, hab⟩ := CARD_2_IMP_DOUBLE S hfin hcard
  have ha : a ∈ S := by rw [hSab]; simp
  have hb : b ∈ S := by rw [hSab]; simp
  have hpa : p = midpoint ℝ a b := by rw [hp, hSab, CIRCUMCENTER_2]
  have hA : Real.pi / 2 < arcV p v a := h0 a ha
  have hB : Real.pi / 2 < arcV p v b := h0 b hb
  -- the two angles are supplementary, so they cannot both exceed `π/2`.
  have hrel : arcV p v b = Real.pi - arcV p v a := by
    rw [hpa]; exact p6_arcV_midpoint a b v
  rw [hrel] at hB
  linarith

/-- Rogers.hl:5292 `ANGLE_GT_PI2`. (HOL `angle (a,b,c)`; Mathlib
`EuclideanGeometry.angle a b c`, the angle at `b`.) -/
theorem ANGLE_GT_PI2 (a b c : V3) :
    Real.pi / 2 < EuclideanGeometry.angle a b c ↔ (a - b) ⬝ᵥ (c - b) < 0 :=
  p6_vec_pi2_dot (a - b) (c - b)

/-- Rogers.hl:5348 `AZIM_COMPL_EXT`. -/
theorem AZIM_COMPL_EXT (v w a b : V3) :
    azim v w b a =
      if azim v w a b = 0 then 0 else 2 * Real.pi - azim v w a b := by
  by_cases ha : Collinear3 v w a
  · simp [azim, ha]
  · by_cases hb : Collinear3 v w b
    · simp [azim, hb]
    · exact azim_compl ha hb

/-- Rogers.hl:5365 `AZIM_EQ_SYM`. (Part A boundary; part B
(`STRICT_CYCLIC_IMP_FAN`, Rogers.hl:5373) in `Kepler/Text/PackingAuto7`.) -/
theorem AZIM_EQ_SYM (v w a b c : V3) :
    azim v w b a = azim v w c a ↔ azim v w a b = azim v w a c := by
  by_cases ha : Collinear3 v w a
  · simp [azim, ha]
  · by_cases hb : Collinear3 v w b
    · have h0b : azim v w b a = 0 ∧ azim v w a b = 0 :=
        ⟨by simp [azim, hb], by simp [azim, hb]⟩
      by_cases hc : Collinear3 v w c
      · have h0c : azim v w c a = 0 ∧ azim v w a c = 0 :=
          ⟨by simp [azim, hc], by simp [azim, hc]⟩
        simp [h0b.1, h0b.2, h0c.1, h0c.2]
      · constructor
        · intro h
          have hca : azim v w c a = 0 := h.symm.trans h0b.1
          have hac : azim v w a c = 0 := (azim_eq_zero_symm hc ha).mp hca
          rw [h0b.2, hac]
        · intro h
          have hac : azim v w a c = 0 := h.symm.trans h0b.2
          have hca : azim v w c a = 0 := (azim_eq_zero_symm hc ha).mpr hac
          rw [h0b.1, hca]
    · by_cases hc : Collinear3 v w c
      · have h0c : azim v w c a = 0 ∧ azim v w a c = 0 :=
          ⟨by simp [azim, hc], by simp [azim, hc]⟩
        constructor
        · intro h
          have hba : azim v w b a = 0 := h.trans h0c.1
          have hab : azim v w a b = 0 := (azim_eq_zero_symm hb ha).mp hba
          rw [hab, h0c.2]
        · intro h
          have hab : azim v w a b = 0 := h.trans h0c.2
          have hba : azim v w b a = 0 := (azim_eq_zero_symm hb ha).mpr hab
          rw [hba, h0c.1]
      · constructor
        · intro h
          rw [azim_compl hb ha, azim_compl hc ha, h]
        · intro h
          rw [azim_compl ha hb, azim_compl ha hc, h]


end Kepler.Text
