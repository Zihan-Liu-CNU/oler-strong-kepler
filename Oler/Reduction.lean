module

public import Oler.Patches
public import Oler.Maximum

/-! A conditional reduction of all three clauses of Theorem 1.1.
The two predicates below are open geometric obligations, not axioms. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Real Set

/-- Uniform large-scale window construction, for roundness r,s. -/
def BallConstruction : Prop :=
  ∀ r s : ℝ, 0 < r → r < s → ∃ C T : ℝ, 0 ≤ C ∧
    ∀ K, ∀ k : Round K r s, ∀ t : ℝ, 1 ≤ t → T ≤ t →
      ∀ X, Fits K t X → Nonempty (BallData k t (t^(1/3:ℝ)) X C)

/-- Large-scale trimmed facet windows, for one polytope at a time. -/
def FacetConstruction : Prop :=
  ∀ K, Body K → Polytope K → ∃ C T : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → T ≤ t → ∀ X, Fits K t X → Nonempty (Prisms K t X C)

theorem uniform_from_balls (hb : BallConstruction) (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    ∃ D, 0 ≤ D ∧ ∀ K, Body K → Roundness r s K → Upper K D powerRate := by
  obtain ⟨C,T,hc,h⟩ := hb r s hr hrs
  have hC : 0 ≤ patchConstant r s C := (show 0 ≤ C+5 by linarith).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hp : 0 ≤ 2*scaleFactor (patchConstant r s C) := by unfold scaleFactor; positivity
  apply extend_rate (T := T) hp (fun _ ht => one_le_rpow ht (by norm_num : (0:ℝ) ≤ 5/3)) Body
  intro K hK hk t ht hT X hx
  obtain ⟨c,hi,ho⟩ := hk
  let k : Round K r s := ⟨hK,c,hr,hrs,hi,ho⟩
  obtain ⟨d⟩ := h K k t ht hT X hx
  have ht' : 0 < t := by linarith
  let w := d.witness ht' (rpow_pos_of_pos ht' _) hc
    (rpow_le_self_of_one_le ht (by norm_num))
  have hu := assemble w
  conv_rhs at hu => rw [optimize ht]
  unfold powerRate at hu
  linarith only [hu,w.goodDelta]

theorem polytope_from_prisms (hf : FacetConstruction) {K : Set Space}
    (hK : Body K) (hp : Polytope K) : ∃ D, 0 ≤ D ∧ Upper K D id := by
  obtain ⟨r,s,_,_,hks⟩ := round_of_body hK
  obtain ⟨C,T,hc,h⟩ := hf K hK hp
  have hh : ∀ K', K' = K → Roundness r s K' → ∀ t : ℝ, 1 ≤ t → T ≤ t →
      ∀ X, Fits K' t X → excess K' t X ≤ S K' / √3 * t^2 + C*id t := by
    rintro _ rfl _ t ht hT X hx
    obtain ⟨d⟩ := h t ht hT X hx
    have hd : 0 ≤ ∑ i, (d.w i).depth := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg (fun p h => ((d.w i).height p h).1)
    simp only [id]
    linarith only [d.estimate,hd,d.core.delta_nonneg]
  obtain ⟨D,hd,hu⟩ := extend_rate (f := id) hc (fun _ ht => ht) (fun K' => K' = K) hh
  exact ⟨D,hd,hu K rfl hks⟩

/-- Main checked implication. Neither argument has been discharged. -/
theorem theorem11_of_geometry (balls : BallConstruction) (facets : FacetConstruction) :
    Theorem11 := by
  refine ⟨?_,uniform_from_balls balls,fun _ => polytope_from_prisms facets⟩
  intro K hK
  obtain ⟨r,s,hr,hrs,h⟩ := round_of_body hK
  obtain ⟨C,hc,hu⟩ := uniform_from_balls balls r s hr hrs
  exact ⟨C,hc,hu K hK h⟩

/-- The same conditional estimate in the literal maximum notation. -/
theorem max_bound_of_balls (balls : BallConstruction) {K : Set Space} (hK : Body K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → (NK K t : ℝ) ≤
      √2 * V K * t^3 + S K / √3 * t^2 + C * t^(5/3:ℝ) := by
  obtain ⟨r,s,hr,hrs,h⟩ := round_of_body hK
  obtain ⟨C,hc,hu⟩ := uniform_from_balls balls r s hr hrs
  exact ⟨C,hc,(upper_iff_max hK C powerRate).mp (hu K hK h)⟩
end Oler
