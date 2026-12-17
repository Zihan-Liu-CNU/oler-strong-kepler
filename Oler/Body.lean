module

public import Oler.Constants
public import Oler.Tetrahedron
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Theorem 1.1, the body and the normalizations used in the cut argument. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open MeasureTheory Real Set

/-- Mathlib uses diameter^2 in its Hausdorff outer measure.
Multiplication by pi/4 gives the conventional normalization in dimension 2. -/
def surfaceMeasure (K : Set Space) : Measure Space :=
  ENNReal.ofReal (π/4) • (μH[2] : Measure Space).restrict (frontier K)
def S (K : Set Space) := (surfaceMeasure K).real univ
def V (K : Set Space) := (volume : Measure Space).real K
def Body (K : Set Space) := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
def Polytope (K : Set Space) := ∃ A : Finset Space, K = convexHull ℝ (A : Set Space)
def Fits (K : Set Space) (t : ℝ) (X : Finset Space) : Prop :=
  UnitSet X ∧ (X : Set Space) ⊆ (fun x : Space => t • x) '' K
def excess (K : Set Space) (t : ℝ) (X : Finset Space) : ℝ :=
  (X.card:ℝ) - rho * V K * t^3
def Upper (K : Set Space) (C : ℝ) (rate : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ X : Finset Space, Fits K t X →
    (X.card:ℝ) ≤ √2 * V K * t^3 + S K / √3 * t^2 + C * rate t
def powerRate (t : ℝ) := t ^ (5/3:ℝ)
def Roundness (r s : ℝ) (K : Set Space) : Prop :=
  ∃ x : Space, Metric.closedBall x r ⊆ K ∧ K ⊆ Metric.closedBall x s

/-- Universal quantification over all finite configurations is the upper-bound
formulation. This is a definition of the goal, not a proof. -/
def Theorem11 : Prop :=
  (∀ K, Body K → ∃ C, 0 ≤ C ∧ Upper K C powerRate) ∧
  (∀ r s : ℝ, 0 < r → r < s → ∃ C, 0 ≤ C ∧
    ∀ K, Body K → Roundness r s K → Upper K C powerRate) ∧
  (∀ K, Body K → Polytope K → ∃ C, 0 ≤ C ∧ Upper K C id)

end Oler
