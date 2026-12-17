module

public import Oler.FiniteFlags
public import Oler.Bump
public import Oler.Reflection
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Concrete geometric scores in the coordinates of the marked edge.
The identification of this cone-volume convention with an external
Marchal-cell library is a separate obligation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Edge
open Real Finset MeasureTheory

def listOf {α : Type*} (S : Set α) : Finset α := if h : S.Finite then h.toFinset else ∅
theorem listOf_coe {α : Type*} {S : Set α} (hs : S.Finite) : (listOf S : Set α) = S := by
  unfold listOf
  rw [dite_eq_left hs,Set.Finite.coe_toFinset]

def loc (p : Point) := Euclid.splitSpace.symm p

theorem loc_sq (p q : Point) : ‖loc p - loc q‖^2 = d2 p q := by
  rw [← Euclid.split_sq]; simp [loc]

def lengthOf (E : Finset Point) : ℝ := (∑ p ∈ E, ∑ q ∈ E, √(d2 p q))/2
theorem length_pair {p q : Point} (hne : p ≠ q) :
    lengthOf {p,q} = √(d2 p q) := by
  unfold lengthOf
  rw [sum_pair hne,sum_pair hne,sum_pair hne,d2_self,d2_self,d2_comm q p,sqrt_zero]
  ring

variable (e : Edge)

def ends : Finset Point := {e.left,e.right}
theorem distinct : e.left ≠ e.right := by
  intro hh
  have he := congrArg Prod.fst hh
  change -e.a = e.a at he
  linarith [e.amin]

theorem length_ends : lengthOf e.ends = 2*e.a := by
  rw [ends,length_pair e.distinct,d2,left,right]
  have h : 0 ≤ 2*e.a := by linarith [e.amin]
  simp only [sub_self,norm_zero]
  rw [show (-e.a-e.a)^2+(0:ℝ)^2 = (2*e.a)^2 by ring,sqrt_sq h]

def vertices (r : Record) := e.ends ∪ listOf r.1
def pairs (r : Record) := (e.vertices r).powersetCard 2
def criticalSet (h : ℝ) (r : Record) :=
  (e.pairs r).filter (fun E => Bump.critical h (lengthOf E))

theorem incident (r : Record) : e.ends ∈ e.pairs r :=
  mem_powersetCard.mpr ⟨subset_union_left,card_pair e.distinct⟩
theorem critical_iff (h : ℝ) (r : Record) :
    e.ends ∈ e.criticalSet h r ↔ Bump.critical h (2*e.a) := by
  simp only [criticalSet,mem_filter,e.incident r,true_and,e.length_ends]

def oppositePair (h : ℝ) (r : Record) :=
  (e.vertices r).card = 4 ∧
   ∀ E ∈ e.criticalSet h r, ∀ F ∈ e.criticalSet h r, E ≠ F → Disjoint E F

def correction (h : ℝ) (r : Record) :=
  Bump.beta (e.criticalSet h r) (e.oppositePair h r) lengthOf

theorem correction_sum (h : ℝ) (r : Record) : ∑ E ∈ e.criticalSet h r, e.correction h r E = 0 :=
  Bump.beta_cancel _ _ _

/-- Three-center pieces use the crossing point. A four-center piece
uses exactly the tetrahedron of its centers. -/
def shape (r : Record) : Set Space :=
  let vs := loc '' (e.vertices r : Set Point)
  convexHull ℝ (if (e.vertices r).card = 3 then insert (loc (0,r.2)) vs else vs)

/-- Tangent cone translated to the origin and truncated at radius one. -/
def conePart (K : Set Space) (p : Space) :=
  {x : Space | ‖x‖ ≤ 1 ∧ ∃ y ∈ K, ∃ t : ℝ, 0 ≤ t ∧ x = t • (y-p)}

def solid (K : Set Space) (p : Space) := 3 * volume.real (conePart K p)
def middle (E : Finset Point) := (1/2:ℝ) • ∑ p ∈ E, loc p
def dihedral (K : Set Space) (E : Finset Point) :=
  3/2 * volume.real (conePart K (middle E))

theorem middle_pair {p q : Point} (hne : p ≠ q) :
    middle {p,q} = (1/2:ℝ) • (loc p + loc q) := by rw [middle,sum_pair hne]

def gamma (r : Record) :=
  rho * volume.real (e.shape r) -
    (1+12*b)/(4*π) * (∑ p ∈ e.vertices r, solid (e.shape r) (loc p)) +
    b/π * (∑ E ∈ e.pairs r, dihedral (e.shape r) E * kiss (lengthOf E))

def portion (h : ℝ) (r : Record) :=
  e.gamma r / (e.criticalSet h r).card + e.correction h r e.ends

def slope := rho*(e.a*e.m^2/3) - (1+12*b)/(4*π)*(2*(1-e.a/R)) + b/π*kiss (2*e.a)
def sector (θ : ℝ) := rho * (e.a*e.m^2/3*θ) -
  (1+12*b)/(4*π)*(2*θ*(1-e.a/R)) + b/π*(θ*kiss (2*e.a))
theorem sector_linear (θ : ℝ) : e.sector θ = e.slope*θ := by unfold sector slope; ring
theorem sector_null : e.sector 0 = 0 := by rw [sector_linear,mul_zero]

/-- Normalization of the cell score under halving of Hales's lengths.
The volume in the unscaled convention is eight times the new volume. -/
theorem normalize_gamma {m₁ m₂ : ℝ} (h₁ : rho*m₁ = 1+12*b) (h₂ : rho*m₂ = b)
    (V Ω D : ℝ) :
    rho/8 * (8*V - (2*m₁/π)*Ω + 8*m₂/π*D) =
      rho*V - (1+12*b)/(4*π)*Ω + b/π*D := by
  rw [← h₁,← h₂]
  ring

def rule (h : ℝ) : Rule where
  theta r := dihedral (e.shape r) e.ends
  gamma := e.gamma
  k r := (e.criticalSet h r).card
  beta r := e.correction h r e.ends
  slope := e.slope
end Oler.Edge
