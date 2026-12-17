module

public import Oler.Partition

/-! The cell charges of (10.1) as Mathlib signed measures.
Short pairs are counted once at each endpoint, with factor b/(2π). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Local
open MeasureTheory Finset Real

def value (v w : Space) := kiss ‖v-w‖
def kappa (Y : Finset Space) (v : Space) :=
  12 - ∑ w ∈ Y.erase v, value v w
def contactLoss (Y : Finset Space) : SM :=
  ∑ v ∈ Y, (b * kappa Y v) • atom v

theorem loss_eval (Y : Finset Space) (F : Set Space) :
    contactLoss Y F = ∑ v ∈ Y, b * kappa Y v * atom v F := by
  rw [contactLoss,sums]
  simp only [smul_apply,smul_eq_mul]

theorem loss_nonneg {Y : Finset Space} (hk : ∀ v ∈ Y, 0 ≤ kappa Y v)
    {F : Set Space} (hf : MeasurableSet F) : 0 ≤ contactLoss Y F := by
  rw [loss_eval]
  exact sum_nonneg fun p hp => mul_nonneg
    (mul_nonneg (by linarith [b_bounds.1]) (hk p hp)) (atom_nonneg p hf)

theorem far_zero {v w : Space} (h : 2*R ≤ ‖v-w‖) : value v w = 0 := by
  unfold value kiss
  unfold R at h
  exact max_eq_left (by linarith [rho_bounds.1])

/-- Raw finite decomposition. No balance equation, score sign, cut estimate,
or partition additivity on arbitrary cuts is a field of this structure. -/
structure Mesh (Y : Finset Space) (n : ℕ) where
  bulk : Pieces n volume (covered Y)
  exposed : Pieces n (surface Y) Set.univ
  omega : Fin n → Space → ℝ
  theta : Fin n → Space → Space → ℝ
  solid : ∀ p ∈ Y, ∑ c, omega c p = 4*π
  around : ∀ p ∈ Y, ∀ q ∈ Y.erase p, ‖p-q‖ < 2*R → ∑ c, theta c p q = 2*π
  mark : Fin n → Space
  edges : Finset (Finset Space)
  crit : Fin n → Finset (Finset Space)
  sub : ∀ c, crit c ⊆ edges
  gate : Fin n → Prop

namespace Mesh
variable {Y : Finset Space} {n : ℕ} (m : Mesh Y n)

def coef (c : Fin n) (p : Space) :=
  (1+12*b)/(4*π) * m.omega c p -
    b/(2*π) * (∑ q ∈ Y.erase p, m.theta c p q * value p q)

def gamma (c : Fin n) :=
  rho * volume.real (m.bulk.body c) - (∑ p ∈ Y, m.coef c p)

def P (c : Fin n) : SM :=
  (∑ p ∈ Y, m.coef c p • atom p) - rho • m.bulk.part c

theorem P_eval (c : Fin n) (F : Set Space) :
    m.P c F = (∑ p ∈ Y, m.coef c p * atom p F) - rho * m.bulk.part c F := by
  rw [P,sub_apply,sums]
  simp only [smul_apply,smul_eq_mul]

theorem P_total (c : Fin n) : m.P c Set.univ = -m.gamma c := by
  rw [P_eval,gamma,Pieces.part,part_total]
  simp only [atom_total,mul_one,neg_sub]

theorem coef_sum (p : Space) (hp : p ∈ Y) : ∑ c, m.coef c p = 1+b*kappa Y p := by
  have ht : ∑ c, ∑ q ∈ Y.erase p, m.theta c p q * value p q =
      ∑ q ∈ Y.erase p, 2*π * value p q := by
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    rw [← sum_mul]
    rcases lt_or_ge ‖p-q‖ (2*R) with h|h
    · rw [m.around p hp q hq h]
    · rw [far_zero h,mul_zero,mul_zero]
  unfold coef kappa
  rw [sum_sub_distrib,← mul_sum,← mul_sum,m.solid p hp,ht,← mul_sum]
  field_simp
  ring

/-- Equation (10.2), including boundary cuts that pass through atoms. -/
theorem sum_P {F : Set Space} (hf : MeasurableSet F) :
    (∑ c, m.P c) F = count Y F + contactLoss Y F - rho * volume.real (F ∩ covered Y) := by
  rw [sums]
  simp only [P_eval,sum_sub_distrib]
  rw [← mul_sum,m.bulk.additivity hf, sum_comm,count,sums,loss_eval,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [← sum_mul,m.coef_sum p hp]
  ring

def edgeLen (E : Finset Space) := (∑ p ∈ E, ∑ q ∈ E, ‖p-q‖)/2
def edgeMark (E : Finset Space) : Space := (1/2:ℝ) • ∑ p ∈ E, p

def incidence : Balance.Incidence (Fin n) (Finset Space) :=
  Bump.incidence univ m.edges m.crit (fun c _ => m.sub c) m.gate edgeLen m.gamma

def cluster (E : Finset Space) := Balance.cluster m.incidence E
def area (c : Fin n) := m.exposed.part c Set.univ

/-- These are precisely the local estimates still required of the mesh.
The third field subsumes both the one-center identity and the other
noncritical scores. A critical cell has no exposed patch. -/
structure Laws : Prop where
  kissing : ∀ p ∈ Y, 0 ≤ kappa Y p
  edges : ∀ E ∈ m.edges, 0 ≤ m.cluster E
  cells : ∀ c, tau*m.area c ≤ if (m.crit c).Nonempty then 0 else m.gamma c

def nuCell (c : Fin n) : SM :=
  (if (m.crit c).Nonempty then 0 else m.P c + m.gamma c • atom (m.mark c)) +
    tau • (m.exposed.part c - m.area c • atom (m.mark c))

def nuEdge (E : Finset Space) : SM :=
  (∑ c, if E ∈ m.crit c then ((m.crit c).card:ℝ)⁻¹ • m.P c -
    m.incidence.beta c E • atom (m.mark c) else 0) + m.cluster E • atom (edgeMark E)

theorem cell_eval (c : Fin n) (F : Set Space) :
    m.nuCell c F =
      (if (m.crit c).Nonempty then 0 else m.P c F + m.gamma c * atom (m.mark c) F) +
        tau * (m.exposed.part c F - m.area c * atom (m.mark c) F) := by
  unfold nuCell
  split <;> simp only [add_apply,zero_apply,sub_apply,smul_apply,smul_eq_mul]

theorem edge_eval (E : Finset Space) (F : Set Space) :
    m.nuEdge E F = Balance.edgeTerm m.incidence (fun c => m.P c F)
      (fun c => atom (m.mark c) F) (fun E => atom (edgeMark E) F) E := by
  rw [nuEdge,add_apply,sums,smul_apply,smul_eq_mul]
  unfold Balance.edgeTerm Balance.share cluster
  congr 1
  change _ = ∑ c, if E ∈ m.crit c then
    m.P c F / (m.crit c).card - m.incidence.beta c E * atom (m.mark c) F else 0
  apply sum_congr rfl
  intro c _
  split <;> simp only [sub_apply,smul_apply,smul_eq_mul,zero_apply,inv_mul_eq_div]

theorem cell_zero (c : Fin n) : m.nuCell c Set.univ = 0 := by
  rw [cell_eval,P_total,atom_total]
  unfold area
  split <;> ring

theorem edge_zero (E : Finset Space) : m.nuEdge E Set.univ = 0 := by
  rw [edge_eval]
  simp only [P_total,atom_total]
  exact Balance.zero_mass m.incidence E

end Mesh
end Oler.Local
