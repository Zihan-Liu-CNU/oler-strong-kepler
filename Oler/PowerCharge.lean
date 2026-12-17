module

public import Oler.PowerSite
public import Oler.GeometricMeshes

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Local.Mesh Finset
variable {Y : Finset Space} {Z A : Set Space}

def mass (Y : Finset Space) (k : Key) (A : Set Space) :=
  (∑ p ∈ k.1, co Y k p * atom p A) - rho * volume.real (A ∩ body Y k)

def score (Y : Finset Space) (k : Key) :=
  rho * volume.real (body Y k) - ∑ p ∈ k.1, co Y k p

def patchMass (Y : Finset Space) (k : Key) (A : Set Space) :=
  (surface Y).real (A ∩ skin k.1)

def patchArea (Y : Finset Space) (k : Key) := (surface Y).real (skin k.1)

def beta (s : Finset Space) := Bump.beta (critical s) (opposite s) edgeLen

def cellPay (Y : Finset Space) (k : Key) (A : Set Space) :=
  (if (critical k.1).Nonempty then 0 else mass Y k A + score Y k * atom (mark k) A) +
    tau * (patchMass Y k A - patchArea Y k * atom (mark k) A)

def edgePay (Y : Finset Space) (k : Key) (A : Set Space) (E : Finset Space) :=
  mass Y k A / (critical k.1).card - beta k.1 E * atom (mark k) A +
    (score Y k / (critical k.1).card + beta k.1 E) * atom (edgeMark E) A

def pay (Y : Finset Space) (k : Key) (Z A : Set Space) :=
  cellPay Y k A * atom (mark k) Z +
    ∑ E ∈ critical k.1, edgePay Y k A E * atom (edgeMark E) Z

theorem mass_eq (hy : UnitSet Y) (i : Fin (keys Y).card) (ha : MeasurableSet A) :
    (mesh Y hy).P i A = mass Y (idx Y i) A := by
  rw [P_eval,Pieces.part,part_apply ha,mass]
  congr 1
  symm
  exact sum_subset (idx_valid hy i).data.1 (fun p _ hp => by rw [co_zero Y hp,zero_mul])

theorem score_eq (hy : UnitSet Y) (i : Fin (keys Y).card) :
    (mesh Y hy).gamma i = score Y (idx Y i) := by
  rw [gamma,score,← co_sum (idx_valid hy i)]
  rfl

theorem pay_cell (hy : UnitSet Y) (i : Fin (keys Y).card) (ha : MeasurableSet A) :
    (mesh Y hy).nuCell i A = cellPay Y (idx Y i) A := by
  rw [cell_eval,mass_eq hy i ha,score_eq,area_eq,Pieces.part,part_apply ha]
  rfl

theorem pay_edge (hy : UnitSet Y) (E : Finset Space) (ha : MeasurableSet A) :
    (mesh Y hy).nuEdge E A =
      ∑ i : Fin (keys Y).card, if E ∈ critical (idx Y i).1 then edgePay Y (idx Y i) A E else 0 := by
  rw [edge_eval,Balance.edgeTerm,Balance.share,Balance.cluster,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mass_eq hy i ha,show (mesh Y hy).incidence.gamma i = score Y (idx Y i) from score_eq hy i]
  change (if E ∈ critical (idx Y i).1 then _ else _) +
    (if E ∈ critical (idx Y i).1 then _ else _) * _ = _
  split
  · rfl
  · simp

theorem marked_eq (hy : UnitSet Y) (hz : MeasurableSet Z) (ha : MeasurableSet A) :
    (mesh Y hy).marked Z A = ∑ k ∈ keys Y, pay Y k Z A := by
  rw [marked_eval _ hz,← sum_idx]
  simp only [pay_cell hy _ ha,pay_edge hy _ ha,sum_mul,pay,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  change (∑ E ∈ critical Y, (if E ∈ critical (idx Y i).1 then _ else 0) * _) = _
  rw [← sum_subset (critical_mono (idx_valid hy i).data.1) (f := fun E =>
    (if E ∈ critical (idx Y i).1 then edgePay Y (idx Y i) A E else 0) * atom (edgeMark E) Z)
      (fun E _ hn => by simp [hn])]
  exact sum_congr rfl fun E he => by rw [ite_eq_left he]

end Oler.Power
