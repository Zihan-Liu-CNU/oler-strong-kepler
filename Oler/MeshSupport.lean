module

public import Oler.MeshBudget
public import Oler.CutSupport

/-! Support of all signed pieces, from Euclidean incidence information. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Local.Mesh
open MeasureTheory Real Metric Set


open Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {B : ℝ}

theorem atom_local {p : Space} {F A : Set Space} (hf : MeasurableSet F)
    (ha : MeasurableSet A) (hp : p ∈ A) : atom p (F ∩ A) = atom p F := by
  rw [atom_eval p (hf.inter ha),atom_eval p hf]
  simp [hp]

theorem Regular.P_local (d : m.Regular B) (c : Fin n)
    {F A : Set Space} (hf : MeasurableSet F) (ha : MeasurableSet A)
    (h : closedBall (m.mark c) (B/8) ⊆ A) : m.P c (F ∩ A) = m.P c F := by
  rw [P_eval,P_eval,Pieces.part,part_apply (hf.inter ha),part_apply hf,Set.inter_assoc,
    Set.inter_eq_self_of_subset_right ((d.bulk c).trans h)]
  congr 1
  apply sum_congr rfl
  intro p hp
  by_cases he : m.coef c p = 0
  · rw [he,zero_mul,zero_mul]
  rw [atom_local hf ha (h (d.sites c p hp he))]

theorem Regular.cell_local (d : m.Regular B) (hb : 0 ≤ B) (c) :
    (m.nuCell c).restrict (closedBall (m.mark c) (B/4)) = m.nuCell c := by
  apply VectorMeasure.ext
  intro F hf
  let A := closedBall (m.mark c) (B/4)
  have ha : MeasurableSet A := measurableSet_closedBall
  have hp : m.mark c ∈ A := mem_closedBall_self (by positivity)
  have h : closedBall (m.mark c) (B/8) ⊆ A := closedBall_subset_closedBall (by linarith)
  have he : m.exposed.part c (F ∩ A) = m.exposed.part c F := by
    rw [Pieces.part,part_apply (hf.inter ha),part_apply hf,Set.inter_assoc,
      Set.inter_eq_self_of_subset_right ((d.exposed c).trans h)]
  rw [VectorMeasure.restrict_apply _ ha hf,cell_eval,cell_eval,
    d.P_local c hf ha h,atom_local hf ha hp,he]

theorem Regular.edge_local (d : m.Regular B) (hb : 0 ≤ B) (hc : m.Certificate)
    (E : Finset Space) :
    (m.nuEdge E).restrict (closedBall (edgeMark E) (B/4)) = m.nuEdge E := by
  apply VectorMeasure.ext
  intro F hf
  let A := closedBall (edgeMark E) (B/4)
  have ha : MeasurableSet A := measurableSet_closedBall
  have hp : edgeMark E ∈ A := mem_closedBall_self (by positivity)
  rw [VectorMeasure.restrict_apply _ ha hf,edge_eval,edge_eval,Balance.edgeTerm,
    Balance.edgeTerm,atom_local hf ha hp,Balance.share,Balance.share]
  congr 1
  apply sum_congr rfl
  intro c _
  split
  · rename_i he
    have h : closedBall (m.mark c) (B/8) ⊆ A := by
      intro x hx
      apply (dist_triangle _ (m.mark c) _).trans
      rw [dist_comm (m.mark c)]
      linarith [mem_closedBall.mp hx,d.midpoint hc c E he]
    rw [d.P_local c hf ha h,atom_local hf ha (h (mem_closedBall_self (by positivity)))]
  · rfl
end Oler.Local.Mesh
