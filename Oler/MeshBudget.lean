module

public import Oler.MeshRadius

/-! Total absolute mass of all cell and edge tests with marks in a fixed ball. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Local.Mesh
open MeasureTheory Real Metric Set


open Finset
variable {Y : Finset Space} {n : ℕ} {m : Mesh Y n} {B : ℝ}

theorem cell_cost (l : m.Laws) (c) {F : Set Space} (hf : MeasurableSet F) :
    |m.nuCell c F| ≤ 4*m.size c := by
  have hp := m.abs_P c hf
  have hγ := m.abs_P c MeasurableSet.univ
  rw [P_total,abs_neg] at hγ
  have hτ : 0 ≤ tau := by linarith [tau_lower]
  have hx : 0 ≤ tau*m.exposed.part c F := mul_nonneg hτ (m.exposed.nonneg c hf)
  have hu : tau*m.exposed.part c F ≤ tau*m.area c := by
    apply mul_le_mul_of_nonneg_left _ hτ
    rw [area,Pieces.part,part_apply hf,part_total]
    exact measureReal_mono Set.inter_subset_right (m.exposed.finite c)
  have hc := l.cells c
  rw [m.cell_eval,atom_eval _ hf]
  split at hc <;> rename_i h
  · rw [ite_eq_left h]
    split <;> apply abs_le.mpr <;> constructor <;> linarith [m.size_nonneg c]
  · rw [ite_eq_right h]
    split <;> apply abs_le.mpr <;> constructor <;> linarith [abs_le.mp hp,abs_le.mp hγ]

theorem bump_size (hc : m.Certificate) {E} (he : E ∈ m.edges) :
    0 ≤ Bump.bump (edgeLen E) ∧ Bump.bump (edgeLen E) ≤ 5/1000 := by
  obtain ⟨_,_,_,_,_,_,hl,hu⟩ := edge_geometry hc he
  unfold Bump.bump Bump.hi
  unfold Bump.hi at hu
  have h : (edgeLen E-63/50)^2/(13254/10000-63/50)^2 ≤ 1 := by
    rw [div_le_one (by norm_num : (0:ℝ) < (13254/10000-63/50)^2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hn : 0 ≤ (edgeLen E-63/50)^2/(13254/10000-63/50)^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor <;> linarith

theorem beta_size (hc : m.Certificate) (c) :
    ∑ E ∈ m.crit c, |m.incidence.beta c E| ≤ if m.gated c then (1:ℝ) else 0 := by
  by_cases hg : m.gated c
  · rw [ite_eq_left hg]
    have hg' := hg.2
    have ht : 0 ≤ ∑ E ∈ m.crit c, Bump.bump (edgeLen E) :=
      sum_nonneg fun E he => (bump_size hc (m.sub c he)).1
    have hh : ∑ E ∈ m.crit c, Bump.bump (edgeLen E) ≤ 1/100 :=
      (sum_le_sum fun E he => (bump_size hc (m.sub c he)).2).trans_eq (by
        rw [sum_const,hg']; norm_num)
    calc
      _ ≤ ∑ _E ∈ m.crit c, (1:ℝ)/2 := by
        refine sum_le_sum fun E he => ?_
        change |Bump.beta (m.crit c) (m.gate c) edgeLen E| ≤ _
        rw [Bump.beta,ite_eq_left (show m.gate c ∧ (m.crit c).card = 2 from hg),abs_mul,
          abs_of_pos (show 0 < rho/8 by linarith [rho_bounds.1])]
        have h₁ : |2*Bump.bump (edgeLen E) - ∑ e ∈ m.crit c, Bump.bump (edgeLen e)| ≤ 1/100 :=
          abs_le.mpr (by constructor <;> linarith [bump_size hc (m.sub c he)])
        exact (mul_le_mul_of_nonneg_left h₁ (by linarith [rho_bounds.1])).trans
          (by linarith [rho_bounds.2])
      _ = 1 := by rw [sum_const,hg'];norm_num
  · rw [ite_eq_right hg]
    exact le_of_eq (sum_eq_zero (fun E _ => by
      change |Bump.beta (m.crit c) (m.gate c) edgeLen E| = 0
      rw [Bump.beta,ite_eq_right (show ¬(m.gate c ∧ (m.crit c).card = 2) from hg),abs_zero]))

def sliceCost (m : Mesh Y n) (c : Fin n) (E : Finset Space) :=
  m.size c / (m.crit c).card + |m.incidence.beta c E|

theorem slice_total (hc : m.Certificate) (c) :
    ∑ E ∈ m.crit c, m.sliceCost c E ≤ m.size c + if m.gated c then 1 else 0 := by
  unfold sliceCost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add _ (beta_size hc c)
  by_cases h : (m.crit c).card = 0
  · simp [h,m.size_nonneg c]
  have hn : ((m.crit c).card:ℝ) ≠ 0 := by exact_mod_cast h
  exact (mul_div_cancel₀ _ hn).le


def edgeCost (m : Mesh Y n) (E : Finset Space) :=
  ∑ c, if E ∈ m.crit c then m.sliceCost c E else 0

theorem abs_share (m : Mesh Y n) (E : Finset Space) {F : Set Space} (hf : MeasurableSet F) :
    |Balance.share m.incidence (fun c => m.P c F) (fun c => atom (m.mark c) F) E| ≤
      m.edgeCost E := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro c _
  change |if E ∈ m.crit c then m.P c F / (m.crit c).card -
    m.incidence.beta c E * atom (m.mark c) F else 0| ≤ _
  split
  · apply (abs_sub _ _).trans
    rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (m.crit c).card by positivity),atom_eval _ hf]
    apply add_le_add (div_le_div_of_nonneg_right (m.abs_P c hf) (by positivity))
    split <;> simp
  · rw [abs_zero]

theorem edge_cost (m : Mesh Y n) (E : Finset Space) {F : Set Space} (hf : MeasurableSet F) :
    |m.nuEdge E F| ≤ 2*m.edgeCost E := by
  have hu := m.edge_zero E
  rw [m.edge_eval,Balance.edgeTerm,atom_total,mul_one] at hu
  have hh := m.abs_share E MeasurableSet.univ
  rw [m.edge_eval,Balance.edgeTerm,atom_eval _ hf]
  split <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hu,abs_le.mp hh,abs_le.mp (m.abs_share E hf)]

theorem Regular.edges_cost (d : m.Regular B) (hb : 0 ≤ B) (hy : UnitSet Y)
    (hc : m.Certificate) (z : Space) :
    ∑ E ∈ m.edges.filter (fun E => dist (edgeMark E) z ≤ B), m.edgeCost E ≤
      massCap B + gateBudget B := by
  let T := m.nearCells B z
  let A := m.edges.filter (fun E => dist (edgeMark E) z ≤ B)
  have hnear {c E} (he : E ∈ A) (hh : E ∈ m.crit c) : c ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,(dist_triangle _ (edgeMark E) _).trans ?_⟩
    rw [dist_comm (m.mark c)]
    linarith [(mem_filter.mp he).2,d.midpoint hc c E hh]
  unfold edgeCost
  rw [sum_comm]
  let f := fun c => ∑ E ∈ A, if E ∈ m.crit c then m.sliceCost c E else 0
  have heq : ∑ c ∈ T, f c = ∑ c, f c := by
    apply sum_subset (subset_univ _)
    intro c _ hn
    exact sum_eq_zero fun E he => ite_eq_right (fun hl => hn (hnear he hl))
  change ∑ c, f c ≤ _
  rw [← heq]
  calc
    _ ≤ ∑ c ∈ T, (m.size c + if m.gated c then 1 else 0) := by
      apply sum_le_sum
      intro c _
      unfold f
      rw [sum_ite_mem]
      apply le_trans _ (slice_total hc c)
      apply sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right)
      exact fun _ _ _ => add_nonneg (div_nonneg (m.size_nonneg _) (by positivity)) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add (d.mass hb hy (hc.laws hy) z) (d.gates hb hy hc z)

theorem Regular.marked_bound (d : m.Regular B) (hb : 0 ≤ B) (hy : UnitSet Y)
    (hc : m.Certificate) (z : Space) {Z F : Set Space} (hz : Z ⊆ closedBall z B)
    (hf : MeasurableSet F) :
    |m.marked Z F| ≤ 6*massCap B + 2*gateBudget B := by
  rw [marked,add_apply,sums,sums]
  have h₁ : |∑ c, (if m.mark c ∈ Z then m.nuCell c else 0 : SM) F| ≤ 4*massCap B := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (d.mass hb hy (hc.laws hy) z)
      (by norm_num : (0:ℝ) ≤ 4))
    rw [nearCells,mul_sum,sum_filter]
    apply sum_le_sum
    intro c _
    by_cases h : m.mark c ∈ Z
    · rw [ite_eq_left h,ite_eq_left (show dist (m.mark c) z ≤ 3*B/2 by
        linarith [mem_closedBall.mp (hz h)])]
      exact cell_cost (hc.laws hy) c hf
    rw [ite_eq_right h,zero_apply,abs_zero]
    split <;> linarith [m.size_nonneg c]
  have h₂ : |∑ E ∈ m.edges, (if edgeMark E ∈ Z then m.nuEdge E else 0 : SM) F| ≤
      2*(massCap B + gateBudget B) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (d.edges_cost hb hy hc z)
      (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum,sum_filter]
    apply sum_le_sum
    intro E _
    by_cases h : edgeMark E ∈ Z
    · rw [ite_eq_left h,ite_eq_left (mem_closedBall.mp (hz h))]
      exact edge_cost m E hf
    rw [ite_eq_right h,zero_apply,abs_zero]
    split
    · exact (abs_nonneg _).trans (edge_cost m E hf)
    · exact le_rfl
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

end Oler.Local.Mesh
