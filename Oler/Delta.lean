module

public import Oler.Mesh

/-! Construction of Δ and the zero-mass terms, assuming a mesh and
the local score bounds. The support and naturality assertions are separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Local.Mesh
open MeasureTheory Finset Metric
variable {Y : Finset Space} {n : ℕ} (m : Mesh Y n)

def total : SM := (∑ c, m.nuCell c) + ∑ E ∈ m.edges, m.nuEdge E

theorem total_zero : m.total Set.univ = 0 := by
  rw [total,add_apply,sums,sums]
  simp [cell_zero,edge_zero]

def inside : SM :=
  m.total - count Y + rho • boundedPart volume (covered Y) (covered_compact Y).measure_lt_top.ne

theorem inside_eval {F : Set Space} (hf : MeasurableSet F) :
    m.inside F = m.total F - count Y F + rho * volume.real (F ∩ covered Y) := by
  rw [inside,add_apply,sub_apply,smul_apply,smul_eq_mul,part_apply hf]

def bonus (c : Fin n) (F : Set Space) :=
  (if (m.crit c).Nonempty then 0 else m.gamma c * atom (m.mark c) F) -
    tau * m.area c * atom (m.mark c) F

theorem bonus_nonneg (h : m.Laws) (c : Fin n) {F : Set Space} (hf : MeasurableSet F) :
    0 ≤ m.bonus c F := by
  have hx := mul_le_mul_of_nonneg_right (h.cells c) (atom_nonneg (m.mark c) hf)
  unfold bonus
  split <;> rename_i ht <;> simp [ht] at hx <;> linarith

theorem bookkeeping (F : Set Space) :
    m.total F = (∑ c, m.P c) F + tau*(∑ c, m.exposed.part c F) +
      (∑ c, m.bonus c F) + ∑ E ∈ m.edges, m.cluster E * atom (edgeMark E) F := by
  have h := Balance.cut_identity m.incidence (fun c => m.P c F)
    (fun c => atom (m.mark c) F) (fun E => atom (edgeMark E) F)
  change (∑ c, if (m.crit c).Nonempty then 0 else m.P c F + m.gamma c * atom (m.mark c) F) +
      (∑ E ∈ m.edges, Balance.edgeTerm m.incidence (fun c => m.P c F)
        (fun c => atom (m.mark c) F) (fun E => atom (edgeMark E) F) E) =
    (∑ c, m.P c F) +
      (∑ c, if (m.crit c).Nonempty then 0 else m.gamma c * atom (m.mark c) F) +
      ∑ E ∈ m.edges, m.cluster E * atom (edgeMark E) F at h
  rw [total,add_apply,sums,sums,sums]
  simp only [cell_eval,edge_eval,bonus,mul_sub,← mul_assoc,sum_add_distrib,sum_sub_distrib,
    ← mul_sum]
  linarith only [h]

/-- The surface mass stays on the actual patches, even if a cut passes
through an atom or an entire cell mark. -/
theorem inside_formula {F : Set Space} (hf : MeasurableSet F) :
    m.inside F = contactLoss Y F + tau*(surface Y).real F +
      (∑ c, m.bonus c F) + ∑ E ∈ m.edges, m.cluster E * atom (edgeMark E) F := by
  rw [inside_eval _ hf,bookkeeping,sum_P _ hf,m.exposed.additivity hf,Set.inter_univ]
  ring

theorem inside_lower (h : m.Laws) {F : Set Space} (hf : MeasurableSet F) :
    contactLoss Y F + tau*(surface Y).real F ≤ m.inside F := by
  rw [m.inside_formula hf]
  exact le_trans (le_add_of_nonneg_right (sum_nonneg fun c _ => m.bonus_nonneg h c hf))
    (le_add_of_nonneg_right (sum_nonneg fun E he =>
      mul_nonneg (h.edges E he) (atom_nonneg _ hf)))

theorem inside_nonneg (h : m.Laws) : 0 ≤ m.inside := by
  apply VectorMeasure.le_iff.mpr
  intro F hf
  rw [zero_apply]
  exact (add_nonneg (loss_nonneg h.kissing hf)
    (mul_nonneg (by linarith [tau_lower] : 0 ≤ tau) measureReal_nonneg)).trans
      (m.inside_lower h hf)

def Delta (h : m.Laws) : Measure Space :=
  positive m.inside (m.inside_nonneg h) +
    ENNReal.ofReal rho • (volume.restrict (covered Y)ᶜ : Measure Space)

theorem exterior_finite {F : Set Space} (hb : volume F ≠ ⊤) :
    (ENNReal.ofReal rho • (volume.restrict (covered Y)ᶜ : Measure Space)) F ≠ ⊤ := by
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top hb (Measure.restrict_le_self F))

theorem Delta_finite (h : m.Laws) {F : Set Space} (hb : volume F ≠ ⊤) :
    m.Delta h F ≠ ⊤ := by
  let := positive_finite (h := m.inside_nonneg h)
  rw [Delta,add_apply]
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,exterior_finite hb⟩

theorem Delta_local (h : m.Laws) : IsLocallyFiniteMeasure (m.Delta h) := by
  refine ⟨fun x => ⟨closedBall x 1,closedBall_mem_nhds x (by norm_num),?_⟩⟩
  exact lt_top_iff_ne_top.mpr (m.Delta_finite h (isCompact_closedBall x 1).measure_lt_top.ne)

theorem Delta_eval (h : m.Laws) {F : Set Space} (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    (m.Delta h).real F = m.inside F + rho*volume.real (F \ covered Y) := by
  let := positive_finite (h := m.inside_nonneg h)
  rw [Delta,measureReal_add_apply (measure_ne_top _ _) (exterior_finite hb),positive_eval hf,
      measureReal_ennreal_smul_apply,measureReal_restrict_apply hf,
      ENNReal.toReal_ofReal (show 0 ≤ rho by linarith [rho_bounds.1])]
  rfl

/-- Identity (2.4) for any Borel cut of finite volume. -/
theorem balance (h : m.Laws) {F : Set Space} (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    count Y F - rho*volume.real F + (m.Delta h).real F =
      (∑ c, m.nuCell c F) + ∑ E ∈ m.edges, m.nuEdge E F := by
  rw [m.Delta_eval h hf hb,m.inside_eval hf,total,add_apply,sums,sums]
  have hv := measureReal_inter_add_sdiff (covered_compact Y).measurableSet hb
  linarith only [congrArg (fun x : ℝ => rho*x) hv]

/-- Simultaneous use of all three lower bounds in Proposition 2.1. -/
theorem dominates (h : m.Laws) {F : Set Space} (hf : MeasurableSet F) (hb : volume F ≠ ⊤) :
    (∑ p ∈ Y, b*kappa Y p * atom p F) + rho*volume.real (F \ covered Y) +
      tau*(surface Y).real F ≤ (m.Delta h).real F := by
  rw [m.Delta_eval h hf hb, ← loss_eval]
  linarith only [m.inside_lower h hf]

end Oler.Local.Mesh
