module

public import Oler.Body
public import Oler.Reflection
public import Oler.Bump
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! Finite volume and exposed-surface partitions, and signed charges. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Local
open MeasureTheory Metric Finset
abbrev SM := SignedMeasure Space

def covered (Y : Finset Space) := ⋃ p ∈ Y, closedBall p R
theorem covered_compact (Y : Finset Space) : IsCompact (covered Y) :=
  (Y.finite_toSet.isCompact_biUnion (f := fun x => closedBall x R) fun _ _ =>
    isCompact_closedBall _ _)

def surface (Y : Finset Space) := surfaceMeasure (covered Y)
def atom (p : Space) : SM := (Measure.dirac p).toSignedMeasure
theorem atom_eval (p : Space) {F : Set Space} (hf : MeasurableSet F) :
    atom p F = if p ∈ F then 1 else 0 := by
  rw [atom,Measure.toSignedMeasure_apply_measurable hf,Measure.real,Measure.dirac_apply' p hf]
  by_cases hp : p ∈ F <;> simp [hp]

theorem atom_total (p : Space) : atom p Set.univ = 1 := by
  simp [atom_eval p MeasurableSet.univ]
theorem atom_nonneg (p : Space) {F : Set Space} (hf : MeasurableSet F) : 0 ≤ atom p F := by
  rw [atom_eval _ hf]
  split <;> norm_num

theorem sums {ι : Type*} (I : Finset ι) (f : ι → SM) (F : Set Space) :
    (∑ i ∈ I, f i) F = ∑ i ∈ I, f i F := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,add_apply,ih,sum_insert hi]

def count (Y : Finset Space) : SM := ∑ p ∈ Y, atom p

theorem count_total (Y : Finset Space) : count Y Set.univ = Y.card := by
  simp [count,atom_total]

theorem count_on {Y : Finset Space} {F : Set Space} (hf : MeasurableSet F)
    (hs : (Y : Set Space) ⊆ F) : count Y F = Y.card := by
  rw [count,sums]
  calc
    _ = ∑ _p ∈ Y, (1:ℝ) := sum_congr rfl fun p hp => by rw [atom_eval p hf,ite_eq_left (hs hp)]
    _ = _ := by simp

def boundedPart (μ : Measure Space) (F : Set Space) (hf : μ F ≠ ⊤) : SM :=
  letI := isFiniteMeasure_restrict.mpr hf
  (μ.restrict F).toSignedMeasure

theorem part_apply {μ : Measure Space} {F : Set Space} {hn : μ F ≠ ⊤}
    {K : Set Space} (hk : MeasurableSet K) :
    boundedPart μ F hn K = μ.real (K ∩ F) := by
  let := isFiniteMeasure_restrict.mpr hn
  exact (Measure.toSignedMeasure_apply_measurable hk).trans (measureReal_restrict_apply hk)

theorem part_total {μ : Measure Space} {F : Set Space} {hn : μ F ≠ ⊤} :
    boundedPart μ F hn Set.univ = μ.real F := by
  rw [part_apply MeasurableSet.univ, Set.univ_inter]

/-- The geometric proof must supply the pieces, their a.e. disjointness
and their coverage. Additivity on all cuts is proved below. -/
structure Pieces (n : ℕ) (μ : Measure Space) (U : Set Space) where
  body : Fin n → Set Space
  measurable : ∀ c, MeasurableSet (body c)
  finite : ∀ c, μ (body c) ≠ ⊤
  disjoint : Pairwise (Function.onFun (AEDisjoint μ) body)
  cover : (⋃ c, body c) =ᵐ[μ] U

namespace Pieces
variable {n : ℕ} {μ : Measure Space} {U : Set Space} (p : Pieces n μ U)

def part (c : Fin n) := boundedPart μ (p.body c) (p.finite c)
theorem nonneg (c : Fin n) {F : Set Space} (hf : MeasurableSet F) :
    0 ≤ p.part c F := by
  rw [part,part_apply hf]; exact measureReal_nonneg

theorem additivity {F : Set Space} (hf : MeasurableSet F) :
    ∑ c, p.part c F = μ.real (F ∩ U) := by
  have he : (⋃ c ∈ (univ : Finset (Fin n)), F ∩ p.body c) =ᵐ[μ] F ∩ U := by
    simp only [mem_univ,Set.iUnion_true,← Set.inter_iUnion]
    exact ae_eq_set_inter (by rfl) p.cover
  rw [← measureReal_congr he,measureReal_biUnion_finset₀ _ _ (fun c _ => ne_top_of_le_ne_top (p.finite c) (measure_mono Set.inter_subset_right))]
  · exact sum_congr rfl fun c _ => part_apply hf
  · intro a _ b _ hab
    exact (p.disjoint hab).mono Set.inter_subset_right Set.inter_subset_right
  · exact fun c _ => (hf.inter (p.measurable c)).nullMeasurableSet

end Pieces

/-- Convert a positive signed charge to an ordinary finite measure,
without silently truncating a negative value. -/
def positive (s : SM) (h : 0 ≤ s) :=
  s.toMeasureOfZeroLE Set.univ MeasurableSet.univ
    ((VectorMeasure.le_restrict_univ_iff_le _ _).mpr h)

theorem positive_eval {s : SM} {h : 0 ≤ s} {F : Set Space} (hf : MeasurableSet F) :
    (positive s h).real F = s F := by
  rw [positive,SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hf,Set.univ_inter]

theorem positive_finite {s : SM} {h : 0 ≤ s} : IsFiniteMeasure (positive s h) :=
  s.toMeasureOfZeroLE_finite _ _

end Oler.Local
