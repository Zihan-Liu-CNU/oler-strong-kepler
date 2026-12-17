module

public import Oler.Score

/-! The transfer for both critical and noncritical edges. The remaining
saturated input is explicitly stated in our geometric normalization.
There is no assumption matching a finite decomposition with a saturated one. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.Edge
open Real Finset
variable (e : Edge)

def angleSum (S : Set Record) :=
  ∑ r ∈ listOf S, dihedral (e.shape r) e.ends

def widths (S : Set Record) {n : ℕ} (w : Fin n → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ e.angleSum S + ∑ i, w i = 2*π

def signs (h : ℝ) (S : Set Record) {n : ℕ} (w : Fin n → ℝ) :=
  (∀ r ∈ S, e.criticalSet h r = ∅ → 0 ≤ e.gamma r) ∧
  (¬ Bump.critical h (2*e.a) → ∀ i, 0 ≤ e.sector (w i)) ∧
  (Bump.critical h (2*e.a) →
    0 ≤ (∑ r ∈ listOf S, e.portion h r) + ∑ i, e.sector (w i))

theorem sectors_sum {n : ℕ} (w : Fin n → ℝ) :
    ∑ i, e.sector (w i) = e.slope * ∑ i, w i := by
  simp only [sector_linear,Finset.mul_sum]

theorem repartition (h : ℝ) {S : Set Record} {m n : ℕ} {w : Fin m → ℝ} {v : Fin n → ℝ}
    (hw : e.widths S w) (hv : e.widths S v) (hs : e.signs h S w) : e.signs h S v := by
  have hsum : ∑ i, w i = ∑ i, v i := by linarith only [hw.2,hv.2]
  have he : ∑ i, e.sector (w i) = ∑ i, e.sector (v i) := by
    rw [sectors_sum,sectors_sum,hsum]
  refine ⟨hs.1,?_,fun hc => he ▸ hs.2.2 hc⟩
  intro hn i
  rcases eq_or_lt_of_le (hv.1 i) with hi|hi
  · rw [← hi,e.sector_null]
  have hp : 0 < ∑ i, w i := by
    rw [hsum]; exact sum_pos' (fun i _ => hv.1 i) ⟨i,mem_univ _,hi⟩
  have ha : 0 ≤ ∑ i, e.sector (w i) := sum_nonneg fun i _ => hs.2.1 hn i
  rw [sectors_sum] at ha
  rw [sector_linear]
  exact mul_nonneg (nonneg_of_mul_nonneg_left ha hp) hi.le

/-- The open external interface. It concerns only saturated packings.
One must supply Hales's estimates for the concrete shapes and flag convention
here, including the sum of the angles around the marked edge. -/
def SaturatedLaw (h : ℝ) :=
  ∀ Y, Saturated Y → e.left ∈ Y → e.right ∈ Y →
    ∃ (n : ℕ) (w : Fin n → ℝ), e.widths (e.records Y) w ∧ e.signs h (e.records Y) w

/-- Conditional Lemma 9.2. For the finite-data side the only packing
hypotheses are separation and inclusion of the two marked centers.
The result holds for *every* subdivision with the prescribed total angle. -/
theorem lemma92_of_saturated {h : ℝ} (sat : e.SaturatedLaw h)
    {X : Set Point} (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    (e.core X).Finite ∧ e.angleSum (e.core X) ≤ 2*π ∧
      ∀ (m : ℕ) (v : Fin m → ℝ), e.widths (e.core X) v → e.signs h (e.core X) v := by
  obtain ⟨Y,hy,hyl,hyr,_,he⟩ := e.protect_flags X hx hl hr
  obtain ⟨n,w,hw,hs⟩ := sat Y hy hyl hyr
  rw [he]
  have hn : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => hw.1 i
  exact ⟨e.records_finite hy hyl hyr,by linarith only [hw.2,hn],
    fun _ _ hv => e.repartition h hw hv hs⟩

/-- The score after combining all external sectors. This uses only data
from the original packing. -/
def combined (h : ℝ) (X : Set Point) :=
  (∑ r ∈ listOf (e.core X), e.portion h r) + e.sector (2*π - e.angleSum (e.core X))

theorem combined_nonneg {h : ℝ} (sat : e.SaturatedLaw h)
    {X : Set Point} (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hc : Bump.critical h (2*e.a)) : 0 ≤ e.combined h X := by
  obtain ⟨_,hs,hu⟩ := e.lemma92_of_saturated sat hx hl hr
  let w : Fin 1 → ℝ := fun _ => 2*π - e.angleSum (e.core X)
  have hw : e.widths (e.core X) w :=
    ⟨fun _ => sub_nonneg.mpr hs,by simp [w]⟩
  simpa [combined,w] using (hu 1 w hw).2.2 hc

theorem make_split {h : ℝ} (sat : e.SaturatedLaw h)
    {X : Set Point} (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (hc : Bump.critical h (2*e.a)) :
    ∃ d : Split e X (e.rule h), score d = e.combined h X ∧ 0 ≤ score d := by
  obtain ⟨hf,hs,_⟩ := e.lemma92_of_saturated sat hx hl hr
  let d : Split e X (e.rule h) := {
    cells := listOf (e.core X)
    exactCells := listOf_coe hf
    n := 1
    width := fun _ => 2*π - e.angleSum (e.core X)
    nonneg := fun _ => sub_nonneg.mpr hs
    critical := fun c _ => card_pos.mpr ⟨e.ends, (e.critical_iff h c).mpr hc⟩
    angle := by simp [rule,angleSum] }
  have he : score d = e.combined h X := by
    simp [score,d,combined,portion,rule,sector_linear]
  exact ⟨d,he,he.symm ▸ e.combined_nonneg sat hx hl hr hc⟩
end Oler.Edge
