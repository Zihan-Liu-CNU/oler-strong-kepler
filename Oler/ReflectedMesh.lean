module

public import Oler.HalfPacking
public import Oler.Bridge

/-! Lemma 3.1 from a mesh and its local laws. In particular, E and Δ
are measured on actual sets. No bound for the allocated sum is assumed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open Real Finset Local Edge MeasureTheory Metric

def omittedBall (p : Point) := ball (loc (mirror p)) (1/2)

structure ReflectedMesh extends HalfPacking where
  P : Finset Point
  J : Finset Point
  inside : P ⊆ S
  used : J ⊆ G
  near : ∀ p ∈ P, ∀ q ∈ G, √(d2 p q) < 63/50 → q ∈ J
  n : ℕ
  mesh : Mesh toHalfPacking.Y n
  certificate : mesh.Certificate
  F : Set Space
  measurable : MeasurableSet F
  finite : volume F ≠ ⊤
  sites : ∀ p ∈ P, loc p ∈ F
  copies : ∀ q ∈ J, loc (mirror q) ∈ F
  balls : ∀ p ∈ P, omittedBall p ⊆ F

namespace ReflectedMesh
variable (w : ReflectedMesh)
theorem laws : w.mesh.Laws := w.certificate.laws w.packingY

def loss := (w.mesh.Delta w.laws).real w.F
def E (p : Point) :=
  rho * volume.real (omittedBall p \ covered w.Y) + tau * (surface w.Y).real (omittedBall p)

theorem E_nonneg (p : Point) : 0 ≤ w.E p :=
  add_nonneg (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg)
    (mul_nonneg (by linarith [tau_lower]) measureReal_nonneg)

theorem deep (p) (hp : p ∈ w.P) (q) (hq : q ∈ w.G) : 1/2 ≤ q.1 ∧ 1 ≤ d2 p q :=
  ⟨w.far q hq,w.sep (mem_union_left _ (w.inside hp)) (mem_union_right _ hq)
    (fun e => disjoint_left.mp w.distinct (w.inside hp) (e.symm ▸ hq))⟩

theorem kissing (p) (hp : p ∈ w.P) :
    originals w.G p + reflected w.G p ≤ 12-shallowSum w.S p := by
  have h := w.laws.kissing _ (w.shallow_in (w.inside hp))
  rw [w.shallow_eq (w.inside hp)] at h
  linarith only [h]

theorem deepKiss (q) (hq : q ∈ w.J) : 0 ≤ deepDef w.S w.G q := by
  have h := w.laws.kissing _ (w.deep_in (w.used hq))
  rw [w.deep_eq (w.used hq)] at h
  exact mul_nonneg (by linarith [b_bounds.1]) h

theorem atom_bound :
    (∑ p ∈ w.P, directDef w.S w.G p) + (∑ q ∈ w.J, copyDef w.S w.G q) ≤
      ∑ v ∈ w.Y, b*kappa w.Y v * atom v w.F := by
  let f (v : Space) := b*kappa w.Y v * atom v w.F
  have nn (v) (hv : v ∈ w.Y) : 0 ≤ f v :=
    mul_nonneg (mul_nonneg (by linarith [b_bounds.1]) (w.laws.kissing v hv))
      (atom_nonneg v w.measurable)
  have hp : (∑ p ∈ w.P, directDef w.S w.G p) ≤ ∑ p ∈ w.S, f (loc p) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg w.inside
      (fun _ h _ => nn _ (w.shallow_in h)))
    apply le_of_eq
    refine sum_congr rfl fun p h => ?_
    dsimp only [f]
    rw [atom_eval _ w.measurable,ite_eq_left (w.sites p h),
      mul_one,w.shallow_eq (w.inside h)]
    rfl
  have hq : (∑ q ∈ w.J, copyDef w.S w.G q) ≤ ∑ q ∈ w.G, f (loc (mirror q)) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg w.used
      (fun _ h _ => nn _ (w.copy_in h)))
    apply le_of_eq
    refine sum_congr rfl fun q h => ?_
    dsimp only [f]
    rw [atom_eval _ w.measurable,ite_eq_left (w.copies q h),mul_one,w.copy_eq (w.used h)]
    rfl
  rw [w.expand]
  exact add_le_add (hp.trans (le_add_of_nonneg_right
    (sum_nonneg fun _ h => nn _ (w.deep_in h)))) hq

theorem disjoint : (w.P : Set Point).PairwiseDisjoint omittedBall := by
  intro p hp q hq hne
  have h₁ : 1 ≤ ‖loc (mirror p) - loc (mirror q)‖^2 := by
    rw [loc_sq,mirror_iso]
    exact w.pack (w.inside hp) (w.inside hq) hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := dist_triangle (loc (mirror p)) x (loc (mirror q))
  rw [dist_comm _ x,dist_eq_norm (loc _) (loc _)] at h
  have h₂ : dist x (loc (mirror p)) < 1/2 := hx
  have h₃ : dist x (loc (mirror q)) < 1/2 := hy
  nlinarith [norm_nonneg (loc (mirror p) - loc (mirror q))]

theorem ball_sum (μ : Measure Space) (hf : μ w.F ≠ ⊤) :
    (∑ p ∈ w.P, μ.real (omittedBall p)) ≤ μ.real w.F := by
  rw [← measureReal_biUnion_finset w.disjoint (fun _ _ => measurableSet_ball)
    (fun p hp => ne_top_of_le_ne_top hf (measure_mono (w.balls p hp)))]
  exact measureReal_mono (Set.iUnion₂_subset w.balls) hf

theorem surface_finite : surface w.Y w.F ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ w.F))
  rw [← measure_congr w.mesh.exposed.cover]
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun i _ => w.mesh.exposed.finite i))
    (measure_iUnion_fintype_le _ _)

theorem geometric :
    (∑ p ∈ w.P, w.E p) ≤ rho*volume.real (w.F \ covered w.Y) + tau*(surface w.Y).real w.F := by
  have hv := w.ball_sum (volume.restrict (covered w.Y)ᶜ)
    (ne_top_of_le_ne_top w.finite (Measure.restrict_le_self _))
  rw [measureReal_restrict_apply w.measurable] at hv
  have hb (p) : MeasurableSet (omittedBall p) := measurableSet_ball
  simp only [measureReal_restrict_apply (hb _)] at hv
  unfold E
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hv (by linarith [rho_bounds.1]))
    (mul_le_mul_of_nonneg_left (w.ball_sum _ w.surface_finite) (by linarith [tau_lower]))

theorem measureBound :
    (∑ p ∈ w.P, directDef w.S w.G p) + (∑ q ∈ w.J, copyDef w.S w.G q) +
      (∑ p ∈ w.P, w.E p) ≤ w.loss := by
  apply le_trans _ (w.mesh.dominates w.laws w.measurable w.finite)
  rw [add_assoc (∑ _ ∈ w.Y, _)]
  exact add_le_add w.atom_bound w.geometric

theorem allocation : (∑ p ∈ w.P, (contact w.G (shallowSum w.S) p + w.E p)) ≤ w.loss := by
  rw [sum_add_distrib]
  exact le_trans (add_le_add (allocate w.S w.P w.G w.J w.inside w.used
    (fun p hp => (w.slab p hp).1) w.far w.near w.deepKiss) le_rfl) w.measureBound
end ReflectedMesh
end Oler
