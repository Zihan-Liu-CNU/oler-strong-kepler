module

public import Oler.ReflectedMesh
public import Oler.Cut

/-! Sections 6.1 and 6.3. Keep the reflected cut exact at atoms. The
unmatched terms and the uncovered part of the cylinder are measured
explicitly. Their uniform size estimates remain geometric obligations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Finset Edge Local

def turn (x : Space) := loc (mirror (Euclid.splitSpace x))

theorem turn_loc (p) : turn (loc p) = loc (mirror p) := by simp [turn,loc]
theorem turn_turn (x) : turn (turn x) = x := by simp [turn,loc,mirror]

def turnLinear : Space ≃ₗᵢ[ℝ] Space where
  toFun := turn
  invFun := turn
  left_inv := turn_turn
  right_inv := turn_turn
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,loc,Euclid.splitSpace,mirror]; ring
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [turn,loc,Euclid.splitSpace,mirror]
  norm_map' x := by
    have h : turn 0 = 0 := by
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [turn,loc,Euclid.splitSpace,mirror]
    have he (x y : Space) : ‖turn x-turn y‖ = ‖x-y‖ := by
      rw [turn,turn,loc_dist,mirror_iso,Euclid.split_sq,Real.sqrt_sq (norm_nonneg _)]
    simpa [h] using he x 0

theorem turn_volume : MeasurePreserving turn volume volume := turnLinear.measurePreserving

namespace Local.Mesh
variable {Y : Finset Space} {n : ℕ} (m : Mesh Y n)

def marked (Z : Set Space) : SM :=
  (∑ c, if m.mark c ∈ Z then m.nuCell c else 0) +
    ∑ E ∈ m.edges, if edgeMark E ∈ Z then m.nuEdge E else 0

theorem marked_eval {Z : Set Space} (hz : MeasurableSet Z) (A : Set Space) :
    m.marked Z A = (∑ c, m.nuCell c A * atom (m.mark c) Z) +
      ∑ E ∈ m.edges, m.nuEdge E A * atom (edgeMark E) Z := by
  rw [marked,add_apply,sums,sums]
  simp only [atom_eval _ hz,mul_ite,mul_one,mul_zero]
  congr 1 <;> apply sum_congr rfl <;> intro p _ <;> split <;> simp

theorem marked_zero (Z : Set Space) : m.marked Z Set.univ = 0 := by
  rw [marked,add_apply,sums,sums]
  rw [show (0:ℝ) = 0 + 0 by ring]
  congr 1 <;> apply sum_eq_zero <;> intro p _ <;> split <;> simp [cell_zero,edge_zero]

end Local.Mesh

theorem CoreCut.xi_marked {K : Set Space} {t : ℝ} {X : Finset Space} (c : CoreCut K t X)
    {Z : Set Space} (hz : MeasurableSet Z) :
    c.xi Z = count X (Z ∩ c.shell) - rho * volume.real (Z ∩ c.shell) +
      c.mesh.marked Z c.innerSet := by
  rw [c.xi_eval hz,c.mesh.marked_eval hz,add_assoc]

/-- The upper part of a matching. Every point of the support sees
complementary indicators, on both cuts, with no atom exceptions. -/
structure Twin (ν : SM) (A F : Set Space) where
  U : Set Space
  meas : MeasurableSet U
  supported : ν.restrict U = ν
  upper : ∀ x ∈ U, x ∈ F ↔ x ∉ A
  lower : ∀ x ∈ U, turn x ∈ F ↔ x ∉ A

theorem Twin.cancel {ν : SM} {A F : Set Space} (d : Twin ν A F)
    (hz : ν Set.univ = 0) (ha : MeasurableSet A) (hf : MeasurableSet F) :
    (ν + ν.map turn) F = -2*ν A := by
  have aux (B : Set Space) (hb : MeasurableSet B) (hh : ∀ x ∈ d.U, x ∈ B ↔ x ∉ A) :
      ν B = -ν A := by
    have he : B ∩ d.U = Aᶜ ∩ d.U := by
      ext x
      exact and_congr_left (fun hx => hh x hx)
    calc
      _ = (ν.restrict d.U) B := by rw [d.supported]
      _ = ν (Aᶜ ∩ d.U) := by rw [VectorMeasure.restrict_apply ν d.meas hb,he]
      _ = (ν.restrict d.U) Aᶜ := (VectorMeasure.restrict_apply ν d.meas ha.compl).symm
      _ = -ν A := by rw [d.supported,VectorMeasure.of_compl ha,hz,zero_sub]
  rw [add_apply,VectorMeasure.map_apply _ turn_volume.measurable hf,aux F hf d.upper,
    aux _ (turn_volume.measurable hf) d.lower]
  ring

end Oler
