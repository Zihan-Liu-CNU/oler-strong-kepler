module

public import Oler.Matching

/-! Actual sets and charges for (6.7)–(6.9), in coordinates where the
support plane is horizontal. The seam below consists of measured errors. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Finset Edge Local

structure Matched (w : ReflectedMesh) where
  K : Set Space
  t : ℝ
  core : CoreCut K t w.X
  Z : Set Space
  meas : MeasurableSet Z
  symmetric : ∀ x, turn x ∈ Z ↔ x ∈ Z
  high : ∀ p : Point, loc p ∈ core.innerSet → 0 < p.1
  cutSet : w.F = Z \ (core.innerSet ∪ turn ⁻¹' core.innerSet)
  paired : Set Space
  twin : Twin (core.mesh.marked paired) core.innerSet w.F

namespace Matched
variable {w : ReflectedMesh} (c : Matched w)

def D := c.Z ∩ c.core.shell
def charge := c.core.xi c.Z
def marks := c.core.mesh.marked c.Z c.core.innerSet
def countD := count w.X c.D
def countJ (w : ReflectedMesh) := count w.Y w.F
def gap := volume.real (w.F \ (c.D ∪ turn ⁻¹' c.D))
def extras := ∑ p ∈ w.S \ w.P, atom (loc p) c.D
def upperPart := c.core.mesh.marked c.paired
def sideY := (w.mesh.total - (c.upperPart + c.upperPart.map turn)) w.F
def sideX := c.marks - c.upperPart c.core.innerSet
def seam := (|c.sideY| + 2*|c.sideX| + rho*c.gap + c.extras)/2

theorem D_meas : MeasurableSet c.D := c.meas.inter c.core.shell_meas
theorem D_finite : volume c.D ≠ ⊤ :=
  ne_top_of_le_ne_top c.core.shell_finite (measure_mono Set.inter_subset_right)

theorem at_site {p} (hp : p ∈ w.S ∪ w.G) : loc p ∈ w.F ↔ loc p ∈ c.D := by
  have h : loc p ∈ dilate c.K c.t := c.core.fits.2 (mem_image_of_mem loc hp)
  have hn : turn (loc p) ∉ c.core.innerSet := by
    rw [turn_loc]
    intro hb
    have h₁ := c.high _ hb
    change 0 < -p.1 at h₁
    linarith [w.heights p hp]
  rw [c.cutSet]
  simp [D,CoreCut.shell,h,hn]

include c in
theorem reflected (x : Space) : turn x ∈ w.F ↔ x ∈ w.F := by
  rw [c.cutSet]
  simp only [Set.mem_sdiff,Set.mem_union,Set.mem_preimage,c.symmetric,turn_turn,or_comm]

theorem counts :
    countJ w = 2*c.countD - w.P.card - c.extras := by
  have hd (p) (hp : p ∈ w.S ∪ w.G) : atom (loc p) w.F = atom (loc p) c.D := by
    rw [atom_eval _ w.measurable,atom_eval _ c.D_meas,c.at_site hp]
  have hc (q) (hq : q ∈ w.G) : atom (loc (mirror q)) w.F = atom (loc q) c.D := by
    rw [← turn_loc,atom_eval _ w.measurable,atom_eval _ c.D_meas,c.reflected,
      c.at_site (mem_union_right _ hq)]
  have hs : (∑ p ∈ w.S, atom (loc p) c.D) = w.P.card + c.extras := by
    have he : (∑ p ∈ w.P, atom (loc p) c.D) = (w.P.card:ℝ) := by
      calc
        _ = ∑ _p ∈ w.P, (1:ℝ) := by
          refine sum_congr rfl fun p hp => ?_
          rw [← hd p (mem_union_left _ (w.inside hp)),atom_eval _ w.measurable,
            ite_eq_left (w.sites p hp)]
        _ = _ := by simp
    rw [← he,extras,add_comm,sum_sdiff w.inside]
  unfold countJ countD count
  rw [sums,sums,w.expand,HalfPacking.X,sum_image loc_inj.injOn,sum_union w.distinct]
  rw [sum_congr rfl (fun p hp => hd p (mem_union_left w.G hp)),
      sum_congr rfl (fun q hq => hd q (mem_union_right w.S hq)),sum_congr rfl hc,hs]
  ring

theorem volumes : volume.real w.F - 2*volume.real c.D ≤ c.gap := by
  have ht := turn_volume.measurable c.D_meas
  have hf : volume (turn ⁻¹' c.D) ≠ ⊤ := by
    rw [turn_volume.measure_preimage c.D_meas.nullMeasurableSet]
    exact c.D_finite
  have hm := (measureReal_mono (μ := volume)
      (Set.inter_subset_right (s := w.F) (t := c.D ∪ turn ⁻¹' c.D))
      (measure_union_ne_top c.D_finite hf)).trans (measureReal_union_le _ _)
  rw [turn_volume.measureReal_preimage c.D_meas.nullMeasurableSet] at hm
  unfold gap
  linarith only [hm,measureReal_inter_add_sdiff (c.D_meas.union ht) w.finite]

theorem charge_eq : c.charge = c.countD - rho*volume.real c.D + c.marks :=
  c.core.xi_marked c.meas

theorem balance :
    countJ w - rho*volume.real w.F + w.loss + 2*c.marks = c.sideY + 2*c.sideX := by
  have he : countJ w - rho*volume.real w.F + w.loss = w.mesh.total w.F := by
    rw [Mesh.total,add_apply,sums,sums]
    exact w.mesh.balance w.laws w.measurable w.finite
  have h : (c.upperPart + c.upperPart.map turn) w.F = -2*c.upperPart c.core.innerSet :=
    c.twin.cancel (c.core.mesh.marked_zero _) c.core.inner_meas w.measurable
  rw [he,sideY,sideX,sub_apply,h]
  ring

theorem cut : 2*c.charge ≤ (w.P.card:ℝ) - w.loss + 2*c.seam := by
  have h : 0 ≤ rho := by linarith [rho_bounds.1]
  rw [c.charge_eq,seam]
  linarith only [c.balance,c.counts,mul_le_mul_of_nonneg_left c.volumes h,
    le_abs_self c.sideY,le_abs_self c.sideX]

end Matched
end Oler
