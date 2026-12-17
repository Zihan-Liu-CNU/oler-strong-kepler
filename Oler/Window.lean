module

public import Oler.Matched
public import Oler.Compensation
public import Oler.Replication

/-! Window estimate (6.11). The weighted planar inequality follows from
separation and heights alone. Neither a diagram nor edge counts are inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Finset Real

structure Window extends ReflectedMesh where
  area : ℝ
  matched : Matched toReflectedMesh

namespace Window
variable (w : Window)
def H := shallowSum w.S
def charge := w.matched.charge
def seam := w.matched.seam
theorem cuts : 2*w.charge ≤ (w.P.card:ℝ) - w.loss + 2*w.seam := w.matched.cut
theorem height (p) (hp : p ∈ w.P) : 0 ≤ p.1 ∧ p.1 ≤ 1/2 := w.slab p (w.inside hp)
theorem angular (p) (hp : p ∈ w.P) : w.H p ≤ 33/5 :=
  shallow_bound w.S w.pack w.slab (w.inside hp)
theorem allocation : (∑ p ∈ w.P, (contact w.G w.H p + w.E p)) ≤ w.loss :=
  w.toReflectedMesh.allocation

def depth := ∑ p ∈ w.P, p.1
def paddedArea := max 0 (MeasureTheory.volume.real (Diagram.spread w.P) - w.area)
def error := w.seam + w.paddedArea/√3

theorem separated : Packing w.P := fun _ hp _ hq => w.pack (w.inside hp) (w.inside hq)
theorem projection : (∑ p ∈ w.P, W p.1) ≤ 2/√3 * (w.area + w.paddedArea) := by
  apply (Diagram.planar w.P w.separated w.height).trans
  have h : MeasureTheory.volume.real (Diagram.spread w.P) ≤ w.area + w.paddedArea := by
    rw [add_comm,← sub_le_iff_le_add]
    exact le_max_right _ _
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem pointwise (p : Point) (hp : p ∈ w.P) :
    1-W p.1+p.1/10 ≤ contact w.G w.H p + w.E p :=
  Rays.compensation_local w.toHalfPacking (w.inside hp)
    (w.laws.kissing _ (w.shallow_in (w.inside hp)))

theorem net :
    (w.P.card:ℝ) - w.loss + w.depth/10 ≤ ∑ p ∈ w.P, W p.1 := by
  have h := (sum_le_sum w.pointwise).trans w.allocation
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div] at h
  unfold depth
  linarith only [h]

theorem signed : w.charge + w.depth/20 ≤ w.area/√3 + w.error := by
  have ha := w.projection
  unfold error
  have hh := w.net.trans ha
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,w.cuts]

theorem bound : w.charge ≤ w.area/√3 + w.error := by
  have hd : 0 ≤ w.depth := sum_nonneg fun p hp => (w.height p hp).1
  linarith only [hd,w.signed]
end Window
end Oler
