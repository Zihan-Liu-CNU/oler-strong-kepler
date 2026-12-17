module

public import Oler.MeshSupport

/-! Control the Jordan variation of the signed cut. The constants are uniform in the packing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.CoreCut
open MeasureTheory Real Metric Set


open Local Local.Mesh Finset
variable {K : Set Space} {t B : ℝ} {X : Finset Space} (c : CoreCut K t X)

theorem regular_support (d : c.mesh.Regular B) (hw : c.H ≤ B/4) : c.Localized B := by
  have hb : 0 ≤ B := by linarith [c.positive]
  exact ⟨hw,d.cell_local hb,fun E _ => d.edge_local hb c.certificate E⟩

theorem count_local (hb : 0 ≤ B) (hy : UnitSet X)
    (z : Space) {F : Set Space} (hf : MeasurableSet F) (h : F ⊆ closedBall z B) :
    |count X F| ≤ siteCap B := by
  rw [count,sums]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ((X.filter (fun p => dist p z ≤ 2*B)).card:ℝ) ≤ (siteCap B:ℝ) := by
    exact_mod_cast site_bound hy hb z
  apply le_trans _ he
  rw [← Finset.sum_boole]
  apply sum_le_sum
  intro p _
  rw [atom_eval _ hf]
  by_cases hp : p ∈ F
  · rw [ite_eq_left hp,ite_eq_left (show dist p z ≤ 2*B by linarith [mem_closedBall.mp (h hp)]),abs_one]
  rw [ite_eq_right hp,abs_zero]
  split <;> norm_num

def cutCap (B : ℝ) := 2*((siteCap B:ℝ) + rho*volume.real (closedBall (0 : Space) B) +
    (6*massCap B + 2*gateBudget B))

theorem cut_bound (d : c.mesh.Regular B) (hb : 0 ≤ B) (z : Space)
    {F : Set Space} (hf : MeasurableSet F) (hs : F ⊆ closedBall z B) :
    |c.xi F| ≤ cutCap B/2 := by
  rw [c.xi_marked hf,cutCap,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_sub _ _).trans ?_)
    (d.marked_bound hb c.fits.1 c.certificate z hs c.inner_meas)
  have hr : 0 ≤ rho := by linarith [rho_bounds.1]
  rw [abs_of_nonneg (show 0 ≤ rho*volume.real (F ∩ c.shell) from mul_nonneg hr measureReal_nonneg)]
  have hu := Set.inter_subset_left (t := c.shell) |>.trans hs
  exact add_le_add (count_local hb c.fits.1 z (hf.inter c.shell_meas) hu)
    (mul_le_mul_of_nonneg_left ((measureReal_mono hu measure_closedBall_lt_top.ne).trans_eq
      (ball_vol z B)) hr)

theorem variation (d : c.mesh.Regular B) (hb : 0 ≤ B) (z : Space) :
    (c.pos + c.neg).real (closedBall z B) ≤ cutCap B := by
  let := c.fp
  let := c.fn
  have hm : MeasurableSet (closedBall z B) := measurableSet_closedBall
  obtain ⟨i,hi,_,_,hp,hn⟩ := c.xi.toJordanDecomposition_spec
  rw [measureReal_add_apply,pos,neg,hp,hn,SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hm,
    SignedMeasure.toMeasureOfLEZero_real_apply _ _ _ hm]
  linarith only [(abs_le.mp (c.cut_bound d hb z (hi.inter hm) Set.inter_subset_right)).2,
    (abs_le.mp (c.cut_bound d hb z (hi.compl.inter hm) Set.inter_subset_right)).1]
end Oler.CoreCut
