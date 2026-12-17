module

public import Oler.Bridge
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The interior cut (6.1)–(6.3). The signed boundary measure is built
from the marks of the finite mesh. No assumption about its total mass. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace Oler
open MeasureTheory Set Real Metric Local

def dilate (K : Set Space) (t : ℝ) := (fun x : Space => t • x) '' K

theorem volume_dilate (K : Set Space) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (dilate K t) = V K * t^3 := by
  change (volume (t • K)).toReal = (volume K).toReal * t^3
  rw [Measure.addHaar_smul_of_nonneg _ ht,ENNReal.toReal_mul,finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity),mul_comm]

structure CoreCut (K : Set Space) (t : ℝ) (X : Finset Space) where
  body : Body K
  fits : Fits K t X
  scale : 1 ≤ t
  H : ℝ
  positive : 0 < H
  n : ℕ
  mesh : Mesh X n
  certificate : mesh.Certificate

namespace CoreCut
variable {K : Set Space} {t : ℝ} {X : Finset Space} (c : CoreCut K t X)

theorem laws : c.mesh.Laws := c.certificate.laws c.fits.1

def innerSet := dilate K t ∩ {x | c.H ≤ infDist x (frontier (dilate K t))}
def shell := dilate K t \ c.innerSet

theorem subset : c.innerSet ⊆ dilate K t := inter_subset_left

include c in
theorem compact : IsCompact (dilate K t) := c.body.1.image (by fun_prop)

theorem inner_meas : MeasurableSet c.innerSet :=
  c.compact.measurableSet.inter (isClosed_le continuous_const
    (continuous_infDist_pt _)).measurableSet

theorem shell_meas : MeasurableSet c.shell := c.compact.measurableSet.diff c.inner_meas
theorem inner_finite : volume c.innerSet ≠ ⊤ :=
  ne_top_of_le_ne_top c.compact.measure_lt_top.ne (measure_mono c.subset)
theorem shell_finite : volume c.shell ≠ ⊤ :=
  ne_top_of_le_ne_top c.compact.measure_lt_top.ne (measure_mono sdiff_subset)
def delta := (c.mesh.Delta c.laws).real c.innerSet
theorem delta_nonneg : 0 ≤ c.delta := measureReal_nonneg

def xi : SM :=
  (count X).restrict c.shell - rho • boundedPart volume c.shell c.shell_finite +
  (∑ i, c.mesh.nuCell i c.innerSet • atom (c.mesh.mark i)) +
    ∑ e ∈ c.mesh.edges, c.mesh.nuEdge e c.innerSet • atom (Mesh.edgeMark e)

theorem xi_eval {F : Set Space} (hf : MeasurableSet F) :
    c.xi F = count X (F ∩ c.shell) - rho * volume.real (F ∩ c.shell) +
    (∑ i, c.mesh.nuCell i c.innerSet * atom (c.mesh.mark i) F) +
    ∑ e ∈ c.mesh.edges, c.mesh.nuEdge e c.innerSet * atom (Mesh.edgeMark e) F := by
  rw [xi,add_apply,add_apply,sub_apply,VectorMeasure.restrict_apply _ c.shell_meas hf,
    smul_apply,smul_eq_mul,part_apply hf,sums,sums]
  simp only [smul_apply,smul_eq_mul]

/-- Exact signed relation with retained core loss, including any centers
on the boundary of the inner set. -/
theorem interior_cut : excess K t X + c.delta = c.xi univ := by
  have hv := c.mesh.balance c.laws c.inner_meas c.inner_finite
  have hcount : count X c.shell = X.card - count X c.innerSet := by
    rw [shell,VectorMeasure.of_sdiff c.inner_meas c.compact.measurableSet c.subset,
      count_on c.compact.measurableSet c.fits.2]
  have hvol : volume.real c.shell = V K * t^3 - volume.real c.innerSet := by
    rw [shell,measureReal_sdiff c.subset c.inner_meas c.compact.measure_lt_top.ne,
      volume_dilate K (by linarith [c.scale])]
  rw [xi_eval _ MeasurableSet.univ,univ_inter,hcount,hvol]
  simp only [atom_total,mul_one,excess,delta]
  linarith only [hv]

def pos := c.xi.toJordanDecomposition.posPart
def neg := c.xi.toJordanDecomposition.negPart
theorem fp : IsFiniteMeasure c.pos := c.xi.toJordanDecomposition.posPart_finite
theorem fn : IsFiniteMeasure c.neg := c.xi.toJordanDecomposition.negPart_finite

theorem jordan {F : Set Space} (hf : MeasurableSet F) :
    c.pos.real F - c.neg.real F = c.xi F := by
  let := c.fp
  let := c.fn
  have he : c.pos.toSignedMeasure - c.neg.toSignedMeasure = c.xi :=
    c.xi.toSignedMeasure_toJordanDecomposition
  rw [← he,sub_apply,Measure.toSignedMeasure_apply_measurable hf,
    Measure.toSignedMeasure_apply_measurable hf]

theorem cut : excess K t X + c.delta = c.pos.real univ - c.neg.real univ :=
  c.interior_cut.trans (c.jordan MeasurableSet.univ).symm

end CoreCut
end Oler
