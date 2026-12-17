module

public import Verified.Pairs
public import Kepler.Text.Packing.PA21.Tsk034Capstone

/-! Cell-by-cell comparison of normalized gamma and Hales's geometric gammaX at the common cutoff. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text

theorem constants : rho*mm1 = 1+12*b ∧ rho*mm2 = b := by
  have hd : 0 < 4*π - 20*omega0 := by
    unfold omega0
    linarith [dihedral_bounds.2,pi_bounds.1]
  have h8 : √8 = 2*rho := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by linarith [rho_bounds.1])).mp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 8),mul_pow,rho_sq]
    norm_num
  unfold mm1 mm2 tau0 b
  rw [h8,show sol0 = omega0 by rfl,show √2 = rho by rfl]
  generalize ht : 4*π - 20*omega0 = t at *
  constructor <;> field_simp <;> ring_nf <;> rw [rho_sq] <;> linarith only [ht]

/-- Geometric data of a non-null record, keeping the
dihedral angles explicit. The score, solid angles, critical set and all
normalizations are derived below. -/
structure Match (X : Set Point) (e : Edge) (r : Record) : Prop where
  cell : region e r ∈ mcellSet (site '' X)
  angle : ∀ E ∈ e.pairs r, ∀ u v, imageSites E = {u,v} →
    dihX (site '' X) (region e r) (u,v) = dihedral (e.shape r) E

variable {X : Set Point} {e : Edge} {r : Record}

theorem gamma_eq (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : Match X e r) :
    rho/8 * gammaX (site '' X) (region e r) lmfun = e.gamma r := by
  have hv := vertices_eq e hx hl hr h hm.cell (nonnull_region e hx.1 hl hr h)
  have ht := total_solid e hx hl hr h hm.cell (nonnull_region e hx.1 hl hr h)
  rw [gammaX,ht,edges_eq hv,set_image_sum]
  have hv' : volume.real (region e r) = 8 * volume.real (e.shape r) := volume_double _
  rw [hv',Edge.normalize_gamma constants.1 constants.2,Edge.gamma]
  congr 2
  apply Finset.sum_congr rfl
  intro E hE
  have he : imageSites E ∈ imageSites '' ↑(e.pairs r) := ⟨E,hE,rfl⟩
  have hs : ∃ a : Space × Space, imageSites E = {a.1,a.2} := by
    obtain ⟨p,q,_,hf⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hE).2
    exact ⟨(site p,site q),by rw [hf,pair_sites]⟩
  have hp := Classical.epsilon_spec hs
  rw [ite_eq_left he]
  dsimp only
  rw [hm.angle E hE _ _ hp,half_length (Finset.mem_powersetCard.mp hE).2 hp,weight_eq]

theorem gamma_nonneg (hnl : pack_nonlinear_non_ox3q1h)
    (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : Match X e r) (hc : e.criticalSet Marchal.hminus r = ∅) :
    0 ≤ e.gamma r := by
  have hv := vertices_eq e hx hl hr h hm.cell (nonnull_region e hx.1 hl hr h)
  have hs : criticalEdgeX (site '' X) (region e r) = ∅ := by
    rw [critical_set_eq hv,hc,Finset.coe_empty,Set.image_empty]
  rw [← gamma_eq hx hl hr h hm]
  exact mul_nonneg (by linarith [rho_bounds.1]) (TSKAJXY _ _ hnl (sat hx) (pack hx.1) hm.cell hs)

end Oler.KeplerLink
