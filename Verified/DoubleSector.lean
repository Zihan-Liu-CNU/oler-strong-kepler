module

public import Verified.Correction
public import Kepler.Text.Packing.Grutoti.Capstone

/-! Every non-null two-centre cell contributes exactly the linear sector score, with its actual dihedral angle. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Kepler.Geom Kepler.Text Edge

def axisPair (e : Edge) := (site e.left, site e.right)

theorem sector_formula (e : Edge) (θ : ℝ) :
    rho/8 * (gamma2_x_div_azim_v2 (h0cut (4*e.a)) ((4*e.a)*(4*e.a)) * θ) =
      e.sector θ := by
  have hp : 0 ≤ 4*e.a := by linarith [e.amin]
  have h8 : √8 = 2*rho := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by linarith [rho_bounds.1])).mp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 8),mul_pow,rho_sq]; norm_num
  have hw : h0cut (4*e.a) * lfun (4*e.a/2) = kiss (2*e.a) := by
    rw [mul_comm,← mi_lmfun_h0cut,weight_eq]
    ring_nf
  have he := Edge.normalize_gamma constants.1 constants.2 (e.a*e.m^2/3*θ)
    (2*θ*(1-e.a/R)) (θ*kiss (2*e.a))
  rw [sector,← he,gamma2_x_div_azim_v2,Real.sqrt_mul_self hp,h8,← hw,R]
  have ht : 4*e.a/(2*rho) = e.a/(rho/2) := by ring
  rw [ht,show e.m^2 = 1/2 - e.a^2 by linarith [e.radii]]
  ring

variable {V W : Set Space} {l : List Space}

theorem two_formula (hs : saturated V) (hp : Kepler.Packing V) (hb : barV V 3 l)
    (hw : W = mcell2 V l) (hn : ¬nullSet W) :
    gammaX V W lmfun = gamma2_x_div_azim_v2 (h0cut (dist (elV l 0) (elV l 1)))
      (dist (elV l 0) (elV l 1)*dist (elV l 0) (elV l 1)) * dihX V W (elV l 0,elV l 1) := by
  have h := NOT_COPLANAR_EXTREME_MCELL2 V l hp hs hb (hw ▸ hn)
  have ha : ¬ Collinear ℝ ({elV l 0,elV l 1,mxi V l} : Set Space) :=
    fun hh => h (p21_collinear3_coplanar4 _ _ _ _ hh)
  have hd : ¬ Collinear ℝ ({elV l 0,elV l 1,omegaListN V l 3} : Set Space) :=
    fun hh => h (p21_collinear3_coplanar4_last _ _ _ _ hh)
  rw [MCELL2_DIHX V W l hs hp hb hw hn,DIHV_EQ_DIH_Y_4PT_B _ _ _ _ ha hd]
  exact (GAMMAX_GAMMA2_X V W l _ _ _ _ _ _ hs hp hb hw hn rfl rfl rfl rfl rfl rfl).2

theorem axis_dist (e : Edge) : dist (site e.left) (site e.right) = 4*e.a := by
  have h := e.length_ends
  rw [ends,length_pair e.distinct] at h
  rw [site_dist,h]; ring

theorem axis_sites (e : Edge) : imageSites e.ends = {site e.left,site e.right} := pair_sites _ _

theorem cell_two (e : Edge) (hs : saturated V) (hp : Kepler.Packing V)
    (hm : W ∈ mcellSet V) (he : imageSites e.ends ∈ edgeX V W) (hb : barV V 3 l)
    (hw : W = mcell2 V l) (hn : ¬nullSet W) :
    rho/8 * gammaX V W lmfun = e.sector (dihX V W (axisPair e)) := by
  have hv := MCELL2_VX_PROPS V W l hs hp hb hw hn
  have hm' : {site e.left,site e.right} ∈ edgeX V W := axis_sites e ▸ he
  rw [hv.2.2,Set.mem_singleton_iff,Set.pair_eq_pair_iff] at hm'
  rw [two_formula hs hp hb hw hn,axisPair]
  rcases hm' with ⟨u,v⟩|⟨u,v⟩
  · rw [← u,← v,axis_dist,sector_formula]
  · rw [← u,← v,dist_comm,axis_dist,DIHX_SYM V W _ _ hp hs hm
      (by rw [Set.pair_comm,← axis_sites]; exact he),sector_formula]

end Oler.KeplerLink
