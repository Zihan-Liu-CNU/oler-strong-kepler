module

public import Verified.DoubleSector

/-! Critical cluster membership, the two-point correction, and the angle sum over all incident cells. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text
variable (e : Edge)

def around (V : Set Space) : Set (Set Space) :=
  {W | W ∈ mcellSet V ∧ imageSites e.ends ∈ edgeX V W}

def turnAt (V W : Set Space) := dihX V W (axisPair e)
def piece (V W : Set Space) := gammaX V W lmfun * criticalWeight V W +
  betaBumpV1 V (imageSites e.ends) W

variable {V W : Set Space}

theorem half_axis : hl [site e.left,site e.right] = 2*e.a := by
  rw [HL_2,axis_dist]; ring

theorem crit_all (he : Bump.critical Marchal.hminus (2*e.a)) :
    cellCluster V (imageSites e.ends) = around e V := by
  ext W
  constructor
  · rintro ⟨⟨_,_,_,ha,_⟩,hb⟩
    exact ⟨hb,ha⟩
  · rintro ⟨hb,ha⟩
    exact ⟨⟨_,_,axis_sites e,ha,by rw [half_axis,critical_eq]; exact he.1,
      by rw [half_axis,show hplus = Bump.hi by norm_num [hplus,Bump.hi]]; exact he.2⟩,hb⟩

theorem two_piece (hs : saturated V) (hp : Kepler.Packing V)
    (he : Bump.critical Marchal.hminus (2*e.a)) (hw : W ∈ around e V)
    {l : List Space} (hb : barV V 3 l) (hW : W = mcell2 V l) :
    rho/8 * piece e V W = e.slope * turnAt e V W := by
  have hn : ¬nullSet W := by
    intro hn
    obtain ⟨u,v,_,hu,_⟩ := hw.2
    simp [VX,hn] at hu
  obtain ⟨hv,_,ha⟩ := MCELL2_VX_PROPS V W l hs hp hb hW hn
  have hf : imageSites e.ends = {elV l 0,elV l 1} := by
    have hu := hw.2
    rwa [ha,Set.mem_singleton_iff] at hu
  have ht : imageSites e.ends ∈ criticalEdgeX V W :=
    (show W ∈ cellCluster V (imageSites e.ends) by rwa [crit_all e he]).1
  have hcrit : criticalEdgeX V W = {imageSites e.ends} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ht)
    rintro F ⟨u,v,_,hu,_⟩
    rwa [hf,← ha]
  have hbeta : betaBumpV1 V (imageSites e.ends) W = 0 := by
    have he' : imageSites e.ends ≠ ∅ := by rw [hf]; simp
    simp [betaBumpV1,hcrit,hv,← hf,Ne.symm he']
  have hweight : criticalWeight V W = 1 := by
    rw [criticalWeight,hcrit,Nat.card_coe_set_eq,Set.ncard_singleton];norm_num
  rw [piece,hweight,mul_one,hbeta,add_zero,cell_two e hs hp hw.1 hw.2 hb hW hn,sector_linear]
  rfl

theorem turns (hs : saturated V) (hp : Kepler.Packing V)
    (hl : site e.left ∈ V) (hr : site e.right ∈ V) :
    setSum (around e V) (turnAt e V) = 2*π := by
  have hn : site e.left ≠ site e.right := fun h => e.distinct (site_inj h)
  have ha : Kepler.Text.hl [site e.left,site e.right] < Real.sqrt 2 := by
    rw [half_axis,show Real.sqrt 2 = rho by rfl]
    nlinarith [e.radii,e.amin,e.mpos,rho_sq,rho_bounds.1]
  exact GRUTOTI _ _ _ _ hs hp hl hr hn ha (axis_sites e)

end Oler.KeplerLink
