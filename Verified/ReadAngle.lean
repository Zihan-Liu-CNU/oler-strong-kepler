module
import all Kepler.Text.Packing.MarchalCells.DihedralSymmetry

public import Verified.TangentLune

/-! Read the ordered parameters used by dihX. An incident cell with at least three vertices has the required tetrahedral description. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom

variable {V W : Set Space} {u v : Space}

theorem angle_parameters (hp : Kepler.Packing V) (hs : saturated V)
    (hm : W ∈ mcellSet V) (hn : ¬nullSet W) (he : {u,v} ∈ edgeX V W) (hc : 3 ≤ (VX V W).ncard) :
    ∃ a b, W = convexHull ℝ ({u,v,a,b} : Set Space) ∧ dihX V W (u,v) = dihV u v a b := by
  have hu : u ∈ VX V W ∧ v ∈ VX V W ∧ u ≠ v := by
    obtain ⟨p,q,h,hp',hq,hpq⟩ := he
    rcases Set.pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hp',hq,hpq⟩
    · exact ⟨hq,hp',hpq.symm⟩
  let d := cellParamsD V W [u,v]
  have hd : d.1 ≤ 4 ∧ barV V 3 d.2 ∧ W = mcell d.1 V d.2 ∧ initialSublist [u,v] d.2 :=
    Classical.epsilon_spec (p15_cellParamsD_exists_of_VX _ _ u v hp hs hm hn hu.1 hu.2.1 hu.2.2)
  have hk : 3 ≤ d.1 := by
    by_contra! hf
    rcases (show d.1 ≤ 1 ∨ d.1 = 2 by omega) with h1|h2
    · rw [hd.2.2.1,BumpP4.EDGE_IMP_K2 _ _ _ hs hp hd.2.1 h1] at he
      exact he.elim
    · have hh := hd.2.2.1
      rw [h2,← BumpP4.MCELL2] at hh
      obtain ⟨hv,hne,_⟩ := MCELL2_VX_PROPS V W d.2 hs hp hd.2.1 hh hn
      rw [hv,Set.ncard_pair hne] at hc
      omega
  obtain ⟨a,b,c,f,hL⟩ := BARV_3_EXPLICIT _ _ hd.2.1
  obtain ⟨t,ht⟩ := hd.2.2.2
  rw [hL] at ht
  simp only [List.cons_append,List.nil_append,List.cons.injEq] at ht
  obtain ⟨rfl,rfl,_⟩ := ht
  have hW := hd.2.2.1
  rw [hL] at hW
  have ne : W ≠ ∅ := by rintro rfl; exact hn measure_empty
  have h2 : d.1 ≠ 2 := by omega
  rcases (show d.1 = 3 ∨ d.1 = 4 by omega) with h3|h4
  · rw [h3,← BumpP4.MCELL3,mcell3] at hW
    split at hW
    · refine ⟨c,mxi V [a,b,c,f],?_,?_⟩
      · rw [hW,(TRUNCATE_SIMPLEX_EXPLICIT_2 a b c f).2]
        congr 1
        ext w
        simp [setOfList]
        tauto
      · rw [p15_dihX_eq_dihu3 V W a b hn h2 h3]
        change dihu3 V d.2 = _
        rw [hL]
        rfl
    · exact (ne hW).elim
  · rw [h4,← BumpP4.MCELL4,mcell4] at hW
    split at hW
    · refine ⟨c,f,?_,?_⟩
      · rw [hW]
        congr 1
        ext w
        simp [setOfList]
      · rw [p15_dihX_eq_dihu4 V W a b hn h2 (show d.1 ≠ 3 by omega) h4]
        change dihu4 d.2 = _
        rw [hL]
        rfl
    · exact (ne hW).elim

theorem angle_of_edge (hp : Kepler.Packing V) (hs : saturated V) (hm : W ∈ mcellSet V)
    (hn : ¬nullSet W) (he : {u,v} ∈ edgeX V W) (hc : 3 ≤ (VX V W).ncard) :
    3/2 * volume.real (conePart W ((1/2:ℝ) • (u+v))) = dihX V W (u,v) := by
  obtain ⟨a,b,hw,hd⟩ := angle_parameters hp hs hm hn he hc
  have ha := (DIHX_RANGE V W u v).1
  rw [hd] at ha
  rw [hd,hw]
  rw [hw] at hn
  exact dihedral_hull hn ha

end Oler.KeplerLink
