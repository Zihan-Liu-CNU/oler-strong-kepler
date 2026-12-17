module

public import Verified.Solid
public import Oler.PositiveShape

/-! Transfer of packing, saturation, vertices and solid angles to the doubled space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Edge Kepler.Text Kepler.Geom
open scoped Pointwise

def site (p : Point) : Space := twice (loc p)
def imageSites (E : Finset Point) : Set Space := site '' (E : Set Point)
def region (e : Edge) (r : Record) := twice '' e.shape r
theorem site_inj : Function.Injective site := twice_inj.comp loc_inj

theorem site_surj : Function.Surjective site := by
  intro x
  obtain ⟨p,hp⟩ := Euclid.splitSpace.symm.surjective ((1/2:ℝ) • x)
  refine ⟨p,?_⟩
  rw [site,loc,hp,twice,smul_smul]
  norm_num

theorem site_dist (p q : Point) : dist (site p) (site q) = 2 * √(d2 p q) := by
  rw [dist_eq_norm,site,site,twice,twice,← smul_sub,← twice,twice_norm,loc_dist]

variable {X : Set Point}
theorem pack (hx : Packing X) : Kepler.Packing (site '' X) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hd
  by_contra hn
  rw [site_dist] at hd
  have ht : 1 ≤ d2 p q := hx hp hq (mt (congrArg site) hn)
  linarith [Real.one_le_sqrt.mpr ht]

theorem sat (hx : Saturated X) : saturated (site '' X) := by
  intro y
  obtain ⟨p,rfl⟩ := site_surj y
  have hn := hx.2 p
  unfold CanAdd at hn
  push Not at hn
  obtain ⟨q,hq,hd⟩ := hn
  refine ⟨site q,mem_image_of_mem site hq,?_⟩
  rw [site_dist]
  linarith [lt_of_not_ge (mt (Real.one_le_sqrt (x := d2 p q)).mp hd.not_ge)]

variable (e : Edge) {r : Record}

theorem nonnull_region (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) : ¬nullSet (region e r) := by
  change volume ((2:ℝ) • e.shape r) ≠ 0
  rw [Measure.addHaar_smul]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' (e.shape_pos hx hl hr h).ne'

theorem vertices_eq (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : region e r ∈ mcellSet (site '' X))
    (hn : ¬nullSet (region e r)) :
    VX (site '' X) (region e r) = imageSites (e.vertices r) := by
  obtain ⟨k,l,he,hb⟩ := hm
  rw [HDTFNFZ (v := 0) (sat hx) (pack hx.1) hb he hn]
  ext z
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,y,hy,he'⟩
    have hu : y = loc p := twice_inj he'
    exact ⟨p,(e.hull_sites hx.1 hl hr h hp).mp (hu ▸ hy),rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨mem_image_of_mem site (e.own_sites hl hr h hp),loc p,e.vertex_mem hp,rfl⟩

theorem set_sum_image (E : Finset Point) (f : Space → ℝ) :
    setSum (imageSites E) f = ∑ p ∈ E, f (site p) := by
  rw [imageSites,← Finset.coe_image,setSum,dite_eq_left (E.image site).finite_toSet,
    Finset.finite_toSet_toFinset,Finset.sum_image site_inj.injOn]

theorem total_solid (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : region e r ∈ mcellSet (site '' X))
    (hn : ¬nullSet (region e r)) :
    totalSolid (site '' X) (region e r) =
      ∑ p ∈ e.vertices r, Edge.solid (e.shape r) (loc p) := by
  rw [totalSolid,vertices_eq e hx hl hr h hm hn,set_sum_image]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact sol_cell (pack hx.1) (sat hx) hm (convex_convexHull ℝ _) (e.vertex_mem hp)
    (mem_image_of_mem site (e.own_sites hl hr h hp))

end Oler.KeplerLink
