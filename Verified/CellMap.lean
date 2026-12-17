module

public import Verified.Angles

/-! Injectivity and transport of the record sum, with all two-centre terms cancelled against the common angular slope. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Kepler.Text Edge

variable {e : Edge} {X : Set Point} {r : Record}

theorem contained (h : r ∈ e.core X) {v : Plane} (hf : e.faces r v)
    {y : Space} (hy : y ∈ region e r) : 0 ≤ ⟪axis v,y⟫ := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [twice,inner_smul_right]
  exact mul_nonneg (by norm_num) (e.shape_half h hf hx)

theorem unique_cells (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    : Set.InjOn (region e) (e.core X) := by
  intro a ha b hb he
  by_contra hn
  obtain ⟨v,hv,h₁,h₂⟩ := e.fan_separate hx hl hr ha hb hn
  let L := innerₗ Space (axis v)
  have hnL : L.ker ≠ ⊤ := by
    intro he'
    have h' : axis v ∈ L.ker := he'.symm ▸ Submodule.mem_top
    have hz : ⟪axis v,axis v⟫ = 0 := LinearMap.mem_ker.mp h'
    rw [real_inner_self_eq_norm_sq] at hz
    exact (pow_pos (norm_pos_iff.mpr (axis_ne hv)) 2).ne' hz
  apply nonnull_region e hx hl hr ha
  refine measure_mono_null ?_ (volume.addHaar_submodule _ hnL)
  intro x hm'
  have h₃ := contained ha h₁ hm'
  have h₄ := contained hb h₂ (he ▸ hm')
  rw [axis_neg,inner_neg_left] at h₄
  exact LinearMap.mem_ker.mpr (show ⟪axis v,x⟫ = 0 by linarith)

theorem incident_image (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : Match X e r) : region e r ∈ around e (site '' X) := by
  refine ⟨hm.cell,?_⟩
  rw [edges_eq (vertices_eq e hx hl hr h hm.cell (nonnull_region e hx.1 hl hr h))]
  exact ⟨e.ends,e.incident r,rfl⟩

def remainderTerm (e : Edge) (V W : Set Space) :=
  rho/8 * piece e V W - e.slope * turnAt e V W

theorem record_term (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (hm : Match X e r) (he : Bump.critical Marchal.hminus (2*e.a)) :
    remainderTerm e (site '' X) (region e r) =
      e.portion Marchal.hminus r - e.slope * dihedral (e.shape r) e.ends := by
  rw [remainderTerm,piece,portion_eq hx hl hr h hm he,turnAt,axisPair,
    hm.angle e.ends (e.incident r) _ _ (axis_sites e)]

/- Forward identification of records. The reverse coverage is proved by exhaustive. -/
structure Correspondence (X : Set Point) (e : Edge) : Prop where
  records : ∀ r ∈ e.core X, Match X e r

theorem correspondence (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    Correspondence X e := ⟨fun _ h => match_record angle_identity hx hl hr h⟩

theorem sum_records (hx : Saturated X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (he : Bump.critical Marchal.hminus (2*e.a))
    (T : Finset (Set Space)) (ht : (T : Set (Set Space)) = around e (site '' X)) :
    (∑ W ∈ T, remainderTerm e (site '' X) W) =
      (∑ r ∈ listOf (e.core X), e.portion Marchal.hminus r) - e.slope*e.angleSum (e.core X) := by
  have hc := correspondence hx hl hr
  let P := listOf (e.core X)
  have hf : (P : Set Record) = e.core X := listOf_coe (e.core_finite hx.1 hl hr)
  have hi : Set.InjOn (region e) ↑P := by rw [hf]; exact unique_cells hx.1 hl hr
  have hs : P.image (region e) ⊆ T := by
    rw [← Finset.coe_subset,Finset.coe_image,hf,ht]
    rintro _ ⟨r,h,rfl⟩
    exact incident_image hx hl hr h (hc.records _ h)
  have hd (W) (hw : W ∈ T) (hn : W ∉ P.image (region e)) :
      remainderTerm e (site '' X) W = 0 := by
    have hu : W ∈ around e (site '' X) := ht ▸ (show W ∈ (T : Set _) from hw)
    obtain ⟨l,hb,hW⟩ := exhaustive hx hu (by rw [← hf,← Finset.coe_image]; exact hn)
    exact sub_eq_zero.mpr (two_piece e (sat hx) (pack hx.1) he hu hb hW)
  rw [← Finset.sum_subset hs hd,Finset.sum_image hi,angleSum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr'
  have hh := hf.subset (show r ∈ (P : Set Record) from hr')
  exact record_term hx hl hr hh (hc.records _ hh) he

end Oler.KeplerLink
