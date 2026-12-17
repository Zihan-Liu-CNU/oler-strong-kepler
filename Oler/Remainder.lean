module

public import Oler.Trim

/-! The lifted rims and all remaining points near the boundary are in the two-wall strips. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

namespace System
variable {K : Set Space} (D : System K) {i : Wall} {t B R : ℝ}

def bad (B R t : ℝ) :=
  ⋃ i ∈ D.walls, ⋃ j ∈ D.walls.erase i, strip i j (60*B) ((R+13*B)) t

theorem bad_thin (hb : 1 ≤ B) (hr : 0 ≤ R) : Thin (D.bad B R) := by
  have hB := zero_le_one.trans hb
  apply thin_union
  intro i hi
  apply thin_union
  intro j hj
  obtain ⟨hn,hj⟩ := Finset.mem_erase.mp hj
  exact strip_thin i j (D.distinct i hi j hj hn.symm) (by positivity)

theorem border_in (hr : K ⊆ closedBall 0 R) (ht : 1 ≤ t) (hb : 1 ≤ B)
    (hi : i ∈ D.walls) :
    border (D.base B t i) B ⊆ i.frame t ⁻¹' D.bad B R t := by
  rintro z ⟨hz,⟨u,hu,hu'⟩,v,hv,hv'⟩
  have h (w) (hw : dist (foot z) w ≤ 3*B) : dist (i.frame t z) (i.lift t w) ≤ 13*B := by
    rw [Wall.lift,(i.frame t).dist_eq]
    apply (dist_triangle _ (basePt (foot z)) _).trans
    rw [dist_base,base_isometry.dist_eq]
    linarith
  change ¬∀ j ∈ D.walls, i ≠ j → 40*B ≤ j.h t (i.lift t v) at hv
  push Not at hv
  obtain ⟨j,hj,hn,hj'⟩ := hv
  apply mem_iUnion₂.mpr
  refine ⟨i,hi,mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨hn.symm,hj⟩,?_,?_,?_⟩⟩
  · have hx := size hr (by linarith : 0 < t) (D.anchor (by linarith) hb hu)
    have hs := h u hu'
    rw [dist_eq_norm] at hs
    nlinarith [norm_sub_norm_le (i.frame t z) (i.lift t u)]
  · rw [i.at_frame]; linarith
  · have hl := abs_le.mp ((j.lip t _ _).trans (h u hu'))
    have hh := abs_le.mp ((j.lip t _ _).trans (h v hv'))
    exact abs_le.mpr (by constructor <;> linarith [hu _ hj hn])

theorem remainder (hr : K ⊆ closedBall 0 R) (ht : 1 ≤ t) (hb : 1 ≤ B)
    {x : Space} (hx : ∀ i ∈ D.walls, x ∉ D.piece B t i)
    (hd : infDist x (frontier (dilate K t)) < 16*B/2) :
    x ∈ D.bad B R t := by
  have hh : 0 < t := by linarith
  have hf : (frontier (dilate K t)).Nonempty := nonempty_frontier_iff.mpr
    ⟨(D.body.2.2.mono interior_subset).image _,
      (show IsCompact (dilate K t) from D.body.1.image (by fun_prop)).ne_univ⟩
  obtain ⟨y,hy,h⟩ := (infDist_lt_iff hf).mp hd
  obtain ⟨ho,i,hi,he⟩ := D.boundary hh hy
  have hz := (i.lip t x y).trans h.le
  rw [he,sub_zero] at hz
  let z := (i.frame t).symm x
  have he' : i.frame t z = x := (i.frame t).apply_symm_apply _
  have hv : |level z| ≤ 8*B := by rw [← i.at_frame t,he'];linarith
  have hu : foot z ∉ D.base B t i := fun hu => hx i hi ⟨hu,hv⟩
  change ¬∀ j ∈ D.walls, i ≠ j → 40*B ≤ j.h t (i.lift t (foot z)) at hu
  push Not at hu
  obtain ⟨j,hj,hn,hu⟩ := hu
  refine mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr
    ⟨j,Finset.mem_erase.mpr ⟨hn.symm,hj⟩,?_,by linarith,?_⟩⟩
  · have ha := size hr hh ((D.scaled hh y).mpr ho)
    rw [dist_eq_norm] at h
    nlinarith [norm_sub_norm_le x y]
  · have hw : dist x (i.lift t (foot z)) ≤ 8*B := by
      rw [← he',Wall.lift,(i.frame t).dist_eq,dist_base];exact hv
    have h₁ := abs_le.mp ((j.lip t _ _).trans hw)
    have h₂ := abs_le.mp ((j.lip t x y).trans h.le)
    exact abs_le.mpr (by constructor <;> linarith [ho _ hj])
end System
end Oler.Facets
