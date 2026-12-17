module

public import Oler.RimMass

/-! All polytope windows, including the rim estimate and the total surface budget. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

namespace System
variable {K : Set Space} (D : System K) (m : Family) {t R C : ℝ} {X : Finset Space}

def coefficient (C : ℝ) := D.walls.card * (C * Panel.cost m.B) + C * (CoreCut.cutCap m.B/2)

theorem prisms (hr : K ⊆ closedBall 0 R) (hr' : 0 < R) (ht : 1 ≤ t) (hx : Fits K t X)
    (hc : Covered (D.bad m.B R t) (C*t)) :
    Nonempty (Prisms K t X (D.coefficient m C)) := by
  let n := Fintype.card ↥D.walls
  let e : Fin n ≃ ↥D.walls := (Fintype.equivFin _).symm
  let f (u : Fin n) : Wall := e u
  have he (u : Fin n) : f u ∈ D.walls := (e u).2
  have h : ∀ u : Fin n, ∃ w : Window, w.area = volume.real (D.base m.B t (f u)) ∧
      w.error ≤ C*t * Panel.cost m.B ∧
      (m.core D.body ht hx).xi (D.piece m.B t (f u)) = w.charge :=
    fun u => D.one_window m hr ht hx hc (he u)
  choose w hw using h
  let F := fun u => D.piece m.B t (f u)
  have eq : (⋃ u, F u) = ⋃ i ∈ D.walls, D.piece m.B t i := by
    ext x
    constructor
    · intro h'
      obtain ⟨u,hu⟩ := mem_iUnion.mp h'
      exact mem_iUnion₂.mpr ⟨_,he u,hu⟩
    · intro h'
      obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp h'
      obtain ⟨u,hu'⟩ := e.surjective ⟨i,hi⟩
      exact mem_iUnion.mpr ⟨u,by simpa only [F,f,hu'] using hu⟩
  refine ⟨n,w,m.core D.body ht hx,F,fun _ => D.measurable _ _ _,?_,
    fun u => (hw u).2.2.le,C*t*(CoreCut.cutCap m.B/2),?_,?_,?_⟩
  · intro u v hn
    exact D.unique m.large t (he u) (he v) (fun h' => hn (e.injective (Subtype.ext h')))
  · rw [eq]
    exact D.rim_mass m hr ht hx hc
  · let g := fun i => volume.real (D.base m.B t i)
    have hu : ∑ u, (w u).area = ∑ i ∈ D.walls, g i := by
      rw [← Finset.sum_coe_sort D.walls g]
      exact Fintype.sum_equiv e (fun i => (w i).area) (fun i => g i.val) (fun u => (hw u).1)
    rw [hu]
    exact D.area_sum hr hr' (by linarith) m.large
  · have h₀ := Finset.sum_le_sum (s := Finset.univ) (fun u _ => (hw u).2.1)
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at h₀
    have hcard : n = D.walls.card := Fintype.card_coe _
    rw [show (n:ℝ) = (D.walls.card:ℝ) by exact_mod_cast hcard] at h₀
    rw [coefficient]
    linarith only [h₀]
end System
end Oler.Facets

namespace Oler.Circular.Family
open Oler.Facets Metric

theorem facets (m : Family) : FacetConstruction := by
  intro K hk hp
  obtain ⟨D⟩ := walls_exist hk hp
  obtain ⟨R,hr⟩ := hk.1.isBounded.subset_closedBall 0
  let R' := max R 1
  have hr' : 0 < R' := zero_lt_one.trans_le (le_max_right _ _)
  have hs := hr.trans (closedBall_subset_closedBall (le_max_left R 1))
  obtain ⟨C,hc,h⟩ := D.bad_thin m.large hr'.le
  refine ⟨max 0 (D.coefficient m C),1,le_max_left _ _,?_⟩
  intro t ht _ X hx
  obtain ⟨d⟩ := D.prisms m hs hr' ht hx (h t ht)
  exact ⟨{ d with edges := d.edges.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (zero_le_one.trans ht)) }⟩

/-- All three bounds, conditional only on a uniform local family of finite meshes. -/
theorem full_bound (m : Family) : Theorem11 :=
  theorem11_of_geometry m.balls m.facets

end Oler.Circular.Family
