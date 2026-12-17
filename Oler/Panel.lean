module

public import Oler.FlatPrism

/-! Reflect above an arbitrary trimmed planar facet with bounded support. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Facets
open MeasureTheory Real Metric Set

open Circular Edge Local Local.Mesh

open Finset
variable (D : Family)
theorem deck_marks (a : HalfPacking) (U : Set Plane) :
    (D.m a.Y a.packingY).marked (deck U D.B ∪ turn ⁻¹' deck U D.B) =
      (D.m a.X (original_pack a)).marked (deck U D.B) +
      ((D.m a.X (original_pack a)).marked (deck U D.B)).map turn := by
  have hb := D.large
  let Z := deck U D.B
  let V := turn ⁻¹' Z
  have hs : (Z ∪ V) \ Z = V := by
    ext z
    have hn (hz : z ∈ V) : z ∉ Z := by
      intro hu
      have hh : D.B ≤ level (turn z) := hz.2.1
      rw [level_turn] at hh
      linarith [hu.2.1]
    exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,hn h⟩⟩
  have hu := D.locality a.packingY (original_pack a) Z (by
    intro z hz p hp
    exact deep_upper a p (by linarith [hz.2.1,abs_le.mp ((level_lip p z).trans hp)]))
  have hf : UnitSet (flipped a) := unit_image (original_pack a) turnLinear.toIsometryEquiv
  have hv := D.locality a.packingY hf V (by
    intro z hz p hp
    have hh : D.B ≤ level (turn z) := hz.2.1
    rw [level_turn] at hh
    exact deep_lower a p (by linarith [abs_le.mp ((level_lip p z).trans hp)]))
  have he := D.natural (original_pack a) hf turnLinear.toIsometryEquiv rfl V
  change _ = ((D.m a.X (original_pack a)).marked (turn ⁻¹' V)).map turn at he
  rw [show turn ⁻¹' V = Z by ext; simp [V,turn_turn]] at he
  rw [Mesh.split_marked _ (Z ∪ V) Z,Set.inter_eq_self_of_subset_right Set.subset_union_left,
    hs,hu,hv,he]


structure Panel (D : Family) where
  a : HalfPacking
  K : Set Space
  t : ℝ
  c : CoreCut K t a.X
  eq : c.mesh.marked = (D.m a.X (original_pack a)).marked
  regular : c.mesh.Regular D.B
  U : Set Plane
  closed : IsClosed U
  finite : volume (prism U D.B) ≠ ⊤
  bounded : volume U ≠ ⊤
  flat : Flat c.innerSet U D.B
  inside : ∀ x ∈ prism U D.B, 0 ≤ level x → x ∈ dilate K t

namespace Panel
variable {D} (g : Panel D)

def P := g.a.S.filter (fun p => closedBall p.2 2 ⊆ g.U)

theorem safe (p : Point) (hp : p ∈ g.P) {y : Space} (hy : dist y (loc p) < 63/50) :
    y ∈ middle g.U D.B := by
  have h := abs_lt.mp ((level_lip y _).trans_lt hy)
  rw [level_loc] at h
  have hx := (foot_dist y _).trans hy.le
  rw [foot_loc] at hx
  obtain ⟨hs,hu⟩ := mem_filter.mp hp
  exact ⟨hu (mem_closedBall.mpr (by linarith)),abs_lt.mpr
    (by constructor <;> linarith [g.a.low p hs,D.large])⟩

def mesh : ReflectedMesh where
  toHalfPacking := g.a
  P := g.P
  J := g.a.G.filter fun q => loc q ∈ middle g.U D.B
  inside := filter_subset _ _
  used := filter_subset _ _
  near := by
    intro p hp q hq h
    exact mem_filter.mpr ⟨hq,g.safe p hp (by rw [dist_comm,dist_eq_norm,loc_dist]; exact h)⟩
  n := D.n g.a.Y
  mesh := D.m g.a.Y g.a.packingY
  certificate := D.cert _ _
  F := middle g.U D.B
  measurable := middle_meas g.closed _
  finite := ne_top_of_le_ne_top g.finite (measure_mono fun _ hx =>
    ⟨hx.1,hx.2.le.trans (by linarith [D.large])⟩)
  sites := by
    intro p hp
    exact g.safe p hp (by rw [dist_self]; norm_num)
  copies := by
    intro q hq
    rw [← turn_loc]
    exact (middle_turn _ _ _).mpr (mem_filter.mp hq).2
  balls := by
    intro p hp y hy
    apply (middle_turn _ _ _).mp
    apply g.safe p hp
    rw [← turn_turn (loc p),show dist (turn y) (turn (turn (loc p))) =
      dist y (turn (loc p)) from turnLinear.dist_map _ _,turn_loc]
    exact (mem_ball.mp hy).trans (by norm_num)

def matched : Matched g.mesh where
  K := g.K
  t := g.t
  core := g.c
  Z := prism g.U D.B
  meas := (prism_closed g.closed _).measurableSet
  symmetric := prism_turn _ _
  high := fun p hp => by simpa only [level_loc] using g.flat.high _ hp
  cutSet := g.flat.cut_eq D.large
  paired := deck g.U D.B
  twin := g.flat.twin D.large g.closed g.regular g.c.certificate

def window : Window where
  toReflectedMesh := g.mesh
  area := volume.real g.U
  matched := g.matched
end Panel
end Oler.Facets
