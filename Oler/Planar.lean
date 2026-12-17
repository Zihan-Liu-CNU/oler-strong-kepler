module

public import Oler.Projection
public import Oler.Reflection

/-! The auxiliary height-zero completion in Proposition 4.1. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open Set

def Slab (X : Set Point) := ∀ p ∈ X, 0 ≤ p.1 ∧ p.1 ≤ 1/2
def Covers (X : Set Point) := ∀ y : Plane, ∃ p ∈ X, ‖y-p.2‖ < 1
def powerCell (X : Set Point) (p : Point) := {y | ∀ q ∈ X, power p y ≤ power q y}

theorem planar_extend {X : Set Point} (hx : Packing X) (hs : Slab X) :
    ∃ Y, X ⊆ Y ∧ Packing Y ∧ Slab Y ∧ Covers Y ∧ ∀ q ∈ Y, q ∉ X → q.1 = 0 := by
  let D := X ∪ {p : Point | p.1 = 0}
  obtain ⟨Y,hxy,hyd,hy,hmax⟩ := maximal_extension X D hx Set.subset_union_left
  refine ⟨Y,hxy,hy,?_,?_,fun q hq hn => (hyd hq).resolve_left hn⟩
  · intro p hp
    rcases hyd hp with h|h
    · exact hs p h
    · change p.1 = 0 at h
      rw [h]; norm_num
  · intro y
    by_contra! h
    apply hmax (0,y) (Or.inr rfl)
    intro p hp
    change 1 ≤ ((0:ℝ)-p.1)^2+‖y-p.2‖^2
    nlinarith [h p hp,sq_nonneg ((0:ℝ)-p.1)]

theorem inner_disk {X : Set Point} (hx : Packing X) (hs : Slab X) {p : Point} (hp : p ∈ X) :
    Metric.closedBall p.2 (radius p.1/2) ⊆ powerCell X p := by
  intro y hy q hq
  by_cases h : p = q
  · exact le_of_eq (h ▸ rfl)
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  exact disk_inside (hs p hp).1 (hs p hp).2 (hs q hq).1 (hs q hq).2 (hx hp hq h) hy

theorem weights {X : Set Point} (hs : Slab X) {p : Point} (hp : p ∈ X) :
    0 ≤ weight p.1 ∧ weight p.1 ≤ 1/4 := by
  obtain ⟨h1,h2,_⟩ := d_bounds (hs p hp).1 (hs p hp).2
  unfold weight
  exact ⟨mul_nonneg (by linarith) (by linarith),by nlinarith [sq_nonneg (d p.1-1/2)]⟩

theorem outer_disk {X : Set Point} (hs : Slab X) (hc : Covers X) {p : Point}
    (hp : p ∈ X) : powerCell X p ⊆ Metric.ball p.2 2 := by
  intro y hy
  obtain ⟨q,hq,hd⟩ := hc y
  have hh := hy q hq
  rw [Metric.mem_ball,dist_eq_norm]
  unfold power at hh
  nlinarith only [hd,hh,weights hs hp |>.1,weights hs hq |>.2,norm_nonneg (y-q.2)]

theorem adjacent {X : Set Point} (hs : Slab X) (hc : Covers X)
    {p q : Point} (hp : p ∈ X) (hq : q ∈ X)
    (h : (powerCell X p ∩ powerCell X q).Nonempty) : ‖p.2-q.2‖ < 4 := by
  obtain ⟨y,hy,hz⟩ := h
  have h1 := Metric.mem_ball.mp (outer_disk hs hc hp hy)
  have h2 := Metric.mem_ball.mp (outer_disk hs hc hq hz)
  rw [← dist_eq_norm]
  rw [dist_comm] at h1
  linarith only [dist_triangle p.2 y q.2,h1,h2]

end Oler
