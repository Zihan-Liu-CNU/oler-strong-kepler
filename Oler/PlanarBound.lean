module

public import Oler.Tile

/-! Unconditional planar bound for an arbitrary finite separated slab.
Only the unit neighborhood of the projected sites appears on the right. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Diagram
open MeasureTheory Real Metric Set

theorem side_area {Y : Finset Point} {p : Point} (D : System Y p)
    (hy : Packing Y) (hs : Slab Y) (hp : p ∈ Y) :
    2*√3*W p.1 + 94/1000*(6-(D.S.card:ℝ)) ≤ 4*volume.real (tile Y p) := by
  have hp' := hs p hp
  apply (Polygon.eq45 hp'.1 hp'.2 D.three).trans
  let m : ℝ := D.S.card
  let θ := π/m
  have hm : 3 ≤ m := by unfold m; exact_mod_cast D.three
  have hm' : 0 < m := by linarith
  have ha : 0 < θ := div_pos pi_pos hm'
  have hb : θ ≤ π/3 := div_le_div_of_nonneg_left pi_pos.le (by norm_num) hm
  have hc : 1/2 ≤ cos θ := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [pi_pos]) hb
  have hc' : 0 < cos θ := by linarith
  have hr : radius p.1 = 2*d p.1-1 := rfl
  obtain ⟨h₁,h₂,_⟩ := d_bounds hp'.1 hp'.2
  let R := radius p.1/2 / cos θ
  have hR : 0 < R := div_pos (by linarith) hc'
  have hR' : R ≤ 1 := (div_le_one hc').mpr (by linarith)
  have he : R * cos θ = radius p.1/2 := div_mul_cancel₀ _ hc'.ne'
  have hx := D.area_cap hy hs hp hR hR' ha.le (by linarith [pi_pos]) he.le
  change π * R^2 ≤ _ + m * (R^2 * (θ-sin θ*cos θ)) at hx
  have ht : m * θ = π := mul_div_cancel₀ _ hm'.ne'
  change m*tan θ*radius p.1^2 ≤ _
  rw [show radius p.1 = 2*R*cos θ by linarith,tan_eq_sin_div_cos]
  field_simp
  linarith only [hx,congrArg (fun a => a*R^2) ht]

theorem planar_bound (P : Finset Point) (hy : Packing P) (hs : Slab P) :
    (∑ p ∈ P, W p.1) ≤ 2/√3 * (volume.real (spread P) + 94/4000*24) := by
  obtain ⟨Y,hP,hy',hs',hY,hb⟩ := enclose hy hs
  have h (p) (hp : p ∈ P) : ∃ m, ∃ D : System Y p, m = D.S.card := by
    obtain ⟨D⟩ := exists_system hy' hs' (hP hp) (hb p hp)
    exact ⟨_,D,rfl⟩
  choose! m hm using h
  have hd := degree_bound hy' hs' hP m hm
  have hdeg : ∑ p ∈ P, (m p:ℝ) ≤ 6*P.card + 24 := by
    exact_mod_cast (show ∑ p ∈ P, m p ≤ 6*P.card + 24 by omega)
  have ht := projection_sum P (fun p => p.1) (fun p => volume.real (tile Y p))
    (fun p => (m p:ℝ)) (volume.real (spread P)) 0 24 (by
      intro p hp
      obtain ⟨D,he⟩ := hm p hp
      rw [he]
      exact side_area D hy' hs' (hP hp)) hdeg (by rw [add_zero]; exact tile_sum hy' hs' hP)
  rwa [add_zero] at ht

theorem disk_bound (P : Finset Point) (hy : Packing P) (hs : Slab P)
    {y : Plane} {L : ℝ} (hl : 0 ≤ L) (hd : ∀ p ∈ P, dist p.2 y ≤ L) :
    (∑ p ∈ P, W p.1) ≤ 2/√3 * (π*L^2 + π*(2*L+1) + 94/4000*24) := by
  have h : spread P ⊆ closedBall y (L+1) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    exact (dist_triangle x p.2 y).trans (by linarith [mem_closedBall.mp hx,hd _ hp])
  apply (planar_bound P hy hs).trans
  have he := Slicing.closed_disk y ((L+1)^2)
  rw [Real.sqrt_sq (by linarith),max_eq_left (sq_nonneg _)] at he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [he,measureReal_mono (μ := volume) h measure_closedBall_lt_top.ne]

end Oler.Diagram
