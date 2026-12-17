module

public import Oler.Opposites
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Every core record spans the ambient affine space, even at a boundary crossing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Edge
open MeasureTheory Real Metric Set


variable (e : Edge) {X : Set Point} {r : Record}

theorem transverse_full (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) {v : Plane} (hv : ∀ p, loc p ∈ e.shape r → ⟪p.2,v⟫ = 0) :
    v = 0 := by
  by_contra hn
  have mem : ∀ p ∈ r.1, loc p ∈ e.shape r := by
    intro p hp
    apply e.vertex_mem
    refine Finset.mem_union_right _ ?_
    rw [← listOf_coe (e.core_info h).1] at hp
    exact hp
  rcases h.2 with ⟨hd,p,hp,he,ht⟩|⟨hi,p,hp,q,hq,h₁,h₂,h₃,h₄,hnq,he,ht,hu⟩
  · have hreg := e.regular_of_cut hx hl hr ⟨hp.1,hp.2.1,hp.2.2.1⟩
      (e.label_active hx hl hr hp)
    have hvp := hv p (mem p (by simp [he]))
    have hlist : listOf r.1 = {p} := by
      apply Finset.coe_injective
      rw [listOf_coe (e.core_info h).1,he]
      simp
    have h3 : (e.vertices r).card = 3 := by
      rw [vertices,hlist,Finset.union_comm,Finset.singleton_union,Finset.card_insert_of_notMem,
        ends,Finset.card_pair e.distinct]
      simp [ends,hp.2.1,hp.2.2.1]
    have hvz : ⟪r.2,v⟫ = 0 := by
      apply hv (0,r.2)
      apply subset_convexHull ℝ
      simp [h3]
    have hw := orthogonal_plane hreg.transverse (norm_pos_iff.mpr hn) hvp hvz
      (e.same_line ht hreg.touch)
    have hfv : ⟪e.foot p,r.2 - e.foot p⟫ = 0 := by
      exact (real_inner_smul_left _ _ _).trans (by rw [e.same_line ht hreg.touch,mul_zero])
    have hu : r.2 = e.foot p := by
      apply sub_eq_zero.mp
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      rw [inner_sub_left,hw,hfv,sub_zero]
    exact hreg.inside.ne (hu ▸ hd)
  · have hreg := e.regular_of_cut hx hl hr ⟨hp,h₁,h₂⟩ (e.interior_active hx hl hr hp h₁ h₂ hi ht)
    have hw := orthogonal_plane hreg.transverse (norm_pos_iff.mpr hn)
      (hv p (mem p (by simp [he]))) (hv q (mem q (by simp [he]))) (e.same_line ht hreg.touch)
    have hs := e.foot_strict hx hl hr hreg ⟨hq,h₃,h₄⟩ hnq
    rw [inner_sub_right] at hw
    rw [tight_iff] at hu
    unfold slack at hs hu
    linarith only [hs,hu,hw]

theorem loc_dot (p q : Point) : ⟪loc p,loc q⟫ = p.1*q.1 + ⟪p.2,q.2⟫ := by
  simp [loc,Euclid.splitSpace,PiLp.inner_apply,Fin.sum_univ_two,Fin.sum_univ_three]
  ring

theorem shape_span (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) : affineSpan ℝ (e.shape r) = ⊤ := by
  have l : loc e.left ∈ e.shape r := e.vertex_mem (by simp [vertices,ends])
  have t : loc e.right ∈ e.shape r := e.vertex_mem (by simp [vertices,ends])
  have ll := subset_affineSpan ℝ _ l
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨_,ll⟩).mp
  apply Submodule.orthogonal_eq_bot_iff.mp
  rw [Submodule.eq_bot_iff]
  intro x hx'
  obtain ⟨p,rfl⟩ := Euclid.splitSpace.symm.surjective x
  have he : ∀ q, loc q ∈ e.shape r → q.1*p.1 + ⟪q.2,p.2⟫ = -e.a*p.1 := by
    intro q hq
    have hw := (Submodule.mem_orthogonal _ _).mp hx' _
      (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hq) ll)
    change ⟪loc q - loc e.left,loc p⟫ = 0 at hw
    simp [inner_sub_left,loc_dot,left] at hw
    linarith only [hw]
  have ha : p.1 = 0 := by
    have hw := he e.right t
    simp [right] at hw
    apply (mul_eq_zero.mp (show e.a*p.1 = 0 by linarith only [hw])).resolve_left
    linarith [e.amin]
  have hb : p.2 = 0 := e.transverse_full hx hl hr h (fun q hq => by simpa [ha] using he q hq)
  change loc p = 0
  rw [show p = (0,0) from Prod.ext ha hb]
  apply PiLp.ext
  simp [loc,Euclid.splitSpace,Fin.forall_fin_succ]

theorem shape_pos (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) : 0 < volume (e.shape r) := by
  have hc : Convex ℝ (e.shape r) := convex_convexHull ℝ _
  exact Measure.measure_pos_of_nonempty_interior volume
    (hc.interior_nonempty_iff_affineSpan_eq_top.mpr (e.shape_span hx hl hr h))

end Oler.Edge
