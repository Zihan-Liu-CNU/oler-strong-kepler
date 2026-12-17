module

public import Oler.PatchDisk
public import Oler.Cut

/-! Localization of both signs of the cut from the support radius of
the individual zero-mass signed measures. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler.CoreCut
open MeasureTheory Set Real Metric Local

variable {K : Set Space} {t : ℝ} {X : Finset Space} (c : CoreCut K t X)

structure Localized (L : ℝ) : Prop where
  width : c.H ≤ L/4
  cell : ∀ i, (c.mesh.nuCell i).restrict (closedBall (c.mesh.mark i) (L/4)) = c.mesh.nuCell i
  edge : ∀ i ∈ c.mesh.edges,
    (c.mesh.nuEdge i).restrict (closedBall (Mesh.edgeMark i) (L/4)) = c.mesh.nuEdge i

theorem cut_zero {L : ℝ} (hl : c.H ≤ L/4) {m : Space}
    (hf : L/2 ≤ infDist m (frontier (dilate K t))) {ν : SM}
    (hs : ν.restrict (closedBall m (L/4)) = ν) (hz : ν univ = 0) :
    ν c.innerSet = 0 := by
  let B := closedBall m (L/4)
  have h₀ : ∀ z ∈ B, c.H ≤ infDist z (frontier (dilate K t)) := by
    intro z hz'
    have hh := (lipschitzWith_iff_dist_le_mul.mp (lipschitz_infDist_pt
      (frontier (dilate K t)))) m z
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm] at hh
    linarith only [hl,hf, (abs_le.mp hh).2,mem_closedBall.mp hz']
  have hm : MeasurableSet B := measurableSet_closedBall
  rw [← hs,VectorMeasure.restrict_apply _ hm c.inner_meas]
  rcases (c.innerSet ∩ B).eq_empty_or_nonempty with he|⟨x,hx,hb⟩
  · rw [he,VectorMeasure.empty]
  · have hh : c.innerSet ∩ B = B := by
      apply inter_eq_self_of_subset_right
      intro y hy
      refine ⟨?_,h₀ _ hy⟩
      by_contra h
      obtain ⟨z,hz',hfr⟩ := cross_frontier c.compact.isClosed
        (convex_closedBall m (L/4)).isPreconnected hb hy (c.subset hx)
        (fun hp => h (interior_subset hp))
      have h' := infDist_le_dist_of_mem (x := z) hfr
      rw [dist_self] at h'
      exact (c.positive.trans_le ((h₀ z hz').trans h')).false
    rw [hh]
    calc
      ν B = (ν.restrict B) univ := by rw [VectorMeasure.restrict_apply _ hm MeasurableSet.univ,univ_inter]
      _ = 0 := by rw [show ν.restrict B = ν from hs,hz]

theorem far_zero {L : ℝ} (h : c.Localized L) {F : Set Space} (hm : MeasurableSet F)
    (hf : ∀ y ∈ F, L/2 ≤ infDist y (frontier (dilate K t))) : c.xi F = 0 := by
  have he : F ∩ c.shell = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨hy,hd,hn⟩
    exact hn ⟨hd,by change c.H ≤ _; linarith [hf y hy,h.width,c.positive]⟩
  have ht {m : Space} {ν : SM} (hs : ν.restrict (closedBall m (L/4)) = ν)
      (hz : ν univ = 0) : ν c.innerSet * atom m F = 0 := by
    rw [atom_eval m hm]
    split
    · rename_i hy
      rw [c.cut_zero h.width (hf m hy) hs hz,zero_mul]
    · exact mul_zero _
  rw [c.xi_eval hm,he,VectorMeasure.empty,measureReal_empty,mul_zero,sub_zero,
    Finset.sum_eq_zero (fun i _ => ht (h.cell i) (c.mesh.cell_zero i)),
    Finset.sum_eq_zero (fun i hi => ht (h.edge i hi) (c.mesh.edge_zero i)),add_zero,add_zero]

theorem signs_near {L : ℝ} (h : c.Localized L) :
    (∀ᵐ y ∂c.pos, ∃ x ∈ frontier K, dist y (t • x) ≤ L/2) ∧
    (∀ᵐ y ∂c.neg, ∃ x ∈ frontier K, dist y (t • x) ≤ L/2) := by
  let A := {y | L/2 ≤ infDist y (frontier (dilate K t))}
  have ha : MeasurableSet A := (isClosed_le continuous_const
    (continuous_infDist_pt _)).measurableSet
  have hf : (frontier (dilate K t)).Nonempty := nonempty_frontier_iff.mpr
    ⟨(c.body.2.2.mono interior_subset).image _,c.compact.ne_univ⟩
  have ht : (fun x : Space => t • x) '' frontier K = frontier (dilate K t) :=
    (Homeomorph.smulOfNeZero t (by linarith [c.scale])).image_frontier K
  have hs : {y | ¬ ∃ x ∈ frontier K, dist y (t • x) ≤ L/2} ⊆ A := by
    intro y hy
    change L/2 ≤ infDist y (frontier (dilate K t))
    apply le_of_not_gt
    intro hh
    obtain ⟨z,hz,hd⟩ := (infDist_lt_iff hf).mp hh
    rw [← ht] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact hy ⟨x,hx,hd.le⟩
  obtain ⟨i,hi,_,_,hp,hn⟩ := c.xi.toJordanDecomposition_spec
  have hz (U : Set Space) (hu : MeasurableSet U) : c.xi (U ∩ A) = 0 :=
    c.far_zero h (hu.inter ha) fun _ hh => hh.2
  constructor
  · rw [ae_iff]
    apply measure_mono_null hs
    rw [pos,hp,SignedMeasure.toMeasureOfZeroLE_apply _ _ _ ha]
    simp [hz i hi]
  · rw [ae_iff]
    apply measure_mono_null hs
    rw [neg,hn,SignedMeasure.toMeasureOfLEZero_apply _ _ _ ha]
    simp [hz iᶜ hi.compl]

end Oler.CoreCut
