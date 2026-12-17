module

public import Oler.MeshVariation
public import Oler.Replication
public import Oler.Patches

/-! Control the number of discarded shallow sites in a thin circular rim. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler
open MeasureTheory Real Metric Set


open Edge Local Finset

theorem proj_norm (p : Point) : ‖p.2‖ ≤ ‖loc p‖ := by
  have h₀ : loc (0,0) = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have h := loc_sq p (0,0)
  rw [h₀,sub_zero,d2,sub_zero,sub_zero] at h
  nlinarith [norm_nonneg (loc p)]

theorem weight_half {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1/2) : 1/2 ≤ W z := by
  have h : 86/100 ≤ √(1-z^2) := by
    have h' : 0 ≤ 1-z^2 := by nlinarith
    nlinarith [Real.sq_sqrt h',Real.sqrt_nonneg (1-z^2)]
  have h' : eta z ≤ 1 := min_le_left _ _
  unfold W radius
  nlinarith

theorem annulus_area (P : Finset Point) {L : ℝ} (hl : 3 ≤ L)
    (hd : ∀ p ∈ P, L-2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ L) :
    volume.real (Diagram.spread P) ≤ 8*π*L := by
  have h : Diagram.spread P ⊆ closedBall 0 (L+1) \ ball 0 (L-3) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    rw [mem_closedBall,dist_eq_norm] at hx
    simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    constructor <;> linarith [hd p hp,norm_sub_norm_le x p.2,norm_sub_norm_le p.2 x,
      norm_sub_rev x p.2]
  have hf : volume (closedBall (0:Plane) (L+1)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hs : ball (0:Plane) (L-3) ⊆ closedBall 0 (L+1) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have he := Slicing.closed_disk 0 ((L+1)^2)
  have he' := Slicing.disk 0 ((L-3)^2)
  rw [Real.sqrt_sq (by linarith),max_eq_left (sq_nonneg _)] at he he'
  apply (measureReal_mono h (ne_top_of_le_ne_top hf (measure_mono Set.sdiff_subset))).trans
  rw [measureReal_sdiff hs measurableSet_ball hf,he,he']
  linarith only [pi_pos]

theorem annulus_count (P : Finset Point) (hy : Packing P) (hs : Slab P)
    {L : ℝ} (hl : 3 ≤ L)
    (hd : ∀ p ∈ P, L-2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ L) :
    (P.card:ℝ) ≤ 32*π*L := by
  have h : (P.card:ℝ)*(1/2) ≤ ∑ p ∈ P, W p.1 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun p hp => weight_half (hs p hp).1 (hs p hp).2
  have hc : 2/√3 ≤ 2 := by
    rw [div_le_iff₀ (by positivity : 0 < √3)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3]
  have h' := (h.trans (Diagram.planar P hy hs)).trans
    (mul_le_mul_of_nonneg_right hc measureReal_nonneg)
  linarith only [h',annulus_area P hl hd]

namespace Matched
variable {w : ReflectedMesh} (c : Matched w) {L e : ℝ}

theorem rim (hl : 3 ≤ L) (hz : c.Z ⊆ closedBall 0 L)
    (hp : ∀ p ∈ w.S, ‖p.2‖ ≤ L-2 → p ∈ w.P) : c.extras ≤ 32*π*L := by
  let P := (w.S \ w.P).filter fun p => loc p ∈ c.D
  have hP {p} (h : p ∈ P) : p ∈ w.S ∧ p ∉ w.P := mem_sdiff.mp (mem_filter.mp h).1
  have he : c.extras = (P.card:ℝ) := by
    unfold extras P
    simp only [atom_eval _ c.D_meas,Finset.sum_boole]
  rw [he]
  apply annulus_count P (fun _ h _ h' => w.pack (hP h).1 (hP h').1)
    (fun p h => w.slab p (hP h).1) hl
  intro p h
  have hd : loc p ∈ c.D := (mem_filter.mp h).2
  have h₁ := mem_closedBall.mp (hz hd.1)
  rw [dist_zero_right] at h₁
  exact ⟨le_of_not_ge fun hh => (hP h).2 (hp p (hP h).1 hh),(proj_norm p).trans h₁⟩

theorem gap_slab (hl : 0 ≤ L) (he : 0 ≤ e) (hz : c.Z ⊆ closedBall 0 L)
    (hin : ∀ p, loc p ∈ c.Z → e ≤ p.1 → loc p ∈ dilate c.K c.t) :
    c.gap ≤ 2*e*(π*L^2) := by
  let A := w.F \ (c.D ∪ turn ⁻¹' c.D)
  have ha : MeasurableSet A :=
    w.measurable.diff (c.D_meas.union (turn_volume.measurable c.D_meas))
  have haux (p : Point) (hf : loc p ∈ w.F) (hd : loc p ∉ c.D) : p.1 < e := by
    rw [c.cutSet] at hf
    exact lt_of_not_ge fun h => hd ⟨hf.1,hin p hf.1 h,fun hu => hf.2 (Or.inl hu)⟩
  have hsub : loc ⁻¹' A ⊆ Icc (-e) e ×ˢ closedBall (0:Plane) L := by
    intro p hp
    have hf : loc p ∈ w.F := hp.1
    have h₁ := haux p hf (fun h => hp.2 (Or.inl h))
    have h₂ : -p.1 < e := by
      apply haux (mirror p)
      · rw [← turn_loc]; exact (c.reflected _).mpr hf
      · rw [← turn_loc]; exact fun h => hp.2 (Or.inr h)
    rw [c.cutSet] at hf
    have h₃ := mem_closedBall.mp (hz hf.1)
    rw [dist_zero_right] at h₃
    exact ⟨⟨by linarith,h₁.le⟩,mem_closedBall.mpr (by rw [dist_zero_right]; exact (proj_norm p).trans h₃)⟩
  change volume.real A ≤ _
  rw [← Slicing.loc_preserving.measureReal_preimage ha.nullMeasurableSet,Measure.volume_eq_prod ℝ Plane]
  have hv := Slicing.closed_disk 0 (L^2)
  rw [sqrt_sq hl,max_eq_left (sq_nonneg _)] at hv
  apply (measureReal_mono hsub (by rw [Measure.prod_prod,Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)).trans
  rw [measureReal_prod_prod,volume_real_Icc,hv,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

end Matched
end Oler
