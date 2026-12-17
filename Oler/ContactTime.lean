module

public import Oler.SolidAngle

/-! Earliest contact of a closed union with a radial segment. The argument also covers tangencies and nonsmooth boundary points. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Rays
open MeasureTheory Real Set Metric Edge Slicing

open Local

def radial (h x : Space) := direction (x-h)
def patch (h : Space) (S : Set Space) := ball h (1/2) ∩ radial h ⁻¹' S

theorem radial_meas (h : Space) : Measurable (radial h) :=
  direction_meas.comp (measurable_id.sub measurable_const)

theorem patch_meas (h : Space) {S} (hs : MeasurableSet S) :
    MeasurableSet (patch h S) := measurableSet_ball.inter (radial_meas h hs)

theorem radial_at {n : Space} (hn : ‖n‖ = 1) (h : Space) {t : ℝ} (ht : 0 < t) :
    radial h (t • n + h) = n := by
  rw [radial,add_sub_cancel_right,direction,norm_smul,hn,mul_one,Real.norm_eq_abs,
    abs_of_pos ht,inv_smul_smul₀ ht.ne']

theorem blocked_iff {Y : Finset Space} {h n : Space} {b : ℝ} :
    n ∈ blocked Y h b ↔ ‖n‖ = 1 ∧ ∃ t ∈ Icc 0 b, t • n + h ∈ covered Y := by
  constructor
  · intro he
    obtain ⟨q,hq,hn,t,ht,he⟩ := Set.mem_iUnion₂.mp he
    refine ⟨hn,t,ht,Set.mem_iUnion₂.mpr ⟨q,hq,?_⟩⟩
    rwa [mem_closedBall,dist_eq_norm,show t • n + h - q = t • n - (q-h) by abel]
  · rintro ⟨hn,t,ht,he⟩
    obtain ⟨q,hq,he⟩ := Set.mem_iUnion₂.mp he
    refine Set.mem_iUnion₂.mpr ⟨q,hq,hn,t,ht,?_⟩
    rwa [mem_closedBall,dist_eq_norm,show t • n + h - q = t • n - (q-h) by abel] at he

theorem blocked_mono (Y : Finset Space) (h : Space) : Monotone (blocked Y h) :=
  fun _ _ hh => Set.iUnion₂_mono fun q _ => hit_mono (q-h) hh

theorem blocked_compact (Y : Finset Space) (h : Space) (b : ℝ) :
    IsCompact (blocked Y h b) := by
  let f (p : Space × ℝ) := p.2 • p.1 + h
  have hc : IsCompact ((unit ×ˢ Icc 0 b) ∩ f ⁻¹' covered Y) :=
    ((isCompact_sphere _ _).prod isCompact_Icc).inter_right
      ((covered_compact Y).isClosed.preimage (show Continuous f by unfold f; fun_prop))
  have he : blocked Y h b = Prod.fst '' ((unit ×ˢ Icc 0 b) ∩ f ⁻¹' covered Y) := by
    ext n
    rw [blocked_iff]
    constructor
    · rintro ⟨hn,t,ht,hc⟩
      exact ⟨(n,t),⟨⟨by simpa [unit,mem_sphere] using hn,ht⟩,hc⟩,rfl⟩
    · rintro ⟨⟨m,t⟩,⟨⟨hn,ht⟩,hc⟩,rfl⟩
      exact ⟨by simpa [unit,mem_sphere] using hn,t,ht,hc⟩
  rw [he]
  exact hc.image continuous_fst

theorem blocked_unit (Y : Finset Space) (h : Space) (b : ℝ) : blocked Y h b ⊆ unit := by
  intro n hn
  simpa [unit,mem_sphere] using (blocked_iff.mp hn).1

theorem first_time {Y : Finset Space} {h n : Space} {a b : ℝ}
    (ha : 0 ≤ a) (hn : n ∈ blocked Y h b \ blocked Y h a) :
    ∃ t ∈ Ioc a b, t • n + h ∈ frontier (covered Y) := by
  let f (t : ℝ) := t • n + h
  have hf : Continuous f := by unfold f; fun_prop
  have hc : IsCompact (Icc 0 b ∩ f ⁻¹' covered Y) :=
    isCompact_Icc.inter_right ((covered_compact Y).isClosed.preimage hf)
  obtain ⟨hu,t,ht,hc'⟩ := blocked_iff.mp hn.1
  obtain ⟨s,⟨hs,hs'⟩,hmin⟩ := hc.exists_isMinOn ⟨t,ht,hc'⟩ continuous_id.continuousOn
  have hlt : a < s := lt_of_not_ge fun he =>
    hn.2 (blocked_iff.mpr ⟨hu,s,⟨hs.1,he⟩,hs'⟩)
  refine ⟨s,⟨hlt,hs.2⟩,subset_closure (show f s ∈ covered Y from hs'),?_⟩
  intro hi
  have hm : s ∈ f ⁻¹' interior (covered Y) := hi
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hf) s hm
  let x := max a (s-ε/2)
  have hx : x < s := max_lt hlt (by linarith)
  have h₀ : x ∈ Icc 0 b := ⟨ha.trans (le_max_left _ _),hx.le.trans hs.2⟩
  have hb : x ∈ ball s ε := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [show s-ε/2 ≤ x from le_max_right _ _],by linarith⟩
  have hfx : f x ∈ covered Y := interior_subset (he hb)
  exact hx.not_ge (hmin (show x ∈ Icc 0 b ∩ f ⁻¹' covered Y from ⟨h₀,hfx⟩))

def band (Y : Finset Space) (h : Space) (S : Set Space) (a : ℝ) :=
  patch h S ∩ frontier (covered Y) ∩ {x | a ≤ ‖x-h‖}

theorem projects {Y : Finset Space} {h : Space} {S : Set Space} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b < 1/2) (hs : S ⊆ blocked Y h b \ blocked Y h a) :
    S ⊆ radial h '' band Y h S a := by
  intro n hn
  obtain ⟨t,ht,hf⟩ := first_time ha (hs hn)
  have hp := ha.trans_lt ht.1
  have hu := (blocked_iff.mp (hs hn).1).1
  have he := radial_at hu h hp
  have hm : ‖t • n + h - h‖ = t := by
    rw [add_sub_cancel_right,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos hp]
  exact ⟨_,⟨⟨⟨mem_ball.mpr (by rw [dist_eq_norm,hm]; exact ht.2.trans_lt hb),
    show radial h (t • n + h) ∈ S from he.symm ▸ hn⟩,hf⟩,
    show a ≤ ‖t • n + h - h‖ by rw [hm]; exact ht.1.le⟩,he⟩

end Oler.Rays
