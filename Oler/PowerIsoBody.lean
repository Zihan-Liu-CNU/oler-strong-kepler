module

public import Oler.PowerIso

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable (f : Space ≃ᵢ Space)
variable {Y s : Finset Space} {x p q z : Space} {k : Key} {A : Set Space}

theorem image_shape (s : Finset Space) (z : Space) :
    shape (s.image f) (f z) = f '' shape s z := by
  have he (A : Set Space) : f '' convexHull ℝ A = convexHull ℝ (f '' A) :=
    f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull A
  rw [shape,shape,he,Finset.card_image_of_injective _ f.injective,Finset.coe_image]
  split <;> simp

theorem Valid.mem_body (h : Valid Y k) (hy : UnitSet Y) (hx : x ∈ body Y k) :
    f x ∈ body (Y.image f) (act f k) := by
  obtain ⟨s,_|z⟩ := k
  · change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ Short s at h
    obtain ⟨_,u,a,ha,rfl⟩ := (show x ∈ region Y s from hx)
    have hw := ha.1.iso f h.2.1
    have he := supp_iso f Y a
    change f x ∈ region (Y.image f) ((supp Y a).image f)
    refine ⟨hw.cover (by rw [he]; exact h.2.1.image _),f u,a ∘ f.symm,
      hw.lowest (Circular.unit_image hy f) ?_ ?_,he⟩
    · rw [he]; exact Finset.card_image_le.trans h.2.2.1
    · rw [he]; exact h.2.2.2.iso f
  change f x ∈ shape (s.image f) (f z)
  rw [image_shape]
  exact Set.mem_image_of_mem _ hx

theorem Valid.body_back (h : Valid Y k) (hy : UnitSet Y) :
    f ⁻¹' body (Y.image f) (act f k) = body Y k := by
  ext x
  refine ⟨fun hx => ?_,h.mem_body f hy⟩
  have he := (h.iso f).mem_body f.symm (Circular.unit_image hy f) (x := f x) hx
  rwa [back_image,act_back,f.symm_apply_apply] at he

theorem Valid.vol (h : Valid Y k) (hy : UnitSet Y) (ha : MeasurableSet A) :
    volume.real (A ∩ body (Y.image f) (act f k)) = volume.real (f ⁻¹' A ∩ body Y k) := by
  rw [← (vol_iso f).measureReal_preimage (ha.inter (body_measurable
    (Circular.unit_image hy f) _)).nullMeasurableSet,Set.preimage_inter,h.body_back f hy]

theorem Valid.body_volume (h : Valid Y k) (hy : UnitSet Y) :
    volume.real (body (Y.image f) (act f k)) = volume.real (body Y k) := by
  simpa using h.vol f hy MeasurableSet.univ

theorem lin_add (x p : Space) (t : ℝ) :
    t • lin f x + f p = f (t • x + p) := by
  have he := diff f (t • x+p) p
  rw [add_sub_cancel_right,map_smul] at he
  exact eq_sub_iff_add_eq.mp he

theorem Valid.germ_iso (h : Valid Y k) (hy : UnitSet Y) (p : Space) :
    lin f ⁻¹' germ (f p) (body (Y.image f) (act f k)) = germ p (body Y k) := by
  ext x
  have he (u : Space) : f u ∈ body (Y.image f) (act f k) ↔ u ∈ body Y k :=
    Set.ext_iff.mp (h.body_back f hy) u
  simp only [germ,Set.mem_preimage,Set.mem_ofPred_eq,lin_add,he,(lin f).norm_map]

theorem Valid.germ_vol (h : Valid Y k) (hy : UnitSet Y) (p : Space)
    (hm : MeasurableSet (germ p (body Y k))) :
    MeasureTheory.volume.real (germ (f p) (body (Y.image f) (act f k))) =
    MeasureTheory.volume.real (germ p (body Y k)) := by
  have ht : MeasurableSet (germ (f p) (body (Y.image f) (act f k))) := by
    have he : germ (f p) (body (Y.image f) (act f k)) =
        (lin f).symm ⁻¹' germ p (body Y k) := by
      rw [← h.germ_iso f hy,Set.preimage_preimage]
      simp
    rw [he]
    exact hm.preimage (lin f).symm.continuous.measurable
  rw [← (lin f).measurePreserving.measureReal_preimage ht.nullMeasurableSet,h.germ_iso f hy]

theorem midpoint_iso (p q : Space) :
    (1/2:ℝ) • (f p + f q) = f ((1/2:ℝ) • (p+q)) := by
  rw [show (1/2:ℝ) • (p+q) = (1/2:ℝ) • (p-q) + q by module,← lin_add,diff]
  module

theorem avg_iso (p q : Space) : avg {f p,f q} = f (avg {p,q}) := by
  by_cases hn : p = q
  · simp [hn,avg]
  rw [avg_pair hn,avg_pair (fun h : f p = f q => hn (f.injective h)),midpoint_iso]

theorem Valid.mark_iso (h : Valid Y k) : mark (act f k) = f (mark k) := by
  obtain ⟨s,_|w⟩ := k
  · change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ _ at h
    change avg (s.image f) = f (avg s)
    have := Finset.card_pos.mpr h.2.1
    have hle := h.2.2.1
    rcases (show s.card = 1 ∨ s.card = 2 by omega) with hh|hh
    · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hh
      simp [avg]
    obtain ⟨p,q,_,rfl⟩ := Finset.card_eq_two.mp hh
    simpa using avg_iso f p q
  rfl

theorem Valid.omega_iso (h : Valid Y k) (hy : UnitSet Y) (p : Space) :
    omega (Y.image f) (act f k) (f p) = omega Y k p := by
  have ht : ({f p} : Finset Space) ⊆ (act f k).1 ↔ ({p} : Finset Space) ⊆ k.1 := by
    rw [Finset.singleton_subset_iff,Finset.singleton_subset_iff]
    exact mem_image_iff f
  by_cases hp : p ∈ k.1
  · have hs := Finset.singleton_subset_iff.mpr hp
    rw [omega,omega,fan,fan,ite_eq_left hs,ite_eq_left (ht.mpr hs)]
    exact congrArg (fun u => 3*u) (h.germ_vol f hy p
      (((vertex_base hy (h.data.1 hp)).stable hy h hs).measurable (body_measurable hy _)))
  rw [omega_zero Y hp,omega_zero _ (show f p ∉ (act f k).1 from fun hp' =>
    hp ((mem_image_iff f).mp hp'))]

theorem Valid.theta_iso (h : Valid Y k) (hy : UnitSet Y) (hp : p ∈ k.1) (hq : q ∈ k.1)
    (hn : p ≠ q) :
    theta (Y.image f) (act f k) (f p) (f q) = theta Y k p q := by
  have hs : ({p,q} : Finset Space) ⊆ k.1 := Finset.insert_subset hp (singleton_subset_iff.mpr hq)
  have ht : ({f p,f q} : Finset Space) ⊆ (act f k).1 :=
    Finset.insert_subset ((mem_image_iff f).mpr hp) (singleton_subset_iff.mpr ((mem_image_iff f).mpr hq))
  have hb := pair_base hy (h.data.1 hp) (h.data.1 hq) hn (h.data.2.2.2 p hp q hq hn)
  rw [theta,theta,avg_iso,fan,fan,ite_eq_left ht,ite_eq_left hs]
  exact congrArg (fun u => 3/2*u) (h.germ_vol f hy _
    ((hb.stable hy h hs).measurable (body_measurable hy _)))

end Oler.Power
