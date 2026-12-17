module

public import Oler.PowerPairs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Local.Mesh Finset
variable (f : Space ≃ᵢ Space)
variable {Y : Finset Space} {x p q : Space} {k : Key} {A Z : Set Space}

theorem clear_iso (Y : Finset Space) (p : Space) :
    f ⁻¹' clear (Y.image f) (f p) = clear Y p := by
  ext x
  simp [clear,← dist_eq_norm,f.isometry.dist_eq]

theorem Valid.patch_iso (h : Valid Y k) (ha : MeasurableSet A) :
    patchMass (Y.image f) (act f k) A = patchMass Y k (f ⁻¹' A) := by
  by_cases he : ∃ p, k.1 = {p}
  · obtain ⟨p,hp⟩ := he
    have hm := h.data.1 (show p ∈ k.1 by rw [hp]; simp)
    have hi : (act f k).1 = {f p} := by simp [act,hp]
    rw [patchMass,patchMass,hi,hp,patch_single (Finset.mem_image_of_mem f hm) ha,
      patch_single hm (ha.preimage f.continuous.measurable),← clear_iso f Y p,
      ← Set.preimage_inter,measureReal_def,measureReal_def,
      ← f.hausdorffMeasure_image 2 (f ⁻¹' _),Set.image_preimage_eq _ f.surjective]
  have hh : ∀ p, (act f k).1 ≠ {p} := by
    intro p hp
    obtain ⟨q,rfl⟩ := f.surjective p
    apply he
    exact ⟨q,Finset.image_injective f.injective (hp.trans (Finset.image_singleton ..).symm)⟩
  simp [patchMass,skin_empty hh,skin_empty (not_exists.mp he)]

theorem Valid.area_iso (h : Valid Y k) : patchArea (Y.image f) (act f k) = patchArea Y k := by
  simpa [patchArea,patchMass] using h.patch_iso f MeasurableSet.univ

theorem Valid.co_iso (h : Valid Y k) (hy : UnitSet Y) (hp : p ∈ k.1) :
    co (Y.image f) (act f k) (f p) = co Y k p := by
  rw [co_local _ _ (h.iso f),co_local _ _ h,h.omega_iso f hy]
  congr 2
  rw [show (act f k).1 = k.1.image f from rfl,← Finset.image_erase f.injective,
    sum_image f.injective.injOn]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq
  rw [h.theta_iso f hy hp hq hn.symm,value,value,map_sq]

theorem atom_iso (ha : MeasurableSet A) (p : Space) :
    atom (f p) A = atom p (f ⁻¹' A) := by
  rw [atom_eval _ ha,atom_eval _ (ha.preimage f.continuous.measurable)]
  rfl

theorem Valid.mass_iso (h : Valid Y k) (hy : UnitSet Y) (ha : MeasurableSet A) :
    mass (Y.image f) (act f k) A = mass Y k (f ⁻¹' A) := by
  rw [mass,mass,h.vol f hy ha,show (act f k).1 = k.1.image f from rfl,
    sum_image f.injective.injOn]
  congr 1
  exact sum_congr rfl fun p hp => by rw [h.co_iso f hy hp,atom_iso f ha]

theorem Valid.score_iso (h : Valid Y k) (hy : UnitSet Y) :
    score (Y.image f) (act f k) = score Y k := by
  rw [score,score,h.body_volume f hy,show (act f k).1 = k.1.image f from rfl,
    sum_image f.injective.injOn]
  exact congrArg _ (sum_congr rfl fun p hp => h.co_iso f hy hp)

theorem Valid.pay_iso (h : Valid Y k) (hy : UnitSet Y) (hz : MeasurableSet Z) (ha : MeasurableSet A) :
    pay (Y.image f) (act f k) Z A = pay Y k (f ⁻¹' Z) (f ⁻¹' A) := by
  have hcr : critical (act f k).1 = (critical k.1).image (Finset.image f) := critical_iso f k.1
  rw [pay,pay,cellPay,cellPay,hcr,sum_image (Finset.image_injective f.injective).injOn,
    h.mark_iso f,atom_iso f hz,atom_iso f ha,h.mass_iso f hy ha,h.score_iso f hy,
    h.area_iso f,h.patch_iso f ha]
  simp only [Finset.image_nonempty]
  congr 1
  apply sum_congr rfl
  intro E he
  have hh := edge_mark_iso f (mem_critical.mp he).2.1
  rw [edgePay,edgePay,h.mass_iso f hy ha,h.score_iso f hy,h.mark_iso f,hcr,
    Finset.card_image_of_injective _ (Finset.image_injective f.injective),hh,
    atom_iso f ha,atom_iso f ha,atom_iso f hz]
  rw [show beta (act f k).1 (E.image f) = beta k.1 E from beta_iso f k.1 E]

theorem keys_iso (hy : UnitSet Y) :
    keys (Y.image f) = (keys Y).image (act f) := by
  ext k
  rw [mem_keys (Circular.unit_image hy f),Finset.mem_image]
  constructor
  · intro h
    have he := h.iso f.symm
    rw [back_image] at he
    exact ⟨act f.symm k,(mem_keys hy).mpr he,act_back f.symm k⟩
  rintro ⟨l,hl,rfl⟩
  exact ((mem_keys hy).mp hl).iso f

theorem move_all (hy : UnitSet Y) (hz : MeasurableSet Z) :
    (mesh (Y.image f) (Circular.unit_image hy f)).marked Z =
      ((mesh Y hy).marked (f ⁻¹' Z)).map f := by
  apply VectorMeasure.ext
  intro F hF
  rw [VectorMeasure.map_apply _ f.continuous.measurable hF,
      marked_eq _ hz hF,marked_eq hy (hz.preimage f.continuous.measurable)
        (hF.preimage f.continuous.measurable),keys_iso f hy,sum_image (act_inj f).injOn]
  exact sum_congr rfl fun k hk => ((mem_keys hy).mp hk).pay_iso f hy hz hF

theorem move (Y : Finset Space) (hy : UnitSet Y) (f : Space ≃ᵢ Space) (z : Space) :
    (mesh (Y.image f) (Circular.unit_image hy f)).marked {z} =
      ((mesh Y hy).marked (f ⁻¹' {z})).map f := move_all f hy (measurableSet_singleton z)

end Oler.Power
