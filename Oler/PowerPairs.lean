module

public import Oler.PowerIsoBody

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Local.Mesh Finset
section
variable {α β : Type} [DecidableEq β] {f : α → β}

theorem pairs_image (hi : Function.Injective f) (s : Finset α) :
    (s.image f).powersetCard 2 = (s.powersetCard 2).image (Finset.image f) := by
  ext E
  constructor
  · intro he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨w,hw,rfl⟩ := Finset.subset_image_iff.mp hs
    rw [Finset.card_image_of_injective w hi] at hc
    exact Finset.mem_image.mpr ⟨w,mem_powersetCard.mpr ⟨hw,hc⟩,rfl⟩
  · intro he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hw
    exact mem_powersetCard.mpr ⟨Finset.image_subset_image hs,
      (Finset.card_image_of_injective w hi).trans hc⟩

theorem filtered_image (hi : Function.Injective f) (s : Finset α) (P : Finset α → Prop)
    (Q : Finset β → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ E : Finset α, E.card = 2 → (Q (E.image f) ↔ P E)) :
    ((s.image f).powersetCard 2).filter Q =
      ((s.powersetCard 2).filter P).image (Finset.image f) := by
  rw [pairs_image hi,Finset.filter_image]
  exact congrArg (Finset.image (Finset.image f)) (Finset.filter_congr fun E hE =>
    h E (mem_powersetCard.mp hE).2)

def apart (T : Finset (Finset α)) : Prop :=
  ∀ E ∈ T, ∀ F ∈ T, E ≠ F → Disjoint E F

theorem apart_image (hi : Function.Injective f) (T : Finset (Finset α)) :
    apart (T.image (Finset.image f)) ↔ apart T := by
  constructor
  · intro h E hE F hF hn
    have hh := h _ (Finset.mem_image_of_mem _ hE) _ (Finset.mem_image_of_mem _ hF)
      (fun he => hn (Finset.image_injective hi he))
    exact Finset.disjoint_left.mpr fun _ he hf => Finset.disjoint_left.mp hh
      (Finset.mem_image_of_mem _ he) (Finset.mem_image_of_mem _ hf)
  · intro h E hE F hF hn
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hF
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp hq
    exact Finset.disjoint_left.mp (h e he u hu (fun e => hn (congrArg _ e))) ha
      (hi hba ▸ hb)

theorem beta_image (hi : Function.Injective f) (T : Finset (Finset α))
    (l : Finset α → ℝ) (L : Finset β → ℝ) (h : ∀ E ∈ T, L (E.image f) = l E)
    (g : Prop) (E : Finset α) (he : L (E.image f) = l E) :
    Bump.beta (T.image (Finset.image f)) g L (E.image f) = Bump.beta T g l E := by
  have hj := Finset.image_injective hi
  rw [Bump.beta,Bump.beta,Finset.card_image_of_injective T hj,he,sum_image hj.injOn,
    sum_congr rfl (fun E hE => congrArg Bump.bump (h E hE))]
end

variable (f : Space ≃ᵢ Space)

theorem length_iso (E : Finset Space) : edgeLen (E.image f) = edgeLen E := by
  simp only [edgeLen,sum_image f.injective.injOn,map_sq]

theorem critical_iso (s : Finset Space) :
    critical (s.image f) = (critical s).image (Finset.image f) :=
  filtered_image f.injective s _ _ fun _ _ => by rw [length_iso]

theorem opposite_iso (s : Finset Space) : opposite (s.image f) ↔ opposite s := by
  change ((s.image f).card = 4 ∧ apart (critical (s.image f))) ↔ _
  rw [critical_iso,apart_image f.injective,Finset.card_image_of_injective _ f.injective]
  rfl

theorem beta_iso (s E : Finset Space) : beta (s.image f) (E.image f) = beta s E := by
  rw [beta,beta,critical_iso,propext (opposite_iso f s)]
  exact beta_image f.injective _ _ _ (fun _ _ => length_iso f _) _ _ (length_iso f _)

theorem edge_mark_iso {E : Finset Space} (hc : E.card = 2) :
    edgeMark (E.image f) = f (edgeMark E) := by
  obtain ⟨p,q,hn,rfl⟩ := Finset.card_eq_two.mp hc
  rw [edgeMark,edgeMark,sum_image f.injective.injOn,sum_pair hn,sum_pair hn]
  exact midpoint_iso ..

end Oler.Power
