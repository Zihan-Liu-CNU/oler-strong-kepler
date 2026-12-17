module

public import Oler.PowerRecBack

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Local.Mesh Finset
variable {Y s : Finset Space} {k : Key} {p q : Space}

theorem pairs_at (hp : p ∈ s) :
    (s.powersetCard 2).filter (fun E => p ∈ E) = (s.erase p).image (fun q => {p,q}) := by
  ext E
  rw [Finset.mem_filter,mem_powersetCard,Finset.mem_image]
  constructor
  · rintro ⟨⟨hs,hc⟩,he⟩
    obtain ⟨u,v,hn,rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact ⟨v,Finset.mem_erase.mpr ⟨hn.symm,hs (by simp)⟩,rfl⟩
    exact ⟨u,Finset.mem_erase.mpr ⟨hn,hs (mem_insert_self ..)⟩,Finset.pair_comm ..⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq
    exact ⟨⟨Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq),card_pair hn.symm⟩,
      mem_insert_self ..⟩

theorem double_pairs (s : Finset Space) (f : Finset Space → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s.erase p, f {p,q} = 2 * ∑ E ∈ s.powersetCard 2, f E := by
  have hi (p : Space) : Set.InjOn (fun q => ({p,q} : Finset Space)) (↑(s.erase p)) := by
    intro x hx y _ he
    change ({p,x} : Finset Space) = {p,y} at he
    have h : x ∈ ({p,y} : Finset Space) := he ▸ (show x ∈ ({p,x} : Finset Space) by simp)
    simpa [(Finset.mem_erase.mp hx).1] using h
  have he (p) (hp : p ∈ s) : ∑ q ∈ s.erase p, f {p,q} =
      ∑ E ∈ s.powersetCard 2, if p ∈ E then f E else 0 := by
    rw [← sum_filter,pairs_at hp,sum_image (hi p)]
  rw [sum_congr rfl he,sum_comm,mul_sum]
  apply sum_congr rfl
  intro E hE
  obtain ⟨h₁,h₂⟩ := Finset.mem_powersetCard.mp hE
  rw [← sum_filter,show s.filter (fun p => p ∈ E) = E from
    Finset.ext fun p => by rw [Finset.mem_filter]; exact and_iff_right_of_imp fun hp => h₁ hp,
    sum_const,h₂,nsmul_eq_mul,Nat.cast_ofNat]

def turn (Y : Finset Space) (k : Key) (E : Finset Space) :=
  3/2 * volume.real (fan Y E (avg E) k)

theorem score_expand (h : Valid Y k) :
    score Y k = rho * volume.real (body Y k) - (1+12*b)/(4*π) * (∑ p ∈ k.1, omega Y k p) +
    b/π * (∑ E ∈ k.1.powersetCard 2, turn Y k E * kiss (edgeLen E)) := by
  let f := fun E => turn Y k E * kiss (edgeLen E)
  have he : ∀ p ∈ k.1, co Y k p = (1+12*b)/(4*π)*omega Y k p -
      b/(2*π)*(∑ q ∈ k.1.erase p, f {p,q}) := by
    intro p _
    rw [co_local Y k h]
    congr 2
    exact sum_congr rfl fun q hq => by
      rw [show f {p,q} = turn Y k {p,q} * kiss (edgeLen {p,q}) from rfl,
        length_pair (Finset.mem_erase.mp hq).1.symm]; rfl
  rw [score,sum_congr rfl he,sum_sub_distrib,← mul_sum,← mul_sum,double_pairs]
  unfold f
  ring

theorem score_two (h : Valid Y k) (he : k.1 = {p,q}) (hn : p ≠ q) :
    score Y k = rho * volume.real (body Y k) -
      (1+12*b)/(4*π) * (omega Y k p + omega Y k q) + b/π * (theta Y k p q * kiss ‖p-q‖) := by
  have hh : k.1.powersetCard 2 = {k.1} := by
    rw [← show k.1.card = 2 by rw [he,card_pair hn],Finset.powersetCard_self]
  rw [score_expand h,hh,sum_singleton,he,sum_pair hn,length_pair hn]
  rfl

end Oler.Power
