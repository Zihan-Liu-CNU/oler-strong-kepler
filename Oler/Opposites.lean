module

public import Oler.OwnHull
public import Oler.Cutoff

/-! The geometric correction gate, characterized solely by the two critical edges. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Edge
open MeasureTheory Real Metric Set


open Finset
variable (e : Edge) {h : ℝ} {r : Record}

def mate (r : Record) := e.vertices r \ e.ends

theorem mate_ne (r : Record) : e.ends ≠ e.mate r := by
  intro he
  have hl : e.left ∈ e.ends := by simp [ends]
  exact (Finset.mem_sdiff.mp (show e.left ∈ e.mate r from he ▸ hl)).2 hl

theorem critical_pair {E : Finset Point} (he : E ∈ e.criticalSet h r) :
    E ⊆ e.vertices r ∧ E.card = 2 ∧ Bump.critical h (lengthOf E) := by
  obtain ⟨hx,hy⟩ := mem_filter.mp he
  exact ⟨(mem_powersetCard.mp hx).1,(mem_powersetCard.mp hx).2,hy⟩

theorem opposite_gate (hE : e.ends ∈ e.criticalSet h r) :
    e.oppositePair h r ∧ (e.criticalSet h r).card = 2 ↔
      e.criticalSet h r = {e.ends,e.mate r} := by
  have hu := (e.critical_pair hE).1
  have ha := (e.critical_pair hE).2.1
  have hb : (e.mate r).card = (e.vertices r).card - 2 := by
    rw [mate,card_sdiff_of_subset hu,ha]
  constructor
  · rintro ⟨⟨hc,hd⟩,hk⟩
    have ht : {e.ends} ⊂ e.criticalSet h r := by
      exact ⟨Finset.singleton_subset_iff.mpr hE,fun hs => by
        have := Finset.card_le_card hs; simp [hk] at this⟩
    obtain ⟨F,hF,hn⟩ := (Finset.ssubset_iff_of_subset ht.1).mp ht
    have hne : F ≠ e.ends := mt Finset.mem_singleton.mpr hn
    have hs : F ⊆ e.mate r := fun _ hx => Finset.mem_sdiff.mpr
      ⟨(e.critical_pair hF).1 hx,Finset.disjoint_left.mp (hd _ hF _ hE hne) hx⟩
    have he : F = e.mate r := Finset.eq_of_subset_of_card_le hs (by
      rw [hb,hc,(e.critical_pair hF).2.1])
    have hs' : ({e.ends,F} : Finset _) ⊆ e.criticalSet h r :=
      Finset.insert_subset hE (Finset.singleton_subset_iff.mpr hF)
    rw [← he]
    exact (Finset.eq_of_subset_of_card_le hs' (by rw [hk,card_pair hne.symm])).symm
  · intro he
    have hf : e.mate r ∈ e.criticalSet h r := by rw [he]; simp
    have hg := (e.critical_pair hf).2.1
    refine ⟨⟨by omega,?_⟩,by rw [he,card_pair (e.mate_ne r)]⟩
    rw [he]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro F (rfl|rfl) G (rfl|rfl) hn
    · contradiction
    · exact Finset.disjoint_sdiff
    · exact Finset.sdiff_disjoint
    · contradiction

theorem orient_pair {P : Finset Point} (hc : P.card = 2) {x : Point} (hx : x ∈ P) :
    ∃ y, x ≠ y ∧ P = {x,y} := by
  obtain ⟨a,b,hn,rfl⟩ := Finset.card_eq_two.mp hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,hn,rfl⟩
  · exact ⟨a,hn.symm,Finset.pair_comm _ _⟩

theorem cross_pair {F : Finset Point} (hp : F ∈ e.pairs r)
    (hm : (e.mate r).card = 2) (hne : F ≠ e.ends) (hne' : F ≠ e.mate r) :
    ∃ x ∈ e.ends, ∃ y ∈ e.mate r, x ≠ y ∧ F = {x,y} := by
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hp
  have h₁ : ¬ F ⊆ e.ends := fun h => hne (Finset.eq_of_subset_of_card_le h
    (by rw [hc,ends,card_pair e.distinct]))
  have h₂ : ¬ F ⊆ e.mate r :=
    fun h => hne' (Finset.eq_of_subset_of_card_le h (by rw [hc,hm]))
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp h₂
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp h₁
  have hx₀ : x ∈ e.ends := by
    by_contra hn
    exact hx' (Finset.mem_sdiff.mpr ⟨hu hx,hn⟩)
  have hn : x ≠ y := fun h => hy' (h ▸ hx₀)
  refine ⟨x,hx₀,y,Finset.mem_sdiff.mpr ⟨hu hy,hy'⟩,hn,?_⟩
  exact (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    (by rw [hc,card_pair hn])).symm


theorem length_loc {p q : Point} (hp : p ≠ q) : lengthOf {p,q} = ‖loc p-loc q‖ := by
  rw [length_pair hp,loc_dist]

theorem cross_short {X : Set Point} (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (h : r ∈ e.core X) (he : e.criticalSet Marchal.hminus r = {e.ends,e.mate r})
    {F : Finset Point} (hf : F ∈ e.pairs r) (hn : F ≠ e.ends) (hn' : F ≠ e.mate r) :
    lengthOf F < Marchal.hminus := by
  obtain ⟨sa,ca,ha⟩ := e.critical_pair (show e.ends ∈ e.criticalSet Marchal.hminus r by rw [he]; simp)
  obtain ⟨sb,cb,hb⟩ := e.critical_pair (show e.mate r ∈ e.criticalSet Marchal.hminus r by rw [he]; simp)
  obtain ⟨x,hx',y,hy,hxy,rfl⟩ := e.cross_pair hf cb hn hn'
  obtain ⟨u,hxu,hu⟩ := orient_pair ca hx'
  obtain ⟨v,hyv,hv⟩ := orient_pair cb hy
  have hu' : u ∈ e.ends := by rw [hu]; simp
  have hv' : v ∈ e.mate r := by rw [hv]; simp
  have hsub := e.own_sites hl hr h
  have hd {s t : Point} (hs : s ∈ e.ends) (ht : t ∈ e.mate r) :
      1 ≤ ‖loc s-loc t‖^2 := by
    rw [loc_sq]
    exact hx (hsub (sa hs)) (hsub (sb ht)) (fun h' => (Finset.mem_sdiff.mp ht).2 (h' ▸ hs))
  rw [hu,length_loc hxu] at ha
  rw [hv,length_loc hyv] at hb
  have hc := Bump.cross_bound (e.vertex_ball h (sa hx')) (e.vertex_ball h (sa hu'))
    (e.vertex_ball h (sb hy)) (e.vertex_ball h (sb hv'))
    (Marchal.bounds.1.le.trans ha.1) (Marchal.bounds.1.le.trans hb.1)
    (hd hx' hv') (hd hu' hy) (hd hu' hv')
  by_contra! hh
  have h₀ : ({x,y} : Finset Point) ∈ e.criticalSet Marchal.hminus r :=
    Finset.mem_filter.mpr ⟨hf,hh,by rw [length_loc hxy]; exact hc.le⟩
  rw [he,Finset.mem_insert,Finset.mem_singleton] at h₀
  exact hn' (h₀.resolve_left hn)

end Oler.Edge
