module

public import Oler.PowerAxIn

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
namespace Axial
variable {Y : Finset Space} {e : Edge} {u : ℝ} {y : Plane}

theorem insert_pair (g : Good e Y) {b d : ℝ} {z x : Space}
    (h : Empty Y {L e,H e} z (R^2))
    (hb : 0 < b) (hd : 0 < d) (hm : b+d ≤ 1)
    (he : b • (L e-z)+d • (H e-z) = x-z) : x ∈ K e Y := by
  let f : Space → ℝ := fun p => if p = L e then b else if p = H e then d else 0
  have hl : f (L e) = b := by simp [f]
  have hr : f (H e) = d := by simp [f,(ne e).symm]
  have hs : supp Y f = {L e,H e} := by
    ext p
    rw [supp,Finset.mem_filter]
    constructor
    · rintro ⟨_,hp⟩
      by_contra hn
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
      simp [f,hn.1,hn.2] at hp
    · intro hp
      refine ⟨h.sub hp,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · exact hl.symm ▸ hb
      · exact hr.symm ▸ hd
  have hz (p : Space) (hp : p ∉ ({L e,H e} : Finset Space)) : f p = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    simp [f,hp.1,hp.2]
  have hw : Weights Y x z f := by
    refine ⟨?_,?_,fun _ => h.radius x,?_,?_⟩
    · intro p _
      unfold f
      split_ifs <;> first | exact hb.le | exact hd.le | exact le_rfl
    · rw [← sum_subset h.sub (f := f) (fun p _ hn => hz p hn),sum_pair (ne e),hl,hr]
      exact hm
    · intro p _ hn
      exact (h.on p (by_contra fun hh => hn (hz p hh))).trans (h.radius x).symm
    · rw [← sum_subset h.sub (f := fun p => f p • (p-z)) (fun p _ hn => by simp [hz p hn]),
        sum_pair (ne e),hl,hr]
      exact he
  exact ⟨hw.cover (by simp [hs]),z,f,hw.lowest g.unit (by rw [hs]; exact card_le_two)
    (by rw [hs]; exact g.pair.data.2.2.2),hs⟩

theorem outward (g : Good e Y) (hy : y ≠ 0) (hc : y ∈ C e Y)
    (hu : |u|/e.a + ‖y‖/e.m < 1) : loc (u,y) ∈ K e Y := by
  let r : Plane := (e.m/‖y‖) • y
  have hn := norm_pos_iff.mpr hy
  have hm : ‖r‖ = e.m := by
    dsimp [r]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos e.mpos hn),
      div_mul_cancel₀ _ hn.ne']
  have h : Empty Y {L e,H e} (loc (0,r)) (R^2) := by
    refine ⟨g.pair.data.1,by simp,le_rfl,?_,?_⟩
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl
      · rw [(radial e r).1,hm,e.radii,R_sq]
      · rw [(radial e r).2,hm,e.radii,R_sq]
    · intro p hp
      have hh := hc p hp
      rw [dist_comm,dist_eq_norm] at hh
      exact pow_le_pow_left₀ Rpos.le hh 2
  have hh : |u/e.a| < 1-‖y‖/e.m := by
    rw [abs_div,abs_of_pos (ap e)]
    linarith only [hu]
  rw [abs_lt] at hh
  have ht := div_pos hn e.mpos
  refine insert_pair (b := (1-‖y‖/e.m-u/e.a)/2) (d := (1-‖y‖/e.m+u/e.a)/2) g h
    (by linarith only [hh.2]) (by linarith only [hh.1]) (by linarith only [ht]) ?_
  rw [weights_eq]
  constructor
  · have ha := ap e
    field_simp
    ring
  · rw [show 1-((1-‖y‖/e.m-u/e.a)/2+(1-‖y‖/e.m+u/e.a)/2) = ‖y‖/e.m by ring]
    dsimp [r]
    rw [← inv_div,inv_smul_smul₀ (div_pos e.mpos hn).ne']

theorem mem_K (g : Good e Y) (hy : y ≠ 0) :
    loc (u,y) ∈ K e Y ↔ y ∈ C e Y ∧ |u|/e.a+‖y‖/e.m < 1 :=
  ⟨inward hy, fun h => outward g hy h.1 h.2⟩

end Axial

end Oler.Power
