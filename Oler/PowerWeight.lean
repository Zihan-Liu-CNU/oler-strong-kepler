module

public import Oler.PowerMin

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset

def radiusSq (Y : Finset Space) (x z : Space) : ℝ := ‖x-z‖^2 + R^2 - cost Y x z

theorem small (Y : Finset Space) (x z : Space) : radiusSq Y x z ≤ R^2 := by
  unfold radiusSq
  linarith only [lower Y x z]

variable {Y : Finset Space} {x z p : Space}

theorem empty_ball (x z : Space) (hp : p ∈ Y) : radiusSq Y x z ≤ ‖p-z‖^2 := by
  have h := test_le x z (some_mem.mpr hp)
  unfold radiusSq
  simp only [test] at h
  linarith only [h]

def ties (Y : Finset Space) (x z : Space) :=
  Y.filter fun p => ‖p-z‖^2 = radiusSq Y x z

theorem active_eq (Y : Finset Space) (x z : Space) :
    center z '' (active Y x z : Set (Option Space)) =
    if radiusSq Y x z = R^2 then insert z (ties Y x z : Set Space)
    else (ties Y x z : Set Space) := by
  have he : ∀ p, some p ∈ active Y x z ↔ p ∈ ties Y x z := by
    intro p
    rw [active,Finset.mem_filter,some_mem,test,ties,Finset.mem_filter,radiusSq]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith only [h]
  have hn : none ∈ active Y x z ↔ radiusSq Y x z = R^2 := by
    rw [active,Finset.mem_filter,and_iff_right (show none ∈ entries Y from mem_insert_self ..),
      test,radiusSq]
    constructor <;> intro h <;> linarith only [h]
  ext p
  constructor
  · rintro ⟨_|q,h,rfl⟩
    · rw [ite_eq_left (hn.mp h)]
      exact Set.mem_insert _ _
    · split
      · exact Set.mem_insert_of_mem _ (he q |>.mp h)
      · exact (he q).mp h
  · intro h
    split at h
    · rename_i hh
      rcases h with rfl|h
      · exact ⟨none,hn.mpr hh,rfl⟩
      · exact ⟨some p,(he _).mpr h,rfl⟩
    · exact ⟨some p,(he _).mpr h,rfl⟩

/-- A barycentric certificate. The residual coefficient belongs to the
auxiliary point z and may only be used at the truncation radius. -/
structure Weights (Y : Finset Space) (x z : Space) (a : Space → ℝ) : Prop where
  pos : ∀ p ∈ Y, 0 ≤ a p
  mass : (∑ p ∈ Y, a p) ≤ 1
  boundary : (∑ p ∈ Y, a p) ≠ 1 → radiusSq Y x z = R^2
  tight : ∀ p ∈ Y, a p ≠ 0 → ‖p-z‖^2 = radiusSq Y x z
  repr : ∑ p ∈ Y, a p • (p-z) = x-z

theorem extend {S : Finset Space} {b : Space → ℝ} (hs : S = ties Y x z)
    (hb : ∀ p ∈ S, 0 ≤ b p) (hm : (∑ p ∈ S, b p) ≤ 1)
    (he : (∑ p ∈ S, b p) ≠ 1 → radiusSq Y x z = R^2)
    (hr : ∑ p ∈ S, b p • (p-z) = x-z) : ∃ a, Weights Y x z a := by
  subst S
  let a : Space → ℝ := fun p => if ‖p-z‖^2 = radiusSq Y x z then b p else 0
  have ha : ∑ p ∈ Y, a p = ∑ p ∈ ties Y x z, b p := by rw [ties,sum_filter]
  refine ⟨a,?_,ha.trans_le hm,fun h => he (ha ▸ h),?_,?_⟩
  · intro p hp
    unfold a
    split
    · exact hb _ (Finset.mem_filter.mpr ⟨hp,by assumption⟩)
    · exact le_rfl
  · intro p _ hn
    exact by_contra fun h => hn (ite_eq_right h)
  · rw [← hr,ties,sum_filter]
    exact sum_congr rfl fun p _ => by simp [a,ite_smul]

theorem has_weights (hmin : ∀ w, cost Y x z ≤ cost Y x w) : ∃ a, Weights Y x z a := by
  have hx := hull_of_min hmin
  rw [active_eq] at hx
  split at hx
  · rename_i he
    rw [← Finset.coe_insert] at hx
    obtain ⟨b,hb,hs,hr⟩ := Finset.mem_convexHull'.mp hx
    have hz : z ∉ ties Y x z := by simp [ties,he,R_sq]
    refine extend rfl (fun p hp => hb p (Finset.mem_insert_of_mem hp)) ?_ (fun _ => he) ?_
    · have h := hb z (mem_insert_self ..)
      rw [sum_insert hz] at hs
      linarith
    · rw [show x - z =
        ∑ p ∈ insert z (ties Y x z), b p • (p-z) by
          simp only [smul_sub,sum_sub_distrib,← sum_smul,hs,one_smul,hr]]
      simp [sum_insert hz]
  · obtain ⟨b,hb,hs,hr⟩ := Finset.mem_convexHull'.mp hx
    refine extend rfl hb hs.le (fun h => (h hs).elim) ?_
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hs,hr,one_smul]

end Oler.Power
