module

public import Oler.PowerTypical

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s t : Finset Space} {x z p : Space} {a : Space → ℝ} {d : ℝ}

structure Empty (Y s : Finset Space) (z : Space) (d : ℝ) : Prop where
  sub : s ⊆ Y
  nonempty : s.Nonempty
  bound : d ≤ R^2
  on : ∀ p ∈ s, ‖p-z‖^2 = d
  far : ∀ p ∈ Y, d ≤ ‖p-z‖^2

theorem Empty.radius (h : Empty Y s z d) (x : Space) : radiusSq Y x z = d := by
  obtain ⟨p,hp⟩ := h.nonempty
  refine ((empty_ball x z (h.sub hp)).trans_eq (h.on p hp)).antisymm ?_
  have hh : cost Y x z ≤ ‖x-z‖^2 + R^2 - d := by
    refine (Finset.sup'_le_iff (entries_ne Y) (test x z)).mpr ?_
    rintro (_|q) hq
    · simp only [test]
      linarith only [h.bound]
    · simp only [test]
      linarith only [h.far q (some_mem.mp hq)]
  unfold radiusSq
  linarith only [hh]

theorem Weights.empty (h : Weights Y x z a) (hn : (supp Y a).Nonempty) :
    Empty Y (supp Y a) z (radiusSq Y x z) :=
  ⟨supp_sub ..,hn,small ..,fun _ hp => (Finset.mem_filter.mp (h.supp_ties hp)).2,
    fun _ hp => empty_ball _ _ hp⟩

theorem Empty.make (h : Empty Y s z d) (a : Space → ℝ)
    (hp : ∀ p ∈ s, 0 ≤ a p) (hm : ∑ p ∈ s, a p ≤ 1)
    (hb : (∑ p ∈ s, a p) ≠ 1 → d = R^2)
    (he : ∑ p ∈ s, a p • (p-z) = x-z) :
    ∃ b, Weights Y x z b ∧ supp Y b ⊆ s := by
  let b : Space → ℝ := fun p => if p ∈ s then a p else 0
  have hs : ∀ p ∈ s, b p = a p := fun p h => ite_eq_left h
  have hu : ∀ p ∉ s, b p = 0 := fun p h => ite_eq_right h
  have hsum : ∑ p ∈ s, a p = ∑ p ∈ Y, b p :=
    (sum_congr rfl hs).symm.trans (sum_subset h.sub (fun p _ hn => hu p hn))
  refine ⟨b,⟨?_,hsum.symm.trans_le hm,fun hn => (h.radius _).trans
    (hb (fun hm => hn (hsum.symm.trans hm))),?_,?_⟩,?_⟩
  · intro p _
    by_cases hh : p ∈ s
    · exact (hp _ hh).trans_eq (hs _ hh).symm
    · exact (hu p hh).ge
  · intro p _ hn
    exact (h.on p (by_contra fun hh => hn (hu p hh))).trans (h.radius _).symm
  · rw [← sum_subset h.sub (f := fun p => b p • (p-z)) (fun p _ hn => by simp [hu p hn])]
    exact (sum_congr rfl (fun p hs' => congrArg (· • (p-z)) (hs p hs'))).trans he
  · intro p hh
    exact by_contra fun hn => (Finset.mem_filter.mp hh).2.ne' (hu p hn)

theorem Empty.hull (h : Empty Y s z d) (hx : x ∈ convexHull ℝ (s : Set Space)) :
    ∃ b, Weights Y x z b ∧ supp Y b ⊆ s := by
  obtain ⟨a,hp,hm,he⟩ := Finset.mem_convexHull'.mp hx
  refine h.make a hp hm.le (fun hn => (hn hm).elim) ?_
  simp only [smul_sub,sum_sub_distrib,← sum_smul,hm,he,one_smul]

theorem Empty.cone (h : Empty Y s z (R^2))
    (hx : x ∈ convexHull ℝ (insert z (s : Set Space))) :
    ∃ b, Weights Y x z b ∧ supp Y b ⊆ s := by
  have hz : z ∉ s := by
    intro hz
    have hh := h.on z hz
    simp [R_sq] at hh
  rw [← Finset.coe_insert] at hx
  obtain ⟨a,hp,hm,he⟩ := Finset.mem_convexHull'.mp hx
  refine h.make a (fun p h' => hp p (Finset.mem_insert_of_mem h')) ?_ (fun _ => rfl) ?_
  · rw [sum_insert hz] at hm
    linarith only [hp z (mem_insert_self ..),hm]
  · have ht : ∑ p ∈ insert z s, a p • (p-z) = x-z := by
      simp only [smul_sub,sum_sub_distrib,← sum_smul,hm,he,one_smul]
    simpa [sum_insert hz] using ht

def Free (s : Finset Space) (z : Space) :=
  LinearIndependent ℝ (fun p : ↥s => (p:Space)-z)

def Cell (Y s : Finset Space) (z : Space) :=
  (s.card = 3 ∧ Empty Y s z (R^2) ∧ Free s z) ∨
  (s.card = 4 ∧ ∃ d < R^2, Empty Y s z d)

def shape (s : Finset Space) (z : Space) : Set Space :=
  convexHull ℝ (if s.card = 3 then insert z (s : Set Space) else (s : Set Space))

theorem Least.cell (h : Least Y x z a) (hy : UnitSet Y) (hx : Typical Y x)
    (hs : 3 ≤ (supp Y a).card) :
    Cell Y (supp Y a) z ∧ x ∈ shape (supp Y a) z := by
  have he := h.1.empty (card_pos.mp (by omega))
  unfold shape
  split
  · rename_i h₃
    have hr := (hx.truncated h.1 h₃.le).2
    exact ⟨Or.inl ⟨h₃,hr ▸ he,h.radius_independent hy hr⟩,h.1.with_center hr⟩
  · rename_i hn
    have hf := h.limit_four hy
    have hc : (supp Y a).card = 4 := by omega
    exact ⟨Or.inr ⟨hc,_,(h.four hy hc).1,he⟩,(h.four hy hc).2⟩

end Oler.Power
