module

public import Oler.PowerCover

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s : Finset Space} {x z : Space} {a : Space → ℝ}

theorem Weights.center_mem (h : Weights Y x z a) (hx : x ∈ Local.covered Y) :
    z ∈ Local.covered Y := by
  obtain ⟨p,hp⟩ := h.covered_iff.mp hx
  obtain ⟨hp,ht⟩ := Finset.mem_filter.mp hp
  exact Set.mem_iUnion₂.mpr ⟨p,hp,closed_iff.mpr (ht.trans_le (small ..))⟩

theorem Weights.rebase (h : Weights Y x z a) {b} (hb : ∀ p ∈ Y, b p = a p) :
    Weights Y x z b := by
  have he := sum_congr rfl hb
  exact ⟨fun p hp => (h.pos _ hp).trans_eq (hb _ hp).symm,he.trans_le h.mass,
    fun hn => h.boundary (fun hm => hn (he.trans hm)),
    fun p hp hn => h.tight _ hp (fun hz => hn ((hb p hp).trans hz)),
    (sum_congr rfl (fun p hp => congrArg (· • (p-z)) (hb p hp))).trans h.repr⟩

abbrev Data := Space × Space × (Space → ℝ)

def constraints (Y s : Finset Space) (v : Data) : Prop :=
  (∑ p ∈ Y, v.2.2 p) ≤ 1 ∧
  (1-∑ p ∈ Y, v.2.2 p) * (R^2 - radiusSq Y v.1 v.2.1) = 0 ∧
  (∑ p ∈ Y, v.2.2 p • (p-v.2.1)) = v.1-v.2.1 ∧
  ∀ p ∈ Y, v.2.2 p * (‖p-v.2.1‖^2 - radiusSq Y v.1 v.2.1) = 0 ∧
    ∀ _ : p ∉ s, v.2.2 p = 0

theorem cost_joint (Y : Finset Space) : Continuous fun v : Data => cost Y v.1 v.2.1 := by
  let f := fun i (v : Data) => test v.1 v.2.1 i
  have h := Continuous.finset_sup' (f := f) (entries_ne Y) (fun i _ => by
    cases i <;> simp only [f,test] <;> fun_prop)
  convert h using 1
  ext v
  exact (Finset.sup'_apply (entries_ne Y) f v).symm

theorem constraints_closed (Y s : Finset Space) : IsClosed {v | constraints Y s v} := by
  have hr : Continuous fun v : Data => radiusSq Y v.1 v.2.1 :=
    Continuous.sub (by fun_prop) (cost_joint Y)
  unfold constraints
  refine IsClosed.and (isClosed_le (by fun_prop) continuous_const) ?_
  refine IsClosed.and (isClosed_eq (Continuous.mul (by fun_prop) (continuous_const.sub hr))
    continuous_const) ?_
  refine IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro p
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro _
  refine IsClosed.and (isClosed_eq (Continuous.mul (by fun_prop) (Continuous.sub
    (by fun_prop) hr)) continuous_const) ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

def carrier (Y s : Finset Space) : Set Space :=
  {x | x ∈ Local.covered Y ∧ ∃ z a, Weights Y x z a ∧ supp Y a ⊆ s}

theorem constraints_iff (hp : ∀ p ∈ Y, 0 ≤ a p) :
    constraints Y s (x,z,a) ↔ Weights Y x z a ∧ supp Y a ⊆ s := by
  constructor
  · rintro ⟨hm,hb,he,ht⟩
    refine ⟨⟨hp,hm,?_,?_,he⟩,?_⟩
    · intro hn
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left
        (sub_ne_zero.mpr (Ne.symm hn)))).symm
    · intro p h hn
      exact sub_eq_zero.mp ((mul_eq_zero.mp (ht p h).1).resolve_left hn)
    · intro p h
      obtain ⟨h,hh⟩ := Finset.mem_filter.mp h
      exact by_contra fun hn => hh.ne' ((ht p h).2 hn)
  · rintro ⟨h,hs⟩
    refine ⟨h.mass,?_,h.repr,fun p h' => ⟨?_,?_⟩⟩
    · by_cases hm : (∑ p ∈ Y, a p) = 1
      · simp [hm]
      simp [h.boundary hm]
    · by_cases hn : a p = 0
      · simp [hn]
      simp [h.tight p h' hn]
    · intro hn
      exact by_contra fun hne =>
        hn (hs (Finset.mem_filter.mpr ⟨h',(hp _ h').lt_of_ne (Ne.symm hne)⟩))

theorem carrier_compact (Y s : Finset Space) : IsCompact (carrier Y s) := by
  let K := Local.covered Y ×ˢ Local.covered Y ×ˢ Set.Icc (0 : Space → ℝ) 1
  have hk : IsCompact K := (Local.covered_compact Y).prod
    ((Local.covered_compact Y).prod isCompact_Icc)
  have heq : carrier Y s = Prod.fst '' (K ∩ {v | constraints Y s v}) := by
    ext x
    constructor
    · rintro ⟨hx,z,a,h,hs⟩
      let b : Space → ℝ := fun p => if p ∈ Y then a p else 0
      have he : ∀ p ∈ Y, b p = a p := fun p hp => ite_eq_left hp
      have hb := h.rebase he
      refine ⟨(x,z,b),⟨⟨hx,h.center_mem hx,?_,?_⟩,
        (constraints_iff hb.pos).mpr ⟨hb,?_⟩⟩,rfl⟩
      · intro p
        change 0 ≤ b p
        unfold b
        split_ifs <;> first | exact h.pos _ (by assumption) | exact le_rfl
      · intro p
        change b p ≤ 1
        by_cases hp : p ∈ Y
        · exact (he p hp).trans_le ((single_le_sum h.pos hp).trans h.mass)
        · simp [b,hp]
      · rw [show supp Y b = supp Y a from filter_congr fun p hp => by rw [he p hp]]
        exact hs
    · rintro ⟨⟨x,z,a⟩,⟨⟨hx,_,ha,_⟩,h⟩,rfl⟩
      exact ⟨hx,z,a,(constraints_iff (fun p _ => ha p)).mp h⟩
  rw [heq]
  exact (hk.inter_right (constraints_closed ..)).image continuous_fst

end Oler.Power
