module

public import Oler.PowerOne

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset
variable {Y s : Finset Space} {x z : Space} {a v : Space → ℝ}

theorem Least.no_shift (h : Least Y x z a) (hy : UnitSet Y)
    (hv : ∀ p ∈ Y, a p = 0 → v p = 0)
    (hs : 0 ≤ ∑ p ∈ Y, v p)
    (hb : radiusSq Y x z ≠ R^2 → (∑ p ∈ Y, v p) = 0)
    (he : ∑ p ∈ Y, v p • (p-z) = 0) : ∀ p ∈ Y, v p = 0 := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p ∈ Y, 0 ≤ a p - t*v p := by
    apply (eventually_all_finset Y).mpr
    intro p hp
    rcases (h.1.pos p hp).eq_or_lt with hn|hn
    · exact Eventually.of_forall fun t => by simp [hv p hp hn.symm,← hn]
    have hc : Continuous fun t : ℝ => a p - t*v p := by fun_prop
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hn))).mono fun _ ht =>
      le_of_lt ht
  obtain ⟨t,hp,ht⟩ := (hh.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  let b := fun p => a p - t*v p
  have hm : ∑ p ∈ Y, b p = ∑ p ∈ Y, a p - t*∑ p ∈ Y, v p := by
    simp only [b,sum_sub_distrib,← mul_sum]
  have hw : Weights Y x z b := by
    refine ⟨hp,hm.trans_le ((sub_le_self _ (mul_nonneg ht.le hs)).trans h.1.mass),?_,?_,?_⟩
    · intro hn
      by_contra hr
      rw [hm,hb hr,mul_zero,sub_zero] at hn
      exact hr (h.1.boundary hn)
    · intro p h' hn
      exact h.1.tight p h' (fun hz => hn (by simp [b,hv p h' hz,hz]))
    · simp only [b,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,he,smul_zero,
        sub_zero,h.1.repr]
  have hv' : ∀ p ∈ Y, v p ≤ 0 := by
    intro p h'
    have hl : a p ≤ a p - t*v p := h.le hy hw h'
    exact nonpos_of_mul_nonpos_right (by linarith only [hl] : t*v p ≤ 0) ht
  exact (sum_eq_zero_iff_of_nonpos hv').mp ((sum_nonpos hv').antisymm hs)

theorem Least.independent (h : Least Y x z a) (hy : UnitSet Y)
    (hv : ∀ p ∈ Y, a p = 0 → v p = 0)
    (hb : radiusSq Y x z ≠ R^2 → (∑ p ∈ Y, v p) = 0)
    (he : ∑ p ∈ Y, v p • (p-z) = 0) : ∀ p ∈ Y, v p = 0 := by
  rcases le_total 0 (∑ p ∈ Y, v p) with hh|hh
  · exact h.no_shift hy hv hh hb he
  have h' := h.no_shift hy (v := fun p => -v p)
    (fun p hp hz => by simp [hv p hp hz]) (by simpa [sum_neg_distrib] using hh)
    (fun hr => by rw [sum_neg_distrib,hb hr,neg_zero])
    (by simp only [neg_smul,sum_neg_distrib,he,neg_zero])
  exact fun p hp => neg_eq_zero.mp (h' p hp)

def lift (s : Finset Space) (g : ↥s → ℝ) (p : Space) := if hp : p ∈ s then g ⟨p,hp⟩ else 0

theorem lift_sum {M : Type} [AddCommMonoid M] [Module ℝ M] (hs : s ⊆ Y)
    (g : ↥s → ℝ) (f : Space → M) :
    ∑ p ∈ Y, lift s g p • f p = ∑ p : ↥s, g p • f p := by
  rw [← sum_subset hs (f := fun p => lift s g p • f p) (fun p _ hn => by simp [lift,hn]),
    ← sum_attach]
  exact sum_congr rfl fun p _ => by simp [lift,p.property]

theorem Least.free (h : Least Y x z a) (hy : UnitSet Y)
    (g : ↥(supp Y a) → ℝ) (hb : radiusSq Y x z ≠ R^2 → (∑ p, g p) = 0)
    (he : ∑ p : ↥(supp Y a), g p • ((p:Space)-z) = 0) : ∀ p, g p = 0 := by
  have hi := h.independent hy (v := lift (supp Y a) g)
    (fun p _ hp => by simp [lift,supp,hp]) (fun hr => by
      have hh := lift_sum (supp_sub Y a) g (fun _ => (1:ℝ))
      simpa using hh.trans (by simpa using hb hr))
    ((lift_sum (supp_sub Y a) g (fun p => p-z)).trans he)
  intro p
  simpa [lift,p.property] using hi p (supp_sub _ _ p.property)

theorem Least.radius_independent (h : Least Y x z a) (hy : UnitSet Y)
    (hr : radiusSq Y x z = R^2) :
    LinearIndependent ℝ (fun p : ↥(supp Y a) => (p:Space)-z) :=
  Fintype.linearIndependent_iff.mpr fun g => h.free hy g (fun hn => (hn hr).elim)

theorem Least.limit_three (h : Least Y x z a) (hy : UnitSet Y)
    (hr : radiusSq Y x z = R^2) : (supp Y a).card ≤ 3 := by
  simpa [Space] using (h.radius_independent hy hr).fintype_card_le_finrank

theorem Least.affine (h : Least Y x z a) (hy : UnitSet Y) :
    LinearIndependent ℝ (fun p : ↥(supp Y a) => ((p:Space)-z,(1:ℝ))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply h.free hy g
  · intro _
    simpa [Prod.snd_sum] using congrArg Prod.snd hg
  · simpa [Prod.fst_sum] using congrArg Prod.fst hg

theorem Least.limit_four (h : Least Y x z a) (hy : UnitSet Y) :
    (supp Y a).card ≤ 4 := by
  simpa [Space,Module.finrank_prod] using (h.affine hy).fintype_card_le_finrank

end Oler.Power
