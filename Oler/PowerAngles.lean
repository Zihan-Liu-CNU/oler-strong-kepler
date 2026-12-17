module

public import Oler.PowerStar

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Finset
variable {Y s : Finset Space} {p q z : Space} {d : ℝ}

def avg (s : Finset Space) := (s.card:ℝ)⁻¹ • ∑ p ∈ s, p

theorem avg_pair (hn : p ≠ q) : avg {p,q} = (1/2:ℝ) • (p+q) := by
  simp [avg,card_pair hn,sum_pair hn,one_div]

theorem Empty.base (he : Empty Y s z d) (hy : UnitSet Y) (hd : d < R^2)
    (hz : avg s = z) : Base Y s z := by
  have hpos : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr he.nonempty
  let b := fun p : Space => if p ∈ s then (s.card:ℝ)⁻¹ else 0
  have hm : ∑ p ∈ Y, b p = 1 := by
    rw [← sum_subset he.sub (f := b) (fun p _ hn => by simp [b,hn]),
      sum_congr rfl (show ∀ p ∈ s, b p = (s.card:ℝ)⁻¹ from fun _ hp => ite_eq_left hp),
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ hpos.ne']
  have hr : ∑ p ∈ Y,b p • p = z := by
    rw [← sum_subset he.sub (f := fun p => b p • p) (fun p _ hn => by simp [b,hn]),
      sum_congr rfl (show ∀ p ∈ s, b p • p = (s.card:ℝ)⁻¹ • p from
        fun p hp => by simp [b,hp]),← smul_sum]
    exact hz
  have hb : Weights Y z z b := by
    refine ⟨fun p _ => ?_,hm.le,fun hn => (hn hm).elim,?_,?_⟩
    · unfold b; split <;> positivity
    · intro p _ hn
      exact (he.on p (by_contra fun h => hn (ite_eq_right h))).trans (he.radius _).symm
    · simp only [smul_sub,sum_sub_distrib,← sum_smul,hm,one_smul,hr]
  have hb' : Least Y z z b := ⟨hb,fun _ hc => sum_le_sum fun _ hp =>
    interior_le hy hb hc ((he.radius _).trans_lt hd).ne hp⟩
  have hs' : supp Y b = s := by
    ext p
    by_cases hp : p ∈ s
    · simp [supp,b,hp,he.sub hp,hpos]
    simp [supp,b,hp]
  refine ⟨?_,hs' ▸ hb.convex hm,⟨z,b,hb',hs'⟩⟩
  obtain ⟨p,hp⟩ := he.nonempty
  refine interior_maximal (show ball p R ⊆ covered Y from fun _ hx =>
    Set.mem_iUnion₂.mpr ⟨p,he.sub hp,ball_subset_closedBall hx⟩) isOpen_ball ?_
  rw [mem_ball,dist_comm,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) Rpos.le]
  exact (he.on _ hp).trans_lt hd

theorem vertex_base (hy : UnitSet Y) (hp : p ∈ Y) : Base Y {p} p := by
  have he : Empty Y {p} p 0 :=
    ⟨singleton_subset_iff.mpr hp,singleton_nonempty _,sq_nonneg _,by simp,fun _ _ => sq_nonneg _⟩
  exact he.base hy (sq_pos_of_pos Rpos) (by simp [avg])

theorem pair_base (hy : UnitSet Y) (hp : p ∈ Y) (hq : q ∈ Y)
    (hn : p ≠ q) (hd : ‖p-q‖ < 2*R) : Base Y {p,q} (avg {p,q}) := by
  let m := avg {p,q}
  have he : p-m = (1/2:ℝ) • (p-q) := by
    unfold m
    rw [avg_pair hn]
    module
  have hf : q-m = -(p-m) := by
    unfold m
    rw [avg_pair hn]
    module
  have hr : ‖p-m‖^2 < R^2 := by
    rw [sq_lt_sq₀ (norm_nonneg _) Rpos.le,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith only [hd]
  have hs : Empty Y {p,q} m (‖p-m‖^2) := by
    refine ⟨Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq),by simp,hr.le,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · rfl
      rw [Finset.mem_singleton.mp hu,hf,norm_neg]
    intro u hu
    by_cases hp' : u = p
    · rw [hp']
    by_cases hq' : u = q
    · rw [hq',hf,norm_neg]
    have h₁ : 1 ≤ ‖u-p‖^2 := hy hu hp hp'
    have h₂ : 1 ≤ ‖u-q‖^2 := hy hu hq hq'
    rw [squared u m p] at h₁
    rw [squared u m q,hf,norm_neg,inner_neg_right] at h₂
    linarith only [h₁,h₂,hr,R_sq]
  exact hs.base hy hr rfl

def omega (Y : Finset Space) (k : Key) (p : Space) :=
  3 * volume.real (fan Y {p} p k)

def theta (Y : Finset Space) (k : Key) (p q : Space) :=
  3/2 * volume.real (fan Y {p,q} (avg {p,q}) k)

theorem sum_idx (Y : Finset Space) (f : Key → ℝ) :
    (∑ i, f (idx Y i)) = ∑ k ∈ keys Y, f k := by
  conv_rhs => rw [← Finset.sum_coe_sort]
  exact Fintype.sum_equiv (keys Y).equivFin.symm (fun i => f (idx Y i))
    (fun k => f k.val) (fun _ => rfl)

theorem sum_solid (hy : UnitSet Y) (hp : p ∈ Y) :
    (∑ i, omega Y (idx Y i) p) = 4*π := by
  rw [sum_idx Y (fun k => omega Y k p)]
  unfold omega
  rw [← mul_sum,(vertex_base hy hp).sum hy]
  linarith only [Edge.full_ball]

theorem sum_around (hy : UnitSet Y) (hp : p ∈ Y) (hq : q ∈ Y.erase p)
    (hd : ‖p-q‖ < 2*R) : (∑ i, theta Y (idx Y i) p q) = 2*π := by
  obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq
  rw [sum_idx Y (fun k => theta Y k p q)]
  unfold theta
  rw [← mul_sum,(pair_base hy hp hq hn.symm hd).sum hy]
  exact Edge.full_ball

theorem theta_symm (Y : Finset Space) (k : Key) (p q : Space) :
    theta Y k p q = theta Y k q p := by rw [theta,theta,Finset.pair_comm p q]

theorem omega_zero {k : Key} (Y : Finset Space) (hp : p ∉ k.1) : omega Y k p = 0 := by
  simp [omega,fan,hp]

theorem theta_zero {k : Key} (Y : Finset Space) (hp : p ∉ k.1) (q : Space) :
    theta Y k p q = 0 := by
  have hn : ¬ ({p,q} : Finset Space) ⊆ k.1 := fun h => hp (h (mem_insert_self ..))
  simp [theta,fan,hn]

end Oler.Power
