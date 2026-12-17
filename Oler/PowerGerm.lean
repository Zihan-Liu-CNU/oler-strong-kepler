module

public import Oler.PowerPartition

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

variable {A B : Set Space} {o x : Space}

/-- An incident cell may omit its boundary. Contractions towards the
base point by positive factors preserve membership. -/
def Stable (o : Space) (A : Set Space) :=
  ∀ y ∈ A, ∀ t : ℝ, 0 < t → t < 1 → t • (y-o) + o ∈ A

theorem stable_convex (ho : o ∈ A) (hc : Convex ℝ A) : Stable o A := by
  intro y hy t ht hu
  have h := hc hy ho ht.le (sub_nonneg.mpr hu.le) (show t+(1-t) = 1 by ring)
  rwa [show t • (y-o) + o = t • y + (1-t) • o by
    rw [smul_sub,sub_smul,one_smul]; abel]

def germ (o : Space) (A : Set Space) : Set Space :=
  {x | ‖x‖ ≤ 1 ∧ ∃ t : ℝ, 0 < t ∧ t • x + o ∈ A}

theorem germ_finite (o : Space) (A : Set Space) : volume (germ o A) ≠ ⊤ :=
  ne_top_of_le_ne_top (show volume (closedBall (0:Space) 1) ≠ ⊤ from measure_closedBall_lt_top.ne)
    (measure_mono (fun _ h => mem_closedBall.mpr (by rw [dist_zero_right]; exact h.1)))

def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity
theorem step_tends : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem Stable.inward (h : Stable o A) {u v : ℝ} (hu : 0 < u) (hv : u < v)
    (hx : v • x + o ∈ A) : u • x + o ∈ A := by
  have hp := hu.trans hv
  have ht := h _ hx (u/v) (div_pos hu hp) ((div_lt_one hp).mpr hv)
  rwa [add_sub_cancel_right,smul_smul,div_mul_cancel₀ _ hp.ne'] at ht

theorem Stable.eventually (h : Stable o A) (hx : x ∈ germ o A) :
    ∀ᶠ n in atTop, step n • x + o ∈ A := by
  obtain ⟨t,ht,he⟩ := hx.2
  filter_upwards [step_tends.eventually (gt_mem_nhds ht)] with n hn
  exact h.inward (step_pos n) hn he

theorem Stable.measurable (h : Stable o A) (ha : MeasurableSet A) :
    MeasurableSet (germ o A) := by
  have he : germ o A = closedBall 0 1 ∩ ⋃ n, (fun x => step n • x + o) ⁻¹' A := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_iUnion,Set.mem_preimage,mem_closedBall,dist_zero_right]
    exact ⟨fun hx => ⟨hx.1,(h.eventually hx).exists⟩,
      fun ⟨hh,n,hn⟩ => ⟨hh,step n,step_pos n,hn⟩⟩
  rw [he]
  exact measurableSet_closedBall.inter (MeasurableSet.iUnion fun _ => ha.preimage (by fun_prop))

theorem step_null (o : Space) (n : ℕ) (h : volume A = 0) :
    volume ((fun x => step n • x + o) ⁻¹' A) = 0 := by
  change volume ((fun x : Space => step n • x) ⁻¹' ((fun y => y+o) ⁻¹' A)) = 0
  rw [Measure.addHaar_preimage_smul _ (step_pos n).ne',measure_preimage_add_right,h,mul_zero]

theorem step_ae (o : Space) {P : Space → Prop} (h : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ x ∂volume, ∀ n, P (step n • x + o) :=
  ae_all_iff.mpr (fun n => ae_iff.mpr (step_null o n (ae_iff.mp h)))

theorem Stable.disjoint (ha : Stable o A) (hb : Stable o B) (hn : AEDisjoint volume A B) :
    AEDisjoint volume (germ o A) (germ o B) := by
  have hu : ∀ᵐ y ∂volume, y ∉ A ∩ B := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using (show volume (A ∩ B) = 0 from hn)
  have hh : ∀ᵐ x ∂volume, x ∉ germ o A ∩ germ o B := by
    filter_upwards [step_ae o hu] with x hx hm
    obtain ⟨n,h⟩ := ((ha.eventually hm.1).and (hb.eventually hm.2)).exists
    exact hx n h
  change volume (germ o A ∩ germ o B) = 0
  simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hh

theorem germ_part (o : Space) (A : Set Space) :
    germ o A =ᵐ[volume] Edge.conePart A o := by
  have hn : ∀ᵐ x : Space ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with x hx
  constructor
  · rintro ⟨hb,t,ht,he⟩
    exact ⟨hb,_,he,t⁻¹,(inv_pos.mpr ht).le,by rw [add_sub_cancel_right,inv_smul_smul₀ ht.ne']⟩
  · rintro ⟨hb,y,hy,t,ht,he⟩
    have hp : 0 < t := ht.lt_of_ne fun hn => hx (by rw [he,← hn,zero_smul])
    exact ⟨hb,t⁻¹,inv_pos.mpr hp,by rwa [he,inv_smul_smul₀ hp.ne',sub_add_cancel]⟩

end Oler.Power
