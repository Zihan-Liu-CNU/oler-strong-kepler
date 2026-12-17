module

public import Oler.PositiveShape
public import Oler.Partition

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

/-- The dummy entry enforces the radius constraint in the dual problem. -/
def entries (Y : Finset Space) : Finset (Option Space) := insert none (Y.image some)

theorem entries_ne (Y : Finset Space) : (entries Y).Nonempty :=
  ⟨none, Finset.mem_insert_self ..⟩

@[simp] theorem some_mem {Y : Finset Space} {p : Space} : some p ∈ entries Y ↔ p ∈ Y := by
  simp [entries]

def test (x z : Space) : Option Space → ℝ
  | none => ‖x-z‖^2
  | some p => ‖x-z‖^2 + R^2 - ‖p-z‖^2

def center (z : Space) : Option Space → Space
  | none => z
  | some p => p

def cost (Y : Finset Space) (x z : Space) : ℝ :=
  (entries Y).sup' (entries_ne Y) (test x z)

variable {Y : Finset Space} {x z : Space}

theorem test_le (x z : Space) {i} (hi : i ∈ entries Y) : test x z i ≤ cost Y x z :=
  Finset.le_sup' (test x z) hi

theorem lower (Y : Finset Space) (x z : Space) : ‖x-z‖^2 ≤ cost Y x z :=
  test_le x z (show none ∈ entries Y from Finset.mem_insert_self ..)

theorem test_cont (x : Space) (i : Option Space) : Continuous fun z => test x z i := by
  cases i <;> simp only [test] <;> fun_prop

theorem cost_cont (Y : Finset Space) (x : Space) : Continuous (cost Y x) := by
  have h := Continuous.finset_sup' (f := fun i z => test x z i) (entries_ne Y)
    (fun i _ => test_cont x i)
  convert h using 1
  ext z
  exact (Finset.sup'_apply (entries_ne Y) (fun i z => test x z i) z).symm

/-- The maximum of these finitely many quadratics attains its minimum. -/
theorem minimize (Y : Finset Space) (x : Space) : ∃ z, ∀ w, cost Y x z ≤ cost Y x w := by
  have h0 : 0 ≤ cost Y x x := (sq_nonneg _).trans (lower Y x x)
  have hx : x ∈ closedBall x (cost Y x x + 1) := mem_closedBall_self (by linarith)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall x _).exists_isMinOn ⟨x,hx⟩
    (cost_cont Y x).continuousOn
  refine ⟨z,fun w => ?_⟩
  by_cases hw : w ∈ closedBall x (cost Y x x + 1)
  · exact hz hw
  refine (hz hx).trans ((show cost Y x x ≤ ‖x-w‖^2 from ?_).trans (lower Y x w))
  rw [mem_closedBall,dist_comm,dist_eq_norm] at hw
  nlinarith

theorem shift (x z d : Space) (t : ℝ) (ht : 0 < t) :
    ‖x-(z+t • d)‖^2 = ‖x-z‖^2 - 2*t*⟪d,x-z⟫ + t^2*‖d‖^2 := by
  rw [← sub_sub,norm_sub_sq_real,real_inner_smul_right,real_inner_comm,
    norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  ring

theorem estimate (x z d : Space) (i : Option Space) {t : ℝ} (ht : 0 < t) :
    test x (z+t • d) i ≤ test x z i + 2*t*⟪d,center z i-x⟫ + t^2*‖d‖^2 := by
  cases i with
  | none =>
    simp only [test,center,shift _ _ _ _ ht]
    rw [← neg_sub x z,inner_neg_right]
    linarith
  | some p =>
    simp only [test,center,shift _ _ _ _ ht,inner_sub_right]
    nlinarith only [mul_nonneg (sq_nonneg t) (sq_nonneg ‖d‖)]

def active (Y : Finset Space) (x z : Space) :=
  (entries Y).filter fun i => test x z i = cost Y x z

theorem active_ne (Y : Finset Space) (x z : Space) : (active Y x z).Nonempty := by
  obtain ⟨i,h,e⟩ := Finset.exists_mem_eq_sup' (entries_ne Y) (test x z)
  exact ⟨i,Finset.mem_filter.mpr ⟨h,e.symm⟩⟩

theorem no_descent (hmin : ∀ w, cost Y x z ≤ cost Y x w)
    {d : Space} (hd : d ≠ 0)
    (h : ∀ i ∈ active Y x z, ⟪d,center z i-x⟫ ≤ -‖d‖^2) : False := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ entries Y, test x (z+t • d) i < cost Y x z := by
    apply (eventually_all_finset _).mpr
    intro i hi
    rcases (test_le x z hi).eq_or_lt with he|he
    · have hn := h i (Finset.mem_filter.mpr ⟨hi,he⟩)
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
      change 0 < t at ht
      change t < 1 at ht'
      refine (estimate x z d i ht).trans_lt ?_
      rw [he]
      have hv := mul_pos (mul_pos ht (show 0 < 2 - t by linarith)) (sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr hd))
      linarith [mul_le_mul_of_nonneg_left hn ht.le]
    · have hc : Continuous (fun t : ℝ => test x (z+t • d) i) :=
        (test_cont x i).comp (by fun_prop : Continuous fun t : ℝ => z+t • d)
      apply eventually_nhdsWithin_of_eventually_nhds
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨t,ht⟩ := hev.exists
  exact (hmin _).not_gt ((Finset.sup'_lt_iff (entries_ne Y)).mpr ht)

/-- The nearest-point projection separates a point from a finite hull.
This supplies a common descent direction for all active tests. -/
theorem hull_of_min (hmin : ∀ w, cost Y x z ≤ cost Y x w) :
    x ∈ convexHull ℝ (center z '' ↑(active Y x z)) := by
  let S := center z '' (↑(active Y x z) : Set (Option Space))
  have hc := convex_convexHull ℝ S
  have hk := ((active Y x z).finite_toSet.image (center z)).isCompact_convexHull ℝ
  have hn : (convexHull ℝ S).Nonempty :=
    ((Finset.coe_nonempty.mpr (active_ne Y x z)).image (center z)).mono (subset_convexHull ..)
  obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex hn hk.isComplete hc x
  by_contra hx
  change x ∉ convexHull ℝ S at hx
  have hd : x-y ≠ 0 := sub_ne_zero.mpr fun e => hx (e.symm ▸ hy)
  apply no_descent hmin hd
  intro i hi
  have h := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp he (center z i)
    (subset_convexHull ℝ S (mem_image_of_mem _ hi))
  rw [show center z i - x = (center z i - y) - (x-y) by abel,
    inner_sub_right,real_inner_self_eq_norm_sq]
  linarith

end Oler.Power
