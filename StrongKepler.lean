module

public import Full
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Oler.Fifteen
public import Oler.Bridge
public import Oler.PowerIso
public import Oler.PowerSkin
public import Oler.SphereArea
public import Oler.RadialMass
public import Oler.Cut

/-!
# Euclidean strong Kepler bound (Theorem 1.2, 17 December 2026)

The main statement and proof are at the end of this file, in namespace Oler.
See Strong.eq11_1, Strong.eq11_2, Strong.eq11_3 for the paper's coefficients.
The main proof uses a sharper cap estimate with coefficient 0.103.
It finishes by a radial projection argument at radius 3T/4.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical RealInnerProductSpace
namespace Oler.Strong
open MeasureTheory Real Metric Set Local Rays
local instance : IsProbabilityMeasure angular := angular_prob

/-! ## Contact deficit near the container boundary -/
section

private theorem tilt {v w : Space} (hv : 1 ≤ ‖v‖) (hw : w ∈ assigned v) :
    ‖‖v‖ • w - (433/500:ℝ) • v‖ ≤ ‖v‖/2 := by
  unfold assigned at hw
  split at hw
  · obtain ⟨h,hh⟩ := hw
    have hi : (13/15:ℝ) * ‖v‖ ≤ ⟪w,v⟫ :=
      (mul_le_mul_of_nonneg_right (by linarith [kiss_le_one hv]) (norm_nonneg _)).trans hh
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),norm_sub_sq_real,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      abs_of_pos (by norm_num : (0:ℝ) < 433/500),h,real_inner_smul_left,real_inner_smul_right]
    nlinarith only [mul_le_mul_of_nonneg_left hi (norm_nonneg v),sq_nonneg ‖v‖]
  · contradiction

def cutoff (r d : ℝ) := 1/2 + 9/10*d - 1/(5*r)

private theorem missed {p v w : Space} {d : ℝ} (hr : 11/25 ≤ ‖p‖)
    (hd : 0 ≤ d) (hu : d ≤ 1/18) (hv : 1 ≤ ‖v‖) (hq : ‖v+p‖ ≤ ‖p‖+d)
    (hw : w ∈ assigned v) : ⟪w,p⟫ < cutoff ‖p‖ d * ‖p‖ := by
  have hi := (real_inner_le_norm _ p).trans (mul_le_mul_of_nonneg_right (tilt hv hw) (norm_nonneg p))
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left] at hi
  have he := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rw [norm_add_sq_real] at he
  have hn : ⟪v,p⟫ ≤ (‖p‖*d - 2/5)*‖v‖ := by
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr hv) (mul_nonneg (norm_nonneg p) hd),
      mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ ‖v‖ from norm_nonneg v),
      pow_le_pow_left₀ hd hu 2,hv]
  have hpos : 0 < ‖p‖ := by linarith
  have heq : cutoff ‖p‖ d * ‖p‖ = ‖p‖/2+9/10*d*‖p‖-1/5 := by
    unfold cutoff
    field_simp
  rw [heq,← mul_lt_mul_iff_right₀ (show 0 < ‖v‖ by linarith)]
  linarith only [hi,hn,hv,mul_nonneg (norm_nonneg v) (mul_nonneg hd (norm_nonneg p))]

/-- An outward polar cap is disjoint from all the contact caps. -/
theorem contact {Y : Finset Space} {p : Space} {d : ℝ} (hy : UnitSet Y)
    (hp : p ∈ Y) (hr : 11/25 ≤ ‖p‖) (hd : 0 ≤ d) (hu : d ≤ 1/18)
    (bound : ∀ q ∈ Y, ‖q‖ ≤ ‖p‖+d) :
    3/4 - 27/4*d + 3/(2*‖p‖) ≤ kappa Y p := by
  let A (q : Space) := assigned (q-p)
  have sep (q) (hq : q ∈ Y.erase p) : 1 ≤ ‖q-p‖ := by
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    have h := hy hq hp hne
    nlinarith [norm_nonneg (q-p)]
  have hdis : ((Y.erase p) : Set Space).PairwiseDisjoint A := by
    intro q hq r hq' hne
    apply Set.disjoint_left.mpr
    intro n hn hm
    have h₁ := in_half_ball (sep q hq) hn
    have h₂ := in_half_ball (sep r hq') hm
    have ht := dist_triangle (q-p) ((433/500:ℝ) • n) (r-p)
    rw [dist_comm (q-p) ((433/500:ℝ) • n),dist_eq_norm (q-p) (r-p),sub_sub_sub_cancel_right] at ht
    have hl := hy (Finset.mem_of_mem_erase hq) (Finset.mem_of_mem_erase hq') hne
    nlinarith [norm_nonneg (q-r)]
  let z := cutoff ‖p‖ d
  have hpos : 0 < ‖p‖ := by linarith
  have hz : 0 < z := by
    have : 1/(5*‖p‖) < 1/2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    unfold z cutoff
    linarith
  have hz' : z ≤ 1 := by
    unfold z cutoff
    linarith [show 0 < 1/(5*‖p‖) by positivity]
  have hs : (⋃ q ∈ Y.erase p, A q) ⊆ (polarCap p z)ᶜ := by
    rintro w hw hc
    obtain ⟨q,hq,h⟩ := Set.mem_iUnion₂.mp hw
    exact (missed hr hd hu (sep q hq) (by rw [sub_add_cancel]; exact bound q (Finset.mem_of_mem_erase hq)) h).not_ge hc.2
  have hb := measureReal_mono (μ := angular) hs
  rw [measureReal_compl (cap_meas _ _),cap_mass hpos hz hz',
    measureReal_biUnion_finset hdis (fun _ _ => assigned_meas _),
    Finset.sum_congr rfl (fun q hq => assigned_mass (sep q hq)),← Finset.sum_div] at hb
  have he : (∑ q ∈ Y.erase p, value p q) = ∑ q ∈ Y.erase p, kiss ‖q-p‖ :=
    Finset.sum_congr rfl fun q _ => by rw [value,norm_sub_rev]
  have hh : angular.real univ = 1 := by simp [measureReal_def]
  rw [kappa,he]
  unfold z cutoff at hb
  rw [show 3/(2*‖p‖) = 15/2*(1/(5*‖p‖)) by field_simp; ring]
  linarith

end

/-! ## Algebraic bounds for the exterior cap -/
section

def level (a r : ℝ) := a - (R^2-a^2)/(2*r)
def capV (a r : ℝ) := π * (r*(a-level a r)^2 + (R-a)^2*(2*R+a)/3)
def capA (a r : ℝ) := 2*π*R*(R-level a r)

theorem rad : 707106/1000000 < R ∧ R < 707107/1000000 := by
  unfold R
  constructor <;> linarith [rho_bounds.1,rho_bounds.2]

theorem levels {a r : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ R) (ht : 1 ≤ a+r) :
    0 < level a r ∧ level a r ≤ a := by
  have hr : 0 < r := by linarith [rad.2]
  have h₀ : 0 ≤ R^2-a^2 := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hu 2)
  unfold level
  refine ⟨?_,sub_le_self _ (by positivity)⟩
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  nlinarith [R_sq,mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ a by linarith),
    mul_nonneg (show 0 ≤ 1-a by linarith [rad.2]) (show 0 ≤ a-1/2 by linarith)]

def F (a : ℝ) := rho*(1/3 - 103/1000 - a^2/3) - a/3
def G (a : ℝ) := rho*((1/2 - a^2)/4 - 103/2000)
def w (a : ℝ) := max (1-18*(a-1/2)) 0

set_option maxHeartbeats 600000 in
theorem split_cost (a r : ℝ) (hr : 0 < r) :
    rho*capV a r - 103/1000*capA a r =
      π*(R-a)*F a + π*(R^2-a^2)*G a/r := by
  unfold capV capA level F G R
  field_simp
  ring_nf
  simp only [show rho^5 = 4*rho by rw [show (5:ℕ) = 2*2+1 from rfl,pow_succ,pow_mul,rho_sq];ring,
    show rho^3 = 2*rho by rw [pow_succ,rho_sq],show rho^4 = 4 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,rho_sq];norm_num,rho_sq]
  ring

theorem cost_bound {a r : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ R) (hr : 0 < r) :
    rho*capV a r - 103/1000*capA a r ≤ (269/10000 + 13/1000/r)*w a := by
  have hp : 0 < rho := by linarith [rho_bounds.1]
  have hn : 0 ≤ w a := le_max_right _ _
  have hw : 1-18*(a-1/2) ≤ w a := le_max_left _ _
  have hq : 1/4+(a-1/2) ≤ a^2 := by nlinarith [sq_nonneg (a-1/2)]
  have hx := mul_le_mul_of_nonneg_left hq hp.le
  have hy := mul_nonneg (sub_nonneg.mpr rho_bounds.1.le) (sub_nonneg.mpr ha)
  have hf : F a ≤ 4125/100000*w a := by
    unfold F
    linarith only [hx,hy,ha,rho_bounds.2,hw]
  have hg : G a ≤ 16/1000*w a := by
    unfold G
    linarith only [hx,hy,ha,rho_bounds.2,hw]
  have h₁ : π*(R-a)*F a ≤ 269/10000*w a := by
    have hc : π*(R-a) ≤ (31416/10000)*(20711/100000 : ℝ) := by
      apply mul_le_mul (by linarith [pi_bounds.2]) (by linarith [rad.2]) (by linarith) (by norm_num)
    apply (mul_le_mul_of_nonneg_left hf (mul_nonneg pi_pos.le (sub_nonneg.mpr hu))).trans
    linarith only [mul_le_mul_of_nonneg_right hc hn,hn]
  have h₂ : π*(R^2-a^2)*G a ≤ 13/1000*w a := by
    have he := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ a) hu 2)
    have hc : π*(R^2-a^2) ≤ (31416/10000)*(1/4 : ℝ) := by
      apply mul_le_mul (by linarith [pi_bounds.2]) (by linarith [R_sq]) he (by norm_num)
    apply (mul_le_mul_of_nonneg_left hg (mul_nonneg pi_pos.le he)).trans
    linarith only [mul_le_mul_of_nonneg_right hc hn,hn]
  rw [split_cost a r hr,add_mul,div_mul_eq_mul_div (13/1000:ℝ) r]
  exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ hr.le)

theorem charge {Y : Finset Space} {p : Space} {a : ℝ}
    (hy : UnitSet Y) (hp : p ∈ Y) (ha : 1/2 ≤ a) (hu : a ≤ R) (ht : 1 ≤ a + ‖p‖)
    (bound : ∀ q ∈ Y, ‖q‖ ≤ ‖p‖+(a-1/2)) (hk : 0 ≤ kappa Y p) :
    rho*capV a ‖p‖ ≤ 103/1000*capA a ‖p‖ + b*kappa Y p := by
  have hr : 0 < ‖p‖ := by linarith [rad.2]
  rw [add_comm,← sub_le_iff_le_add]
  apply (cost_bound ha hu hr).trans
  by_cases h : a-1/2 ≤ 1/18
  · have hc := contact hy hp (by linarith : 11/25 ≤ ‖p‖) (sub_nonneg.mpr ha) h bound
    have he : 0 ≤ 1-18*(a-1/2) := by linarith
    rw [w,max_eq_left he]
    apply le_trans _ (mul_le_mul_of_nonneg_right b_bounds.1.le hk)
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (by norm_num))
    field_simp
    linarith only [hr,sub_nonneg.mpr ha,mul_nonneg hr.le (sub_nonneg.mpr ha)]
  · rw [w,max_eq_right (by linarith),mul_zero]
    exact mul_nonneg (by linarith [b_bounds.1]) hk

end

/-! ## Volume by perpendicular disks and annuli -/
section

open Edge Slicing

def outside (p : Space) (T : ℝ) := closedBall p R \ ball (0:Space) T
def capSet (a r : ℝ) := closedBall (0:Space) R \ ball (loc (-r,0)) (a+r)

theorem out_meas (p : Space) (T : ℝ) : MeasurableSet (outside p T) :=
  measurableSet_closedBall.diff measurableSet_ball
theorem out_fin (p : Space) (T : ℝ) : volume (outside p T) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sdiff_subset)
theorem capSet_meas (a r : ℝ) : MeasurableSet (capSet a r) :=
  measurableSet_closedBall.diff measurableSet_ball

theorem aligned (p : Space) (a : ℝ) :
    volume.real (outside p (a+‖p‖)) = volume.real (capSet a ‖p‖) := by
  let v := loc (-‖p‖,0)
  have hn : ‖-p‖ = ‖v‖ := by
    rw [norm_neg]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [v,loc_norm]
  let L := (ℝ ∙ (-p-v))ᗮ.reflection
  have hl : L (-p) = v := Submodule.reflection_sub hn
  let E := (IsometryEquiv.addRight (-p)).trans L.toIsometryEquiv
  have he : E 0 = v := by change L (0 + -p) = v; rwa [zero_add]
  have hp : E p = 0 := by change L (p + -p) = 0; rw [add_neg_cancel,map_zero]
  rw [← (Power.vol_iso E).measureReal_preimage (capSet_meas a ‖p‖).nullMeasurableSet]
  congr 1
  ext x
  change dist x p ≤ R ∧ ¬dist x 0 < a+‖p‖ ↔ dist (E x) 0 ≤ R ∧ ¬dist (E x) v < a+‖p‖
  rw [← he,show dist (E x) 0 = dist x p by rw [← hp,E.dist_eq],E.dist_eq]

theorem level_id {r : ℝ} (hr : 0 < r) (a : ℝ) :
    2*r*level a r = (a+r)^2-r^2-R^2 := by
  unfold level
  field_simp
  ring

theorem support_cap {r : ℝ} (hr : 0 < r) (a : ℝ) (ht : 1 ≤ a+r) :
    ∀ x ∉ Icc (level a r) R, area (capSet a r) x = 0 := by
  intro x hx
  suffices slice (capSet a r) x = ∅ by rw [area,this,measureReal_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro y ⟨hb,hn⟩
  have h₁ := mem_closedBall.mp hb
  rw [dist_zero_right] at h₁
  have hh := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [loc_norm] at hh
  have hl : a+r ≤ ‖loc (x,y) - loc (-r,0)‖ := by
    simpa only [mem_ball,dist_eq_norm,not_lt] using hn
  have h₂ : (a+r)^2 ≤ ‖loc (x,y) - loc (-r,0)‖^2 ∨ a+r < 0 := by
    rcases lt_or_ge (a+r) 0 with h|h
    · exact Or.inr h
    exact Or.inl (pow_le_pow_left₀ h hl 2)
  apply hx
  constructor
  · have hd := h₂.resolve_right (by linarith)
    rw [loc_sq] at hd
    simp only [d2,sub_zero] at hd
    rw [← mul_le_mul_iff_right₀ (show 0 < 2*r by positivity),level_id hr]
    linarith
  · nlinarith [Power.Rpos,sq_nonneg ‖y‖]

private theorem section_sub (a r x : ℝ) :
    slice (capSet a r) x ⊆ closedBall (0:Plane) (√(R^2-x^2)) := by
  intro y hy
  have hb : loc (x,y) ∈ closedBall (0:Space) R := hy.1
  rw [mem_closedBall,dist_zero_right] at hb
  rw [mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  have h := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [loc_norm] at h
  linarith

theorem left_slice {a r x : ℝ} (hr : 0 < r) (hl : 0 < level a r)
    (hx : x ∈ Icc (level a r) a) :
    area (capSet a r) x ≤ π * (2*r*(x-level a r)) := by
  let s := R^2-x^2
  let t := (a+r)^2-(x+r)^2
  have ht : 0 ≤ t := by
    unfold t
    exact sub_nonneg.mpr (pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2]) 2)
  have he : s-t = 2*r*(x-level a r) := by
    unfold s t
    linarith only [level_id hr a]
  have hh : t ≤ s := sub_nonneg.mp (he.symm ▸ mul_nonneg (by positivity) (sub_nonneg.mpr hx.1))
  have hs : ball (0:Plane) (√t) ⊆ closedBall 0 (√s) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (sqrt_le_sqrt hh))
  have hc : slice (capSet a r) x ⊆ closedBall (0:Plane) (√s) \ ball 0 (√t) := by
    intro y hy
    refine ⟨section_sub a r x hy,?_⟩
    have hy' : y ∉ slice (ball (loc (-r,0)) (a+r)) x := hy.2
    simpa only [section_ball _ (show 0 < a+r by linarith [hx.1,hx.2]),sub_neg_eq_add,t] using hy'
  have h := measureReal_mono (μ := volume) hc
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sdiff_subset))
  rw [measureReal_sdiff hs measurableSet_ball measure_closedBall_lt_top.ne,
    closed_disk,disk,max_eq_left (ht.trans hh),max_eq_left ht,← mul_sub,he] at h
  exact h

theorem right_slice {a r x : ℝ} (ha : 1/2 ≤ a) (hx : x ∈ Icc a R) :
    area (capSet a r) x ≤ π*(R^2-x^2) := by
  have h := measureReal_mono (μ := volume) (section_sub a r x) measure_closedBall_lt_top.ne
  rw [closed_disk,max_eq_left (sub_nonneg.mpr
    (pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2))] at h
  exact h

theorem volume_bound {a r : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ R) (ht : 1 ≤ a+r) :
    volume.real (capSet a r) ≤ capV a r := by
  have hr : 0 < r := by linarith [rad.2]
  obtain ⟨hl,hh⟩ := levels ha hu ht
  obtain ⟨hi,he⟩ := integrate (capSet_meas a r)
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sdiff_subset))
  have h₁ := intervalIntegral.integral_mono_on hh hi.intervalIntegrable
    ((show Continuous (fun x => π*(2*r*(x-level a r))) by fun_prop).intervalIntegrable _ _)
    (fun _ hx => left_slice hr hl hx)
  have h₂ := intervalIntegral.integral_mono_on hu hi.intervalIntegrable
    ((show Continuous (fun x : ℝ => π*(R^2-x^2)) by fun_prop).intervalIntegrable _ _)
    (fun _ hx => right_slice (r := r) ha hx)
  rw [← he,← setIntegral_eq_integral_of_forall_compl_eq_zero (support_cap hr a ht),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hh.trans hu),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (a := level a r) (b := a)) hi.intervalIntegrable]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_pow]
  norm_num [smul_eq_mul,capV]
  ring

end

/-! ## Disjoint exterior portions and exposed spherical patches -/
section

variable {Y : Finset Space} {T : ℝ} {p q x : Space}

def Confined (Y : Finset Space) (T : ℝ) := ∀ p ∈ Y, ‖p‖ ≤ T-1/2

private theorem mid {a b : Space} {s : ℝ} (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s)
    (hd : 1 ≤ ‖a-b‖^2) : ‖(1/2:ℝ) • (a+b)‖^2 ≤ s^2 - 1/4 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_pow,norm_add_sq_real]
  rw [norm_sub_sq_real] at hd
  linarith only [hd,pow_le_pow_left₀ (norm_nonneg _) ha 2,pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem apart (hy : UnitSet Y) (hb : Confined Y T) :
    (Y : Set Space).PairwiseDisjoint (fun p => outside p T) := by
  intro p hp q hq hn
  apply Set.disjoint_left.mpr
  rintro x ⟨h₁,hx⟩ ⟨h₂,_⟩
  rw [mem_closedBall,dist_eq_norm] at h₁ h₂
  have h := hy hp hq hn
  have hm := mid (hb p hp) (hb q hq) h
  have hm' := mid h₁ h₂ (by rwa [sub_sub_sub_cancel_left,norm_sub_rev])
  let m := (1/2:ℝ) • (p+q)
  have he : (1/2:ℝ) • (x-p+(x-q)) = x-m := by unfold m; module
  rw [he,R_sq] at hm'
  have hu : ‖x-m‖ ≤ 1/2 := by nlinarith [norm_nonneg (x-m)]
  have hv : ‖m‖ < T-1/2 := by
    change ‖m‖^2 ≤ _ at hm
    nlinarith [norm_nonneg m, (norm_nonneg p).trans (hb p hp)]
  apply hx
  rw [mem_ball,dist_zero_right]
  linarith [norm_sub_norm_le x m]

private theorem on_frontier (hy : UnitSet Y) (hb : Confined Y T) (hp : p ∈ Y)
    (hx : x ∈ outside p T) (hs : x ∈ sphere p R) :
    x ∈ frontier (covered Y) := by
  have he (q : Space) (hq : q ∈ Y) (hn : q ≠ p) : R < dist x q := by
    by_contra! h
    exact Set.disjoint_left.mp (apart hy hb hp hq hn.symm) hx ⟨mem_closedBall.mpr h,hx.2⟩
  have hc : x ∈ Power.clear Y p := by
    refine ⟨hs,fun q hq => ?_⟩
    by_cases h : q = p
    · exact (h.symm ▸ (mem_sphere.mp hs).ge)
    exact (he q hq h).le
  by_contra h
  obtain ⟨q,hq,hx'⟩ := Power.clear_near hp hc h
  obtain ⟨hn,hq⟩ := Finset.mem_erase.mp hq
  exact (he q hq hn).not_ge (mem_sphere.mp hx').le

/-- Exterior volume and area with the container boundary excluded, as in §11.
Mathlib's two-dimensional Hausdorff measure requires the factor π/4. -/
def patchVolume (p : Space) (T : ℝ) :=
  volume.real (closedBall p R \ closedBall (0:Space) T)
def patchArea (p : Space) (T : ℝ) :=
  π/4 * (μH[2] : Measure Space).real (sphere p R \ closedBall (0:Space) T)

theorem strict_area {a : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ R) (ht : 1 ≤ T) (he : T = a+‖p‖) :
    capA a ‖p‖ ≤ patchArea p T := by
  have hr : 0 < ‖p‖ := by linarith [rad.2]
  obtain ⟨hl,hla⟩ := levels ha hu (he ▸ ht : 1 ≤ a+‖p‖)
  have hR := Power.Rpos
  let z := level a ‖p‖ / R
  have hz : 0 < z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_one hR).mpr (hla.trans hu)
  have hh : polarCap p z ⊆ unit := fun _ hw => by simpa [unit,mem_sphere] using hw.1
  let A := polarCap p z \ Power.latitude p z
  have hm : angular.real A = angular.real (polarCap p z) := by
    have hlat : MeasurableSet (Power.latitude p z) := by
      unfold Power.latitude
      exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
        (isClosed_eq continuous_const (continuous_id.inner continuous_const)).measurableSet
    have hinc : Power.latitude p z ⊆ polarCap p z := fun _ h => ⟨h.1,h.2.le⟩
    unfold A
    rw [measureReal_sdiff hinc hlat,Power.latitude_null hr hz,sub_zero]
  have hsub : onSphere p R '' A ⊆ sphere p R \ closedBall (0:Space) T := by
    rintro _ ⟨w,⟨⟨hw,hwp⟩,hne⟩,rfl⟩
    have hs : onSphere p R w ∈ sphere p R := by
      rw [mem_sphere,onSphere,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos hR,hw,mul_one]
    refine ⟨hs,?_⟩
    rw [mem_closedBall,dist_zero_right,not_le,← sq_lt_sq₀ (by linarith : 0 ≤ T) (norm_nonneg _),
      onSphere,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos hR,hw,
      real_inner_smul_left,he]
    have hc := mul_lt_mul_of_pos_left (lt_of_le_of_ne hwp (fun he => hne ⟨hw,he⟩)) hR
    rw [← mul_assoc,show R*z = level a ‖p‖ by unfold z; field_simp] at hc
    linarith only [hc,level_id hr a]
  unfold patchArea
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono hsub
    (ne_top_of_le_ne_top (sphere_finite p hR) (measure_mono sdiff_subset)))
      (show 0 ≤ π/4 by positivity))
  rw [Power.scaled_area p hR (show A ⊆ unit from sdiff_subset.trans hh),hm,cap_mass hr hz hz']
  apply le_of_eq
  unfold capA z
  field_simp
  ring

theorem patch_bound (hy : UnitSet Y) (hb : Confined Y T) (hp : p ∈ Y) :
    patchArea p T ≤ (surface Y).real (outside p T) := by
  have hsub : sphere p R \ closedBall (0:Space) T ⊆ outside p T ∩ frontier (covered Y) := by
    rintro x ⟨hs,ho⟩
    have hx : x ∈ outside p T := ⟨sphere_subset_closedBall hs,fun h => ho (ball_subset_closedBall h)⟩
    exact ⟨hx,on_frontier hy hb hp hx hs⟩
  let := covered_finite Y
  rw [surface_real Y (out_meas p T)]
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono hsub (Hfinite (Y := Y) (out_meas p T))) (by positivity)

theorem area_bound (hy : UnitSet Y) (hb : Confined Y T) (hp : p ∈ Y)
    {a : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ R) (ht : 1 ≤ T) (he : T = a+‖p‖) :
    capA a ‖p‖ ≤ (surface Y).real (outside p T) := by
  exact (strict_area ha hu ht he).trans (patch_bound hy hb hp)

theorem outer_cost (hy : UnitSet Y) (hb : Confined Y T) (ht : 1 ≤ T)
    (hp : p ∈ Y) (hk : 0 ≤ kappa Y p) :
    rho * volume.real (outside p T) ≤ 103/1000 * (surface Y).real (outside p T) + b*kappa Y p := by
  let a := T-‖p‖
  have he : T = a + ‖p‖ := by unfold a;ring
  have ha : 1/2 ≤ a := by unfold a; linarith [hb p hp]
  have hρ : 0 < rho := by linarith [rho_bounds.1]
  rcases le_or_gt a R with hu|hu
  · have hT : 1 ≤ a+‖p‖ := by linarith
    have hi : volume.real (outside p T) ≤ capV a ‖p‖ := by
      rw [he,aligned];exact volume_bound ha hu hT
    have hq : ∀ q ∈ Y, ‖q‖ ≤ ‖p‖ + (a-1/2) := fun q hq => by linarith [hb q hq]
    exact (mul_le_mul_of_nonneg_left hi hρ.le).trans
      ((charge hy hp ha hu hT hq hk).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (area_bound hy hb hp ha hu ht he) (by norm_num)) _))
  · have hem : outside p T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,h⟩
      apply h
      rw [mem_ball,dist_zero_right]
      rw [mem_closedBall,dist_eq_norm] at hx
      linarith [norm_sub_norm_le x p]
    rw [hem,measureReal_empty,measureReal_empty,mul_zero,mul_zero,zero_add]
    exact mul_nonneg (by linarith [b_bounds.1]) hk

theorem accounting (hy : UnitSet Y) (hb : Confined Y T) (ht : 1 ≤ T)
    {n : ℕ} {m : Mesh Y n} (law : m.Laws) :
    (Y.card:ℝ) + 1/400 * (surface Y).real univ ≤
      rho * volume.real (covered Y ∩ ball (0:Space) T) := by
  let := covered_finite Y
  have h₁ := m.inside_lower law MeasurableSet.univ
  rw [m.inside_eval MeasurableSet.univ,m.total_zero,count_total,univ_inter,loss_eval] at h₁
  simp only [atom_total,mul_one] at h₁
  have h₂ := Finset.sum_le_sum (s := Y) (fun p hp => outer_cost hy hb ht hp (law.kissing p hp))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← measureReal_biUnion_finset (apart hy hb) (fun p _ => out_meas p T) (fun p _ => out_fin p T),
    ← measureReal_biUnion_finset (apart hy hb) (fun p _ => out_meas p T)] at h₂
  have he : (⋃ p ∈ Y, outside p T) = covered Y \ ball (0:Space) T := by
    simp only [covered,outside,iUnion_sdiff]
  rw [he] at h₂
  have hv := measureReal_inter_add_sdiff (μ := volume) (s := covered Y)
    (measurableSet_ball (x := (0:Space)) (ε := T)) (covered_compact Y).measure_lt_top.ne
  have hs := measureReal_mono (μ := surface Y) (subset_univ (covered Y \ ball (0:Space) T))
  have hz : 0 ≤ (surface Y).real univ := measureReal_nonneg
  linarith only [h₁,h₂,congrArg (rho * ·) hv,hs,mul_le_mul_of_nonneg_right tau_lower.le hz,hz]

end

/-! ## Estimates (11.1)–(11.3) with the coefficients of Section 11 -/
section

/-- The global accounting inequality (11.1) with the original coefficients. -/
theorem eq11_1 {Y : Finset Space} (hy : UnitSet Y) :
    (Y.card:ℝ) + 35/1000 * (∑ p ∈ Y, kappa Y p) + 10553/100000 * (surface Y).real univ ≤
      rho * volume.real (covered Y) := by
  let g := Power.geometricMeshes
  let m := g.m Y hy
  have hc : m.Certificate :=
    ⟨weighted_kissing,Marchal.hminus,Marchal.bounds.1.le,saturated_scores,g.cells Y hy,g.edges Y hy⟩
  have h := m.inside_lower (hc.laws hy) MeasurableSet.univ
  rw [m.inside_eval MeasurableSet.univ,m.total_zero,count_total,univ_inter,loss_eval] at h
  simp only [atom_total,mul_one] at h
  rw [← Finset.mul_sum] at h
  have hk : 0 ≤ ∑ p ∈ Y, kappa Y p := Finset.sum_nonneg (weighted_kissing Y hy)
  have hs : 0 ≤ (surface Y).real univ := measureReal_nonneg
  linarith only [h,mul_le_mul_of_nonneg_right b_bounds.1.le hk,
    mul_le_mul_of_nonneg_right tau_lower.le hs,hk]

def w20 (a : ℝ) := max (1-20*(a-1/2)) 0

theorem paper_split (a r : ℝ) (hr : 0 < r) :
    rho*capV a r - 105/1000*capA a r =
      π*(R-a)*(F a - R/250) + π*(R^2-a^2)*(G a - R/500)/r := by
  rw [show (105/1000:ℝ) = 103/1000 + 2/1000 by norm_num, add_mul, ← sub_sub, split_cost a r hr]
  unfold capA level
  field_simp
  ring

theorem paper_cost_bound {a r : ℝ} (ha : 1/2 ≤ a) (hu : a ≤ R) (hr : 0 < r) :
    rho*capV a r - 105/1000*capA a r ≤ (26/1000 + 12/1000/r)*w20 a := by
  have hp : 0 < rho := by linarith [rho_bounds.1]
  have hn : 0 ≤ w20 a := le_max_right _ _
  have hw : 1-20*(a-1/2) ≤ w20 a := le_max_left _ _
  have hq : 1/4+(a-1/2) ≤ a^2 := by nlinarith [sq_nonneg (a-1/2)]
  have hx := mul_le_mul_of_nonneg_left hq hp.le
  have hy := mul_nonneg (sub_nonneg.mpr rho_bounds.1.le) (sub_nonneg.mpr ha)
  have hf : (F a - R/250) ≤ 39/1000*w20 a := by
    unfold F
    linarith only [hx,hy,ha,rho_bounds.2,hw,rad.1]
  have hg : (G a - R/500) ≤ 15/1000*w20 a := by
    unfold G
    linarith only [hx,hy,ha,rho_bounds.2,hw,rad.1]
  have h₁ : π*(R-a)*(F a - R/250) ≤ 26/1000*w20 a := by
    have hc : π*(R-a) ≤ (31416/10000)*(20711/100000 : ℝ) := by
      apply mul_le_mul (by linarith [pi_bounds.2]) (by linarith [rad.2]) (by linarith) (by norm_num)
    apply (mul_le_mul_of_nonneg_left hf (mul_nonneg pi_pos.le (sub_nonneg.mpr hu))).trans
    linarith only [mul_le_mul_of_nonneg_right hc hn,hn]
  have h₂ : π*(R^2-a^2)*(G a - R/500) ≤ 12/1000*w20 a := by
    have he := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith : 0 ≤ a) hu 2)
    have hc : π*(R^2-a^2) ≤ (31416/10000)*(1/4 : ℝ) := by
      apply mul_le_mul (by linarith [pi_bounds.2]) (by linarith [R_sq]) he (by norm_num)
    apply (mul_le_mul_of_nonneg_left hg (mul_nonneg pi_pos.le he)).trans
    linarith only [mul_le_mul_of_nonneg_right hc hn,hn]
  rw [paper_split a r hr,add_mul,div_mul_eq_mul_div (12/1000:ℝ) r]
  exact add_le_add h₁ (div_le_div_of_nonneg_right h₂ hr.le)

/-- Equation (11.3), with the two branches expressed by a positive part. -/
theorem eq11_3 {p : Space} {T : ℝ} (ht : 1 ≤ T) (ha : 1/2 ≤ T-‖p‖) (hu : T-‖p‖ ≤ R) :
    rho * patchVolume p T - 105/1000 * patchArea p T ≤
      (26/1000 + 12/1000/‖p‖) * w20 (T-‖p‖) := by
  let a := T-‖p‖
  have he : T = a+‖p‖ := by unfold a; ring
  have hr : 0 < ‖p‖ := by linarith [rad.2]
  have hi : patchVolume p T ≤ capV a ‖p‖ := by
    have hsub : closedBall p R \ closedBall (0:Space) T ⊆ outside p T :=
      fun _ h => ⟨h.1,fun hx => h.2 (ball_subset_closedBall hx)⟩
    apply (measureReal_mono hsub (out_fin p T)).trans
    rw [he,aligned]
    exact volume_bound ha hu (by linarith)
  have hρ : 0 ≤ rho := by linarith [rho_bounds.1]
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hi hρ)
    (mul_le_mul_of_nonneg_left (strict_area ha hu ht he) (by norm_num))).trans (paper_cost_bound ha hu hr)

/-- Equation (11.2) for the actual exterior patch and volume, excluding ∂D. -/
theorem eq11_2 {Y : Finset Space} {p : Space} {T : ℝ}
    (hy : UnitSet Y) (hb : Confined Y T) (ht : 1 ≤ T) (hp : p ∈ Y) :
    rho * patchVolume p T ≤ 105/1000 * patchArea p T + 35/1000 * kappa Y p := by
  let a := T-‖p‖
  have he : T = a + ‖p‖ := by unfold a; ring
  have ha : 1/2 ≤ a := by unfold a; linarith [hb p hp]
  have hk := weighted_kissing Y hy p hp
  rcases le_or_gt a R with hu|hu
  · have hr : 0 < ‖p‖ := by linarith [rad.2]
    rw [add_comm,← sub_le_iff_le_add]
    apply (eq11_3 ht ha hu).trans
    change (26/1000 + 12/1000/‖p‖) * w20 a ≤ _
    by_cases h : a-1/2 ≤ 1/20
    · have hq : ∀ q ∈ Y, ‖q‖ ≤ ‖p‖+(a-1/2) := fun q hq => by linarith [hb q hq]
      have hc := contact hy hp (by linarith : 11/25 ≤ ‖p‖)
        (sub_nonneg.mpr ha) (by linarith : a-1/2 ≤ 1/18) hq
      rw [w20,max_eq_left (by linarith)]
      apply le_trans _ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 35/1000))
      field_simp
      linarith only [hr,sub_nonneg.mpr ha,mul_nonneg hr.le (sub_nonneg.mpr ha)]
    · rw [w20,max_eq_right (by linarith),mul_zero]
      exact mul_nonneg (by norm_num) hk
  · have hem : closedBall p R \ closedBall (0:Space) T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,h⟩
      apply h
      rw [mem_closedBall,dist_zero_right]
      rw [mem_closedBall,dist_eq_norm] at hx
      linarith [norm_sub_norm_le x p]
    rw [patchVolume,hem,measureReal_empty,mul_zero]
    have hA : 0 ≤ patchArea p T := mul_nonneg (by positivity) measureReal_nonneg
    positivity

/-- Summation on page 25. Both sides use the closed container. -/
theorem paper_sum {Y : Finset Space} {T : ℝ}
    (hy : UnitSet Y) (hb : Confined Y T) (ht : 1 ≤ T) :
    (Y.card:ℝ) + 53/100000 * (surface Y).real univ ≤
      rho * volume.real (covered Y ∩ closedBall (0:Space) T) := by
  let := covered_finite Y
  let E := fun p : Space => closedBall p R \ closedBall (0:Space) T
  have hm (p) : MeasurableSet (E p) := measurableSet_closedBall.diff measurableSet_closedBall
  have hi (p) : E p ⊆ outside p T := fun _ hx => ⟨hx.1,fun h => hx.2 (ball_subset_closedBall h)⟩
  have hd : (Y : Set Space).PairwiseDisjoint E :=
    fun p hp q hq hn => (apart hy hb hp hq hn).mono (hi p) (hi q)
  have he : (⋃ p ∈ Y, E p) = covered Y \ closedBall (0:Space) T := by
    simp only [E,covered,iUnion_sdiff]
  have hv : (∑ p ∈ Y, patchVolume p T) = volume.real (covered Y \ closedBall (0:Space) T) := by
    rw [← he,measureReal_biUnion_finset hd (fun p _ => hm p)
      (fun p _ => ne_top_of_le_ne_top (out_fin p T) (measure_mono (hi p)))]
    rfl
  have hs : (∑ p ∈ Y, patchArea p T) ≤ (surface Y).real univ := by
    apply (Finset.sum_le_sum (s := Y) fun p hp => patch_bound hy hb hp).trans
    rw [← measureReal_biUnion_finset (apart hy hb) (fun p _ => out_meas p T)]
    exact measureReal_mono (subset_univ _)
  have hc := measureReal_inter_add_sdiff (μ := volume) (s := covered Y)
    (measurableSet_closedBall (x := (0:Space)) (ε := T)) (covered_compact Y).measure_lt_top.ne
  have h := Finset.sum_le_sum (s := Y) fun p hp => eq11_2 hy hb ht hp
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,hv] at h
  linarith only [eq11_1 hy, h, hs, congrArg (rho * ·) hc]

end

/-! ## Radial projection of the outer boundary -/
section

theorem ball_volume (c : Space) {r : ℝ} (hr : 0 < r) :
    volume.real (ball c r) = 4*π/3*r^3 := by
  have h : angular.real univ = 1 := by simp [measureReal_def]
  rw [angular_real MeasurableSet.univ,preimage_univ,univ_inter] at h
  have he : volume.real (ball (0:Space) 1) = 4*π/3 := by
    field_simp at h
    linarith
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume c hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← measureReal_def,he,mul_comm]

/-- Every occupied ray reaches the frontier at or beyond the original point. -/
theorem last_point {K : Set Space} (hk : IsCompact K) {x : Space} (hx : x ∈ K) (hn : 0 < ‖x‖) :
    ∃ y ∈ frontier K, ‖x‖ ≤ ‖y‖ ∧ direction y = direction x := by
  let u := direction x
  have hu : ‖u‖ = 1 := by simpa [unit,mem_sphere,u] using unit_mem (norm_pos_iff.mp hn)
  let A := K ∩ {y : Space | ‖y‖ • u = y}
  have hc : IsCompact A := hk.inter_right (isClosed_eq (by fun_prop) continuous_id)
  have hx' : x ∈ A := ⟨hx,radial_id x⟩
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨x,hx'⟩ continuous_norm.continuousOn
  have hl : ‖x‖ ≤ ‖y‖ := hm hx'
  have hp := hn.trans_le hl
  have hd : ‖y‖ • u = y := hy.2
  have he : direction y = u := by
    unfold direction
    exact (congrArg (fun z : Space => ‖y‖⁻¹ • z) hd.symm).trans (inv_smul_smul₀ hp.ne' u)
  refine ⟨y,⟨subset_closure hy.1,?_⟩,hl,he⟩
  intro h
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let z := (‖y‖ + ε/2) • u
  have hz : ‖z‖ = ‖y‖ + ε/2 := by
    rw [show z = _ from rfl,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hm' : z ∈ K := by
    apply hb
    rw [mem_ball,dist_eq_norm,show z-y = (ε/2) • u by unfold z; rw [add_smul,hd];abel,
      norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]
    linarith
  have hle : ‖z‖ ≤ ‖y‖ := hm (show z ∈ A from ⟨hm',by change ‖z‖ • u = z; rw [hz]⟩)
  linarith

theorem cone_volume {S : Set Space} (hm : MeasurableSet S) {t : ℝ} (ht : 0 < t) :
    volume.real (direction ⁻¹' S ∩ ball (0:Space) t) = (4*π/3)*t^3*angular.real S := by
  let K := direction ⁻¹' S ∩ ball (0:Space) 1
  have he : direction ⁻¹' S ∩ ball (0:Space) t = dilate K t := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      rw [mem_ball,dist_zero_right] at hx
      refine ⟨t⁻¹ • x,⟨?_,?_⟩,smul_inv_smul₀ ht.ne' x⟩
      · rwa [mem_preimage,direction_smul x (inv_pos.mpr ht)]
      · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
          inv_mul_lt_iff₀ ht,mul_one]
        exact hx
    · rintro ⟨y,⟨h,hy⟩,rfl⟩
      rw [mem_ball,dist_zero_right] at hy
      refine ⟨?_,?_⟩
      · rwa [mem_preimage,direction_smul y ht]
      · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
        simpa using mul_lt_mul_of_pos_left hy ht
  rw [he,volume_dilate K ht.le,angular_real hm]
  unfold V K
  field_simp

/-- A radial substitute for the isoperimetric step, with a fixed inner radius 3T/4. -/
theorem projection (Y : Finset Space) {T : ℝ} (ht : 0 < T) :
    volume.real (covered Y ∩ ball (0:Space) T) ≤
      (4*π/3)*(3*T/4)^3 + 16/27*T*(surface Y).real univ := by
  let a := 3*T/4
  have ha : 0 < a := by unfold a; positivity
  let A := {x : Space | a ≤ ‖x‖} ∩ frontier (covered Y)
  let S := radial 0 '' A
  have hc : IsCompact A := ((covered_compact Y).of_isClosed_subset isClosed_frontier (covered_compact Y).isClosed.frontier_subset).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hs (x) (hx : x ∈ A) : a ≤ ‖x-0‖ := by rw [sub_zero]; exact hx.1
  have hm : MeasurableSet S :=
    (hc.image_of_continuousOn (radial_lip ha hs).continuousOn).measurableSet
  let := covered_finite Y
  have hf := Hfinite (Y := Y) MeasurableSet.univ
  rw [univ_inter] at hf
  have hproj : 16*a^2*angular.real S ≤ (μH[2] : Measure Space).real (frontier (covered Y)) :=
    (radial_area ha hs (Subset.rfl : S ⊆ radial 0 '' A)
      (ne_top_of_le_ne_top hf (measure_mono inter_subset_right))).trans
        (measureReal_mono inter_subset_right hf)
  have hsub : covered Y ∩ ball (0:Space) T ⊆ ball 0 a ∪ (direction ⁻¹' S ∩ ball 0 T) := by
    rintro x ⟨hx,hx'⟩
    by_cases h : ‖x‖ < a
    · exact Or.inl (by simpa [mem_ball] using h)
    have hl := le_of_not_gt h
    obtain ⟨y,hy,hxy,he⟩ := last_point (covered_compact Y) hx (ha.trans_le hl)
    exact Or.inr ⟨⟨y,⟨hl.trans hxy,hy⟩,by simpa [radial] using he⟩,hx'⟩
  have hv := measureReal_mono (μ := volume) hsub
    (measure_union_ne_top measure_ball_lt_top.ne
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)))
  apply (hv.trans (measureReal_union_le _ _)).trans
  rw [ball_volume _ ha,cone_volume hm ht,surface_real Y MeasurableSet.univ,univ_inter]
  unfold a at *
  linarith only [mul_le_mul_of_nonneg_left hproj (show 0 ≤ π*T by positivity)]

end

/-! ## From the surface term to the quantitative density deficit -/
section

/-- No global isoperimetric theorem is needed. For small containers, radial
projection forces enough boundary area. Larger containers have spare volume. -/
private theorem margin {a T V x : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ T) (hx : 1 ≤ x)
    (hv : V ≤ 4*π/3*T^3)
    (hs : V ≤ 4*π/3*(3*T/4)^3 + 16/27*T*a)
    (hm : x^3 + 1/400*a ≤ rho*V) :
    x^3 + x^2/500 < rho*(4*π/3*T^3) := by
  have hr : 0 < rho := by linarith [rho_bounds.1]
  have hl : 5 ≤ rho*(4*π/3) := by
    have hh := mul_le_mul rho_bounds.1.le pi_bounds.1.le (by norm_num) hr.le
    linarith
  have hu : rho*(4*π/3) ≤ 59259/10000 := by
    have hh := mul_le_mul rho_bounds.2.le pi_bounds.2.le pi_pos.le (by norm_num)
    linarith
  have hT : 0 < T := by linarith
  have hX : 0 < x := by linarith
  by_contra! h
  have ht' : T ≤ 3/5*x := by
    by_contra! h'
    have hc := pow_lt_pow_left₀ h' (by positivity) (by decide : (3:ℕ) ≠ 0)
    linarith only [mul_le_mul_of_nonneg_right hl (pow_nonneg hT.le 3),hc,h,
      mul_le_mul_of_nonneg_right hx (sq_nonneg x),pow_pos hX 3]
  have ha' : a ≤ 4/5*x^2 := by
    linarith only [hm,mul_le_mul_of_nonneg_left hv hr.le,h]
  have hq : rho*V ≤ 5/2*T^3 + 21/25*T*a := by
    have h₁ := mul_le_mul_of_nonneg_right hu (pow_nonneg hT.le 3)
    have h₂ := mul_le_mul_of_nonneg_right rho_bounds.2.le (mul_nonneg hT.le ha)
    linarith only [mul_le_mul_of_nonneg_left hs hr.le,h₁,h₂,
      pow_pos hT 3,mul_nonneg hT.le ha]
  have hc := pow_le_pow_left₀ hT.le ht' 3
  have hd := mul_le_mul ht' ha' ha (show 0 ≤ 3/5*x by positivity)
  linarith only [hm,ha,hq,hc,hd,pow_pos hX 3]

theorem container_radius {Y : Finset Space} {T : ℝ} (hn : 2 ≤ Y.card)
    (hy : UnitSet Y) (hb : Confined Y T) : 1 ≤ T := by
  obtain ⟨p,hp,q,hq,hne⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  have h := hy hp hq hne
  have hs : 1 ≤ ‖p-q‖ := by nlinarith [norm_nonneg (p-q)]
  linarith [norm_sub_le p q,hb p hp,hb q hq]

theorem cube {N : ℝ} (hn : 1 ≤ N) :
    1 ≤ N^(1/3:ℝ) ∧ (N^(1/3:ℝ))^3 = N := by
  refine ⟨Real.one_le_rpow hn (by norm_num),?_⟩
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ N)]
  norm_num

theorem normalized {Y : Finset Space} {T : ℝ} (hn : 2 ≤ Y.card)
    (hy : UnitSet Y) (hb : Confined Y T) {n : ℕ} {m : Mesh Y n} (laws : m.Laws) :
    (Y.card:ℝ) + ((Y.card:ℝ)^(1/3:ℝ))^2 / 500 < rho * (4*π/3*T^3) := by
  have ht := container_radius hn hy hb
  have hT : 0 < T := by linarith
  have hv := measureReal_mono (μ := volume) (inter_subset_right
    (s := covered Y) (t := ball (0:Space) T)) measure_ball_lt_top.ne
  rw [ball_volume 0 hT] at hv
  obtain ⟨hx,hcube⟩ := cube (show 1 ≤ (Y.card:ℝ) by exact_mod_cast (show 1 ≤ Y.card by omega))
  have hm := accounting hy hb ht laws
  have h := margin (a := (surface Y).real univ) measureReal_nonneg ht hx hv (projection Y hT)
    (by rwa [hcube])
  rwa [hcube] at h

/-- Convert the additive deficit to the paper's multiplicative density. -/
theorem density {N T : ℝ} (hn : 1 ≤ N) (ht : 0 < T)
    (h : N + (N^(1/3:ℝ))^2/500 < rho * (4*π/3*T^3)) :
    N/(8*T^3) < π/√18 * (1/(1 + 1/(500*N^(1/3:ℝ)))) ∧
    π/√18 * (1/(1 + 1/(500*N^(1/3:ℝ)))) < π/√18 := by
  obtain ⟨hx,he⟩ := cube hn
  let x := N^(1/3:ℝ)
  have hp : 0 < x := by unfold x; linarith
  have hρ : 0 < rho := by linarith [rho_bounds.1]
  have hs : √18 = 3*rho := by
    rw [← sq_eq_sq₀ (sqrt_nonneg _) (by positivity),sq_sqrt (by norm_num),mul_pow,rho_sq]
    norm_num
  rw [hs]
  change N/(8*T^3) < π/(3*rho) * (1/(1 + 1/(500*x))) ∧ _
  constructor
  · have hh : N*(1+1/(500*x)) < rho * (4*π/3*T^3) := by
      convert h using 1
      change N*(1+1/(500*x)) = N + x^2/500
      have he' : x^3 = N := he
      rw [← he']
      field_simp
    rw [← div_eq_mul_one_div,lt_div_iff₀ (by positivity),div_mul_eq_mul_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    apply (mul_lt_mul_of_pos_right hh (show 0 < 3*rho by positivity)).trans_eq
    ring_nf
    rw [rho_sq]
    ring
  · apply mul_lt_of_lt_one_right (by positivity)
    rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_right _ (by positivity)

end

/-! ## Reduction of a Euclidean packing to unit separation -/
section

variable {N : ℕ} {c : Space} {p : Fin N → Space} {r t : ℝ}

/-- Containment of a whole ball gives the stronger bound on its centre. -/
theorem depth {q : Space} (hr : 0 < r) (h : closedBall q r ⊆ closedBall c t) :
    ‖q-c‖ + r ≤ t := by
  obtain ⟨u,hu,hq⟩ : ∃ u : Space, ‖u‖ = 1 ∧ ‖q-c‖ • u = q-c := by
    by_cases hz : q-c = 0
    · exact ⟨Edge.loc (1,0),axis_norm (by norm_num),by simp [hz]⟩
    exact ⟨direction (q-c),by simpa [unit,mem_sphere] using unit_mem hz,radial_id _⟩
  have he : r • u + q ∈ closedBall q r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,hu,Real.norm_eq_abs,
      abs_of_pos hr,mul_one]
  have ht := mem_closedBall.mp (h he)
  rw [dist_eq_norm,show r • u+q-c = (‖q-c‖+r) • u by rw [add_smul,hq];abel,
    norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)] at ht
  exact ht

theorem rescale (hr : 0 < r) (inc : ∀ i, closedBall (p i) r ⊆ closedBall c t)
    (hd : Pairwise fun i j => Disjoint (ball (p i) r) (ball (p j) r)) :
    ∃ Y : Finset Space, Y.card = N ∧ UnitSet Y ∧ Confined Y (t/(2*r)) := by
  let f (i : Fin N) := (2*r)⁻¹ • (p i - c)
  have hp : 0 < 2*r := by positivity
  have hsep (i j : Fin N) (h : i ≠ j) : 1 ≤ ‖f i - f j‖ := by
    have hh := (disjoint_ball_ball_iff hr hr).mp (hd h)
    rw [dist_eq_norm] at hh
    unfold f
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),le_inv_mul_iff₀ hp]
    linarith
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hi := hsep i j hn
    rw [he,sub_self,norm_zero] at hi
    linarith
  refine ⟨Finset.univ.image f,by rw [Finset.card_image_of_injective _ hinj];simp,?_,?_⟩
  · intro x hx y hy hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    simpa using pow_le_pow_left₀ zero_le_one (hsep i j (mt (congrArg f) hn)) 2
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [show f i = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div,le_sub_iff_add_le,div_add' _ _ _ hp.ne',div_le_div_iff_of_pos_right hp]
    linarith [depth hr (inc i)]

theorem closed_volume (q : Space) (hr : 0 < r) :
    volume.real (closedBall q r) = 4*π/3*r^3 := by
  rw [measureReal_def,Measure.addHaar_closedBall_eq_addHaar_ball,← measureReal_def,ball_volume _ hr]

/-- Closed balls may touch. The open and closed unions have equal volume. -/
theorem union_volume (hr : 0 < r)
    (hd : Pairwise fun i j => Disjoint (ball (p i) r) (ball (p j) r)) :
    volume.real (⋃ i, closedBall (p i) r) = N * (4*π/3*r^3) := by
  have hc := isCompact_iUnion (f := fun i => closedBall (p i) r) (fun i => isCompact_closedBall _ _)
  refine le_antisymm ?_ ?_
  · apply (measureReal_iUnion_fintype_le (μ := volume) (fun i => closedBall (p i) r)).trans_eq
    simp [closed_volume _ hr]
  · have hs : (⋃ i, ball (p i) r) ⊆ ⋃ i, closedBall (p i) r :=
      iUnion_mono fun _ => ball_subset_closedBall
    have hv := measureReal_mono (μ := volume) hs hc.measure_lt_top.ne
    rw [measureReal_iUnion_fintype (f := fun i => ball (p i) r) hd
      (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)] at hv
    simpa [ball_volume _ hr] using hv

theorem fraction (hr : 0 < r) (ht : 0 < t)
    (hd : Pairwise fun i j => Disjoint (ball (p i) r) (ball (p j) r)) :
    volume.real (⋃ i, closedBall (p i) r) / volume.real (closedBall c t)
      = N / (8 * (t/(2*r))^3) := by
  rw [union_volume hr hd,closed_volume c ht]
  field_simp
  ring

end

end Oler.Strong

/-! ## Theorem 1.2 -/
namespace Oler
open MeasureTheory Real Metric Set Local Strong

/-- A finite unit packing inside the concentric ball of radius T - 1/2. -/
theorem strong_normalized {Y : Finset Space} {T : ℝ} (hn : 2 ≤ Y.card)
    (hy : UnitSet Y) (hb : Confined Y T) :
    (Y.card:ℝ) + ((Y.card:ℝ)^(1/3:ℝ))^2 / 500 < √2 * volume.real (ball (0:Space) T) := by
  let g := Power.geometricMeshes
  have hc : (g.m Y hy).Certificate :=
    ⟨weighted_kissing,Marchal.hminus,Marchal.bounds.1.le,saturated_scores,g.cells Y hy,g.edges Y hy⟩
  rw [ball_volume _ (by linarith [container_radius hn hy hb])]
  exact normalized hn hy hb (hc.laws hy)

/-- Euclidean strong Kepler bound. The numerator is the volume of the union,
and the containment condition applies to every point of each closed ball. -/
def Theorem12 : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (p : Fin N → EuclideanSpace ℝ (Fin 3))
    (c : EuclideanSpace ℝ (Fin 3)) (r t : ℝ), 0 < r →
    (∀ i, closedBall (p i) r ⊆ closedBall c t) →
    (Pairwise fun i j => Disjoint (interior (closedBall (p i) r))
                                  (interior (closedBall (p j) r))) →
    volume.real (⋃ i, closedBall (p i) r) / volume.real (closedBall c t)
      < π / √18 * (1 / (1 + 1 / (500 * (N:ℝ)^(1/3:ℝ)))) ∧
    π / √18 * (1 / (1 + 1 / (500 * (N:ℝ)^(1/3:ℝ)))) < π / √18

theorem theorem12 : Theorem12 := by
  intro N hn p c r t hr inc hd
  have hsep : Pairwise fun i j => Disjoint (ball (p i) r) (ball (p j) r) := by
    simpa only [interior_closedBall _ hr.ne'] using hd
  obtain ⟨Y,he,hy,hb⟩ := rescale hr inc hsep
  have hc : 2 ≤ Y.card := he.symm ▸ hn
  have hu : 0 < t/(2*r) := lt_of_lt_of_le zero_lt_one (container_radius hc hy hb)
  have ht : 0 < t := by simpa using (lt_div_iff₀ (show 0 < 2*r by positivity)).mp hu
  have h := strong_normalized hc hy hb
  rw [he,ball_volume _ hu] at h
  rw [fraction hr ht hsep]
  exact density (by exact_mod_cast (show 1 ≤ N by omega)) hu h

/-- The strict density bound without the explicit correction factor. -/
theorem euclidean_strong_kepler {N : ℕ} (hn : 2 ≤ N) (p : Fin N → Space)
    (c : Space) {r t : ℝ} (hr : 0 < r) (inc : ∀ i, closedBall (p i) r ⊆ closedBall c t)
    (hd : Pairwise fun i j => Disjoint (interior (closedBall (p i) r))
                                       (interior (closedBall (p j) r))) :
    volume.real (⋃ i, closedBall (p i) r) / volume.real (closedBall c t) < π / √18 := by
  obtain ⟨h₁,h₂⟩ := theorem12 N hn p c r t hr inc hd
  exact lt_trans h₁ h₂

/-- The same quantitative result for the convention using open balls. -/
theorem theorem12_open {N : ℕ} (hn : 2 ≤ N) (p : Fin N → Space)
    (c : Space) {r t : ℝ} (hr : 0 < r) (inc : ∀ i, ball (p i) r ⊆ ball c t)
    (hd : Pairwise fun i j => Disjoint (ball (p i) r) (ball (p j) r)) :
    volume.real (⋃ i, ball (p i) r) / volume.real (ball c t)
      < π / √18 * (1 / (1 + 1 / (500 * (N:ℝ)^(1/3:ℝ)))) ∧
    π / √18 * (1 / (1 + 1 / (500 * (N:ℝ)^(1/3:ℝ)))) < π / √18 := by
  have hc (i) : closedBall (p i) r ⊆ closedBall c t := by
    rw [← closure_ball _ hr.ne']
    exact closure_minimal ((inc i).trans ball_subset_closedBall) isClosed_closedBall
  have h := theorem12 N hn p c r t hr hc (by simpa only [interior_closedBall _ hr.ne'] using hd)
  have he : volume.real (⋃ i, ball (p i) r) = volume.real (⋃ i, closedBall (p i) r) := by
    rw [measureReal_iUnion_fintype (f := fun i => ball (p i) r) hd
      (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne),union_volume hr hd]
    simp [ball_volume _ hr]
  rw [he,show volume.real (ball c t) = volume.real (closedBall c t) by
    rw [measureReal_def,measureReal_def,Measure.addHaar_closedBall_eq_addHaar_ball]]
  exact h

end Oler

end
end
