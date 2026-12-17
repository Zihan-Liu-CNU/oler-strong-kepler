module

public import Oler.FlatArea

/-! The concrete hypotheses for the large-scale estimate. The positive
and negative parts come from the signed interior cut. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open MeasureTheory Real Set

def lowerPatch (μ σ : Measure Space) (t L C : ℝ) : Prop :=
  ∀ᵐ y ∂σ, 0 < patchArea μ t L y ∧ area₀ t L ≤ C*patchArea μ t L y

def flat (μ σ : Measure Space) (t L C e : ℝ) (x : Space) : Prop :=
  ∀ᵐ y ∂σ, y ∈ nearby t L x →
    |patchArea μ t L y - area₀ t L| ≤ C*area₀ t L*rate L e

theorem inverse_error {μ σ : Measure Space} {t L C e : ℝ} {x : Space}
    (ht : 0 < t) (hl : 0 < L) (hc : 0 ≤ C) (he : 0 ≤ e)
    (h : lowerPatch μ σ t L C) (hf : flat μ σ t L C e x) :
    ∀ᵐ y ∂σ, y ∈ nearby t L x →
    |(patchArea μ t L y)⁻¹ - (area₀ t L)⁻¹| ≤ C^2*(area₀ t L)⁻¹*rate L e := by
  have ha : 0 < area₀ t L := by unfold area₀; positivity
  have hr : 0 ≤ rate L e := by unfold rate; positivity
  unfold lowerPatch at h
  unfold flat at hf
  exact (h.and hf).mono fun _ hh hy =>
    reciprocal ha hh.1.1 hc hr hh.1.2 (hh.2 hy)

/-- Inputs still needed for the ball-window argument. Patch areas are
measured on K, so the nominal area is pi L²/t². The local mass bound is
on balls of radius B. All estimates on the averaging kernel are derived. -/
structure BallData {K : Set Space} {r s : ℝ} (k : Round K r s) (t L : ℝ) (X : Finset Space) (C : ℝ) where
  core : CoreCut K t X
  B : ℝ
  small : 1 ≤ B
  large : B ≤ L
  bounded : B ≤ C
  localized : core.Localized B
  localMass : ∀ z, (core.pos + core.neg).real (nearby t B z) ≤ C
  bounds : ∀ᵐ x ∂surfaceMeasure K, k.deviation t L x ≤ 1/10 →
    ∃ w : Window, w.area ≤ π*L^2 ∧
      core.xi (nearby t L x) - w.charge + w.error
        ≤ C*(π*L^2)*rate L (k.deviation t L x)

def roughCoeff := 10 * (surfaceBudget 1 / π + 1)
def patchConstant (r s C : ℝ) :=
  max (max (C+5) (max roughCoeff (growth r s C))) (max (max (surfaceBudget s) (patchCoeff r s)) (devCoeff r s))

theorem rough_flat {K : Set Space} {σ : Measure Space} {t L e : ℝ} (hk : Body K)
    (ht : 0 < t) (hl : 0 < L) (he : 1/10 ≤ e) (x : Space) :
    flat (surfaceMeasure K) σ t L roughCoeff e x := by
  have h₁ : 0 ≤ area₀ t L := by unfold area₀; positivity
  have h₂ : 0 ≤ surfaceBudget 1 := surfaceBudget_nonneg _
  have hr : 1 ≤ 10 * rate L e := by unfold rate; linarith [one_div_pos.mpr hl]
  filter_upwards with y _
  have hh : 0 ≤ patchArea (surfaceMeasure K) t L y := measureReal_nonneg
  calc
    _ ≤ patchArea (surfaceMeasure K) t L y + area₀ t L := abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ surfaceBudget (L/t) + area₀ t L := add_le_add (patch_upper hk ht hl y) le_rfl
    _ = (surfaceBudget 1 / π + 1) * area₀ t L := by
      unfold surfaceBudget area₀
      field_simp
    _ ≤ _ := by
      unfold roughCoeff
      linarith only [mul_le_mul_of_nonneg_left hr
        (show 0 ≤ (surfaceBudget 1 / π + 1) * area₀ t L by positivity)]

theorem lowerPatch_of_near {K : Set Space} {r s t L B : ℝ} {σ : Measure Space}
    (hk : Body K) (hr : 0 < r) (hrs : r < s) (h : Roundness r s K)
    (ht : 0 < t) (hl : 0 < L) (hl' : L ≤ t) (hb : patchCoeff r s ≤ B)
    {U : ℝ} (hu : U ≤ L)
    (hn : ∀ᵐ y ∂σ, ∃ x ∈ frontier K, dist y (t • x) ≤ U/2) :
    lowerPatch (surfaceMeasure K) σ t L B := by
  filter_upwards [hn] with y hy
  obtain ⟨x,hx,hy⟩ := hy
  have he := patch_lower hk hr hrs h ht hl hl' hx (hy.trans (by gcongr))
  have hp : 0 < area₀ t L := by unfold area₀; positivity
  have ha : 0 < patchArea (surfaceMeasure K) t L y := by
    apply pos_of_mul_pos_right (hp.trans_le he)
    exact sq_nonneg _
  exact ⟨ha,he.trans (mul_le_mul_of_nonneg_right hb ha.le)⟩

theorem flat_mono {μ σ : Measure Space} {t L C D e : ℝ} {x : Space}
    (h : flat μ σ t L C e x) (hl : 0 < L) (he : 0 ≤ e) (hd : C ≤ D) :
    flat μ σ t L D e x := by
  filter_upwards [h] with y hy hm
  apply (hy hm).trans
  have ha : 0 ≤ area₀ t L := by unfold area₀; positivity
  have hr : 0 ≤ rate L e := by unfold rate; positivity
  gcongr

def BallData.witness {K : Set Space} {t L C : ℝ} {X : Finset Space}
    {r s : ℝ} {k : Round K r s} (d : BallData k t L X C) (ht : 0 < t) (hl : 0 < L) (hc : 0 ≤ C)
    (hl' : L ≤ t) :
    BoundaryWitness K t X (scaleFactor (patchConstant r s C) * scaleCost t L) := by
  have hr := k.pos
  have hrs := k.lt
  have hK : Roundness r s K := ⟨k.center,k.inner,k.outer⟩
  let D := patchConstant r s C
  have hc5 : C + 5 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hcd : C ≤ D := by linarith
  have hrough : roughCoeff ≤ D := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  have hgrowth : growth r s C ≤ D := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_left _ _))
  have hd := hc.trans hcd
  have ha₀ : max (surfaceBudget s) (patchCoeff r s) ≤ D :=
    (le_max_left _ _).trans (le_max_right _ _)
  have harea := (le_max_left _ _).trans ha₀
  have hpatch := (le_max_right _ _).trans ha₀
  have hdev : devCoeff r s ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hz := hK.choose_spec.2
  obtain ⟨fs,hs⟩ := area_of_body d.core.body (hr.trans hrs) hz
  let := d.core.fp
  let := d.core.fn
  let := fs
  obtain ⟨sp,sn⟩ := d.core.signs_near d.localized
  have lp := lowerPatch_of_near d.core.body hr hrs hK ht hl hl' hpatch d.large sp
  have ln := lowerPatch_of_near d.core.body hr hrs hK ht hl hl' hpatch d.large sn
  have hm : (∫ x, k.deviation t L x ∂surfaceMeasure K) ≤ D*L^2/t := (k.deviation_mean hl hl').trans (by gcongr)
  have hp : ∀ᵐ y ∂d.core.pos, 0 < patchArea (surfaceMeasure K) t L y :=
    Filter.Eventually.mono lp (fun _ hy => hy.1)
  have hn : ∀ᵐ y ∂d.core.neg, 0 < patchArea (surfaceMeasure K) t L y :=
    Filter.Eventually.mono ln (fun _ hy => hy.1)
  have ip := kernel_integrable hp
  have ineg := kernel_integrable hn
  obtain ⟨hi,ha⟩ := integrated_allowance ht hl hd (k.deviation_int t L) (hs.trans harea) hm
  refine ⟨d.core.pos,d.core.neg,d.core.fp,d.core.fn,fs,d.core.delta,d.core.delta_nonneg,d.core.cut,
    ballKernel (surfaceMeasure K) t L,ip,ineg,
    hp.mono (fun _ hy => normalize_ball hy),hn.mono (fun _ hy => normalize_ball hy),
    (fun x => allowance D t L (k.deviation t L x)),hi,?_,ha⟩
  filter_upwards [d.bounds,ip.prod_right_ae,ineg.prod_right_ae,on_frontier K] with x hw h₁ h₂ hx
  have he := k.deviation_nonneg ht.le L x
  have hv := quadratic_growth d.core.body hr hrs hK d.small d.large hl' hc
    (d.core.pos + d.core.neg) (ae_add_measure_iff.mpr ⟨sp,sn⟩) d.localMass x
  rw [measureReal_add_apply] at hv
  have fit (σ : Measure Space) (h' : ∀ᵐ y ∂σ, ∃ z ∈ frontier K, dist y (t • z) ≤ d.B/2) :
      flat (surfaceMeasure K) σ t L D (k.deviation t L x) x := by
    rcases le_total (k.deviation t L x) (1/10) with h'₁|h'₁
    · apply flat_mono _ hl he ((add_le_add d.bounded le_rfl).trans hc5)
      filter_upwards [h'] with y hy hy'
      obtain ⟨z,hz,hδ⟩ := hy
      exact k.flat_estimate hx (d.small.trans d.large) ht h'₁ hy' d.large hz hδ
    · exact flat_mono (rough_flat d.core.body ht hl h'₁ x) hl he hrough
  have ep := inverse_error ht hl hd he lp (fit _ sp)
  have en := inverse_error ht hl hd he ln (fit _ sn)
  rw [← d.core.jordan (F := nearby t L x) measurableSet_closedBall] at hw
  have hr' : 0 ≤ rate L (k.deviation t L x) := by unfold rate; positivity
  refine compare_ball ht hl hd he measureReal_nonneg (hv.trans (by gcongr))
    (sample_bounds h₁ ep).2 (sample_bounds h₂ en).1 ?_
  intro hg
  obtain ⟨w,ha',hw'⟩ := hw hg
  exact ⟨w,ha',hw'.trans (by gcongr)⟩

/-- The polytope argument uses a finite list of facet windows and
a remainder near edges and vertices. No smoothness is assumed. -/
structure Prisms (K : Set Space) (t : ℝ) (X : Finset Space) (C : ℝ) where
  n : ℕ
  w : Fin n → Window
  core : CoreCut K t X
  piece : Fin n → Set Space
  measurable : ∀ i, MeasurableSet (piece i)
  disjoint : Pairwise (Function.onFun Disjoint piece)
  matchXi : ∀ i, core.xi (piece i) ≤ (w i).charge
  rim : ℝ
  rimControl : core.xi (⋃ i, piece i)ᶜ ≤ rim
  area : (∑ i, (w i).area) ≤ S K * t^2
  edges : (∑ i, (w i).error) + rim ≤ C * t

theorem Prisms.cut {K : Set Space} {t C : ℝ} {X : Finset Space}
    (d : Prisms K t X C) :
    excess K t X + d.core.delta ≤ (∑ i, (d.w i).charge) + d.rim := by
  have hu : MeasurableSet (⋃ i, d.piece i) := MeasurableSet.iUnion d.measurable
  have hpart : d.core.xi (⋃ i, d.piece i) = ∑ i, d.core.xi (d.piece i) := by
    simpa only [Finset.mem_univ,Set.iUnion_true] using
      (VectorMeasure.of_biUnion_finset (v := d.core.xi) (s := Finset.univ) (f := d.piece)
        (fun _ _ _ _ hij => d.disjoint hij) (fun i _ => d.measurable i))
  have hr := d.rimControl
  rw [VectorMeasure.of_compl hu,hpart] at hr
  rw [d.core.interior_cut]
  linarith only [hr,Finset.sum_le_sum (s := Finset.univ) (fun i _ => d.matchXi i)]

theorem Prisms.estimate {K : Set Space} {t C : ℝ} {X : Finset Space}
    (d : Prisms K t X C) :
    excess K t X + d.core.delta + (∑ i, (d.w i).depth)/20 ≤ S K / √3 * t^2 + C*t := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (d.w i).signed)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hs
  have ha := div_le_div_of_nonneg_right d.area (by positivity : 0 ≤ √3)
  simp only [div_eq_mul_inv] at hs ha ⊢
  linarith only [d.cut,ha,d.edges,hs]

end Oler
