module

public import Oler.Side

/-! Recover the three- and four-center data from flags of the ordinary
face. At a circle point, each side is counted with its own label. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Oler.Edge
open Set Filter Topology Metric
variable (e : Edge)

def along (p : Point) (z : Plane) (t : ℝ) := e.foot p + t • (z-e.foot p)
theorem along_continuous (p : Point) (z : Plane) : Continuous (e.along p z) := by
  unfold along; fun_prop

theorem along_tight {X : Set Point} {p : Point} (hp : e.Regular X p)
    {z : Plane} (hz : e.tight p z) (t : ℝ) : e.tight p (e.along p z t) := by
  have hf := hp.touch
  rw [tight_iff] at hz hf ⊢
  unfold slack at *
  rw [along,inner_add_right,inner_smul_right,inner_sub_right]
  linarith only [hf,congrArg (fun x : ℝ => t*x) hz,congrArg (fun x : ℝ => t*x) hf]

theorem along_sq {X : Set Point} {p : Point} (hp : e.Regular X p)
    {z : Plane} (hz : e.tight p z) (t : ℝ) :
    ‖e.along p z t‖^2 = ‖e.foot p‖^2 + t^2*‖z-e.foot p‖^2 := by
  rw [e.pythagoras hp.touch (e.along_tight hp hz t),along,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem along_unique {X : Set Point} {p : Point} (hp : e.Regular X p)
    {z : Plane} (hz : e.tight p z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h₁ : ‖e.along p z s‖ = e.m) (h₂ : ‖e.along p z t‖ = e.m) : s = t := by
  have h : ‖e.along p z s‖^2 = ‖e.along p z t‖^2 := by rw [h₁,h₂]
  rw [along_sq e hp hz,along_sq e hp hz] at h
  have hn : z ≠ e.foot p := by
    intro he
    simp [he,along] at h₁
    exact hp.inside.ne h₁
  exact (sq_eq_sq₀ hs ht).mp (mul_right_cancel₀ (pow_ne_zero 2
    (norm_sub_pos_iff.mpr hn).ne') (add_left_cancel h))

theorem last_point {X : Set Point} (hx : Saturated X) {p : Point} (hp : e.Regular X p)
    {z : Plane} (hz : z ∈ e.ordinary X) (ht : e.tight p z) (hne : z ≠ e.foot p) :
    ∃ t : ℝ, 1 ≤ t ∧ e.along p z t ∈ e.ordinary X ∧
      ∃ q, e.extra X q ∧ q ≠ p ∧ e.tight q (e.along p z t) := by
  let f := e.along p z
  let L := 3 / ‖z-e.foot p‖
  have hpos := norm_sub_pos_iff.mpr hne
  have hbound (t : ℝ) (ht : 1 ≤ t) (hy : f t ∈ e.ordinary X) : t ≤ L := by
    have hb := e.ordinary_bound hx hy
    have ha : ‖f t - e.foot p‖ ≤ ‖f t‖ + ‖e.foot p‖ := norm_sub_le _ _
    rw [show f t - e.foot p = t • (z-e.foot p) by simp [f,along],
      norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t)] at ha
    exact (le_div_iff₀ hpos).mpr (by linarith [hp.inside,e.m_le])
  have h1 : f 1 ∈ e.ordinary X := by simpa [f,along,add_comm] using hz
  have hm := isCompact_Icc (a := (1:ℝ)) (b := L) |>.inter_right
    ((e.ordinary_closed X).preimage (e.along_continuous p z))
  obtain ⟨t,⟨⟨ht₁,_⟩,hft⟩,hmax⟩ := hm.exists_isMaxOn
    ⟨1,⟨le_rfl,hbound 1 le_rfl h1⟩,h1⟩ (continuousOn_id)
  change f t ∈ e.ordinary X at hft
  refine ⟨t,ht₁,hft,?_⟩
  by_contra! hn
  have he : ∀ᶠ s in 𝓝 t, f s ∈ e.ordinary X := by
    refine e.open_side hx.1 (e.along_continuous p z)
      (lt_trans (e.ordinary_bound hx hft) (by norm_num)) (e.along_tight hp ht) ?_
    intro q hq hqp
    exact lt_of_le_of_ne (hft _ hq.1) fun hh => hn q hq hqp ((e.tight_iff _ _).mpr hh.symm)
  obtain ⟨s,hs,hfs⟩ := ((frequently_gt_nhds t).and_eventually he).exists
  have hs' := ht₁.trans hs.le
  exact hs.not_ge (hmax (a := s) ⟨⟨hs',hbound s hs' hfs⟩,hfs⟩)

/-- The untruncated flag consists of the third and fourth centers and
a common endpoint. The third bisector passes inside the cutoff. -/
def flag (X : Set Point) (p q : Point) (w : Plane) : Prop :=
  e.Regular X p ∧ e.extra X q ∧ q ≠ p ∧ w ∈ e.ordinary X ∧ e.tight p w ∧ e.tight q w

def records (X : Set Point) : Set Record :=
  {r | ∃ p q w, e.flag X p q w ∧
    ((‖w‖ < e.m ∧ r = ({p,q},w)) ∨
     (e.m ≤ ‖w‖ ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ‖e.along p w t‖ = e.m ∧ r = ({p},e.along p w t)))}

theorem records_sub {X : Set Point} (hX : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) : e.records X ⊆ e.core X := by
  rintro r ⟨p,q,w,⟨hp,hq,hne,hw,hp',hq'⟩,⟨hi,rfl⟩|⟨_,t,ht,ht',hz,rfl⟩⟩
  · exact ⟨(e.face_iff _ _).mpr ⟨hi.le,hw⟩, Or.inr ⟨hi,p,hp.extra.1,q,hq.1,
      hp.extra.2.1,hp.extra.2.2,hq.2.1,hq.2.2,hne.symm,rfl,hp',hq'⟩⟩
  · have hf := e.regular_face hX hl hr hp
    have ha : e.along p w t ∈ e.face X :=
      (e.face_iff _ _).mpr ⟨hz.le,e.ordinary_between ((e.face_iff _ _).mp hf).2 hw ht ht'⟩
    have ht'' := e.along_tight hp hp' t
    have hne' : e.foot p ≠ e.along p w t := by
      intro he; exact hp.inside.ne ((congrArg norm he).trans hz)
    have hlabel : p ∈ e.labels X := ⟨hp.extra.1,hp.extra.2.1,hp.extra.2.2,e.foot p,hf,
      e.along p w t,ha,hne',hp.touch,ht''⟩
    exact ⟨ha,Or.inl ⟨hz,p,hlabel,rfl,ht''⟩⟩

theorem records_eq {X : Set Point} (hX : Saturated X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) : e.records X = e.core X := by
  refine Set.Subset.antisymm (e.records_sub hX.1 hl hr) ?_
  rintro ⟨S,z⟩ ⟨hf, ⟨hz,p,hp,he,ht⟩|⟨hz,p,hp,q,hq,hpl,hpr,hql,hqr,hne,he,ht,hu⟩⟩
  · change S = {p} at he
    change ‖z‖ = e.m at hz
    subst S
    have hreg := e.regular_of_cut hX.1 hl hr ⟨hp.1,hp.2.1,hp.2.2.1⟩
      (e.label_active hX.1 hl hr hp)
    have hne : z ≠ e.foot p := by intro h; rw [h] at hz; exact hreg.inside.ne hz
    obtain ⟨t,h1,h2,q,h3,h4,h5⟩ :=
      e.last_point hX hreg ((e.face_iff _ _).mp hf).2 ht hne
    have hpos : 0 < t := by linarith
    have hge : e.m ≤ ‖e.along p z t‖ := by
      have hs := e.along_sq hreg ht t
      have hy := e.pythagoras hreg.touch ht
      rw [hz] at hy
      nlinarith only [hs,hy,e.mpos,norm_nonneg (e.along p z t),
        mul_le_mul_of_nonneg_right (show 1 ≤ t^2 by nlinarith) (sq_nonneg ‖z-e.foot p‖)]
    have hback : e.along p (e.along p z t) t⁻¹ = z := by
      rw [along,along,add_sub_cancel_left,inv_smul_smul₀ hpos.ne',add_comm,sub_add_cancel]
    refine ⟨p,q,e.along p z t,⟨hreg,h3,h4,h2,e.along_tight hreg ht t,h5⟩,
      Or.inr ⟨hge,t⁻¹,by positivity,inv_le_one_of_one_le₀ h1,?_,?_⟩⟩
    · rw [hback,hz]
    · rw [hback]
  · change S = {p,q} at he
    subst S
    have hreg := e.regular_of_cut hX.1 hl hr ⟨hp,hpl,hpr⟩
      (e.interior_active hX.1 hl hr hp hpl hpr hz ht)
    exact ⟨p,q,z,⟨hreg,⟨hq,hql,hqr⟩,hne.symm,((e.face_iff _ _).mp hf).2,ht,hu⟩,
      Or.inl ⟨hz,rfl⟩⟩

theorem protect_flags (X : Set Point) (hX : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X) :
    ∃ Y, Saturated Y ∧ e.left ∈ Y ∧ e.right ∈ Y ∧
      e.face X = e.face Y ∧ e.core X = e.records Y := by
  obtain ⟨Y,hy,hyl,hyr,hf,hc⟩ := e.protect_core X hX hl hr
  exact ⟨Y,hy,hyl,hyr,hf,hc.trans (e.records_eq hy hyl hyr).symm⟩
end Oler.Edge
