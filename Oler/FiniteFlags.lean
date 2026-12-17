module

public import Oler.Flags

/-! A line of the ordinary face has at most one endpoint for each
specified fourth label. Counting flags only bounds the number of
records. The final score counts the unordered records themselves. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Oler.Edge
open Set

theorem plane_identity (u v w x : Plane) :
    det u v * ⟪w,x⟫ = det w v * ⟪u,x⟫ + det u w * ⟪v,x⟫ := by
  simp [det,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply]
  ring

theorem orthogonal_plane {u v w x : Plane} (hu : 0 < ‖u‖) (hv : 0 < ‖v‖)
    (huv : ⟪u,v⟫ = 0) (hwv : ⟪w,v⟫ = 0) (hux : ⟪u,x⟫ = 0) : ⟪w,x⟫ = 0 := by
  have hdet : det u v ≠ 0 := by
    have h := lagrange u u v
    rw [huv,real_inner_self_eq_norm_sq] at h
    intro he
    rw [he] at h
    linarith only [h,mul_pos (pow_pos hu 2) (pow_pos hv 2)]
  have hh := plane_identity u v w v
  rw [huv,hwv,real_inner_self_eq_norm_sq,mul_zero,mul_zero,zero_add] at hh
  have ht := (mul_eq_zero.mp hh.symm).resolve_right (pow_pos hv 2).ne'
  have hl := plane_identity u v w x
  rw [ht,hux,mul_zero,zero_mul,add_zero] at hl
  exact (mul_eq_zero.mp hl).resolve_left hdet

variable (e : Edge)

theorem same_line {p : Point} {y z : Plane} (hy : e.tight p y) (hz : e.tight p z) :
    ⟪p.2,y-z⟫ = 0 := by
  rw [tight_iff] at hy hz
  unfold slack at hy hz
  rw [inner_sub_right]; linarith only [hy,hz]

theorem flag_unique {X : Set Point} (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    {p q : Point} {y z : Plane} (hy : e.flag X p q y) (hz : e.flag X p q z) : y = z := by
  by_contra hne
  obtain ⟨hp,hq,hqp,_,hpy,hqy⟩ := hy
  obtain ⟨_,_,_,_,hpz,hqz⟩ := hz
  have h := orthogonal_plane hp.transverse (norm_sub_pos_iff.mpr hne)
    (e.same_line hpy hpz) (e.same_line hqy hqz) (e.same_line hpy hp.touch)
  have hs := e.foot_strict hx hl hr hp hq hqp.symm
  rw [inner_sub_right] at h
  rw [tight_iff] at hqy
  unfold slack at hs hqy
  linarith only [hs,hqy,h]

def emitted (X : Set Point) (p q : Point) : Set Record :=
  {r | ∃ w, e.flag X p q w ∧
    ((‖w‖ < e.m ∧ r = ({p,q},w)) ∨
     (e.m ≤ ‖w‖ ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ‖e.along p w t‖ = e.m ∧ r = ({p},e.along p w t)))}

theorem emitted_unique {X : Set Point} (hx : Packing X) (hl : e.left ∈ X) (hr : e.right ∈ X)
    (p q : Point) : (e.emitted X p q).Subsingleton := by
  rintro a ⟨w,hw,h⟩ b ⟨z,hz,h'⟩
  obtain rfl := e.flag_unique hx hl hr hw hz
  rcases h with ⟨hi,rfl⟩|⟨he,s,hs,_,hs',rfl⟩ <;>
    rcases h' with ⟨hj,rfl⟩|⟨hf,t,ht,_,ht',rfl⟩
  · rfl
  · exact (hi.not_ge hf).elim
  · exact (hj.not_ge he).elim
  · rw [e.along_unique hw.1 hw.2.2.2.2.1 hs ht hs' ht']

theorem records_finite {X : Set Point} (hx : Saturated X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) : (e.records X).Finite := by
  let A := {p | p ∈ X ∧ d2 p (0,0) ≤ 5^2}
  have ha : A.Finite := local_finite hx.1 (0,0) 5
  have hf : (⋃ p ∈ A, ⋃ q ∈ A, e.emitted X p q).Finite :=
    ha.biUnion fun p _ => ha.biUnion fun q _ => (e.emitted_unique hx.1 hl hr p q).finite
  refine hf.subset ?_
  rintro a ⟨p,q,w,h,h'⟩
  have hw : ‖w‖ < 2 := lt_trans (e.ordinary_bound hx h.2.2.2.1) (by norm_num)
  have hp := e.near_slack hw ((e.tight_iff p w).mp h.2.2.2.2.1).le
  have hq := e.near_slack hw ((e.tight_iff q w).mp h.2.2.2.2.2).le
  exact mem_iUnion₂.mpr ⟨p,⟨h.1.extra.1,hp⟩,mem_iUnion₂.mpr
    ⟨q,⟨h.2.1.1,hq⟩,w,h,h'⟩⟩

theorem core_finite {X : Set Point} (hx : Packing X) (hl : e.left ∈ X)
    (hr : e.right ∈ X) : (e.core X).Finite := by
  obtain ⟨Y,hy,hyl,hyr,_,he⟩ := e.protect_flags X hx hl hr
  rw [he]
  exact e.records_finite hy hyl hyr

/-- The normalized radius test in (9.4), retaining the strict cutoff. -/
theorem radius_test {z : Plane} {h D : ℝ} (hD : 0 ≤ D)
    (hd : D^2 = e.a^2 + ‖z‖^2) (hle : h ≤ D) (hsmall : h < R → h = D) :
    (h < R ↔ D < R) ∧ (D < R ↔ ‖z‖ < e.m) := by
  have hr : 0 < R := by unfold R; linarith [rho_bounds.1]
  refine ⟨⟨fun hh => (hsmall hh).symm.trans_lt hh, fun he => hle.trans_lt he⟩,?_⟩
  constructor
  · intro h
    by_contra! ht
    nlinarith only [hd,e.radii,R_sq,pow_le_pow_left₀ e.mpos.le ht 2,
      mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hr hD)]
  · intro h
    by_contra! ht
    nlinarith only [hd,e.radii,R_sq,pow_le_pow_left₀ hr.le ht 2,
      mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg e.mpos (norm_nonneg z))]
end Oler.Edge
