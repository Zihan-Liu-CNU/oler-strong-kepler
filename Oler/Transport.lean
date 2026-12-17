module

public import Oler.Family

/-! Transport of both the body and signed cut into an inward normal frame. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Circular
open MeasureTheory Real Metric Set


open Local Edge Finset
variable {K : Set Space} {t : ℝ} {X : Finset Space}

def shift (v : Space) (T : Space ≃ₗᵢ[ℝ] Space) : Space ≃ᵢ Space :=
  T.toIsometryEquiv.trans (IsometryEquiv.addLeft v)

theorem shift_volume (v : Space) (T : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving (shift v T) volume volume :=
  (measurePreserving_add_left volume v).comp T.measurePreserving

theorem local_body (hk : Body K) (ht : 1 ≤ t) (v : Space) (T : Space ≃ₗᵢ[ℝ] Space) :
    Body ((shift v T) ⁻¹' dilate K t) := by
  let f := (shift v T).toHomeomorph
  have ht' : t ≠ 0 := by linarith
  have hd : Body (dilate K t) := by
    refine ⟨hk.1.image (by fun_prop),hk.2.1.smul t,?_⟩
    let g : Space ≃ₜ Space := Homeomorph.smulOfNeZero t ht'
    change (interior (g '' K)).Nonempty
    rw [← g.image_interior]
    exact hk.2.2.image _
  refine ⟨f.isCompact_preimage.mpr hd.1,?_,?_⟩
  · intro p hp q hq a b ha hb hab
    have h := hd.2.1 hp hq ha hb hab
    change v + T (a • p + b • q) ∈ dilate K t
    change a • (v + T p) + b • (v + T q) ∈ dilate K t at h
    rw [map_add,map_smul,map_smul,show v+(a • T p+b • T q) =
      a • (v + T p) + b • (v + T q) by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]]
    exact h
  · change (interior (f ⁻¹' dilate K t)).Nonempty
    rw [← f.preimage_interior]
    obtain ⟨x,hx⟩ := hd.2.2
    exact ⟨f.symm x,by simpa using hx⟩

theorem height_transport (f : Space ≃ᵢ Space) (x : Space) (A : Set Space) :
    infDist x (f ⁻¹' A) = infDist (f x) A := by
  let g : ↥(f ⁻¹' A) ≃ ↥A := {
    toFun := fun y => ⟨f y,y.2⟩
    invFun := fun y => ⟨f.symm y,by simp⟩
    left_inv := fun y => Subtype.ext (f.symm_apply_apply _)
    right_inv := fun y => Subtype.ext (f.apply_symm_apply _) }
  rw [infDist_eq_iInf,infDist_eq_iInf,← g.iInf_comp]
  exact iInf_congr fun y => (f.dist_eq x y).symm

theorem count_image (Y : Finset Space) (f : Space ≃ᵢ Space)
    {A : Set Space} (ha : MeasurableSet A) :
    count (Y.image f) A = count Y (f ⁻¹' A) := by
  rw [count,count,sums,sums,sum_image f.injective.injOn]
  refine sum_congr rfl fun p _ => ?_
  rw [atom_eval _ ha,atom_eval _ (f.continuous.measurable ha)]
  simp

namespace Family
variable (D : Family)

def core (hk : Body K) (ht : 1 ≤ t) (hx : Fits K t X) : CoreCut K t X where
  body := hk
  fits := hx
  scale := ht
  H := 3*D.B
  positive := by linarith [D.large]
  n := D.n X
  mesh := D.m X hx.1
  certificate := D.cert _ _

theorem transport {K' : Set Space} {t' : ℝ} {Y : Finset Space}
    {hk : Body K} {ht : 1 ≤ t} {hx : Fits K t X}
    {hk' : Body K'} {ht' : 1 ≤ t'} {hy : Fits K' t' Y}
    (f : Space ≃ᵢ Space) (hf : MeasurePreserving f volume volume)
    (hd : dilate K' t' = f ⁻¹' dilate K t) (he : Y.image f = X) :
    (D.core hk ht hx).xi = (D.core hk' ht' hy).xi.map f := by
  let c := D.core hk ht hx
  let d := D.core hk' ht' hy
  have hi : d.innerSet = f ⁻¹' c.innerSet := by
    ext y
    rw [CoreCut.innerSet,hd,show frontier (f ⁻¹' dilate K t) = f ⁻¹' frontier (dilate K t) from (f.toHomeomorph.preimage_frontier _).symm]
    change (f y ∈ dilate K t ∧ 3*D.B ≤ infDist y (f ⁻¹' frontier (dilate K t))) ↔ _
    rw [height_transport]
    rfl
  have hs : d.shell = f ⁻¹' c.shell := by rw [CoreCut.shell,hd,hi];rfl
  apply VectorMeasure.ext
  intro F hF
  have hm : c.mesh.marked F = (d.mesh.marked (f ⁻¹' F)).map f :=
    D.natural hy.1 hx.1 f he F
  have hv : count X (F ∩ c.shell) = count Y (f ⁻¹' (F ∩ c.shell)) :=
    (congrArg (fun W => count W (F ∩ c.shell)) he.symm).trans (count_image Y f (hF.inter c.shell_meas))
  rw [VectorMeasure.map_apply _ hf.measurable hF,c.xi_marked hF,
    d.xi_marked (hf.measurable hF),hs,hi,hm,VectorMeasure.map_apply _ hf.measurable c.inner_meas,
    hv,← hf.measureReal_preimage (hF.inter c.shell_meas).nullMeasurableSet]
  rfl
end Family
end Oler.Circular
