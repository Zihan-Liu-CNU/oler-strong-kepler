module

public import Oler.Annulus
public import Oler.Cutoff
public import Oler.AngleBudget
public import Kepler.Text.Packing.CountSpheres.Defs

/-! Exact conversion of distances, weights, critical thresholds and the local annulus sum to Kepler's conventions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.KeplerLink
open MeasureTheory Real Metric Set


open Kepler.Text

def twice (p : Space) : Space := (2:ℝ) • p
theorem twice_inj : Function.Injective twice := by
  intro p q he
  exact smul_right_injective Space (by norm_num : (2:ℝ) ≠ 0) he

theorem twice_norm (p : Space) : ‖twice p‖ = 2*‖p‖ := by
  simp [twice,norm_smul]

theorem scaled_packing {A : Finset Space} (h : UnitSet A) : Kepler.Packing ↑(A.image twice) := by
  intro u hu v hv hd
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
  by_contra hn
  have ht : 1 ≤ ‖x-y‖^2 := h hx hy (mt (congrArg twice) hn)
  rw [dist_eq_norm,twice,twice,← smul_sub,← twice,twice_norm] at hd
  nlinarith [norm_nonneg (x-y)]

theorem cutoff : Kepler.Text.h0 = 63/50 := by norm_num [h0]

theorem weight_eq (x : ℝ) : lmfun x = kiss x := by
  rw [lmfun,cutoff,kiss,show (63:ℝ)/50-1 = 13/50 by norm_num]
  split
  · exact (max_eq_right (by linarith)).symm
  · exact (max_eq_left (by linarith)).symm

theorem quartic_eq (x : ℝ) : marchalQuartic x = Marchal.quartic x := by
  unfold marchalQuartic Marchal.quartic Marchal.denom hplus Bump.hi rho
  norm_num

theorem critical_eq : Kepler.Text.hminus = Marchal.hminus := by
  unfold Kepler.Text.hminus Marchal.hminus
  congr 1
  ext x
  rw [Marchal.root,quartic_eq,weight_eq]
  norm_num

theorem scaled_shell {A : Finset Space} (hs : Rays.shell A 0) :
    (A.image twice : Set Space) ⊆ ballAnnulus := by
  intro u hu
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
  have ht := hs p hp
  rw [sub_zero] at ht
  have hn : 2 ≤ ‖twice p‖ := by rw [twice_norm]; linarith [ht.1]
  exact (ckq_in_ball_annulus _).mpr ⟨hn,by rw [twice_norm,cutoff]; linarith [ht.2],
    norm_pos_iff.mp (by linarith)⟩

theorem summand (p : Space) : lmfun (hl [0,twice p]) = kiss ‖p‖ := by
  rw [cs_hl_center,twice_norm,weight_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem local_eq (A : Finset Space) :
    localAnnulusInequality ↑(A.image twice) ↔ (∑ p ∈ A, kiss ‖p‖) ≤ 12 := by
  rw [localAnnulusInequality,setSum,dite_eq_left (A.image twice).finite_toSet,
    Finset.finite_toSet_toFinset,Finset.sum_image twice_inj.injOn]
  simp only [summand]

end Oler.KeplerLink
