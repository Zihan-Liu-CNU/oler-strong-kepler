module

public import Oler.PowerMatch
public import Oler.Cone

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Finset Edge
namespace Axial
abbrev L (e : Edge) := loc e.left
abbrev H (e : Edge) := loc e.right
abbrev K (e : Edge) (Y : Finset Space) := region Y {L e,H e}
def C (e : Edge) (Y : Finset Space) : Set Plane :=
  {y | ∀ p ∈ Y, R ≤ dist (loc (0,(e.m/‖y‖) • y)) p}
structure Good (e : Edge) (Y : Finset Space) : Prop where
  unit : UnitSet Y
  pair : Valid Y (two (L e) (H e))
variable {Y : Finset Space} {e : Edge} {u : ℝ} {y : Plane}
theorem ap (e : Edge) : 0 < e.a := by linarith [e.amin]
theorem ne (e : Edge) : L e ≠ H e := by
  intro he
  have hh := congrArg Prod.fst (loc_inj he)
  change -e.a = e.a at hh
  linarith [ap e]

theorem la (x u : ℝ) (y r : Plane) :
    loc (x,y) + loc (u,r) = loc (x+u,y+r) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem ls (x u : ℝ) (y r : Plane) :
    loc (x,y) - loc (u,r) = loc (x-u,y-r) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem lm (b u : ℝ) (y : Plane) :
    b • loc (u,y) = loc (b*u,b • y) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem weights_eq (e : Edge) (b d u : ℝ) (r y : Plane) :
    b • (L e-loc (0,r)) + d • (H e-loc (0,r)) = loc (u,y)-loc (0,r) ↔
    u = e.a*(d-b) ∧ y = (1-(b+d)) • r := by
  simp only [L,H,left,right,ls,lm,la,loc_inj.eq_iff,Prod.mk.injEq,sub_zero,zero_sub]
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨by linarith only [hx],by rw [← sub_add_cancel y r,← hy]; module⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨by ring,by module⟩

theorem bisector (e : Edge) (z : Space) (he : ‖L e-z‖^2 = ‖H e-z‖^2) :
    ∃ r : Plane, z = loc (0,r) := by
  obtain ⟨⟨x,r⟩,rfl⟩ := Euclid.splitSpace.symm.surjective z
  change ‖loc (-e.a,0)-loc (x,r)‖^2 = ‖loc (e.a,0)-loc (x,r)‖^2 at he
  simp only [loc_sq,d2] at he
  have hz : e.a*x = 0 := by linarith only [he]
  rw [(mul_eq_zero.mp hz).resolve_left (ap e).ne']
  exact ⟨r,rfl⟩

theorem radial (e : Edge) (r : Plane) : ‖L e-loc (0,r)‖^2 = e.a^2 + ‖r‖^2 ∧
    ‖H e-loc (0,r)‖^2 = e.a^2 + ‖r‖^2 := by
  simp [L,H,left,right,loc_sq,d2]

end Axial

end Oler.Power
