module

public import Oler.Seam
public import Oler.Reduction

/-! Ball estimates from geometric matching and two covers. Error estimates are conclusions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler
open MeasureTheory Real Metric Set


open Edge Local Local.Mesh

structure RoundMatch (w : Window) (B L M : ℝ) : Prop where
  original : w.matched.core.mesh.Regular B
  reflected : w.mesh.Regular B
  ball : w.matched.Z = closedBall 0 L
  area : w.area = π*L^2
  trimmed : ∀ p ∈ w.S, ‖p.2‖ ≤ L-2 → p ∈ w.P
  sub : w.matched.paired ⊆ w.matched.Z
  same : w.mesh.marked (w.matched.paired ∪ turn ⁻¹' w.matched.paired) =
    w.matched.upperPart + w.matched.upperPart.map turn
  coverX : RimCover B (M*L) (w.matched.Z \ w.matched.paired) w.matched.core.innerSet
  coverY : RimCover B (M*L)
    (Set.univ \ (w.matched.paired ∪ turn ⁻¹' w.matched.paired)) w.F

namespace RoundMatch
variable {w : Window} {B L M e : ℝ} (a : RoundMatch w B L M)
include a

theorem original_cost (hb : 0 ≤ B) : |w.matched.sideX| ≤ M*L*markCap B :=
  a.original.residual hb w.matched.core.fits.1 w.matched.core.certificate
    w.matched.core.inner_meas a.sub a.coverX

theorem reflected_cost (hb : 0 ≤ B) : |w.matched.sideY| ≤ M*L*markCap B := by
  have hu := a.reflected.residual hb w.packingY w.certificate w.measurable
    (Set.subset_univ _) a.coverY
  rw [marked_univ,a.same] at hu
  rw [Matched.sideY,sub_apply]
  exact hu

theorem padding (hl : 3 ≤ L) : w.paddedArea ≤ 3*π*L := by
  have hd : ∀ p ∈ w.P, dist p.2 0 ≤ L := by
    intro p hp
    have h := w.sites p hp
    rw [w.matched.cutSet,a.ball] at h
    rw [dist_zero_right]
    exact (proj_norm p).trans (by simpa only [mem_closedBall,dist_zero_right] using h.1)
  have hv := Diagram.spread_disk w.P (by linarith : 0 ≤ L) hd
  rw [Window.paddedArea,a.area]
  apply max_le (by have : 0 ≤ L := (by linarith); positivity)
  linarith only [hv,mul_le_mul_of_nonneg_left hl pi_pos.le,pi_pos]

theorem error (hb : 0 ≤ B) (hl : 3 ≤ L) (hm : 0 ≤ M) (he : 0 ≤ e)
    (hin : ∀ p, loc p ∈ w.matched.Z → e ≤ p.1 → loc p ∈ dilate w.matched.K w.matched.t) :
    w.error ≤ (M*markCap B + 20)*(π*L^2)*rate L e := by
  have hL : 0 < L := by linarith
  have hz := a.ball.subset
  have hgap := w.matched.gap_slab hL.le he hz hin
  have hr := w.matched.rim hl hz a.trimmed
  have hp : w.paddedArea / √3 ≤ 3*π*L := by
    rw [div_le_iff₀ (by positivity : 0 < √3)]
    apply (a.padding hl).trans
    exact le_mul_of_one_le_right (by positivity) (by
      nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3])
  have hu : rho * w.matched.gap ≤ 2*(2*e*(π*L^2)) :=
    mul_le_mul (by linarith [rho_bounds.2]) hgap measureReal_nonneg (by norm_num)
  have ht : (π*L^2)*rate L e = π*L + π*L^2*e := by unfold rate;field_simp
  have h₁ := mul_le_mul_of_nonneg_right pi_gt_three.le
    (mul_nonneg (mul_nonneg hm (markCap_nonneg B)) hL.le)
  have h₂ := mul_nonneg (mul_nonneg hm (markCap_nonneg B))
    (show 0 ≤ π*L^2*e by positivity)
  rw [mul_assoc _ (π*L^2),ht,Window.error,Window.seam,Matched.seam]
  linarith only [a.original_cost hb,a.reflected_cost hb,hp,hr,hu,h₁,h₂,
    mul_nonneg (mul_nonneg hm (markCap_nonneg B)) hL.le,
    show 0 ≤ π*L by positivity,show 0 ≤ π*L^2*e by positivity]
end RoundMatch

/-- The orthogonal map T takes local Euclidean coordinates into the original
frame. The entire cut measure, not a numerical upper bound, is transported. -/
structure BallChart {K : Set Space} {r s t : ℝ} {X : Finset Space}
    (k : Round K r s) (c : CoreCut K t X) (x : Space) (B L M : ℝ) where
  w : Window
  matched : RoundMatch w B L M
  support : k.Support x
  T : Space ≃ₗᵢ[ℝ] Space
  aligned : ∀ p, -support.n (T (loc p)) = p.1
  body : dilate w.matched.K w.matched.t = (fun y => t • x + T y) ⁻¹' dilate K t
  transport : c.xi = w.matched.core.xi.map (fun y => t • x + T y)

namespace BallChart
variable {K : Set Space} {r s t L B M : ℝ} {X : Finset Space}
    {k : Round K r s} {c : CoreCut K t X} {x : Space} (d : BallChart k c x B L M)

theorem charge : c.xi (nearby t L x) = d.w.charge := by
  have h : (fun y => t • x + d.T y) ⁻¹' nearby t L x = d.w.matched.Z := by
    rw [d.matched.ball]
    ext y
    simp [nearby,dist_eq_norm]
  rw [d.transport,VectorMeasure.map_apply _
    (show Measurable (fun y => t • x + d.T y) from (by fun_prop : Continuous _).measurable)
    (show MeasurableSet (nearby t L x) from measurableSet_closedBall),h]
  rfl

theorem compare (hx : x ∈ frontier K) (hb : 0 ≤ B) (hl : 3 ≤ L) (hm : 0 ≤ M) :
    c.xi (nearby t L x) - d.w.charge + d.w.error ≤
      (M*markCap B + 20)*(π*L^2)*rate L (k.deviation t L x) := by
  have ht : 0 < t := by linarith [c.scale]
  rw [d.charge,sub_self,zero_add]
  apply d.matched.error hb hl hm (k.deviation_nonneg ht.le L x)
  intro p hp he
  rw [d.body]
  apply d.support.cap_inside hx ht (by linarith : 0 < L)
  · rw [d.T.norm_map]
    rw [d.matched.ball,mem_closedBall,dist_zero_right] at hp
    linarith
  · rwa [d.aligned]
end BallChart

def matchConstant (B M : ℝ) := max (max (16*B) (CoreCut.cutCap (16*B))) (M*markCap B+20)

structure ChartData {K : Set Space} {r s : ℝ} (k : Round K r s) (t L : ℝ)
    (X : Finset Space) (B M : ℝ) where
  core : CoreCut K t X
  regular : core.mesh.Regular (16*B)
  depth : core.H ≤ 16*B/4
  scale : 16*B ≤ L
  radius : 3 ≤ L
  charts : ∀ᵐ x ∂surfaceMeasure K, k.deviation t L x ≤ 1/10 →
    Nonempty (BallChart k core x B L M)

def ChartData.toBallData {K : Set Space} {r s t L M B : ℝ} {k : Round K r s}
    {X : Finset Space} (d : ChartData k t L X B M) (hb : 1 ≤ B) (hm : 0 ≤ M) :
    BallData k t L X (matchConstant B M) := by
  have hB := zero_le_one.trans hb
  refine ⟨d.core,16*B,by linarith,d.scale,(le_max_left _ _).trans (le_max_left _ _),
    d.core.regular_support d.regular d.depth,
    fun z => (d.core.variation d.regular (by positivity) _).trans
      ((le_max_right _ _).trans (le_max_left _ _)),?_⟩
  filter_upwards [d.charts,on_frontier K] with x hx hk hg
  obtain ⟨g⟩ := hx hg
  refine ⟨g.w,g.matched.area.le,(g.compare hk hB d.radius hm).trans ?_⟩
  have hL := zero_lt_one.trans_le ((show 1 ≤ 16*B by linarith).trans d.scale)
  have he := k.deviation_nonneg (zero_le_one.trans d.core.scale) L x
  have hr : 0 ≤ rate L (k.deviation t L x) := by unfold rate; positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right _ _) (by positivity)) hr

def ChartConstruction : Prop :=
  ∀ r s : ℝ, 0 < r → r < s → ∃ B M T : ℝ, 1 ≤ B ∧ 0 ≤ M ∧
    ∀ K, ∀ k : Round K r s, ∀ t : ℝ, 1 ≤ t → T ≤ t →
      ∀ X, Fits K t X → Nonempty (ChartData k t (t^(1/3:ℝ)) X B M)

theorem balls_of_charts (h : ChartConstruction) : BallConstruction := by
  intro r s hr hrs
  obtain ⟨B,M,T,hb,hm,h⟩ := h r s hr hrs
  refine ⟨matchConstant B M,T,(show 0 ≤ 16*B by linarith).trans
    ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro K k t ht hT X hx
  obtain ⟨d⟩ := h K k t ht hT X hx
  exact ⟨d.toBallData hb hm⟩

theorem theorem11_of_charts (h : ChartConstruction) (f : FacetConstruction) : Theorem11 :=
  theorem11_of_geometry (balls_of_charts h) f

end Oler
