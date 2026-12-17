module

public import Oler.Transport

/-! Eliminate ball windows entirely from the assumptions, given a coherent family of finite meshes. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Circular
open MeasureTheory Real Metric Set


open Local Edge Finset

theorem split_pack {Y : Finset Space} (hy : UnitSet Y) (hz : ∀ y ∈ Y, 0 ≤ level y) :
    ∃ a : HalfPacking, a.X = Y := by
  let P := Y.image Euclid.splitSpace
  let S := P.filter (fun p => p.1 < 1/2)
  let G := P.filter (fun p => 1/2 ≤ p.1)
  have he : S ∪ G = P := by
    ext p
    simp only [S,G,Finset.mem_union,mem_filter,← and_or_left,lt_or_ge,and_true]
  have hlow (p) (hp : p ∈ S) : 0 ≤ p.1 ∧ p.1 < 1/2 := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact ⟨hz x hx,h'⟩
  have hs : Packing ↑(S ∪ G : Finset Point) := by
    rw [he]
    intro p hp q hq hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hq
    rw [Euclid.split_sq]
    exact hy hx hy' (mt (congrArg _) hn)
  let a : HalfPacking := ⟨S,G,hlow,fun _ h => (mem_filter.mp h).2,hs⟩
  refine ⟨a,?_⟩
  change (S ∪ G).image loc = _
  rw [he]
  simp [P,Finset.image_image,Function.comp_def,loc]

theorem aligned_frame {K : Set Space} {r s : ℝ} {k : Round K r s} {x : Space} (p : k.Support x) :
    ∃ T : Space ≃ₗᵢ[ℝ] Space, ∀ y : Space, -p.n (T y) = level y := by
  obtain ⟨u,hu,hn⟩ := normal_vector (-p.n) (by rw [norm_neg,p.unit])
  let g := Tangent.make x hu
  refine ⟨g.T.symm,fun y => ?_⟩
  have h := g.T.inner_map_map (𝕜 := ℝ) (g.T.symm y) u
  rw [g.axis,g.T.apply_symm_apply,hn] at h
  have hy : ⟪y,loc (1,0)⟫ = level y := by
    obtain ⟨⟨a,b⟩,rfl⟩ := Euclid.splitSpace.symm.surjective y
    change ⟪loc (a,b),loc (1,0)⟫ = level (loc (a,b))
    rw [Rays.axis_inner,level_loc,mul_one]
  exact h.symm.trans hy

theorem regular_mono {Y n} {m : Mesh Y n} {B D : ℝ} (d : m.Regular B)
    (h : B ≤ D) : m.Regular D :=
  ⟨d.omega,d.theta,
    fun c p hp he => (d.sites c p hp he).trans (by linarith),
    fun c => (d.bulk c).trans (closedBall_subset_closedBall (by linarith)),
    fun c => (d.exposed c).trans (closedBall_subset_closedBall (by linarith)),
    fun c E he p hp => (d.ends c E he p hp).trans (by linarith),d.unique⟩


namespace Family
variable (D : Family) {K : Set Space} {r s t L : ℝ} {X : Finset Space}

theorem chart (k : Round K r s) (ht : 1 ≤ t) (hx : Fits K t X)
    (hl : 16*D.B ≤ L) {x} (hx' : x ∈ frontier K) (hg : k.deviation t L x ≤ 1/10) :
    Nonempty (BallChart k (D.core k.body ht hx) x D.B L (rimCoeff D.B)) := by
  have hb := D.large
  have ht' : 0 < t := by linarith
  obtain ⟨p⟩ := k.support_exists hx'
  obtain ⟨T,hT⟩ := aligned_frame p
  let f := shift (t • x) T
  let K' := f ⁻¹' dilate K t
  have hk' : Body K' := local_body k.body ht _ _
  have he : dilate K' 1 = K' := by simp [dilate]
  have ho (y) (hy : y ∈ K') : 0 ≤ level y := by
    rw [← hT]
    exact p.cap_outside ht' hy
  have hy : UnitSet (X.image f.symm) := unit_image hx.1 _
  have hy' : (↑(X.image f.symm) : Set Space) ⊆ K' := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    change f (f.symm z) ∈ dilate K t
    rw [f.apply_symm_apply]
    exact hx.2 hz
  obtain ⟨a,ha⟩ := split_pack hy (fun y h => ho y (hy' h))
  have hX : a.X.image f = X := by
    rw [ha,Finset.image_image]
    simp [Function.comp_def]
  have hfit : Fits K' 1 a.X :=
    ⟨original_pack a,by change (a.X : Set Space) ⊆ dilate K' 1; rw [he,ha];exact hy'⟩
  let c := D.core hk' (le_refl 1) hfit
  have hd : Depth c.innerSet D.B L := by
    refine core_depth c hb hl rfl ?_ ?_
    · rw [he]; exact ho
    intro y h h'
    rw [he]
    exact p.cap_inside hx' ht' (by linarith : 0 < L)
      (w := T y) (by rwa [T.norm_map]) (by rw [hT]; linarith)
  let g : PairData (a := a) c D.B L :=
    ⟨D.regular _ _,D.n a.Y,D.m a.Y a.packingY,D.cert _ _,D.regular _ _,D.mirror_marks a L⟩
  exact ⟨g.window hb hd,g.match_window hb hd hl,p,T,
    fun q => (hT _).trans (level_loc _),he,
    D.transport (hk := k.body) (ht := ht) (hx := hx) (hk' := hk') (ht' := le_refl 1)
      (hy := hfit) f (shift_volume _ _) he hX⟩

theorem charts (D : Family) : ChartConstruction := by
  intro r s hr hrs
  have hb := D.large
  have hu := unitVol_pos
  refine ⟨D.B,rimCoeff D.B,(16*D.B)^3,hb,by unfold rimCoeff; positivity,?_⟩
  intro K k t ht hT X hx
  have hB := zero_le_one.trans hb
  have hl : 16*D.B ≤ t^(1/3:ℝ) := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (16*D.B)^3) hT
      (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ 16*D.B)] at hh
    norm_num at hh
    exact hh
  refine ⟨D.core k.body ht hx,regular_mono (D.regular _ _) (by linarith),
    show 3*D.B ≤ 16*D.B/4 by linarith,hl,by linarith,?_⟩
  filter_upwards [on_frontier K] with x hx' hg
  exact D.chart k ht hx hl hx' hg

theorem balls (D : Family) : BallConstruction := balls_of_charts D.charts

theorem upper (D : Family) (r s : ℝ) (hr : 0 < r) (hs : r < s) :
    ∃ C, 0 ≤ C ∧ ∀ K, Body K → Roundness r s K → Upper K C powerRate :=
  uniform_from_balls D.balls r s hr hs

theorem theorem11 (D : Family) (hf : FacetConstruction) : Theorem11 :=
  theorem11_of_geometry D.balls hf

end Family
end Oler.Circular
