module

public import Oler.Crossings

/-! The twin is constructed from the geometric upper region, including atoms on its boundary. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Circular
open MeasureTheory Real Metric Set


open Edge Local Local.Mesh Finset

theorem level_continuous : Continuous level := by
  apply (show LipschitzWith 1 level from ?_).continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using level_lip x y

def upper (L : ℝ) := closedBall (0:Space) L ∩ {x | 0 ≤ level x}

theorem upper_meas (L : ℝ) : MeasurableSet (upper L) :=
  measurableSet_closedBall.inter (isClosed_le continuous_const level_continuous).measurableSet

theorem upper_supported {Y n} {m : Mesh Y n} {B L : ℝ} (hb : 1 ≤ B)
    (d : m.Regular B) (hc : m.Certificate) :
    (m.marked (pairing B L)).restrict (upper L) = m.marked (pairing B L) := by
  have hB := zero_le_one.trans hb
  apply VectorMeasure.ext
  intro F hf
  have hu := upper_meas L
  have h (x : Space) (ν : SM) (hν : ν.restrict (closedBall x (B/4)) = ν) :
      (@ite SM (x ∈ pairing B L) (Classical.propDecidable _) ν 0) (F ∩ upper L) =
      (@ite SM (x ∈ pairing B L) (Classical.propDecidable _) ν 0) F := by
    split
    · rename_i hx
      have hs : closedBall x (B/4) ⊆ upper L := by
        intro y hy
        have ht := abs_le.mp ((level_lip y x).trans hy)
        rw [mem_closedBall,dist_eq_norm] at hy
        refine ⟨?_,show 0 ≤ level y by linarith [hx.2]⟩
        rw [mem_closedBall,dist_zero_right]
        linarith [hx.1,norm_sub_norm_le y x]
      have ha : MeasurableSet (closedBall x (B/4)) := measurableSet_closedBall
      rw [← hν,VectorMeasure.restrict_apply _ ha (hf.inter hu),VectorMeasure.restrict_apply _ ha hf,
        Set.inter_assoc,Set.inter_eq_self_of_subset_right hs]
    · simp
  rw [VectorMeasure.restrict_apply _ hu hf,marked,add_apply,add_apply,sums,sums,sums,sums]
  exact congrArg₂ (· + ·)
    (sum_congr rfl (fun c _ => h _ _ (d.cell_local hB c)))
    (sum_congr rfl (fun E _ => h _ _ (d.edge_local hB hc E)))

theorem turn_cut (A : Set Space) (L : ℝ) (x : Space) : turn x ∈ cut A L ↔ x ∈ cut A L := by
  simp only [cut,Set.mem_sdiff,mem_closedBall,dist_zero_right,norm_turn,Set.mem_union,
    Set.mem_preimage,turn_turn,or_comm]

def makeTwin {Y n} {m : Mesh Y n} {B L : ℝ} {A : Set Space} (hb : 1 ≤ B)
    (d : m.Regular B) (hc : m.Certificate) (hd : Depth A B L) :
    Twin (m.marked (pairing B L)) A (cut A L) := by
  have h (x) (hx : x ∈ upper L) : x ∈ cut A L ↔ x ∉ A := by
    have hn : turn x ∉ A := by
      intro hm
      have hu := hd.above _ hm
      rw [level_turn] at hu
      linarith [show 0 ≤ level x from hx.2]
    simp [cut,hx.1,hn]
  exact ⟨upper L,upper_meas L,upper_supported hb d hc,h,
    fun x hx => (turn_cut A L x).trans (h x hx)⟩

theorem level_le_norm (x : Space) : |level x| ≤ ‖x‖ := by
  have h₀ : level 0 = 0 := by simp [level,Euclid.splitSpace]
  simpa [h₀] using level_lip x 0

theorem cut_mem {B L : ℝ} {A : Set Space} (hd : Depth A B L) {x : Space}
    (h : ‖x‖ ≤ L) (hv : |level x| < 2*B) : x ∈ cut A L := by
  refine ⟨by rwa [mem_closedBall,dist_zero_right],?_⟩
  rintro (hh|hh)
  · linarith [hd.above x hh,abs_lt.mp hv]
  · have ht := hd.above (turn x) hh
    rw [level_turn] at ht
    linarith [abs_lt.mp hv]

theorem loc_norm (p : Point) : ‖loc p‖ ≤ |p.1| + ‖p.2‖ := by
  have h₀ : loc (0,0) = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have h := loc_sq p (0,0)
  rw [h₀,sub_zero,d2,sub_zero,sub_zero] at h
  nlinarith [sq_abs p.1,norm_nonneg p.2,abs_nonneg p.1,
    mul_nonneg (abs_nonneg p.1) (norm_nonneg p.2)]

variable {K : Set Space} {t B L : ℝ} {a : HalfPacking}

structure PairData (c : CoreCut K t a.X) (B L : ℝ) where
  regular : c.mesh.Regular B
  n : ℕ
  reflected : Mesh a.Y n
  cert : reflected.Certificate
  radius : reflected.Regular B
  agree : reflected.marked (pairing B L ∪ turn ⁻¹' pairing B L) =
    c.mesh.marked (pairing B L) + (c.mesh.marked (pairing B L)).map turn

namespace PairData
variable {c : CoreCut K t a.X}

theorem safe (p : Point) (hp : p ∈ a.S) (hu : ‖p.2‖ ≤ L-2)
    {y : Space} (hy : dist y (loc p) < 63/50)
    (hb' : 1 ≤ B) (hd' : Depth c.innerSet B L) :
    y ∈ cut c.innerSet L := by
  have h := abs_lt.mp ((level_lip y _).trans_lt hy)
  rw [level_loc] at h
  have hv := loc_norm p
  rw [abs_of_nonneg (a.low p hp).1] at hv
  rw [dist_eq_norm] at hy
  exact cut_mem hd' (by linarith [norm_sub_norm_le y (loc p),a.low p hp])
    (abs_lt.mpr (by constructor <;> linarith [a.low p hp]))

def reflectedWindow (g : PairData (a := a) c B L) (hb : 1 ≤ B) (hd : Depth c.innerSet B L) :
    ReflectedMesh where
  toHalfPacking := a
  P := a.S.filter fun p => ‖p.2‖ ≤ L-2
  J := a.G.filter fun q => loc q ∈ cut c.innerSet L
  inside := filter_subset _ _
  used := filter_subset _ _
  near := by
    intro p hp q hq h
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,safe p hp hu (by rw [dist_comm,dist_eq_norm,loc_dist]; exact h) hb hd⟩
  n := g.n
  mesh := g.reflected
  certificate := g.cert
  F := cut c.innerSet L
  measurable := measurableSet_closedBall.diff
    (c.inner_meas.union (turn_volume.measurable c.inner_meas))
  finite := ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono Set.sdiff_subset)
  sites := by
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact safe p hp hu (by rw [dist_self]; norm_num) hb hd
  copies := by
    intro q hq
    rw [← turn_loc]
    exact (turn_cut _ _ _).mpr (mem_filter.mp hq).2
  balls := by
    intro p hp y hy
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    apply (turn_cut _ _ _).mp
    apply safe p hp hu _ hb hd
    rw [← turn_turn (loc p),show dist (turn y) (turn (turn (loc p))) =
      dist y (turn (loc p)) from turnLinear.dist_map _ _,turn_loc]
    exact (mem_ball.mp hy).trans (by norm_num)

def window (g : PairData (a := a) c B L) (hb : 1 ≤ B) (hd : Depth c.innerSet B L) :
    Window where
  toReflectedMesh := g.reflectedWindow hb hd
  area := π*L^2
  matched := {
    K := K
    t := t
    core := c
    Z := closedBall 0 L
    meas := measurableSet_closedBall
    symmetric := fun x => by simp only [mem_closedBall,dist_zero_right,norm_turn]
    high := fun p hp => by
      have h := hd.above _ hp
      rw [level_loc] at h
      linarith
    cutSet := rfl
    paired := pairing B L
    twin := makeTwin hb g.regular c.certificate hd }

theorem match_window (g : PairData (a := a) c B L) (hb : 1 ≤ B) (hd : Depth c.innerSet B L)
    (hl : 16*B ≤ L) : RoundMatch (g.window hb hd) B L (rimCoeff B) := by
  refine ⟨g.regular,g.radius,rfl,rfl,fun p hp h => mem_filter.mpr ⟨hp,h⟩,
    ?_,g.agree,hd.crossX hb hl,hd.crossY hb hl⟩
  change pairing B L ⊆ closedBall 0 L
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  linarith [hx.1]

end PairData
end Oler.Circular
