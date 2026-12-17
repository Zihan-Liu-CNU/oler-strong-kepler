module

public import Oler.BallMatch

/-! A geometric cover of a circular edge, uniform in its radius. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Circular
open MeasureTheory Real Metric Set


open Edge Local.Mesh

def level (x : Space) := (Euclid.splitSpace x).1
theorem level_loc (p : Point) : level (loc p) = p.1 := by simp [level,loc]
theorem level_turn (x : Space) : level (turn x) = -level x := by
  rw [turn,level_loc]; rfl
theorem level_lip (x y : Space) : |level x-level y| ≤ dist x y := by
  rw [dist_eq_norm,← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,← Euclid.split_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

def tube (B L : ℝ) := {x : Space | L-B ≤ ‖x‖ ∧ ‖x‖ ≤ L+B ∧ |level x| ≤ 6*B}

theorem maximal_net {U : Set Space} {L : ℝ} (hl : 0 ≤ L) (hu : U ⊆ closedBall 0 (2*L)) :
    ∃ P : Finset Space, UnitSet P ∧ (P : Set Space) ⊆ U ∧ ∀ x ∈ U, ∃ p ∈ P, dist x p ≤ 1 := by
  let N := {n : ℕ | ∃ P : Finset Space, UnitSet P ∧ (P : Set Space) ⊆ U ∧ P.card = n}
  have h₀ : N.Nonempty := ⟨0,∅,by intro p hp; simp at hp,by simp,rfl⟩
  have hb : BddAbove N := by
    refine ⟨siteCap L,?_⟩
    rintro _ ⟨P,hp,hh,rfl⟩
    have h := site_bound hp hl 0
    rwa [Finset.filter_true_of_mem (fun p h => mem_closedBall.mp (hu (hh h)))] at h
  obtain ⟨P,hp,hh,he⟩ := Nat.sSup_mem h₀ hb
  refine ⟨P,hp,hh,?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ P := by intro hm; have := h _ hm; norm_num at this
  have hv : UnitSet (insert x P) := by
    have h₁ (p) (h' : p ∈ P) : 1 ≤ ‖x-p‖^2 := by
      have ht := h p h'
      rw [dist_eq_norm] at ht
      nlinarith
    intro p h₁' q h₂' hne
    rcases Finset.mem_insert.mp h₁' with rfl|h' <;> rcases Finset.mem_insert.mp h₂' with rfl|g
    · contradiction
    · exact h₁ _ g
    · rw [norm_sub_rev]; exact h₁ _ h'
    · exact hp h' g hne
  have hi : (↑(insert x P : Finset Space) : Set Space) ⊆ U := by
    rw [Finset.coe_insert]; exact Set.insert_subset hx hh
  have ha := le_csSup hb (show (insert x P).card ∈ N from ⟨_,hv,hi,rfl⟩)
  rw [Finset.card_insert_of_notMem hn] at ha
  omega

def unitVol := volume.real (ball (0:Space) (1/2))
theorem unitVol_pos : 0 < unitVol := ENNReal.toReal_pos
  (measure_ball_pos volume _ (by norm_num : (0:ℝ) < 1/2)).ne' measure_ball_lt_top.ne

theorem net_volume (P : Finset Space) (hp : UnitSet P) :
    volume.real (⋃ p ∈ P, ball p (1/2)) = P.card*unitVol := by
  have hdis : (P : Set Space).PairwiseDisjoint (fun p => ball p (1/2)) := by
    intro p h q g hn
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hv := dist_triangle_left p q x
    rw [dist_eq_norm p q] at hv
    nlinarith [hp h g hn,mem_ball.mp hx,mem_ball.mp hx',norm_nonneg (p-q)]
  rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)]
  simp only [measureReal_def,Measure.addHaar_ball_center volume,Finset.sum_const,nsmul_eq_mul]
  rfl

def rimCoeff (B : ℝ) := (14*22*π*B^2)/unitVol

theorem ring_net {B L : ℝ} (hb : 1 ≤ B) (hl : 16*B ≤ L) :
    ∃ A : Finset Space, A.card ≤ rimCoeff B*L ∧ ∀ x ∈ tube B L, ∃ y ∈ A, dist x y ≤ B := by
  have hL : 0 ≤ L := by linarith
  have hB : 0 ≤ B := by linarith
  have hu : tube B L ⊆ closedBall 0 (2*L) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    linarith [hx.2.1]
  obtain ⟨A,ha,hsub,hm⟩ := maximal_net hL hu
  refine ⟨A,?_,fun x hx => ?_⟩
  case refine_2 =>
    obtain ⟨y,hy,h⟩ := hm x hx
    exact ⟨y,hy,h.trans hb⟩
  let U := ⋃ p ∈ A, ball p (1/2)
  let V := closedBall (0 : Plane) (L+2*B) \ ball 0 (L-9*B)
  have hs : loc ⁻¹' U ⊆ Icc (-(7*B)) (7*B) ×ˢ V := by
    intro p h
    obtain ⟨q,hq,h'⟩ := mem_iUnion₂.mp h
    obtain ⟨h₁,h₂,h₃⟩ := hsub hq
    have ht := (level_lip (loc p) q).trans (mem_ball.mp h').le
    rw [level_loc] at ht
    have h₄ : |p.1| ≤ 7*B := abs_le.mpr (by constructor <;> linarith [abs_le.mp ht,abs_le.mp h₃])
    have hx : L-2*B ≤ ‖loc p‖ ∧ ‖loc p‖ ≤ L+2*B := by
      rw [mem_ball,dist_eq_norm] at h'
      constructor <;> linarith [norm_sub_norm_le (loc p) q,norm_sub_norm_le q (loc p),
        norm_sub_rev q (loc p)]
    have h₅ : ‖loc p‖ ≤ |p.1| + ‖p.2‖ := by
      have h₀ : loc (0,0) = 0 := by
        apply PiLp.ext
        intro i
        fin_cases i <;> rfl
      have h₆ := loc_sq p (0,0)
      rw [h₀,sub_zero,d2,sub_zero,sub_zero] at h₆
      nlinarith [sq_abs p.1,norm_nonneg p.2,abs_nonneg p.1,
        mul_nonneg (abs_nonneg p.1) (norm_nonneg p.2)]
    refine ⟨abs_le.mp h₄,?_⟩
    simp only [V,Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt]
    constructor <;> linarith [proj_norm p]
  have hf : volume (closedBall (0 : Plane) (L+2*B)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hv : volume V ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono Set.sdiff_subset)
  have hv' : volume.real V ≤ 22*π*B*L := by
    have he := Slicing.closed_disk 0 ((L+2*B)^2)
    have he' := Slicing.disk 0 ((L-9*B)^2)
    rw [Real.sqrt_sq (by linarith),max_eq_left (sq_nonneg _)] at he he'
    have h' : ball (0 : Plane) (L-9*B) ⊆ closedBall 0 (L+2*B) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    rw [show V = _ from rfl,measureReal_sdiff h' measurableSet_ball hf,he,he']
    linarith only [show 0 ≤ π*B^2 by positivity]
  have hU : MeasurableSet U := (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball) |>.measurableSet
  have hf' : ((volume : Measure ℝ).prod (volume : Measure Plane))
      (Icc (-(7*B)) (7*B) ×ˢ V) ≠ ⊤ := by
    rw [Measure.prod_prod,Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv
  rw [rimCoeff,div_mul_eq_mul_div,le_div_iff₀ unitVol_pos,← net_volume A ha,
    ← Slicing.loc_preserving.measureReal_preimage hU.nullMeasurableSet,Measure.volume_eq_prod ℝ Plane]
  apply (measureReal_mono hs hf').trans
  rw [measureReal_prod_prod,volume_real_Icc,max_eq_left (by linarith)]
  exact (mul_le_mul_of_nonneg_left hv' (by linarith)).trans_eq (by ring)

end Oler.Circular
