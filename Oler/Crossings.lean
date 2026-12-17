module

public import Oler.RimCover

/-! All unmatched marks crossing the two cuts lie near the circular edge. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Circular
open MeasureTheory Real Metric Set


open Edge Local.Mesh
def pairing (B L : ℝ) := {x : Space | ‖x‖ ≤ L-B ∧ B ≤ level x}

theorem norm_turn (x : Space) : ‖turn x‖ = ‖x‖ := turnLinear.norm_map _

structure Depth (A : Set Space) (B L : ℝ) : Prop where
  above : ∀ x ∈ A, 2*B ≤ level x
  inside : ∀ x : Space, ‖x‖ ≤ 2*L → 5*B ≤ level x → x ∈ A

variable {A : Set Space} {B L : ℝ}

theorem Depth.crossX (d : Depth A B L) (hb : 1 ≤ B) (hl : 16*B ≤ L) :
    RimCover B (rimCoeff B*L) (closedBall 0 L \ pairing B L) A := by
  obtain ⟨T,ht,hT⟩ := ring_net hb hl
  refine ⟨T,ht,?_⟩
  rintro z ⟨⟨hz,hp⟩,⟨x,hx,h₁⟩,y,hy,h₂⟩
  rw [mem_closedBall,dist_zero_right] at hz
  have h₃ := abs_le.mp ((level_lip x z).trans hx)
  have h₄ := abs_le.mp ((level_lip y z).trans hy)
  have he : B ≤ level z := by linarith [d.above x h₁]
  have hn : L-B ≤ ‖z‖ := le_of_not_ge fun h => hp ⟨h,he⟩
  have hh : level y < 5*B := by
    rw [mem_closedBall,dist_eq_norm] at hy
    exact lt_of_not_ge fun h => h₂ (d.inside y (by linarith [norm_sub_norm_le y z]) h)
  exact hT z ⟨hn,by linarith,abs_le.mpr (by constructor <;> linarith)⟩

def cut (A : Set Space) (L : ℝ) := closedBall (0:Space) L \ (A ∪ turn ⁻¹' A)

theorem Depth.crossY (d : Depth A B L) (hb : 1 ≤ B) (hl : 16*B ≤ L) :
    RimCover B (rimCoeff B*L)
      (Set.univ \ (pairing B L ∪ turn ⁻¹' pairing B L)) (cut A L) := by
  obtain ⟨T,ht,hT⟩ := ring_net hb hl
  refine ⟨T,ht,?_⟩
  rintro z ⟨⟨_,hp⟩,⟨x,hx,hx',h₁⟩,y,hy,h₂⟩
  have h₃ := abs_le.mp ((level_lip x z).trans hx)
  have h₄ := abs_le.mp ((level_lip y z).trans hy)
  rw [mem_closedBall,dist_zero_right] at hx'
  rw [mem_closedBall,dist_eq_norm] at hx hy
  have hhigh : level x < 5*B := lt_of_not_ge fun h => h₁ (Or.inl
    (d.inside x (by linarith) h))
  have hlow : level (turn x) < 5*B := lt_of_not_ge fun h => h₁ (Or.inr
    (d.inside _ (by rw [norm_turn]; linarith) h))
  rw [level_turn] at hlow
  have hn : ‖z‖ ≤ L+B := by linarith [norm_sub_norm_le z x,norm_sub_rev z x]
  apply hT
  refine ⟨?_,hn,abs_le.mpr (by constructor <;> linarith)⟩
  by_contra! h
  have h₅ : level z < B := lt_of_not_ge fun hh => hp (Or.inl ⟨h.le,hh⟩)
  have h₆ : level (turn z) < B := lt_of_not_ge fun hh =>
    hp (Or.inr ⟨by rw [norm_turn]; exact h.le,hh⟩)
  rw [level_turn] at h₆
  apply h₂
  refine ⟨by rw [mem_closedBall,dist_zero_right]; linarith [norm_sub_norm_le y z],?_⟩
  rintro (hy'|hy')
  · linarith [d.above y hy']
  · have hu := d.above (turn y) hy'
    rw [level_turn] at hu
    linarith

theorem core_depth {K : Set Space} {t : ℝ} {X : Finset Space} (c : CoreCut K t X)
    (hb : 1 ≤ B) (hl : 16*B ≤ L) (hh : c.H = 3*B)
    (ho : ∀ x ∈ dilate K t, 0 ≤ level x)
    (hi : ∀ x : Space, ‖x‖ ≤ 6*L → B ≤ level x → x ∈ dilate K t) :
    Depth c.innerSet B L := by
  constructor
  · intro x hx
    let p := Euclid.splitSpace x
    let y := loc (p.1-2*B,p.2)
    have hxy : dist y x = 2*B := by
      have he : loc p = x := by simp [loc,p]
      apply (sq_eq_sq₀ dist_nonneg (by linarith : 0 ≤ 2*B)).mp
      rw [dist_eq_norm,← he,loc_sq]
      simp [d2]
    have hy : y ∈ dilate K t := by
      by_contra h
      obtain ⟨z,hz,hf⟩ := cross_frontier c.compact.isClosed
        (convex_closedBall x (2*B)).isPreconnected
        (mem_closedBall_self (by linarith)) (mem_closedBall.mpr hxy.le)
        (c.subset hx) (fun h' => h (interior_subset h'))
      have h₁ := hx.2.trans (infDist_le_dist_of_mem hf)
      rw [dist_comm] at h₁
      linarith [mem_closedBall.mp hz]
    have hv := ho y hy
    rw [show y = loc (p.1-2*B,p.2) from rfl,level_loc] at hv
    exact sub_nonneg.mp hv
  · intro x hx h
    have hs : ball x c.H ⊆ dilate K t := by
      intro y hy
      have h' := abs_le.mp (level_lip y x)
      rw [mem_ball] at hy
      apply hi
      · rw [dist_eq_norm] at hy
        linarith [norm_sub_norm_le y x]
      · linarith
    refine ⟨hs (mem_ball_self c.positive),?_⟩
    have hf : (frontier (dilate K t)).Nonempty := nonempty_frontier_iff.mpr
      ⟨(c.body.2.2.mono interior_subset).image _,c.compact.ne_univ⟩
    change c.H ≤ infDist x (frontier (dilate K t))
    apply le_of_not_gt
    intro hh'
    obtain ⟨y,hy,h'⟩ := (infDist_lt_iff hf).mp hh'
    rw [dist_comm] at h'
    exact hy.2 (interior_maximal hs isOpen_ball (mem_ball.mpr h'))

end Oler.Circular
