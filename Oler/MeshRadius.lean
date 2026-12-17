module

public import Oler.Maximum

/-! Local geometry for a finite mesh. No bound on the number of cells is needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Local.Mesh
open MeasureTheory Real Metric Set


open Finset

def siteCap (B : ℝ) := (bounded_count 0 (2*B) 1).choose

theorem site_bound {Y : Finset Space} (hy : UnitSet Y) {B : ℝ} (hb : 0 ≤ B) (z : Space) :
    (Y.filter (fun p => dist p z ≤ 2*B)).card ≤ siteCap B := by
  apply (bounded_count 0 (2*B) 1).choose_spec (closedBall z (2*B))
    ⟨z,closedBall_subset_closedBall (by positivity),Subset.rfl⟩ 1 le_rfl le_rfl
  constructor
  · exact fun _ h _ h' => hy (mem_filter.mp h).1 (mem_filter.mp h').1
  · exact fun p h => ⟨p,(mem_filter.mp h).2,one_smul _ _⟩

theorem edge_geometry {Y : Finset Space} {n} {m : Mesh Y n} (hc : m.Certificate)
    {E} (he : E ∈ m.edges) :
    ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ E = {a,b} ∧ 1231/1000 ≤ edgeLen E ∧ edgeLen E ≤ Bump.hi := by
  obtain ⟨h,hh,_,_,hh'⟩ := hc.data
  obtain ⟨g⟩ := hh' E he
  let a := g.a
  have ha : 1/2 ≤ a.edge.a := a.edge.amin
  have h₁ : ‖a.v-a.w‖ = 2*a.edge.a := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [← a.frame.iso,a.frame.l,a.frame.r]
    simp only [EdgeChart.edge,Edge.left,Edge.right,d2,sub_self,norm_zero]
    ring
  have hn : a.v ≠ a.w := by
    intro heq
    rw [heq,sub_self,norm_zero] at h₁
    linarith
  have hv : E = {a.v,a.w} := g.endpoints
  have hl : edgeLen E = 2*a.edge.a := by
    rw [edgeLen,hv,sum_pair hn,sum_pair hn,sum_pair hn,norm_sub_rev a.w a.v]
    simp only [sub_self,norm_zero,h₁]
    ring
  exact ⟨_,a.left,_,a.right,hn,hv,hl.symm ▸ hh.trans g.critical.1,hl.symm ▸ g.critical.2⟩

variable {Y : Finset Space} {n : ℕ} (m : Mesh Y n)

/-- Distances to the cell mark, positivity of geometric angles, and uniqueness
of a tetrahedron specified by its two opposite edges. -/
structure Regular (B : ℝ) : Prop where
  omega : ∀ c, ∀ p ∈ Y, 0 ≤ m.omega c p
  theta : ∀ c, ∀ p ∈ Y, ∀ q ∈ Y.erase p, 0 ≤ m.theta c p q
  sites : ∀ c, ∀ p ∈ Y, m.coef c p ≠ 0 → dist p (m.mark c) ≤ B/8
  bulk : ∀ c, m.bulk.body c ⊆ closedBall (m.mark c) (B/8)
  exposed : ∀ c, m.exposed.body c ⊆ closedBall (m.mark c) (B/8)
  ends : ∀ c, ∀ E ∈ m.crit c, ∀ p ∈ E, dist p (m.mark c) ≤ B/8
  unique : Set.InjOn m.crit {c | m.gate c ∧ (m.crit c).card = 2}

def size (c : Fin n) := (∑ p ∈ Y, |m.coef c p|) + rho*volume.real (m.bulk.body c)

theorem size_nonneg (c : Fin n) : 0 ≤ m.size c :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (mul_nonneg (by linarith [rho_bounds.1]) measureReal_nonneg)

theorem abs_P (c : Fin n) {F : Set Space} (hf : MeasurableSet F) :
    |m.P c F| ≤ m.size c := by
  rw [P_eval]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    rw [atom_eval p hf]
    split <;> simp
  · rw [abs_of_nonneg (mul_nonneg (by linarith [rho_bounds.1]) (m.bulk.nonneg c hf)),
      Pieces.part,part_apply hf]
    exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right (m.bulk.finite c))
      (by linarith [rho_bounds.1])

variable {m} {B : ℝ}

theorem Regular.coef_budget (d : m.Regular B) (l : m.Laws) (p) (hp : p ∈ Y) :
    ∑ c, |m.coef c p| ≤ 2 := by
  let f (c : Fin n) := (1+12*b)/(4*π)*m.omega c p
  have hb : 0 ≤ b := by linarith [b_bounds.1]
  have hh (c) : |m.coef c p| ≤ 2*f c - m.coef c p := by
    have h₁ : 0 ≤ f c := mul_nonneg (by positivity) (d.omega c p hp)
    have h₂ : m.coef c p ≤ f c := sub_le_self _ (mul_nonneg (by positivity)
      (sum_nonneg fun q hq => mul_nonneg (d.theta c p hp q hq) (kiss_nonneg _)))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : ∑ c, f c = 1+12*b := by
    unfold f
    rw [← mul_sum,m.solid p hp]
    field_simp
  apply (sum_le_sum (fun c _ => hh c)).trans
  rw [sum_sub_distrib,← mul_sum,he,m.coef_sum _ hp]
  linarith only [b_bounds.2,mul_nonneg hb (l.kissing p hp)]

def massCap (B : ℝ) := 2*(siteCap B:ℝ) + rho*volume.real (closedBall (0 : Space) (2*B))

theorem ball_vol (z : Space) (r : ℝ) :
    volume.real (closedBall z r) = volume.real (closedBall (0 : Space) r) := by
  have he : closedBall z r = (fun y => y-z) ⁻¹' closedBall (0 : Space) r := by
    ext x
    simp [dist_eq_norm]
  rw [he]
  exact (measurePreserving_sub_right volume z).measureReal_preimage
    measurableSet_closedBall.nullMeasurableSet

def nearCells (m : Mesh Y n) (B : ℝ) (z : Space) :=
  univ.filter fun c => dist (m.mark c) z ≤ 3*B/2

theorem Regular.mass (d : m.Regular B) (hb : 0 ≤ B) (hy : UnitSet Y) (l : m.Laws) (z : Space) :
    ∑ c ∈ m.nearCells B z, m.size c ≤ massCap B := by
  let T := m.nearCells B z
  let U := Y.filter fun p => dist p z ≤ 2*B
  have h (c) (hc : c ∈ T) (x) (hx : dist x (m.mark c) ≤ B/8) : dist x z ≤ 2*B :=
    (dist_triangle _ (m.mark c) _).trans (by linarith [(mem_filter.mp hc).2])
  unfold size massCap
  rw [sum_add_distrib,sum_comm,← mul_sum]
  apply add_le_add
  · have he : ∑ p ∈ U, ∑ c ∈ T, |m.coef c p| = ∑ p ∈ Y, ∑ c ∈ T, |m.coef c p| := by
      apply sum_subset (filter_subset _ _)
      intro p hp hn
      apply sum_eq_zero
      intro c hc
      apply abs_eq_zero.mpr
      exact by_contradiction fun hh => hn (mem_filter.mpr ⟨hp,h c hc p (d.sites c p hp hh)⟩)
    rw [← he]
    calc
      _ ≤ ∑ _p ∈ U, (2:ℝ) := sum_le_sum fun p hp =>
        (sum_le_sum_of_subset_of_nonneg (subset_univ T)
          (fun _ _ _ => abs_nonneg _)).trans (d.coef_budget l p (mem_filter.mp hp).1)
      _ = 2*(U.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := by gcongr; exact site_bound hy hb z
  · apply mul_le_mul_of_nonneg_left _ (by linarith [rho_bounds.1])
    rw [← ball_vol z]
    let F := closedBall z (2*B)
    have hf : MeasurableSet F := measurableSet_closedBall
    calc
      _ = ∑ c ∈ T, m.bulk.part c F := by
        refine sum_congr rfl fun c hc => ?_
        rw [Pieces.part,part_apply hf,Set.inter_eq_self_of_subset_right
          (show m.bulk.body c ⊆ F from fun x hx => h c hc x (d.bulk c hx))]
      _ ≤ ∑ c, m.bulk.part c F :=
        sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun c _ _ => m.bulk.nonneg c hf)
      _ ≤ _ := by
        rw [m.bulk.additivity hf]
        exact measureReal_mono Set.inter_subset_left measure_closedBall_lt_top.ne


theorem Regular.midpoint (d : m.Regular B) (hc : m.Certificate) (c) (E) (he : E ∈ m.crit c) :
    dist (edgeMark E) (m.mark c) ≤ B/8 := by
  obtain ⟨p,_,q,_,hn,heq,_,_⟩ := edge_geometry hc (m.sub c he)
  subst E
  have hp := d.ends c _ he p (by simp)
  have hq := d.ends c _ he q (by simp)
  rw [edgeMark,sum_pair hn,dist_eq_norm,
    show (1/2:ℝ) • (p+q) - m.mark c = (1/2:ℝ) • ((p-m.mark c)+(q-m.mark c)) by module,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  rw [dist_eq_norm] at hp hq
  linarith [norm_add_le (p-m.mark c) (q-m.mark c)]

def gateBudget (B : ℝ) : ℝ := ↑((siteCap B)^4:ℕ)
def gated (m : Mesh Y n) (c : Fin n) := m.gate c ∧ (m.crit c).card = 2

theorem Regular.gates (d : m.Regular B) (hb : 0 ≤ B) (hy : UnitSet Y)
    (hc : m.Certificate) (z : Space) :
    (((m.nearCells B z).filter m.gated).card:ℝ) ≤ gateBudget B := by
  let U := Y.filter fun p => dist p z ≤ 2*B
  let T := (m.nearCells B z).filter m.gated
  have h : T.image m.crit ⊆ (U.powersetCard 2).powersetCard 2 := by
    intro s hs
    obtain ⟨c,ht,rfl⟩ := mem_image.mp hs
    refine mem_powersetCard.mpr ⟨?_,(mem_filter.mp ht).2.2⟩
    intro E he
    obtain ⟨a,ha,b,hb',hn,hE,_,_⟩ := edge_geometry hc (m.sub c he)
    refine mem_powersetCard.mpr ⟨?_,by simp [hE,hn]⟩
    intro p hp
    have hpY : p ∈ Y := by
      rw [hE,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> assumption
    exact mem_filter.mpr ⟨hpY,(dist_triangle _ (m.mark c) _).trans
      (by linarith [(mem_filter.mp (mem_filter.mp ht).1).2,d.ends c _ he _ hp])⟩
  have hh := Finset.card_le_card h
  rw [card_image_iff.mpr (show Set.InjOn m.crit ↑T from
    d.unique.mono (fun _ hi => (mem_filter.mp hi).2)),card_powersetCard,card_powersetCard] at hh
  have hU : U.card ≤ siteCap B := site_bound hy hb z
  unfold gateBudget
  have hv : T.card ≤ (siteCap B)^4 := calc
    _ ≤ (U.card.choose 2)^2 := hh.trans (Nat.choose_le_pow _ _)
    _ ≤ (U.card^2)^2 := Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _
    _ = U.card^4 := by ring
    _ ≤ _ := by gcongr
  exact_mod_cast hv

end Oler.Local.Mesh
