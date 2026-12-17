module

public import Oler.PowerAngles
public import Oler.MeshRadius
public import Oler.Cutoff

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Classical
namespace Oler.Power
open MeasureTheory Real Metric Set Filter Topology

open Local Local.Mesh Finset

def critical (s : Finset Space) := (s.powersetCard 2).filter
  (fun E => Bump.critical Marchal.hminus (edgeLen E))

def opposite (s : Finset Space) : Prop := s.card = 4 ∧
  ∀ E ∈ critical s, ∀ F ∈ critical s, E ≠ F → Disjoint E F

def mark (k : Key) := k.2.getD (avg k.1)

variable {Y s t E : Finset Space} {k l : Key} {p q x z : Space}

theorem mem_critical : E ∈ critical s ↔ E ⊆ s ∧ E.card = 2 ∧
    Bump.critical Marchal.hminus (edgeLen E) := by
  rw [critical,Finset.mem_filter,mem_powersetCard,and_assoc]

theorem critical_mono (hs : s ⊆ Y) : critical s ⊆ critical Y := by
  intro E hE
  obtain ⟨he,hh⟩ := mem_critical.mp hE
  exact mem_critical.mpr ⟨he.trans hs,hh⟩

def mesh (Y : Finset Space) (hy : UnitSet Y) : Mesh Y (keys Y).card where
  bulk := bulk Y hy
  exposed := exposed Y hy
  omega i := omega Y (idx Y i)
  theta i := theta Y (idx Y i)
  solid _ := sum_solid hy
  around _ hp _ hq := sum_around hy hp hq
  mark i := mark (idx Y i)
  edges := critical Y
  crit i := critical (idx Y i).1
  sub i := critical_mono (idx_valid hy i).data.1
  gate i := opposite (idx Y i).1

theorem length_pair (hn : p ≠ q) : edgeLen {p,q} = ‖p-q‖ := by
  rw [edgeLen,sum_pair hn,sum_pair hn,sum_pair hn,norm_sub_rev q p]
  simp

theorem Valid.near (h : Valid Y k) (hp : p ∈ k.1) : dist p (mark k) ≤ R := by
  obtain ⟨s,_|w⟩ := k
  · change p ∈ s at hp
    change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ Short s at h
    change dist p (avg s) ≤ R
    have hpos := card_pos.mpr h.2.1
    have hle := h.2.2.1
    rcases (show s.card = 1 ∨ s.card = 2 by omega) with hs|hs
    · obtain ⟨u,rfl⟩ := card_eq_one.mp hs
      obtain rfl := Finset.mem_singleton.mp hp
      simpa [avg] using Rpos.le
    obtain ⟨u,v,hn,rfl⟩ := card_eq_two.mp hs
    have hd := h.2.2.2 u (mem_insert_self ..) v (by simp) hn
    have he : u - avg {u,v} = (1/2:ℝ) • (u-v) := by rw [avg_pair hn]; module
    have hf : v - avg {u,v} = -(u - avg {u,v}) := by rw [avg_pair hn]; module
    rw [dist_eq_norm]
    rcases Finset.mem_insert.mp hp with rfl|hp
    · rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      linarith
    · rw [Finset.mem_singleton.mp hp,hf,norm_neg,he,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
      linarith
  · change Cell Y s w at h
    change dist p w ≤ R
    rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) Rpos.le]
    rcases h with ⟨_,he,_⟩|⟨_,d,_,he⟩ <;> exact (he.on p hp).trans_le he.bound

theorem Cell.near (h : Cell Y s z) (hx : x ∈ shape s z) : dist x z ≤ R := by
  have hv : (s : Set Space) ⊆ closedBall z R :=
    fun _ hp => Valid.near (k := (s,some z)) h hp
  refine mem_closedBall.mp (convexHull_min ?_ (convex_closedBall z R) hx)
  split
  · exact Set.insert_subset (mem_closedBall_self Rpos.le) hv
  exact hv

theorem Valid.bulk_bound (h : Valid Y k) (hx : x ∈ body Y k) : dist x (mark k) ≤ 3*R := by
  obtain ⟨s,_|z⟩ := k
  · obtain ⟨p,hp⟩ := h.data.2.1
    exact (dist_triangle _ p _).trans (by
      linarith only [region_near (show x ∈ region Y s from hx) hp,h.near hp])
  · exact (Cell.near h hx).trans (by linarith [Rpos])

theorem Valid.skin_bound (h : Valid Y k) (hx : x ∈ skin k.1) : dist x (mark k) ≤ 2*R := by
  obtain ⟨p,hp,hs⟩ := hx
  have ht := h.near (show p ∈ k.1 by simp [hp])
  linarith only [dist_triangle x p (mark k),ht,mem_sphere.mp hs]

theorem opposite_union (h : opposite s) (hc : (critical s).card = 2) :
    (critical s).biUnion id = s := by
  obtain ⟨E,F,hn,he⟩ := Finset.card_eq_two.mp hc
  have hu : E ∈ critical s := by simp [he]
  have hv : F ∈ critical s := by simp [he]
  have he' := mem_critical.mp hu
  have hf' := mem_critical.mp hv
  have hd := h.2 E hu F hv hn
  rw [he]
  have hh : ({E,F} : Finset (Finset Space)).biUnion id = E ∪ F := by
    ext p; simp
  rw [hh]
  exact Finset.eq_of_subset_of_card_le (Finset.union_subset he'.1 hf'.1)
    (by rw [Finset.card_union_of_disjoint hd,h.1,he'.2.1,hf'.2.1])

theorem Valid.four_unique (hk : Valid Y k) (hl : Valid Y l) (hy : UnitSet Y)
    (hs : k.1 = l.1) (hc : k.1.card = 4) : k = l := by
  obtain ⟨s,v⟩ := k
  obtain ⟨t,w⟩ := l
  change s = t at hs
  change s.card = 4 at hc
  subst t
  cases v with
  | none =>
    change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ _ at hk
    have := hk.2.2.1
    omega
  | some z =>
    cases w with
    | none =>
      change s ⊆ Y ∧ s.Nonempty ∧ s.card ≤ 2 ∧ _ at hl
      have := hl.2.2.1
      omega
    | some u => rw [Cell.unique hk hl hy hc]

theorem regular (hy : UnitSet Y) : (mesh Y hy).Regular 32 := by
  have hr : R ≤ 1 := by unfold R; linarith [rho_bounds.2]
  have hl : ∀ i p, p ∈ (idx Y i).1 → dist p ((mesh Y hy).mark i) ≤ (32:ℝ)/8 :=
    fun i _ hp => ((idx_valid hy i).near hp).trans (by linarith)
  constructor
  · intro i p _
    exact mul_nonneg (by norm_num) measureReal_nonneg
  · intro i p _ q _
    exact mul_nonneg (by norm_num) measureReal_nonneg
  · intro i p _ hn
    apply hl
    by_contra h
    apply hn
    change (1+12*b)/(4*π)*omega Y (idx Y i) p -
      b/(2*π)*(∑ q ∈ Y.erase p,theta Y (idx Y i) p q * value p q) = 0
    simp [omega_zero Y h,theta_zero Y h]
  · intro i x hx
    exact mem_closedBall.mpr (((idx_valid hy i).bulk_bound hx).trans (by linarith))
  · intro i x hx
    exact mem_closedBall.mpr (((idx_valid hy i).skin_bound hx).trans (by linarith))
  · intro i E he p hp
    exact hl i p ((mem_critical.mp he).1 hp)
  · intro i hi j hj he
    change opposite (idx Y i).1 ∧ (critical (idx Y i).1).card = 2 at hi
    change opposite (idx Y j).1 ∧ (critical (idx Y j).1).card = 2 at hj
    change critical (idx Y i).1 = critical (idx Y j).1 at he
    apply idx_inj Y
    apply (idx_valid hy i).four_unique (idx_valid hy j) hy _ hi.1.1
    exact (opposite_union hi.1 hi.2).symm.trans
      ((congrArg (fun s : Finset (Finset Space) => s.biUnion id) he).trans
        (opposite_union hj.1 hj.2))

end Oler.Power
