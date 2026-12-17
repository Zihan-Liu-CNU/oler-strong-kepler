module

public import Oler.Transfer
public import Oler.Delta

/-! A bridge between the saturated input of Section 9 and the finite
signed measures of Section 10. The matching is explicitly per cell and
per incident edge. Neither score nonnegativity nor a cluster sum is a
field of the correspondence. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open MeasureTheory Real Finset Edge

def WeightedKissing := ∀ Y : Finset Space, UnitSet Y → ∀ v ∈ Y, 0 ≤ Local.kappa Y v
def SaturatedScores (h : ℝ) := ∀ e : Edge, e.SaturatedLaw h

namespace Local
variable {Y : Finset Space} {n : ℕ}

/-- The attached edge is in the same configuration as the mesh. -/
structure EdgeChart (Y : Finset Space) where
  v : Space
  w : Space
  left : v ∈ Y
  right : w ∈ Y
  frame : Euclid.Frame v w
  k : ℕ
  widths : Fin k → ℝ
  angles : frame.e.widths (frame.e.core (frame.f '' (Y : Set Space))) widths

namespace EdgeChart
variable (a : EdgeChart Y)
def edge := a.frame.e
def sites := a.frame.f '' (Y : Set Space)
def flags := listOf (a.edge.core a.sites)

theorem separated (hy : UnitSet Y) : Packing a.sites := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne
  rw [a.frame.iso]
  exact hy hp hq (fun h => hne (congrArg _ h))

theorem signs {h : ℝ} (sat : SaturatedScores h) (hy : UnitSet Y) :
    a.edge.signs h (a.edge.core a.sites) a.widths :=
  ((a.edge.lemma92_of_saturated (sat a.edge) (a.separated hy)
    ⟨_,a.left,a.frame.l⟩ ⟨_,a.right,a.frame.r⟩).2.2 _ _ a.angles)

end EdgeChart

namespace Mesh
variable (m : Mesh Y n) (h : ℝ)

def incidentCells (E : Finset Space) := univ.filter (fun c => E ∈ m.crit c)
def contribution (E : Finset Space) (c : Fin n) :=
  m.gamma c / (m.crit c).card + m.incidence.beta c E

theorem cluster_sum (E : Finset Space) :
    m.cluster E = ∑ c : ↥(m.incidentCells E), m.contribution E c := by
  rw [sum_coe_sort,incidentCells,sum_filter]
  rfl

/-- Unproved geometric data. The bijection handles every incident cell
once. The last two equations are identifications of the individual
terms, not bounds for any of them. -/
structure EdgeIdentification (E : Finset Space) where
  a : EdgeChart Y
  endpoints : E = {a.v,a.w}
  critical : Bump.critical h (2*a.edge.a)
  index : (↥a.flags ⊕ Fin a.k) ≃ ↥(m.incidentCells E)
  record : ∀ r : ↥a.flags, m.contribution E (index (.inl r)) = a.edge.portion h r
  sector : ∀ i : Fin a.k, m.contribution E (index (.inr i)) = a.edge.sector (a.widths i)

variable {m h}

theorem EdgeIdentification.nonneg {E : Finset Space} (g : m.EdgeIdentification h E)
    (sat : SaturatedScores h) (hy : UnitSet Y) : 0 ≤ m.cluster E := by
  let f : (↥g.a.flags ⊕ Fin g.a.k) → ℝ :=
    Sum.elim (fun r => g.a.edge.portion h r) (fun i => g.a.edge.sector (g.a.widths i))
  have he := Fintype.sum_equiv g.index f
    (fun c : ↥(m.incidentCells E) => m.contribution E c)
    (fun x => by
      cases x with
      | inl r => exact (g.record r).symm
      | inr i => exact (g.sector i).symm)
  rw [cluster_sum,← he,Fintype.sum_sum_type]
  change 0 ≤ (∑ r : ↥g.a.flags, g.a.edge.portion h r) + ∑ i, g.a.edge.sector (g.a.widths i)
  rw [sum_coe_sort]
  exact (g.a.signs sat hy).2.2 g.critical

variable (m h)

/-- The three noncritical possibilities. For a one-center piece we
supply its cone volume and the solid angle coefficient separately. -/
def CellIdentification (c : Fin n) :=
  (m.crit c = ∅ ∧ volume.real (m.bulk.body c) = R*m.area c/3 ∧
      (∑ p ∈ Y, m.coef c p) = (1+12*b)/(4*π)*(m.area c/R^2)) ∨
  (m.area c = 0 ∧ (m.crit c = ∅ →
    ∃ a : EdgeChart Y,
      (∃ r ∈ a.edge.core a.sites, a.edge.criticalSet h r = ∅ ∧ m.gamma c = a.edge.gamma r) ∨
      (¬ Bump.critical h (2*a.edge.a) ∧ ∃ i, m.gamma c = a.edge.sector (a.widths i))))

theorem cell_sign (sat : SaturatedScores h) (hy : UnitSet Y) (c : Fin n)
    (hc : m.CellIdentification h c) :
    tau*m.area c ≤ if (m.crit c).Nonempty then 0 else m.gamma c := by
  rcases hc with ⟨he,hv,hc⟩|⟨ha,hc⟩
  · simp only [he,Finset.not_nonempty_empty,ite_false,gamma,hv,hc]
    exact (Balance.exposed_score _).symm.le
  rw [ha,mul_zero]
  split
  · exact le_rfl
  rename_i hn
  obtain ⟨a,he⟩ := hc (not_nonempty_iff_eq_empty.mp hn)
  have hs := a.signs sat hy
  rcases he with ⟨r,hr,hk,he⟩|⟨hn,i,he⟩
  · exact he.symm ▸ hs.1 r hr hk
  · exact he.symm ▸ hs.2.1 hn i

/-- Explicit hypothesis list for using a candidate finite mesh.
The cutoff is shared across all cells and incident edges of this mesh. -/
structure Certificate : Prop where
  kissing : WeightedKissing
  data : ∃ h : ℝ, 1231/1000 ≤ h ∧ SaturatedScores h ∧
    (∀ c, m.CellIdentification h c) ∧ (∀ E ∈ m.edges, Nonempty (m.EdgeIdentification h E))

theorem Certificate.laws {m : Mesh Y n} (d : m.Certificate) (hy : UnitSet Y) : m.Laws := by
  obtain ⟨h,_,hs,hc,he⟩ := d.data
  refine ⟨d.kissing Y hy,?_,fun c => m.cell_sign h hs hy c (hc c)⟩
  intro E hE
  obtain ⟨g⟩ := he E hE
  exact g.nonneg hs hy

end Mesh
end Local
end Oler
