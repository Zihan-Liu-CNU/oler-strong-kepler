import StrongKepler

#check Oler.theorem11
#check Oler.theorem11_max
example : Oler.Theorem11 := Oler.theorem11
example : Oler.MaxForm := Oler.theorem11_max
#print axioms Oler.theorem11
#print axioms Oler.theorem11_max

/- 定理 1.1 的直接表述。以下定义仅用 Mathlib。
   两点距离按欧氏距离计算，表面积是归一化的二维豪斯多夫测度。 -/
set_option autoImplicit false
noncomputable section
namespace Statement
open MeasureTheory Real Metric Set

abbrev E := EuclideanSpace ℝ (Fin 3)

def area (K : Set E) : ℝ :=
  ((ENNReal.ofReal (π / 4) • (μH[2] : Measure E).restrict (frontier K)) : Measure E).real univ

def estimate (K : Set E) (C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ X : Finset E,
    (X : Set E) ⊆ (fun x : E => t • x) '' K →
    (X : Set E).Pairwise (fun p q => 1 ≤ dist p q) →
    (X.card : ℝ) ≤ √2 * volume.real K * t^3 + area K / √3 * t^2 + C * f t

private theorem transfer {K : Set E} {C : ℝ} {f : ℝ → ℝ} (h : Oler.Upper K C f) :
    estimate K C f := by
  intro t ht X sub sep
  exact h t ht X ((Oler.admissible_iff K t X).mp ⟨sep,sub⟩)

theorem general (K : Set E) (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ estimate K C (fun t => t^(5/3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := Oler.theorem11.1 K ⟨hc,hv,hi⟩
  exact ⟨C,hC,transfer h⟩

theorem uniform (r s : ℝ) (hr : 0 < r) (hs : r < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set E, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∀ x : E, closedBall x r ⊆ K → K ⊆ closedBall x s →
        estimate K C (fun t => t^(5/3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := Oler.theorem11.2.1 r s hr hs
  exact ⟨C,hC,fun K hc hv hi x l u => transfer (h K ⟨hc,hv,hi⟩ ⟨x,l,u⟩)⟩

theorem polytope (K : Set E) (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (A : Finset E) (hA : K = convexHull ℝ (A : Set E)) :
    ∃ C : ℝ, 0 ≤ C ∧ estimate K C (fun t => t) := by
  obtain ⟨C,hC,h⟩ := Oler.theorem11.2.2 K ⟨hc,hv,hi⟩ ⟨A,hA⟩
  exact ⟨C,hC,transfer h⟩

#print axioms general
#print axioms uniform
#print axioms polytope
end Statement

end

#print Oler.Theorem12
#check Oler.theorem12
#check Oler.theorem12_open
#check Oler.euclidean_strong_kepler
example : Oler.Theorem12 := Oler.theorem12
#print axioms Oler.strong_normalized
#print axioms Oler.theorem12
#print axioms Oler.theorem12_open
#print axioms Oler.euclidean_strong_kepler
#print axioms Oler.Strong.eq11_1
#print axioms Oler.Strong.eq11_2
#print axioms Oler.Strong.eq11_3
#print axioms Oler.Strong.paper_sum
