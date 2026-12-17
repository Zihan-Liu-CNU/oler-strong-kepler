module

public import Oler.Maximum

/-! The same statement using the attained maximum and Euclidean distance. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Oler
open Real Set Metric

def admissible (K : Set Space) (t : ℝ) (X : Finset Space) : Prop :=
  (X : Set Space).Pairwise (fun p q => 1 ≤ dist p q) ∧
  (X : Set Space) ⊆ (fun x : Space => t • x) '' K

theorem admissible_iff (K : Set Space) (t : ℝ) (X : Finset Space) :
    admissible K t X ↔ Fits K t X := by
  unfold admissible Fits UnitSet
  refine and_congr_left fun _ => ?_
  constructor
  · intro h p hp q hq hn
    have hd : 1 ≤ dist p q := h hp hq hn
    rw [dist_eq_norm] at hd
    simpa using pow_le_pow_left₀ zero_le_one hd 2
  · intro h p hp q hq hn
    rw [dist_eq_norm,← sq_le_sq₀ zero_le_one (norm_nonneg _),one_pow]
    exact h hp hq hn

theorem maximum_attained {K : Set Space} (h : Body K) {t : ℝ} (ht : 1 ≤ t) :
    (∃ X : Finset Space, admissible K t X ∧ X.card = NK K t) ∧
    ∀ X : Finset Space, admissible K t X → X.card ≤ NK K t := by
  obtain ⟨X,hx,he⟩ := maximum_exists h ht
  refine ⟨⟨X,(admissible_iff ..).mpr hx,he⟩,?_⟩
  intro Y hy
  exact le_csSup (sizes_bounded h ht) ⟨Y,(admissible_iff ..).mp hy,rfl⟩

def MaxForm : Prop :=
  (∀ K, Body K → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    (NK K t : ℝ) ≤ √2 * V K * t^3 + S K / √3 * t^2 + C*t^(5/3:ℝ)) ∧
  (∀ r s : ℝ, 0 < r → r < s → ∃ C : ℝ, 0 ≤ C ∧
    ∀ K, Body K → Roundness r s K → ∀ t : ℝ, 1 ≤ t →
      (NK K t : ℝ) ≤ √2 * V K * t^3 + S K / √3 * t^2 + C*t^(5/3:ℝ)) ∧
  (∀ K, Body K → Polytope K → ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
    (NK K t : ℝ) ≤ √2 * V K * t^3 + S K / √3 * t^2 + C*t)

theorem theorem11_iff_max : Theorem11 ↔ MaxForm := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨fun K h => ?_,fun r s hr hs => ?_,fun K h hp => ?_⟩
    · obtain ⟨C,hC,hx⟩ := ha K h
      exact ⟨C,hC,(upper_iff_max h C powerRate).mp hx⟩
    · obtain ⟨C,hC,hx⟩ := hb r s hr hs
      exact ⟨C,hC,fun K h ht => (upper_iff_max h C powerRate).mp (hx K h ht)⟩
    · obtain ⟨C,hC,hx⟩ := hc K h hp
      exact ⟨C,hC,(upper_iff_max h C id).mp hx⟩
  · rintro ⟨ha,hb,hc⟩
    refine ⟨fun K h => ?_,fun r s hr hs => ?_,fun K h hp => ?_⟩
    · obtain ⟨C,hC,hx⟩ := ha K h
      exact ⟨C,hC,(upper_iff_max h C powerRate).mpr hx⟩
    · obtain ⟨C,hC,hx⟩ := hb r s hr hs
      exact ⟨C,hC,fun K h ht => (upper_iff_max h C powerRate).mpr (hx K h ht)⟩
    · obtain ⟨C,hC,hx⟩ := hc K h hp
      exact ⟨C,hC,(upper_iff_max h C id).mpr hx⟩

end Oler
