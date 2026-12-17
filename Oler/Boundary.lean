module

public import Oler.Body
public import Oler.Window

/-! Theorem 1.1 as a target and an explicitly CONDITIONAL reduction.
This file never asserts that the needed boundary witnesses exist. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Oler
open MeasureTheory Real Set

def sample (φ : Space → Space → ℝ) (σ : Measure Space) (x : Space) :=
  ∫ y, φ x y ∂σ

/-- The Fubini identity (6.14) for a kernel normalized in the surface
variable. Applied separately to the two positive components below. -/
theorem average (μ σ : Measure Space) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (φ : Space → Space → ℝ) (hi : Integrable (Function.uncurry φ) (μ.prod σ))
    (hn : ∀ᵐ y ∂σ, (∫ x, φ x y ∂μ) = 1) :
    (∫ x, sample φ σ x ∂μ) = σ.real univ := by
  unfold sample
  rw [integral_integral_swap hi, integral_congr_ae (g := fun _ => (1:ℝ)) hn, integral_const]
  simp

/-- At a good point scale the signed local inequality by 'k'. On an
exceptional window the full local contribution is charged to the error.
'err' can also absorb the signed rim and kernel-normalization errors. -/
def LocalEstimate (t mass err : ℝ) : Prop :=
  mass ≤ err ∨ ∃ (w : Window) (k : ℝ), 0 ≤ k ∧ k*w.area ≤ t^2 ∧
    mass - k*w.charge + k*w.error ≤ err

theorem local_bound {t mass err : ℝ} (h : LocalEstimate t mass err) :
    mass ≤ t^2/√3 + err := by
  rcases h with h|⟨w,k,hk,ha,he⟩
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  have h1 := mul_le_mul_of_nonneg_left w.bound hk
  have h2 := div_le_div_of_nonneg_right ha (by positivity : (0:ℝ) ≤ √3)
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [h1,h2,he]

/-- Missing geometric construction. Positive and negative measures encode
the signed cut. 'budget' is the total integrated remainder, not a point count. -/
structure BoundaryWitness (K : Set Space) (t : ℝ) (X : Finset Space) (budget : ℝ) where
  pos : Measure Space
  neg : Measure Space
  finitePos : IsFiniteMeasure pos
  finiteNeg : IsFiniteMeasure neg
  finiteSurface : IsFiniteMeasure (surfaceMeasure K)
  delta : ℝ
  goodDelta : 0 ≤ delta
  cut : excess K t X + delta = pos.real univ - neg.real univ
  kernel : Space → Space → ℝ
  ip : Integrable (Function.uncurry kernel) ((surfaceMeasure K).prod pos)
  ineg : Integrable (Function.uncurry kernel) ((surfaceMeasure K).prod neg)
  np : ∀ᵐ y ∂pos, (∫ x, kernel x y ∂surfaceMeasure K) = 1
  nn : ∀ᵐ y ∂neg, (∫ x, kernel x y ∂surfaceMeasure K) = 1
  error : Space → ℝ
  ie : Integrable error (surfaceMeasure K)
  windows : ∀ᵐ x ∂surfaceMeasure K,
    LocalEstimate t (sample kernel pos x - sample kernel neg x) (error x)
  control : (∫ x, error x ∂surfaceMeasure K) ≤ budget

/-- Given the signed measures, integral estimates and windows, the
conclusion keeps the core loss on the left, as in (6.15). -/
theorem assemble {K : Set Space} {t budget : ℝ} {X : Finset Space}
    (w : BoundaryWitness K t X budget) :
    excess K t X + w.delta ≤ S K / √3 * t^2 + budget := by
  let := w.finitePos
  let := w.finiteNeg
  let := w.finiteSurface
  have h1 : Integrable (sample w.kernel w.pos) (surfaceMeasure K) := w.ip.integral_prod_left
  have h2 : Integrable (sample w.kernel w.neg) (surfaceMeasure K) := w.ineg.integral_prod_left
  have h3 : Integrable (fun _ : Space => t^2/√3) (surfaceMeasure K) := integrable_const _
  have h : (∫ x, sample w.kernel w.pos x - sample w.kernel w.neg x ∂surfaceMeasure K) ≤
      (∫ x, t^2/√3 + w.error x ∂surfaceMeasure K) :=
    integral_mono_ae (h1.sub h2) (h3.add w.ie) (w.windows.mono fun _ hx => local_bound hx)
  rw [integral_sub h1 h2, average _ _ _ w.ip w.np, average _ _ _ w.ineg w.nn,
      integral_add h3 w.ie, integral_const, smul_eq_mul] at h
  rw [w.cut]
  unfold S
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [w.control,h]

def scaleCost (t L : ℝ) := t^2/L + t*L^2

theorem optimize {t : ℝ} (ht : 1 ≤ t) :
    scaleCost t (t^(1/3:ℝ)) = 2*powerRate t := by
  have hp : 0 < t := by linarith
  have h1 : t^2 / t^(1/3:ℝ) = powerRate t := by
    unfold powerRate
    rw [← Real.rpow_two, ← Real.rpow_sub hp]
    norm_num
  have h2 : t*(t^(1/3:ℝ))^2 = powerRate t := by
    unfold powerRate
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_one t, Real.rpow_one t]
    calc
      _ = t^(1:ℝ) * t^((1/3:ℝ)*(↑(2:ℕ):ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  unfold scaleCost
  rw [h1,h2]; ring

/-- The family required after a scale has been chosen. Bounded t and
exceptional windows, too, must be covered by the supplied budget. -/
def HasWindows (K : Set Space) (cost : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∀ X : Finset Space, Fits K t X →
    Nonempty (BoundaryWitness K t X (cost t))

def generalCost (C t : ℝ) := C * scaleCost t (t^(1/3:ℝ))
def linearCost (C t : ℝ) := C * t

theorem general_of_windows {K : Set Space} {C : ℝ}
    (h : HasWindows K (generalCost C)) : Upper K (2*C) powerRate := by
  intro t ht X hx
  obtain ⟨w⟩ := h t ht X hx
  have h1 := assemble w
  unfold excess rho generalCost at h1
  exact le_trans (show (X.card:ℝ) ≤ √2 * V K * t^3 + S K / √3 * t^2 + C * scaleCost t (t^(1/3:ℝ)) by linarith only [h1, w.goodDelta]) (by rw [optimize ht]; exact le_of_eq (by ring))

theorem polytope_of_windows {K : Set Space} {C : ℝ}
    (h : HasWindows K (linearCost C)) : Upper K C id := by
  intro t ht X hx
  obtain ⟨w⟩ := h t ht X hx
  have h1 := assemble w
  unfold excess rho linearCost at h1
  change _ ≤ _ + C*t
  linarith only [h1, w.goodDelta]

/-- Conditional theorem, with the missing input stated in full. -/
theorem theorem11_of_windows
    (general : ∀ K, Body K → ∃ C, 0 ≤ C ∧ HasWindows K (generalCost C))
    (uniform : ∀ r s : ℝ, 0 < r → r < s → ∃ C, 0 ≤ C ∧
      ∀ K, Body K → Roundness r s K → HasWindows K (generalCost C))
    (poly : ∀ K, Body K → Polytope K → ∃ C, 0 ≤ C ∧ HasWindows K (linearCost C)) :
    Theorem11 := by
  refine ⟨?_,?_,?_⟩
  · intro K hK
    obtain ⟨C,hc,h⟩ := general K hK
    exact ⟨2*C, by positivity, general_of_windows h⟩
  · intro r s hr hs
    obtain ⟨C,hc,h⟩ := uniform r s hr hs
    exact ⟨2*C, by positivity, fun K hk hks => general_of_windows (h K hk hks)⟩
  · intro K hK hp
    obtain ⟨C,hc,h⟩ := poly K hK hp
    exact ⟨C,hc,polytope_of_windows h⟩
end Oler
