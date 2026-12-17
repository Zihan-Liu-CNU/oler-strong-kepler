/-
Kepler 2.0 `S7` Text-Side Uniform Floor Layer & Face-Partition Helpers
(`Kepler.Text.Tame.Tight.FloorUnif`).

Defines the uniform floor weight `wtFloorUnif w f := nfloor 10000 (w f)` (eliminating
legacy `TameCorrFloor.lean` and `L1Bounds.lean` glue!), plus:
1. `nsum`, `nfloor`, `Adm1Floor`, `finiteSetOfFaceMeetingNode`, `finiteSetOfNMeetingNode`
2. `setOfTQMeetingNode`, `setOfPentMeetingNode`, `setOfHexMeetingNode` and filter bridges
3. `floor_sum_transfer` (generic floor-safe real-to-integer sum transfer)
4. `adm1FloorUnif_of_adm1`, `totalWeightFloorUnif`, and zero-floor-loss combiners
   `nsum_faceMeeting_ge_tq_add_pent_hex` / `nsum_faceMeeting_ge_tri_add_pent_hex`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`.
-/
module

public import Kepler.Text.Local.TameLp.Root
public import Kepler.Graphs.StaticPeel.SquanderConsts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Kepler.Text.Tame.Tight

open Classical
open Kepler.Text (Hypermap setSum dTame tgt)
open Kepler.Text.TameLp
open Kepler.Graphs (squanderFace squanderVertex squanderTarget excessTCount)

/-! ## §1 Basic Integer Sum, Floor, and Meeting-Node Finiteness -/

/-- Finite-support natural set sum (matches `StaticPeel.staticNsum` verbatim). -/
noncomputable def nsum {α : Type*} (s : Set α) (f : α → ℕ) : ℕ :=
  if h : s.Finite then ∑ x ∈ h.toFinset, f x else 0

/-- Scaled natural floor `⌊x * d⌋₊`. -/
noncomputable def nfloor (d : ℕ) (x : ℝ) : ℕ := ⌊x * (d : ℝ)⌋₊

/-- Uniform `10000`-scaled floor weight: keeps full `tauVEF` surplus on ALL faces. -/
noncomputable def wtFloorUnif {α : Type*} (w : Set α → ℝ) (f : Set α) : ℕ :=
  nfloor 10000 (w f)

/-- Integer face-weight lower bound (`Adm1Floor`). -/
def Adm1Floor {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℕ) : Prop :=
  ∀ x ∈ H.darts, squanderFace (H.face x).ncard ≤ w (H.face x)

theorem wtFloorNN {α : Type*} [DecidableEq α] {H : Hypermap α} {w : Set α → ℝ} {x : α}
    (hx : x ∈ H.darts) (hw : Adm1 H w) : 0 ≤ w (H.face x) := by
  have hd : 0 ≤ dTame (H.face x).ncard := by
    unfold dTame
    split_ifs <;> norm_num [tgt]
  linarith [hw x hx]

theorem finiteSetOfFaceMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (setOfFaceMeetingNode H x).Finite :=
  (Kepler.Text.Hypermap.faceSet_finite H).subset fun _ ⟨y, hy, hF, _⟩ =>
    hF ▸ (Kepler.Text.Hypermap.mem_darts_iff_face_mem H y).mp hy

theorem finiteSetOfNMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (x : α) :
    (setOfTrianglesMeetingNode H x).Finite ∧
      (setOfQuadrilateralsMeetingNode H x).Finite ∧
        (setOfExceptionalMeetingNode H x).Finite := by
  have hF := finiteSetOfFaceMeetingNode H x
  refine ⟨hF.subset ?_, hF.subset ?_, hF.subset ?_⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩; exact ⟨y, hy, rfl, hyx⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩; exact ⟨y, hy, rfl, hyx⟩
  · rintro F ⟨y, hy, rfl, _, hyx⟩; exact ⟨y, hy, rfl, hyx⟩

/-! ## §2 Face-Class Sets & Filter Bridges -/

/-- Faces of length ≤ 4 (triangles and quadrilaterals) meeting node `d`. -/
def setOfTQMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard ≤ 4}

/-- Pentagons (length = 5) meeting node `d`. -/
def setOfPentMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 5}

/-- Hexagons (length = 6) meeting node `d`. -/
def setOfHexMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) : Set (Set α) :=
  {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 6}

theorem setOfTriangles_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfTrianglesMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 3} := by
  ext f
  simp only [setOfTrianglesMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h3, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, h3⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h3⟩; exact ⟨y, hy, rfl, h3, hny⟩

theorem setOfQuads_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfQuadrilateralsMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ f.ncard = 4} := by
  ext f
  simp only [setOfQuadrilateralsMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h4, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, h4⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h4⟩; exact ⟨y, hy, rfl, h4, hny⟩

theorem setOfExcept_eq_filter {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    setOfExceptionalMeetingNode H d = {f | f ∈ setOfFaceMeetingNode H d ∧ 5 ≤ f.ncard} := by
  ext f
  simp only [setOfExceptionalMeetingNode, setOfFaceMeetingNode, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, hy, rfl, h4, hny⟩; exact ⟨⟨y, hy, rfl, hny⟩, by omega⟩
  · rintro ⟨⟨y, hy, rfl, hny⟩, h5⟩; exact ⟨y, hy, rfl, by omega, hny⟩

theorem finite_setOfTQMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfTQMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem finite_setOfPentMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfPentMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem finite_setOfHexMeetingNode {α : Type*} [DecidableEq α] (H : Hypermap α) (d : α) :
    (setOfHexMeetingNode H d).Finite :=
  (finiteSetOfFaceMeetingNode H d).subset fun _ hf => hf.1

theorem setOfTQ_eq_union {α : Type*} [DecidableEq α] (H : Hypermap α) (h9 : Tame9a H) (d : α) :
    setOfTQMeetingNode H d =
      setOfTrianglesMeetingNode H d ∪ setOfQuadrilateralsMeetingNode H d := by
  ext f
  rw [setOfTriangles_eq_filter, setOfQuads_eq_filter]
  simp only [setOfTQMeetingNode, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hf, hle4⟩
    obtain ⟨y, hy, rfl, hny⟩ := hf
    have hge3 : 3 ≤ (H.face y).ncard := (h9 y hy).1
    have hcases : (H.face y).ncard = 3 ∨ (H.face y).ncard = 4 := by omega
    rcases hcases with h3 | h4
    · exact Or.inl ⟨⟨y, hy, rfl, hny⟩, h3⟩
    · exact Or.inr ⟨⟨y, hy, rfl, hny⟩, h4⟩
  · rintro (⟨hf, h3⟩ | ⟨hf, h4⟩)
    · exact ⟨hf, by omega⟩
    · exact ⟨hf, by omega⟩

theorem setOfTQ_ncard_eq {α : Type*} [DecidableEq α] (H : Hypermap α) (h9 : Tame9a H) (d : α) :
    (setOfTQMeetingNode H d).ncard =
      (setOfTrianglesMeetingNode H d).ncard + (setOfQuadrilateralsMeetingNode H d).ncard := by
  rw [setOfTQ_eq_union H h9 d]
  have hdisj : Disjoint (setOfTrianglesMeetingNode H d) (setOfQuadrilateralsMeetingNode H d) := by
    rw [Set.disjoint_left, setOfTriangles_eq_filter, setOfQuads_eq_filter]
    intro f h3 h4; simp only [Set.mem_setOf_eq] at h3 h4; omega
  have hfin := finiteSetOfNMeetingNode H d
  exact Set.ncard_union_eq hdisj hfin.1 hfin.2.1

/-! ## §3 Floor Transfer & Zero-Floor-Loss Combiners -/

theorem wtFloorUnif_le_wt {α : Type*} {w : Set α → ℝ} {f : Set α} (hnn : 0 ≤ w f) :
    (wtFloorUnif w f : ℝ) ≤ w f * 10000 := by
  unfold wtFloorUnif nfloor
  have h : (0 : ℝ) ≤ w f * ((10000 : ℕ) : ℝ) := by push_cast; linarith
  exact by simpa using Nat.floor_le h

theorem wt_lt_wtFloorUnif_add_one {α : Type*} (w : Set α → ℝ) (f : Set α) :
    w f * 10000 < (wtFloorUnif w f : ℝ) + 1 := by
  unfold wtFloorUnif nfloor
  simpa using Nat.lt_floor_add_one (w f * ((10000 : ℕ) : ℝ))

private theorem nsum_cast_real' {α : Type*} {s : Set α} (f : α → ℕ) :
    (nsum s f : ℝ) = setSum s (fun x => (f x : ℝ)) := by
  by_cases hs : s.Finite
  · rw [nsum, dif_pos hs, setSum, dif_pos hs, Nat.cast_sum]
  · rw [nsum, dif_neg hs, setSum, dif_neg hs]; norm_num

private theorem setSum_le' {α : Type*} {s : Set α} (hs : s.Finite) {f g : α → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : setSum s f ≤ setSum s g := by
  rw [setSum, dif_pos hs, setSum, dif_pos hs]
  exact Finset.sum_le_sum fun x hx => h x (hs.mem_toFinset.1 hx)

private theorem setSum_mul_const' {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) (c : ℝ) : setSum s (fun x => f x * c) = setSum s f * c := by
  rw [setSum, dif_pos hs, setSum, dif_pos hs, Finset.sum_mul]

private theorem setSum_add_one' {α : Type*} {s : Set α} (hs : s.Finite) (g : α → ℕ) :
    setSum s (fun f => (g f : ℝ) + 1) = (nsum s g : ℝ) + (s.ncard : ℝ) := by
  have h1 : setSum s (fun f => (g f : ℝ) + 1) =
      setSum s (fun f => (g f : ℝ)) + setSum s (fun _ => (1 : ℝ)) := by
    rw [setSum, dif_pos hs, setSum, dif_pos hs, setSum, dif_pos hs, Finset.sum_add_distrib]
  have hc : setSum s (fun _ => (1 : ℝ)) = (s.ncard : ℝ) := by
    have hcard : hs.toFinset.card = s.ncard := (Set.ncard_eq_toFinset_card s hs).symm
    rw [setSum, dif_pos hs, Finset.sum_const]
    simp only [nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  rw [h1, ← nsum_cast_real', hc]

/-- Generic floor-safe transfer from real `setSum S w` to integer `nsum S (wtFloorUnif w)`:
if `(B : ℝ) + S.ncard ≤ setSum S w * 10000`, then `B ≤ nsum S (wtFloorUnif w)`. -/
theorem floor_sum_transfer {α : Type*} {S : Set (Set α)} (hS : S.Finite) (w : Set α → ℝ) {B : ℕ}
    (hB : (B : ℝ) + (S.ncard : ℝ) ≤ setSum S w * 10000) :
    B ≤ nsum S (wtFloorUnif w) := by
  by_cases hne : S.Nonempty
  · have hlt : setSum S (fun f => w f * 10000) < setSum S (fun f => (wtFloorUnif w f : ℝ) + 1) := by
      rw [setSum, dif_pos hS, setSum, dif_pos hS]
      refine Finset.sum_lt_sum (fun f _ => le_of_lt (wt_lt_wtFloorUnif_add_one w f)) ?_
      obtain ⟨f0, hf0⟩ := hne
      exact ⟨f0, hS.mem_toFinset.mpr hf0, wt_lt_wtFloorUnif_add_one w f0⟩
    rw [setSum_mul_const' hS w 10000, setSum_add_one' hS (wtFloorUnif w)] at hlt
    have hltNat : (B : ℝ) < (nsum S (wtFloorUnif w) : ℝ) + 1 := by linarith
    have hltNat' : B < nsum S (wtFloorUnif w) + 1 := by exact_mod_cast hltNat
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hsum0 : setSum (∅ : Set (Set α)) w = 0 := by simp [setSum]
    have hcard0 : (∅ : Set (Set α)).ncard = 0 := by simp
    rw [hsum0, hcard0] at hB
    have hB0 : B = 0 := by
      have : (B : ℝ) ≤ 0 := by linarith
      have : B ≤ 0 := by exact_mod_cast this
      omega
    rw [hB0]; exact Nat.zero_le _

/-- `Adm1Floor` holds for `wtFloorUnif w`. -/
theorem adm1FloorUnif_of_adm1 {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h1 : Adm1 H w) (h9 : Tame9a H) : Adm1Floor H (wtFloorUnif w) := by
  intro x hx
  have hle := h1 x hx
  have h3 : 3 ≤ (H.face x).ncard := (h9 x hx).1
  have htab : (squanderFace (H.face x).ncard : ℝ) ≤ dTame (H.face x).ncard * 10000 := by
    generalize (H.face x).ncard = n
    rcases eq_or_ne n 3 with rfl | hn3
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 4 with rfl | hn4
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 5 with rfl | hn5
    · norm_num [squanderFace, dTame]
    rcases eq_or_ne n 6 with rfl | hn6
    · norm_num [squanderFace, dTame]
    · have hs : squanderFace n = squanderTarget := by
        unfold squanderFace
        rw [if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6]
      have hd : dTame n = tgt := by
        unfold dTame
        rw [if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6]
      rw [hs, hd, squanderTarget]; norm_num [tgt]
  unfold wtFloorUnif nfloor
  exact Nat.le_floor (by push_cast; linarith)

/-- Total weight bound: `nsum H.faceSet (wtFloorUnif w) < squanderTarget`. -/
theorem totalWeightFloorUnif {α : Type*} [DecidableEq α] (H : Hypermap α) (w : Set α → ℝ)
    (h1 : Adm1 H w) (htw : setSum H.faceSet w < tgt) :
    nsum H.faceSet (wtFloorUnif w) < squanderTarget := by
  have hfin := Kepler.Text.Hypermap.faceSet_finite H
  have hpoint : ∀ f ∈ H.faceSet, (wtFloorUnif w f : ℝ) ≤ w f * 10000 := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := by
      simpa [Kepler.Text.Hypermap.faceSet, Kepler.Text.setOfOrbits, Kepler.Text.Hypermap.face] using hf
    exact wtFloorUnif_le_wt (wtFloorNN hx h1)
  have hle : (nsum H.faceSet (wtFloorUnif w) : ℝ) ≤ setSum H.faceSet w * 10000 := by
    rw [nsum_cast_real']
    calc setSum H.faceSet (fun f => (wtFloorUnif w f : ℝ))
        ≤ setSum H.faceSet (fun f => w f * 10000) := setSum_le' hfin hpoint
      _ = setSum H.faceSet w * 10000 := setSum_mul_const' hfin w 10000
  have hlt : (nsum H.faceSet (wtFloorUnif w) : ℝ) < (squanderTarget : ℝ) := by
    have h2' : tgt * 10000 = (squanderTarget : ℝ) := by unfold squanderTarget tgt; norm_num
    linarith
  exact Nat.cast_lt.mp hlt

/-- Zero-floor-loss combiner: if `B_tq ≤ nsum (setOfTQMeetingNode H d) w`
and `Adm1Floor H w`, then adding `r5` pentagons and `r6` hexagons gives
`B_tq + 4819 * r5 + 7120 * r6 ≤ nsum (setOfFaceMeetingNode H d) w`. -/
theorem nsum_faceMeeting_ge_tq_add_pent_hex {α : Type*} [DecidableEq α] (H : Hypermap α)
    (w : Set α → ℕ) (hadm1 : Adm1Floor H w) (d : α) {B_tq : ℕ}
    (hB : B_tq ≤ nsum (setOfTQMeetingNode H d) w) :
    B_tq + 4819 * (setOfPentMeetingNode H d).ncard + 7120 * (setOfHexMeetingNode H d).ncard ≤
      nsum (setOfFaceMeetingNode H d) w := by
  have hfinF := finiteSetOfFaceMeetingNode H d
  have hfinTQ := finite_setOfTQMeetingNode H d
  have hfinP := finite_setOfPentMeetingNode H d
  have hfinH := finite_setOfHexMeetingNode H d
  have hdisj_TQ_P : Disjoint hfinTQ.toFinset hfinP.toFinset := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have a := (hfinTQ.mem_toFinset.mp h1).2
    have b := (hfinP.mem_toFinset.mp h2).2
    omega
  have hdisj_TQP_H : Disjoint (hfinTQ.toFinset ∪ hfinP.toFinset) hfinH.toFinset := by
    rw [Finset.disjoint_left]; intro f h1 h2
    have c := (hfinH.mem_toFinset.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have a := (hfinTQ.mem_toFinset.mp h1).2; omega
    · have b := (hfinP.mem_toFinset.mp h1).2; omega
  have hsub : (hfinTQ.toFinset ∪ hfinP.toFinset) ∪ hfinH.toFinset ⊆ hfinF.toFinset := by
    intro f hf
    rw [hfinF.mem_toFinset]
    rcases Finset.mem_union.mp hf with hf | hf
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact (hfinTQ.mem_toFinset.mp hf).1
      · exact (hfinP.mem_toFinset.mp hf).1
    · exact (hfinH.mem_toFinset.mp hf).1
  have hsum_le := Finset.sum_le_sum_of_subset (f := w) hsub
  rw [Finset.sum_union hdisj_TQP_H, Finset.sum_union hdisj_TQ_P] at hsum_le
  have hP_ge : 4819 * (setOfPentMeetingNode H d).ncard ≤ ∑ f ∈ hfinP.toFinset, w f := by
    have hcard : hfinP.toFinset.card = (setOfPentMeetingNode H d).ncard :=
      (Set.ncard_eq_toFinset_card _ hfinP).symm
    calc 4819 * (setOfPentMeetingNode H d).ncard
        = ∑ _f ∈ hfinP.toFinset, 4819 := by rw [Finset.sum_const, smul_eq_mul, hcard, Nat.mul_comm]
      _ ≤ ∑ f ∈ hfinP.toFinset, w f := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨⟨y, hy, rfl, _⟩, h5⟩ := hfinP.mem_toFinset.mp hf
        have h1 := hadm1 y hy
        rw [h5, show squanderFace 5 = 4819 by decide] at h1
        exact h1
  have hH_ge : 7120 * (setOfHexMeetingNode H d).ncard ≤ ∑ f ∈ hfinH.toFinset, w f := by
    have hcard : hfinH.toFinset.card = (setOfHexMeetingNode H d).ncard :=
      (Set.ncard_eq_toFinset_card _ hfinH).symm
    calc 7120 * (setOfHexMeetingNode H d).ncard
        = ∑ _f ∈ hfinH.toFinset, 7120 := by rw [Finset.sum_const, smul_eq_mul, hcard, Nat.mul_comm]
      _ ≤ ∑ f ∈ hfinH.toFinset, w f := by
        refine Finset.sum_le_sum fun f hf => ?_
        obtain ⟨⟨y, hy, rfl, _⟩, h6⟩ := hfinH.mem_toFinset.mp hf
        have h1 := hadm1 y hy
        rw [h6, show squanderFace 6 = 7120 by decide] at h1
        exact h1
  rw [nsum, dif_pos hfinTQ] at hB
  rw [nsum, dif_pos hfinF]
  omega

/-- Zero-floor-loss combiner starting from triangles only. -/
theorem nsum_faceMeeting_ge_tri_add_pent_hex {α : Type*} [DecidableEq α] (H : Hypermap α)
    (w : Set α → ℕ) (hadm1 : Adm1Floor H w) (d : α) {B_tri : ℕ}
    (hB : B_tri ≤ nsum (setOfTrianglesMeetingNode H d) w) :
    B_tri + 4819 * (setOfPentMeetingNode H d).ncard + 7120 * (setOfHexMeetingNode H d).ncard ≤
      nsum (setOfFaceMeetingNode H d) w := by
  have hle_tq : nsum (setOfTrianglesMeetingNode H d) w ≤ nsum (setOfTQMeetingNode H d) w := by
    have hfinT := (finiteSetOfNMeetingNode H d).1
    have hfinTQ := finite_setOfTQMeetingNode H d
    rw [nsum, dif_pos hfinT, nsum, dif_pos hfinTQ]
    refine Finset.sum_le_sum_of_subset fun f hf => ?_
    rw [hfinTQ.mem_toFinset]
    have hmem := hfinT.mem_toFinset.mp hf
    rw [setOfTriangles_eq_filter] at hmem
    have h3 : f.ncard = 3 := hmem.2
    exact ⟨hmem.1, by omega⟩
  exact nsum_faceMeeting_ge_tq_add_pent_hex H w hadm1 d (le_trans hB hle_tq)

end Kepler.Text.Tame.Tight
