module

public import Kepler.Text.Hypermap.Planarity

@[expose] public section

/-!
# Convolution, Möbius Contours, and Combinatorial Jordan Curve Theorem

Möbius contour elimination and the combinatorial Jordan curve theorem for planar
hypermaps ported from Flyspeck `hypermap/hypermap.hl`:
* Convolution identities and `IsMoebiusContour` path shifting and gluing.
* Eliminating darts outside and along Möbius contours via `edgeWalkup`,
  `nodeWalkup`, and `faceWalkup`.
* Non-planarity of minimal 3-dart Möbius hypermaps and the combinatorial Jordan
  curve theorem (`not_exists_isMoebiusContour_of_planar`, Flyspeck `lemmaLIPYTUI`).
-/

namespace Kepler.Text

/-! ## Convolution (`hypermap.hl`:4793–4935) -/

/-- `hypermap.hl`:4793 `convolution_rep`。 -/
theorem mul_self_eq_one_iff_eq_inv {α : Type*} (p : Equiv.Perm α) :
    p * p = 1 ↔ p = p⁻¹ := by
  constructor
  · intro h; exact eq_inv_of_mul_eq_one_left h
  · intro h; nth_rewrite 1 [h]; exact inv_mul_cancel p

/-- `hypermap.hl`:4801 `convolution_inv`。 -/
theorem mul_self_eq_one_iff_inv_mul_self {α : Type*} (p : Equiv.Perm α) :
    p * p = 1 ↔ p⁻¹ * p⁻¹ = 1 := by
  constructor
  · intro h
    rw [← mul_inv_rev, h, inv_one]
  · intro h
    have h2 : p * p = (p⁻¹ * p⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
    rw [h2, h, inv_one]

/-- `hypermap.hl`:4816 `convolution_belong`。 -/
theorem PermutesOn.mul_self_eq_one_iff {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    (hp : PermutesOn p s) : p * p = 1 ↔ ∀ x ∈ s, p (p x) = x := by
  constructor
  · intro h x _
    have : (p * p) x = (1 : Equiv.Perm α) x := by rw [h]
    rwa [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at this
  · intro h
    ext x
    by_cases hx : x ∈ s
    · rw [Equiv.Perm.mul_apply, h x hx, Equiv.Perm.one_apply]
    · rw [Equiv.Perm.mul_apply, hp x hx, hp x hx, Equiv.Perm.one_apply]

namespace Hypermap

variable {α : Type*} [DecidableEq α] {x y z : α}

/-- `hypermap.hl`:4834 `edge_convolution`。 -/
theorem plain_iff_node_face_mul_apply (H : Hypermap α) :
    H.Plain ↔ ∀ x ∈ H.darts, H.nodeMap (H.faceMap (H.nodeMap (H.faceMap x))) = x := by
  unfold Plain
  rw [mul_self_eq_one_iff_inv_mul_self]
  have h1 : H.edgeMap⁻¹ = H.nodeMap * H.faceMap := H.inverse_hypermap_maps.1
  rw [h1, PermutesOn.mul_self_eq_one_iff (H.nodeMap_permutes.mul H.faceMap_permutes)]
  exact forall_congr' fun x => forall_congr' fun _ => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

/-- `hypermap.hl`:4843 `edge_map_convolution`。 -/
theorem plain_iff_edgeMap_eq (H : Hypermap α) :
    H.Plain ↔ H.edgeMap = H.nodeMap * H.faceMap := by
  unfold Plain
  rw [mul_self_eq_one_iff_eq_inv, H.inverse_hypermap_maps.1]

/-- `hypermap.hl`:4850 `lemma_convolution_evaluation`。 -/
theorem PermutesOn.apply_apply_self_iff_ncard_le_two {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    {x : α} (hp : PermutesOn p s) : p (p x) = x ↔ (orbitMap p x).ncard ≤ 2 := by
  constructor
  · intro h
    have h2 : (p ^ 2) x = x := by
      rw [pow_two, Equiv.Perm.mul_apply, h]
    exact card_orbit_le p (by omega) h2
  · intro h
    by_cases hfix : p x = x
    · simp [hfix]
    · have hfin := orbitMap_finite hp x
      have hge : 2 ≤ (orbitMap p x).ncard := by
        have hsub : ({x, p x} : Set α) ⊆ orbitMap p x :=
          Set.pair_subset (mem_orbitMap_self p x) (apply_mem_orbitMap p x)
        have h2 := Set.ncard_le_ncard hsub hfin
        rwa [Set.ncard_pair (Ne.symm hfix)] at h2
      have hcard : (orbitMap p x).ncard = 2 := by omega
      have hcycle := hp.pow_ncard_orbitMap_apply_self x
      rw [hcard, pow_two, Equiv.Perm.mul_apply] at hcycle
      exact hcycle

/-- `hypermap.hl`:4869 `lemma_orbit_of_size_2`。 -/
theorem PermutesOn.ncard_orbit_eq_two_iff {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    {x : α} (hp : PermutesOn p s) :
    (orbitMap p x).ncard = 2 ↔ p x ≠ x ∧ p (p x) = x := by
  constructor
  · intro h
    have hle : (orbitMap p x).ncard ≤ 2 := by omega
    have hpp : p (p x) = x := (PermutesOn.apply_apply_self_iff_ncard_le_two hp).mpr hle
    refine ⟨?_, hpp⟩
    intro hfix
    have h1 : orbitMap p x = {x} := (orbitMap_singleton_iff p x).mpr hfix
    rw [h1, Set.ncard_singleton] at h
    omega
  · rintro ⟨hfix, hpp⟩
    have hle : (orbitMap p x).ncard ≤ 2 := (PermutesOn.apply_apply_self_iff_ncard_le_two hp).mp hpp
    have hge : 2 ≤ (orbitMap p x).ncard := by
      have hsub : ({x, p x} : Set α) ⊆ orbitMap p x :=
        Set.pair_subset (mem_orbitMap_self p x) (apply_mem_orbitMap p x)
      have h2 := Set.ncard_le_ncard hsub (orbitMap_finite hp x)
      rwa [Set.ncard_pair (Ne.symm hfix)] at h2
    omega

/-- `hypermap.hl`:4905 `power_permutation_outside_domain`。 -/
theorem PermutesOn.pow_apply_eq_self_of_not_mem {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    {x : α} (hp : PermutesOn p s) (hx : x ∉ s) (n : ℕ) : (p ^ n) x = x :=
  hp.pow n x hx

/-- `hypermap.hl`:4895 `NODE_OF_SIZE_2`。 -/
theorem node_ncard_eq_two_iff (H : Hypermap α) (x : α) :
    (H.node x).ncard = 2 ↔ H.nodeMap x ≠ x ∧ H.nodeMap (H.nodeMap x) = x :=
  PermutesOn.ncard_orbit_eq_two_iff H.nodeMap_permutes

/-- `hypermap.hl`:4915 `lemma_node_exception`。 -/
theorem node_eq_singleton_of_not_mem (H : Hypermap α) (hx : x ∉ H.darts) :
    H.node x = {x} := (orbitMap_singleton_iff H.nodeMap x).mpr (H.nodeMap_permutes x hx)

/-- `hypermap.hl`:4921 `lemma_face_exception`。 -/
theorem face_eq_singleton_of_not_mem (H : Hypermap α) (hx : x ∉ H.darts) :
    H.face x = {x} := (orbitMap_singleton_iff H.faceMap x).mpr (H.faceMap_permutes x hx)

/-- `hypermap.hl`:4927 `lemma_simple_hypermap`。 -/
theorem Simple.apply (H : Hypermap α) (hs : H.Simple) (x : α) :
    H.node x ∩ H.face x = {x} := by
  by_cases hx : x ∈ H.darts
  · exact hs x hx
  · rw [H.node_eq_singleton_of_not_mem hx, H.face_eq_singleton_of_not_mem hx,
      Set.inter_self]

/-! ## Möbius Contours (`hypermap.hl`:4939–5058) -/

/-- `hypermap.hl`:4941 `is_Moebius_contour`。 -/
def IsMoebiusContour (H : Hypermap α) (p : ℕ → α) (k : ℕ) : Prop :=
  H.isInjContour p k ∧
    ∃ i j : ℕ, 0 < i ∧ i ≤ j ∧ j < k ∧ p j = H.nodeMap (p 0) ∧ p k = H.nodeMap (p i)

/-- `hypermap.hl`:4943 `lemma_contour_in_dart`。 -/
theorem contour_mem_darts (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp0 : p 0 ∈ H.darts) (hp : H.isContour p n) : p n ∈ H.darts := by
  induction n with
  | zero => exact hp0
  | succ k ih =>
    rw [H.isContour_succ] at hp
    rcases hp.2 with h | h
    · rw [h]; exact H.faceMap_apply_mem (ih hp.1)
    · rw [h]; exact H.nodeMap_symm_apply_mem (ih hp.1)

/-- `hypermap.hl`:4964 `lemma_darts_in_contour`。 -/
theorem contour_support_subset_darts (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp0 : p 0 ∈ H.darts) (hp : H.isContour p n) :
    (fun i => p i) '' ↑(Finset.range (n + 1)) ⊆ ↑H.darts := by
  rintro y ⟨i, hi, rfl⟩
  have hi' : i < n + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
  exact H.contour_mem_darts hp0 (H.isContour_mono hp (by omega))

/-- `hypermap.hl`:4975 `lemma_first_dart_on_inj_contour`。 -/
theorem first_dart_mem_of_injContour (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hn : 0 < n) (hp : H.isInjContour p n) : p 0 ∈ H.darts := by
  by_contra h0
  have key : ∀ m ≤ n, p m = p 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ k ih =>
      intro hkn
      have hk : p k = p 0 := ih (by omega)
      have hstep : H.oneStepContour (p k) (p (k + 1)) := by
        have hcont : H.isContour p n := (H.isInjContour_iff p n).mp hp |>.1
        exact (H.isContour_iff p n).mp hcont k (by omega)
      rcases hstep with h | h
      · rw [h, hk, H.faceMap_permutes _ h0]
      · rw [h, hk, H.nodeMap_permutes.symm _ h0]
  have hinj := (H.isInjContour_iff p n).mp hp |>.2
  exact hinj n 0 (by omega) (by omega) (key n le_rfl).symm

/-- `isInjContour` 的两两不同形式（`injOrbit_iff_pairwise` 的 contour 版）。 -/
theorem isInjContour_pairwise (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isInjContour p n) : ∀ i j : ℕ, i ≤ n → j ≤ n → p i = p j → i = j := by
  have hinj := (H.isInjContour_iff p n).mp hp |>.2
  intro i j hi hj heq
  rcases lt_trichotomy i j with hlt | heq' | hgt
  · exact absurd heq (hinj j i hj hlt)
  · exact heq'
  · exact absurd heq.symm (hinj i j hi hgt)

/-- `hypermap.hl`:5006 `lemma_darts_on_Moebius_contour`。 -/
theorem darts_on_Moebius_contour (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) :
    2 ≤ k ∧ p 0 ∈ H.darts ∧ k + 1 ≤ H.darts.card := by
  obtain ⟨hinj, i, j, hi0, hij, hjk, -, -⟩ := hp
  refine ⟨by omega, ?_, ?_⟩
  · exact H.first_dart_mem_of_injContour (by omega) hinj
  · have hp0 : p 0 ∈ H.darts := H.first_dart_mem_of_injContour (by omega) hinj
    have hsub := H.contour_support_subset_darts hp0 (H.isContour_of_isInjContour hinj)
    have hinjOn : Set.InjOn p ↑(Finset.range (k + 1)) := by
      intro a ha b hb hab
      have ha' : a < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have hb' : b < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
      exact H.isInjContour_pairwise hinj a b (by omega) (by omega) hab
    have hcard : ((fun i => p i) '' ↑(Finset.range (k + 1))).ncard = k + 1 := by
      rw [hinjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
    have hle := Set.ncard_le_ncard hsub H.darts.finite_toSet
    rw [hcard, Set.ncard_coe_finset] at hle
    exact hle

/-- `hypermap.hl`:5029 `lemma_Moebius_contour_points_subset_darts`。 -/
theorem Moebius_contour_points_subset_darts (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) :
    (fun i => p i) '' ↑(Finset.range (k + 1)) ⊆ ↑H.darts ∧
      ((fun i => p i) '' ↑(Finset.range (k + 1))).ncard = k + 1 := by
  obtain ⟨h2, hp0, -⟩ := H.darts_on_Moebius_contour hp
  refine ⟨H.contour_support_subset_darts hp0 (H.isContour_of_isInjContour hp.1), ?_⟩
  obtain ⟨hinj, -⟩ := hp
  have hinjOn : Set.InjOn p ↑(Finset.range (k + 1)) := by
    intro a ha b hb hab
    have ha' : a < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < k + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    exact H.isInjContour_pairwise hinj a b (by omega) (by omega) hab
  rw [hinjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- `hypermap.hl`:5045 `lemma_darts_is_Moebius_contour`。 -/
theorem darts_eq_of_Moebius_contour (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) (hcard : k + 1 = H.darts.card) :
    ↑H.darts = (fun i => p i) '' ↑(Finset.range (k + 1)) := by
  obtain ⟨hsub, hncard⟩ := H.Moebius_contour_points_subset_darts hp
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hncard, hcard, Set.ncard_coe_finset])
    H.darts.finite_toSet).symm

/-- `hypermap.hl`:5053 `lemma_point_in_support_of_sequence`。 -/
theorem mem_support_iff {α : Type*} {p : ℕ → α} {k : ℕ} {x : α} :
    x ∈ (fun i => p i) '' ↑(Finset.range (k + 1)) ↔ ∃ j ≤ k, x = p j := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mp hj |> Nat.lt_succ_iff.mp, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

/-- `hypermap.hl`:5055 `lemma_point_not_in_support_of_sequence`。 -/
theorem not_mem_support_iff {α : Type*} {p : ℕ → α} {k : ℕ} {x : α} :
    x ∉ (fun i => p i) '' ↑(Finset.range (k + 1)) ↔ ∀ j ≤ k, x ≠ p j := by
  rw [mem_support_iff]
  constructor
  · intro h j hj hcon
    exact h ⟨j, hj, hcon⟩
  · intro h hmem
    obtain ⟨j, hj, hcon⟩ := hmem
    exact h j hj hcon

/-- `hypermap.hl`:5174 `shift_path`。 -/
def shiftPath {α : Type*} (p : ℕ → α) (l : ℕ) : ℕ → α := fun i => p (l + i)

/-- `hypermap.hl`:5178 `lemma_shift_contour`。 -/
theorem isContour_shiftPath (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isContour p n) (l : ℕ) (hl : l ≤ n) : H.isContour (shiftPath p l) (n - l) := by
  rw [H.isContour_iff] at hp ⊢
  intro i hi
  have h := hp (l + i) (by omega)
  have h' : H.oneStepContour (p (l + i)) (p (l + (i + 1))) := by
    rw [(by omega : l + (i + 1) = l + i + 1)]
    exact h
  exact h'

/-- `hypermap.hl`:5191 `lemma_shift_inj_contour`。 -/
theorem isInjContour_shiftPath (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isInjContour p n) (l : ℕ) (hl : l ≤ n) :
    H.isInjContour (shiftPath p l) (n - l) := by
  rw [H.isInjContour_iff] at hp ⊢
  refine ⟨H.isContour_shiftPath hp.1 l hl, fun i j hi hj => ?_⟩
  exact hp.2 (l + i) (l + j) (by omega) (by omega)

/-- `hypermap.hl`:690 `join`（两路径的无缝拼接，中间不共享端点）。 -/
def joinPaths {α : Type*} (p q : ℕ → α) (n : ℕ) : ℕ → α :=
  fun i => if i ≤ n then p i else q (i - n - 1)

/-- `hypermap.hl`:693 `first_join_evaluation`。 -/
theorem joinPaths_apply_le {α : Type*} {p q : ℕ → α} {n i : ℕ} (h : i ≤ n) :
    joinPaths p q n i = p i := if_pos h

/-- `hypermap.hl`:697 `second_join_evaluation`。 -/
theorem joinPaths_apply_add {α : Type*} {p q : ℕ → α} {n : ℕ} (i : ℕ) :
    joinPaths p q n (n + (i + 1)) = q i := by
  have hle : ¬n + (i + 1) ≤ n := by omega
  have hsub : n + (i + 1) - n - 1 = i := by omega
  simp [joinPaths, hle]

/-- `hypermap.hl`:5204 `lemma_join_contours`。 -/
theorem isContour_joinPaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isContour p n) (hq : H.isContour q m) (h : H.oneStepContour (p n) (q 0)) :
    H.isContour (joinPaths p q n) (n + m + 1) := by
  rw [H.isContour_iff] at hp hq ⊢
  intro i hi
  by_cases hin : i < n
  · rw [joinPaths_apply_le hin.le, joinPaths_apply_le (by omega)]
    exact hp i hin
  · rcases (by omega : i = n ∨ n + 1 ≤ i) with hie | hin'
    · rw [hie, joinPaths_apply_le le_rfl]
      have h1 : joinPaths p q n (n + 1) = q 0 := by
        show joinPaths p q n (n + (0 + 1)) = q 0
        exact joinPaths_apply_add 0
      rw [h1]
      exact h
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = n + (j + 1) := ⟨i - (n + 1), by omega⟩
      have hj : j < m := by omega
      rw [joinPaths_apply_add j, show n + (j + 1) + 1 = n + ((j + 1) + 1) from by omega,
        joinPaths_apply_add (j + 1)]
      exact hq j hj

/-- `hypermap.hl`:5237 `lemma_join_inj_contours`。 -/
theorem isInjContour_joinPaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m)
    (h : H.oneStepContour (p n) (q 0))
    (hdisj : ∀ i ≤ n, ∀ j ≤ m, p i ≠ q j) :
    H.isInjContour (joinPaths p q n) (n + m + 1) := by
  rw [H.isInjContour_iff] at hp hq ⊢
  refine ⟨H.isContour_joinPaths hp.1 hq.1 h, fun i j hi hj => ?_⟩
  have hpj := hp.2
  have hqj := hq.2
  by_cases hi1 : i ≤ n
  · rw [joinPaths_apply_le hi1, joinPaths_apply_le (by omega)]
    exact hpj i j hi1 hj
  · obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = n + (i' + 1) := ⟨i - (n + 1), by omega⟩
    have hi'm : i' ≤ m := by omega
    rw [joinPaths_apply_add i']
    by_cases hj1 : j ≤ n
    · rw [joinPaths_apply_le hj1]
      exact hdisj j hj1 i' hi'm
    · obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = n + (j' + 1) := ⟨j - (n + 1), by omega⟩
      have hj' : j' < i' := by omega
      rw [joinPaths_apply_add j']
      exact hqj i' j' hi'm (by omega)

/-- `is_glueing`（`hypermap.hl`:653）：`glue` 的无重叠拼接条件。 -/
def IsGlueing {α : Type*} (p q : ℕ → α) (n m : ℕ) : Prop :=
  p n = q 0 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ m → q j ∉ (fun i => p i) '' ↑(Finset.range (n + 1))

/-- `hypermap.hl`:5249 `lemma_glue_inj_contours`。 -/
theorem isInjContour_gluePaths (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m) (hg : IsGlueing p q n m) :
    H.isInjContour (gluePaths p q n) (n + m) := by
  obtain ⟨hg0, hgdisj⟩ := hg
  rw [H.isInjContour_iff] at hp hq ⊢
  refine ⟨H.isContour_gluePaths hp.1 hq.1 hg0, fun i j hi hj => ?_⟩
  have hpj := hp.2
  have hqj := hq.2
  by_cases hi1 : i ≤ n
  · rw [gluePaths_apply_le hi1, gluePaths_apply_le (by omega)]
    exact hpj i j hi1 hj
  · obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = n + i' := ⟨i - n, by omega⟩
    have hi'0 : 1 ≤ i' := by omega
    have hi'm : i' ≤ m := by omega
    rw [gluePaths_apply_add hg0 i']
    by_cases hj1 : j ≤ n
    · rw [gluePaths_apply_le hj1]
      intro hcon
      exact hgdisj i' hi'0 hi'm ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), hcon⟩
    · obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = n + j' := ⟨j - n, by omega⟩
      have hj'0 : 1 ≤ j' := by omega
      have hj'lt : j' < i' := by omega
      rw [gluePaths_apply_add hg0 j']
      exact hqj i' j' hi'm (by omega)

/-- `hypermap.hl`:5257 `concatenate_two_contours`。 -/
theorem concatenate_two_contours (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m) (h : p n = q 0)
    (hdisj : ∀ j : ℕ, 0 < j → j ≤ m → ∀ i ≤ n, q j ≠ p i) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m) = q m ∧ H.isInjContour g (n + m) ∧
      (∀ i ≤ n, g i = p i) ∧ (∀ i ≤ m, g (n + i) = q i) := by
  have hg : IsGlueing p q n m := by
    refine ⟨h, fun j hj1 hjm hmem => ?_⟩
    obtain ⟨i, hi, hiq⟩ := hmem
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi))
    exact hdisj j (by omega) hjm i hi_le hiq.symm
  exact ⟨gluePaths p q n, gluePaths_apply_le (Nat.zero_le n), gluePaths_apply_add h m,
    H.isInjContour_gluePaths hp hq hg, fun i hi => gluePaths_apply_le hi,
    fun i _ => gluePaths_apply_add h i⟩

/-- `hypermap.hl`:5266 `concatenate_two_disjoint_contours`。 -/
theorem concatenate_two_disjoint_contours (H : Hypermap α) {p q : ℕ → α} {n m : ℕ}
    (hp : H.isInjContour p n) (hq : H.isInjContour q m)
    (h : H.oneStepContour (p n) (q 0))
    (hdisj : ∀ i ≤ n, ∀ j ≤ m, q j ≠ p i) :
    ∃ g : ℕ → α, g 0 = p 0 ∧ g (n + m + 1) = q m ∧ H.isInjContour g (n + m + 1) ∧
      (∀ i ≤ n, g i = p i) ∧ (∀ i ≤ m, g (n + i + 1) = q i) :=
  ⟨joinPaths p q n, joinPaths_apply_le (Nat.zero_le n),
    by rw [show n + m + 1 = n + (m + 1) from by omega, joinPaths_apply_add m],
    H.isInjContour_joinPaths hp hq h (fun i hi j hj => (hdisj i hi j hj).symm),
    fun i hi => joinPaths_apply_le hi, fun i _ => joinPaths_apply_add i⟩

/-- `hypermap.hl`:5353 `lemma_one_step_contour`。 -/
theorem oneStepContour_iff (H : Hypermap α) (x y : α) :
    H.oneStepContour x y ↔ y = H.faceMap x ∨ x = H.nodeMap y := by
  unfold oneStepContour
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ((Equiv.symm_apply_eq H.nodeMap).mp h.symm)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (((Equiv.symm_apply_eq H.nodeMap).mpr h).symm)

/-- `hypermap.hl`:5360 `lemma_only_one_orbit`。 -/
theorem PermutesOn.setOfOrbits_eq_singleton {α : Type*} {p : Equiv.Perm α} {s : Finset α}
    {x : α} (hp : PermutesOn p s) (h : orbitMap p x = ↑s) :
    setOfOrbits s p = {orbitMap p x} := by
  have hx : x ∈ s := by
    have h1 : x ∈ orbitMap p x := mem_orbitMap_self p x
    rw [h] at h1
    exact Finset.mem_coe.mp h1
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff]
    have hne : (orbitMap p y ∩ orbitMap p x).Nonempty := by
      refine ⟨y, mem_orbitMap_self p y, ?_⟩
      have hsub := orbitMap_subset_of_permutesOn hp hy
      rw [← h] at hsub
      exact hsub (mem_orbitMap_self p y)
    rcases orbitMap_disjoint_or_eq hp y x with hdis | heq
    · exact absurd hne (hdis.symm ▸ Set.not_nonempty_empty)
    · exact heq
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    rw [hu, h]
    exact ⟨x, hx, h⟩

/-- `hypermap.hl`:5383 `lemma_only_one_component`。 -/
theorem setOfComponents_eq_singleton (H : Hypermap α) {x : α}
    (h : H.combComponent x = ↑H.darts) : H.setOfComponents = {H.combComponent x} := by
  have hx : x ∈ H.darts := by
    have h1 : x ∈ H.combComponent x := H.mem_combComponent_self x
    rw [h] at h1
    exact Finset.mem_coe.mp h1
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff]
    have hne : (H.combComponent y ∩ H.combComponent x).Nonempty :=
      ⟨y, H.mem_combComponent_self y, by rw [h]; exact Finset.mem_coe.mp hy⟩
    rcases H.partition_components y x with heq | hdis
    · exact heq
    · exact absurd hne (hdis.symm ▸ Set.not_nonempty_empty)
  · intro hu
    rw [Set.mem_singleton_iff] at hu
    rw [hu]
    exact ⟨x, hx, rfl⟩

/-- `hypermap.hl`:5061 `lemma_eliminate_dart_ouside_Moebius_contour`。
`x` 避开整个 contour 时，walkup 保持 Moebius contour（`nodeMap_walkup`/
`faceMap_walkup` 的第三分量在接缝外逐点成立）。 -/
theorem isMoebiusContour_edgeWalkup_of_not_mem_support (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) {x : α}
    (hx : x ∉ (fun i => p i) '' ↑(Finset.range (k + 1))) :
    (H.edgeWalkup x).IsMoebiusContour p k := by
  have hni : ∀ i ≤ k, p i ≠ x := by
    intro i hi hcon
    exact hx ⟨i, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), hcon⟩
  obtain ⟨hinj, i, j, hi0, hij, hjk, h1, h2⟩ := hp
  have keyN : ∀ a ≤ k, ∀ b ≤ k, H.nodeMap (p a) = p b →
      (H.edgeWalkup x).nodeMap (p a) = p b := by
    intro a ha b hb hab
    have h3 : p a ≠ H.nodeMap.symm x := by
      intro hcon
      apply hx
      refine ⟨b, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      show p b = x
      rw [← hab, hcon]
      exact Equiv.apply_symm_apply _ _
    exact ((H.nodeMap_walkup x (p a)).2.2 ⟨hni a ha, h3⟩).trans hab
  have keyNs : ∀ a ≤ k, ∀ b ≤ k, H.nodeMap.symm (p a) = p b →
      (H.edgeWalkup x).nodeMap.symm (p a) = p b := by
    intro a ha b hb hab
    have h4 : (H.edgeWalkup x).nodeMap (p b) = p a :=
      keyN b hb a ha ((Equiv.symm_apply_eq H.nodeMap).mp hab).symm
    exact (Equiv.symm_apply_eq (H.edgeWalkup x).nodeMap).mpr h4.symm
  have keyF : ∀ a ≤ k, ∀ b ≤ k, H.faceMap (p a) = p b →
      (H.edgeWalkup x).faceMap (p a) = p b := by
    intro a ha b hb hab
    have h3 : p a ≠ H.faceMap.symm x := by
      intro hcon
      apply hx
      refine ⟨b, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      show p b = x
      rw [← hab, hcon]
      exact Equiv.apply_symm_apply _ _
    exact ((H.faceMap_walkup x (p a)).2.2 ⟨hni a ha, h3⟩).trans hab
  have hcont : (H.edgeWalkup x).isInjContour p k := by
    rw [H.isInjContour_iff p k] at hinj
    rw [(H.edgeWalkup x).isInjContour_iff p k]
    refine ⟨?_, hinj.2⟩
    rw [(H.edgeWalkup x).isContour_iff]
    intro a ha
    have hstep := (H.isContour_iff p k).mp hinj.1 a ha
    rcases hstep with hstep | hstep
    · exact Or.inl (keyF a (by omega) (a + 1) (by omega) hstep.symm).symm
    · exact Or.inr (keyNs a (by omega) (a + 1) (by omega) hstep.symm).symm
  refine ⟨hcont, i, j, hi0, hij, hjk, ?_, ?_⟩
  · exact (keyN 0 (by omega) j (by omega) h1.symm).symm
  · exact (keyN i (by omega) k (by omega) h2.symm).symm

/-- `hypermap.hl`:5279 `lemmaQZTPGJV`：contour 可提取为同端点的 inj contour。 -/
theorem exists_injContour_of_isContour (H : Hypermap α) {p : ℕ → α} {n : ℕ}
    (hp : H.isContour p n) :
    ∃ q : ℕ → α, ∃ m : ℕ, m ≤ n ∧ q 0 = p 0 ∧ q m = p n ∧ H.isInjContour q m ∧
      (∀ i < m, ∃ j : ℕ, i ≤ j ∧ j < n ∧ q i = p j ∧ q (i + 1) = p (j + 1)) := by
  induction n with
  | zero => exact ⟨p, 0, Nat.le_refl 0, rfl, rfl, trivial, fun i hi => by omega⟩
  | succ n ihn =>
    rw [H.isContour_succ] at hp
    obtain ⟨q, m, hmn, hq0, hqm, hq, hseg⟩ := ihn hp.1
    by_cases hk : ∃ k ≤ m, q k = p (n + 1)
    · obtain ⟨k, hkm, hkeq⟩ := hk
      refine ⟨q, k, by omega, hq0, hkeq, H.isInjContour_mono hq hkm, fun i hi => ?_⟩
      obtain ⟨j, hij, hjn, h1, h2⟩ := hseg i (by omega)
      exact ⟨j, hij, by omega, h1, h2⟩
    · -- 在末尾接一段常值路径 `p (n+1)`（长度 1）
      have hdisj : ∀ i ≤ m, ∀ j ≤ 0, (fun _ => p (n + 1)) j ≠ q i := by
        intro i hi j hj
        simp only
        intro hcon
        apply hk
        exact ⟨i, hi, hcon.symm⟩
      obtain ⟨g, hg0, hgm, hgpath, hg1, hg2⟩ := H.concatenate_two_disjoint_contours hq
        (by trivial : H.isInjContour (fun _ => p (n + 1)) 0) (by simpa [hqm] using hp.2) hdisj
      refine ⟨g, m + 1, by omega, hg0.trans hq0, hgm, hgpath, ?_⟩
      intro i hi
      rcases (by omega : i < m ∨ i = m) with him | hie
      · obtain ⟨j, hij, hjn, h1, h2⟩ := hseg i him
        refine ⟨j, hij, by omega, ?_, ?_⟩
        · rw [hg1 i (by omega)]; exact h1
        · rw [hg1 (i + 1) (by omega)]; exact h2
      · refine ⟨n, by omega, by omega, ?_, ?_⟩
        · rw [hie, hg1 m (Nat.le_refl m)]
          exact hqm
        · rw [hie, show m + 1 = m + 0 + 1 from by omega, hg2 0 (by omega)]

/-- `hypermap.hl`:5629 `dart_face_walkup`。 -/
theorem darts_faceWalkup (H : Hypermap α) (x : α) :
    (H.faceWalkup x).darts = H.darts.erase x := rfl

/-- `hypermap.hl`:5636 `lemma_card_face_walkup_dart`。 -/
theorem card_faceWalkup_dart (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.darts.card = (H.faceWalkup x).darts.card + 1 := by
  show H.darts.card = (H.darts.erase x).card + 1
  rw [Finset.card_erase_of_mem hx]
  have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- `hypermap.hl`:5662 `dart_node_walkup`。 -/
theorem darts_nodeWalkup (H : Hypermap α) (x : α) :
    (H.nodeWalkup x).darts = H.darts.erase x := rfl

/-- `hypermap.hl`:5669 `lemma_card_node_walkup_dart`。 -/
theorem card_nodeWalkup_dart (H : Hypermap α) {x : α} (hx : x ∈ H.darts) :
    H.darts.card = (H.nodeWalkup x).darts.card + 1 := by
  show H.darts.card = (H.darts.erase x).card + 1
  rw [Finset.card_erase_of_mem hx]
  have hpos : 0 < H.darts.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- `hypermap.hl`:5641 `face_map_face_walkup`（即 `edgeMap_walkup` 在 `shift²` 上的实例）。 -/
theorem faceMap_faceWalkup (H : Hypermap α) (x y : α) :
    (H.faceWalkup x).faceMap x = x ∧
    (H.edgeMap x ≠ x ∧ H.faceMap x ≠ x →
      (H.faceWalkup x).faceMap (H.edgeMap x) = H.faceMap x) ∧
    (H.nodeMap⁻¹ x ≠ x ∧ H.faceMap⁻¹ x ≠ x →
      (H.faceWalkup x).faceMap (H.faceMap⁻¹ x) = H.nodeMap⁻¹ x) ∧
    (y ≠ x ∧ y ≠ H.faceMap⁻¹ x ∧ y ≠ H.edgeMap x →
      (H.faceWalkup x).faceMap y = H.faceMap y) :=
  (H.shift.shift).edgeMap_walkup x y

/-- `hypermap.hl`:5652 `node_map_face_walkup`（即 `faceMap_walkup` 在 `shift²` 上的实例）。 -/
theorem nodeMap_faceWalkup (H : Hypermap α) (x y : α) :
    (H.faceWalkup x).nodeMap x = x ∧
    (H.faceWalkup x).nodeMap (H.nodeMap.symm x) = H.nodeMap x ∧
    (y ≠ x ∧ y ≠ H.nodeMap.symm x → (H.faceWalkup x).nodeMap y = H.nodeMap y) :=
  (H.shift.shift).faceMap_walkup x y

/-- `hypermap.hl`:5675 `node_map_node_walkup`（即 `edgeMap_walkup` 在 `shift` 上的实例）。 -/
theorem nodeMap_nodeWalkup (H : Hypermap α) (x y : α) :
    (H.nodeWalkup x).nodeMap x = x ∧
    (H.faceMap x ≠ x ∧ H.nodeMap x ≠ x →
      (H.nodeWalkup x).nodeMap (H.faceMap x) = H.nodeMap x) ∧
    (H.edgeMap⁻¹ x ≠ x ∧ H.nodeMap⁻¹ x ≠ x →
      (H.nodeWalkup x).nodeMap (H.nodeMap⁻¹ x) = H.edgeMap⁻¹ x) ∧
    (y ≠ x ∧ y ≠ H.nodeMap⁻¹ x ∧ y ≠ H.faceMap x →
      (H.nodeWalkup x).nodeMap y = H.nodeMap y) :=
  (H.shift).edgeMap_walkup x y

/-- `hypermap.hl`:5683 `face_map_node_walkup`（即 `nodeMap_walkup` 在 `shift` 上的实例）。 -/
theorem faceMap_nodeWalkup (H : Hypermap α) (x y : α) :
    (H.nodeWalkup x).faceMap x = x ∧
    (H.nodeWalkup x).faceMap (H.faceMap.symm x) = H.faceMap x ∧
    (y ≠ x ∧ y ≠ H.faceMap.symm x → (H.nodeWalkup x).faceMap y = H.faceMap y) :=
  (H.shift).nodeMap_walkup x y

/-- inj 序列中不同下标对应不同点的常用形式。 -/
theorem ne_of_pairwise {α : Type*} [DecidableEq α] {p : ℕ → α} {k : ℕ}
    (hinj : ∀ i j : ℕ, i ≤ k → j ≤ k → p i = p j → i = j) {a b : ℕ}
    (ha : a ≤ k) (hb : b ≤ k) (hab : a ≠ b) : p a ≠ p b :=
  fun hcon => hab (hinj a b ha hb hcon)

/-- `hypermap.hl`:5691 `lemma_face_walkup_second_segment_contour`。 -/
theorem isInjContour_faceWalkup_shift (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm : m < k) (hstep : H.nodeMap (p (m + 1)) = p m) :
    (H.faceWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  have hcont := H.isContour_of_isInjContour hp
  rw [(H.faceWalkup (p m)).isInjContour_iff]
  refine ⟨?_, fun i j hi hj hcon =>
    absurd (hinj (m + 1 + j) (m + 1 + i) (by omega) (by omega) hcon) (by omega)⟩
  rw [(H.faceWalkup (p m)).isContour_iff]
  intro i hi
  have hst := (H.isContour_iff p k).mp hcont (m + 1 + i) (by omega)
  show (H.faceWalkup (p m)).oneStepContour (p (m + 1 + i)) (p ((m + 1 + i) + 1))
  rcases hst with hst | hst
  · -- f 步：用 `faceMap_faceWalkup` 第 4 分量
    have hne1 := ne_of_pairwise hinj (by omega) (by omega) (by omega : m + 1 + i ≠ m)
    have hne2 : p (m + 1 + i) ≠ H.faceMap.symm (p m) := by
      intro hcon
      have h1 : p ((m + 1 + i) + 1) = p m := by
        rw [hst, hcon]; exact Equiv.apply_symm_apply _ _
      exact absurd (hinj ((m + 1 + i) + 1) m (by omega) (by omega) h1) (by omega)
    have hne3 : p (m + 1 + i) ≠ H.edgeMap (p m) := by
      intro hcon
      have h1 : H.nodeMap (p ((m + 1 + i) + 1)) = p m := by
        have h2 : H.faceMap (H.edgeMap (p m)) = p ((m + 1 + i) + 1) := (hcon ▸ hst).symm
        rw [← h2]; exact H.nfe_apply (p m)
      have h3 := H.nodeMap.injective (h1.trans hstep.symm)
      exact absurd (hinj ((m + 1 + i) + 1) (m + 1) (by omega) (by omega) h3) (by omega)
    exact Or.inl (hst.trans ((H.faceMap_faceWalkup (p m) _).2.2.2 ⟨hne1, hne2, hne3⟩).symm)
  · -- n⁻¹ 步：用 `nodeMap_faceWalkup` 第 3 分量
    have hne1 := ne_of_pairwise hinj (by omega) (by omega)
      (by omega : (m + 1 + i) + 1 ≠ m)
    have hne2 : p ((m + 1 + i) + 1) ≠ H.nodeMap.symm (p m) := by
      intro hcon
      have h1 : H.nodeMap (p ((m + 1 + i) + 1)) = p m := by
        rw [hcon]; exact Equiv.apply_symm_apply _ _
      have h2 := H.nodeMap.injective (h1.trans hstep.symm)
      exact absurd (hinj ((m + 1 + i) + 1) (m + 1) (by omega) (by omega) h2) (by omega)
    have h4 : H.nodeMap (p ((m + 1 + i) + 1)) = p (m + 1 + i) :=
      ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
    have h5 : (H.faceWalkup (p m)).nodeMap (p ((m + 1 + i) + 1)) = p (m + 1 + i) :=
      ((H.nodeMap_faceWalkup (p m) _).2.2 ⟨hne1, hne2⟩).trans h4
    exact Or.inr ((Equiv.symm_apply_eq (H.faceWalkup (p m)).nodeMap).mpr h5.symm).symm

/-- `hypermap.hl`:5774 `lemma_face_walkup_eliminate_dart_on_Moebius_contour`。 -/
theorem isInjContour_faceWalkup_eliminate (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm0 : 0 < m) (hm : m < k)
    (hstep : H.nodeMap (p (m + 1)) = p m) :
    (H.faceWalkup (p m)).isInjContour p (m - 1) ∧
      (H.faceWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - m - 1) ∧
      (H.faceWalkup (p m)).oneStepContour (p (m - 1)) (p (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  have hcont := H.isContour_of_isInjContour hp
  refine ⟨?_, H.isInjContour_faceWalkup_shift hp hm hstep, ?_⟩
  · rw [(H.faceWalkup (p m)).isInjContour_iff]
    refine ⟨?_, fun i j hi hj hcon => absurd (hinj i j (by omega) (by omega) hcon.symm) (by omega)⟩
    rw [(H.faceWalkup (p m)).isContour_iff]
    intro i hi
    have hst := (H.isContour_iff p k).mp hcont i (by omega)
    rcases hst with hst | hst
    · have hne1 := ne_of_pairwise hinj (by omega) (by omega) (by omega : i ≠ m)
      have hne2 : p i ≠ H.faceMap.symm (p m) := by
        intro hcon
        have h1 : p (i + 1) = p m := by
          rw [hst, hcon]; exact Equiv.apply_symm_apply _ _
        exact absurd (hinj (i + 1) m (by omega) (by omega) h1) (by omega)
      have hne3 : p i ≠ H.edgeMap (p m) := by
        intro hcon
        have h1 : H.nodeMap (p (i + 1)) = p m := by
          have h2 : H.faceMap (H.edgeMap (p m)) = p (i + 1) := (hcon ▸ hst).symm
          rw [← h2]; exact H.nfe_apply (p m)
        have h3 := H.nodeMap.injective (h1.trans hstep.symm)
        exact absurd (hinj (i + 1) (m + 1) (by omega) (by omega) h3) (by omega)
      exact Or.inl (hst.trans ((H.faceMap_faceWalkup (p m) _).2.2.2 ⟨hne1, hne2, hne3⟩).symm)
    · have hne1 := ne_of_pairwise hinj (by omega) (by omega) (by omega : i + 1 ≠ m)
      have hne2 : p (i + 1) ≠ H.nodeMap.symm (p m) := by
        intro hcon
        have h1 : H.nodeMap (p (i + 1)) = p m := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 := H.nodeMap.injective (h1.trans hstep.symm)
        exact absurd (hinj (i + 1) (m + 1) (by omega) (by omega) h2) (by omega)
      have h4 : H.nodeMap (p (i + 1)) = p i := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      have h5 : (H.faceWalkup (p m)).nodeMap (p (i + 1)) = p i :=
        ((H.nodeMap_faceWalkup (p m) _).2.2 ⟨hne1, hne2⟩).trans h4
      exact Or.inr ((Equiv.symm_apply_eq (H.faceWalkup (p m)).nodeMap).mpr h5.symm).symm
  · -- 连接步：`p (m-1) → p (m+1)`
    have hst := (H.isContour_iff p k).mp hcont (m - 1) (by omega)
    rw [(by omega : m - 1 + 1 = m)] at hst
    rcases hst with hst | hst
    · -- H 中 `p (m-1) →f p m`：用 `faceMap_faceWalkup` 第 3 分量
      have hL : p (m - 1) = H.faceMap.symm (p m) := by
        rw [hst]; exact (Equiv.symm_apply_apply _ _).symm
      have hcond1 : H.nodeMap⁻¹ (p m) ≠ p m := by
        show H.nodeMap.symm (p m) ≠ p m
        have h1 : H.nodeMap.symm (p m) = p (m + 1) :=
          (Equiv.symm_apply_eq H.nodeMap).mpr hstep.symm
        rw [h1]
        exact ne_of_pairwise hinj (by omega) (by omega) (by omega : m + 1 ≠ m)
      have hcond2 : H.faceMap⁻¹ (p m) ≠ p m := by
        show H.faceMap.symm (p m) ≠ p m
        rw [← hL]
        exact ne_of_pairwise hinj (by omega) (by omega) (by omega : m - 1 ≠ m)
      have h1 : (H.faceWalkup (p m)).faceMap (p (m - 1)) = H.nodeMap⁻¹ (p m) := by
        rw [hL]
        exact (H.faceMap_faceWalkup (p m) (p m)).2.2.1 ⟨hcond1, hcond2⟩
      have h2 : H.nodeMap.symm (p m) = p (m + 1) :=
        (Equiv.symm_apply_eq H.nodeMap).mpr hstep.symm
      exact Or.inl (h1.trans h2).symm
    · -- H 中 `n (p m) = p (m-1)`：用 `nodeMap_faceWalkup` 第 2 分量
      have hL : H.nodeMap (p m) = p (m - 1) := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      have h1 : (H.faceWalkup (p m)).nodeMap (p (m + 1)) = H.nodeMap (p m) := by
        have h2 : p (m + 1) = H.nodeMap.symm (p m) :=
          ((Equiv.symm_apply_eq H.nodeMap).mpr hstep.symm).symm
        rw [h2]
        exact (H.nodeMap_faceWalkup (p m) (p m)).2.1
      exact Or.inr (((Equiv.symm_apply_eq (H.faceWalkup (p m)).nodeMap).mpr
        (h1.trans hL).symm).symm)

/-- `hypermap.hl`:5888 `lemma_node_walkup_second_segment_contour`。 -/
theorem isInjContour_nodeWalkup_shift (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm : m < k) (hstep : p (m + 1) = H.faceMap (p m)) :
    (H.nodeWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  have hcont := H.isContour_of_isInjContour hp
  rw [(H.nodeWalkup (p m)).isInjContour_iff]
  refine ⟨?_, fun i j hi hj hcon =>
    absurd (hinj (m + 1 + j) (m + 1 + i) (by omega) (by omega) hcon) (by omega)⟩
  rw [(H.nodeWalkup (p m)).isContour_iff]
  intro i hi
  have hst := (H.isContour_iff p k).mp hcont (m + 1 + i) (by omega)
  show (H.nodeWalkup (p m)).oneStepContour (p (m + 1 + i)) (p ((m + 1 + i) + 1))
  rcases hst with hst | hst
  · have hne1 := ne_of_pairwise hinj (by omega) (by omega) (by omega : m + 1 + i ≠ m)
    have hne2 : p (m + 1 + i) ≠ H.faceMap.symm (p m) := by
      intro hcon
      have h1 : p ((m + 1 + i) + 1) = p m := by
        rw [hst, hcon]; exact Equiv.apply_symm_apply _ _
      exact absurd (hinj ((m + 1 + i) + 1) m (by omega) (by omega) h1) (by omega)
    exact Or.inl (hst.trans ((H.faceMap_nodeWalkup (p m) _).2.2 ⟨hne1, hne2⟩).symm)
  · have hne1 := ne_of_pairwise hinj (by omega) (by omega)
      (by omega : (m + 1 + i) + 1 ≠ m)
    have hne2 : p ((m + 1 + i) + 1) ≠ H.nodeMap⁻¹ (p m) := by
      intro hcon
      have h1 : H.nodeMap (p ((m + 1 + i) + 1)) = p m := by
        rw [hcon]; exact Equiv.apply_symm_apply _ _
      have h2 : p (m + 1 + i) = p m := by
        have h3 := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
        rw [h1] at h3
        exact h3.symm
      exact absurd (hinj (m + 1 + i) m (by omega) (by omega) h2) (by omega)
    have hne3 : p ((m + 1 + i) + 1) ≠ H.faceMap (p m) := by
      rw [← hstep]
      exact ne_of_pairwise hinj (by omega) (by omega)
        (by omega : (m + 1 + i) + 1 ≠ m + 1)
    have h4 : H.nodeMap (p ((m + 1 + i) + 1)) = p (m + 1 + i) :=
      ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
    have h5 : (H.nodeWalkup (p m)).nodeMap (p ((m + 1 + i) + 1)) = p (m + 1 + i) :=
      ((H.nodeMap_nodeWalkup (p m) _).2.2.2 ⟨hne1, hne2, hne3⟩).trans h4
    exact Or.inr ((Equiv.symm_apply_eq (H.nodeWalkup (p m)).nodeMap).mpr h5.symm).symm

/-- `hypermap.hl`:5969 `lemma_node_walkup_eliminate_dart_on_Moebius_contour`。 -/
theorem isInjContour_nodeWalkup_eliminate (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.isInjContour p k) (hm0 : 0 < m) (hm : m < k)
    (hstep : p (m + 1) = H.faceMap (p m)) :
    (H.nodeWalkup (p m)).isInjContour p (m - 1) ∧
      (H.nodeWalkup (p m)).isInjContour (shiftPath p (m + 1)) (k - m - 1) ∧
      (H.nodeWalkup (p m)).oneStepContour (p (m - 1)) (p (m + 1)) := by
  have hinj := H.isInjContour_pairwise hp
  have hcont := H.isContour_of_isInjContour hp
  refine ⟨?_, H.isInjContour_nodeWalkup_shift hp hm hstep, ?_⟩
  · rw [(H.nodeWalkup (p m)).isInjContour_iff]
    refine ⟨?_, fun i j hi hj hcon => absurd (hinj i j (by omega) (by omega) hcon.symm) (by omega)⟩
    rw [(H.nodeWalkup (p m)).isContour_iff]
    intro i hi
    have hst := (H.isContour_iff p k).mp hcont i (by omega)
    rcases hst with hst | hst
    · have hne1 := ne_of_pairwise hinj (by omega) (by omega) (by omega : i ≠ m)
      have hne2 : p i ≠ H.faceMap.symm (p m) := by
        intro hcon
        have h1 : p (i + 1) = p m := by
          rw [hst, hcon]; exact Equiv.apply_symm_apply _ _
        exact absurd (hinj (i + 1) m (by omega) (by omega) h1) (by omega)
      exact Or.inl (hst.trans ((H.faceMap_nodeWalkup (p m) _).2.2 ⟨hne1, hne2⟩).symm)
    · have hne1 := ne_of_pairwise hinj (by omega) (by omega) (by omega : i + 1 ≠ m)
      have hne2 : p (i + 1) ≠ H.nodeMap⁻¹ (p m) := by
        intro hcon
        have h1 : H.nodeMap (p (i + 1)) = p m := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p i = p m := by
          have h3 := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
          rw [h1] at h3
          exact h3.symm
        exact absurd (hinj i m (by omega) (by omega) h2) (by omega)
      have hne3 : p (i + 1) ≠ H.faceMap (p m) := by
        rw [← hstep]
        exact ne_of_pairwise hinj (by omega) (by omega) (by omega : i + 1 ≠ m + 1)
      have h4 : H.nodeMap (p (i + 1)) = p i := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      have h5 : (H.nodeWalkup (p m)).nodeMap (p (i + 1)) = p i :=
        ((H.nodeMap_nodeWalkup (p m) _).2.2.2 ⟨hne1, hne2, hne3⟩).trans h4
      exact Or.inr ((Equiv.symm_apply_eq (H.nodeWalkup (p m)).nodeMap).mpr h5.symm).symm
  · have hst := (H.isContour_iff p k).mp hcont (m - 1) (by omega)
    rw [(by omega : m - 1 + 1 = m)] at hst
    rcases hst with hst | hst
    · -- H 中 `p (m-1) →f p m`：`fNode (f⁻¹ (p m)) = f (p m) = p (m+1)`
      have hL : p (m - 1) = H.faceMap.symm (p m) := by
        rw [hst]; exact (Equiv.symm_apply_apply _ _).symm
      have h1 : (H.nodeWalkup (p m)).faceMap (p (m - 1)) = H.faceMap (p m) := by
        rw [hL]
        exact (H.faceMap_nodeWalkup (p m) (p m)).2.1
      exact Or.inl (h1.trans hstep.symm).symm
    · -- H 中 `n (p m) = p (m-1)`：`nodeNode (f (p m)) = n (p m)`
      have hL : H.nodeMap (p m) = p (m - 1) := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      have hcond1 : H.faceMap (p m) ≠ p m := by
        rw [← hstep]
        exact ne_of_pairwise hinj (by omega) (by omega) (by omega : m + 1 ≠ m)
      have hcond2 : H.nodeMap (p m) ≠ p m := by
        rw [hL]
        exact ne_of_pairwise hinj (by omega) (by omega) (by omega : m - 1 ≠ m)
      have h1 : (H.nodeWalkup (p m)).nodeMap (p (m + 1)) = H.nodeMap (p m) := by
        rw [hstep]
        exact (H.nodeMap_nodeWalkup (p m) (p m)).2.1 ⟨hcond1, hcond2⟩
      exact Or.inr (((Equiv.symm_apply_eq (H.nodeWalkup (p m)).nodeMap).mpr
        (h1.trans hL).symm).symm)

end Hypermap

/-- `hypermap.hl`:5406 `lemma_minimum_Moebius_hypermap`：3 个 dart 的 hypermap
有 Moebius contour 则非平面（LIPYTUI 的 `k = 2` 收尾分支）。 -/
theorem not_planar_of_Moebius_contour_card_three {α : Type*} [DecidableEq α]
    (H : Hypermap α) (hcard : H.darts.card = 3)
    (hmoe : ∃ p : ℕ → α, ∃ k : ℕ, H.IsMoebiusContour p k) : ¬ H.Planar := by
  obtain ⟨p, k, hp⟩ := hmoe
  obtain ⟨h2k, hp0, hks⟩ := H.darts_on_Moebius_contour hp
  have hk : k = 2 := by omega
  subst hk
  have hsup : ↑H.darts = (fun i => p i) '' ↑(Finset.range (2 + 1)) :=
    H.darts_eq_of_Moebius_contour hp (by rw [hcard])
  obtain ⟨hinj, i, j, hi0, hij, hjk, h1, h2⟩ := hp
  have hij12 : i = 1 ∧ j = 1 := by omega
  obtain ⟨rfl, rfl⟩ := hij12
  -- `p 1 = n (p 0)`，`p 2 = n (p 1)`
  have hF8 : p 2 = H.nodeMap (p 1) := h2
  -- inj 事实
  have hF9 : p 1 ≠ p 0 := ((H.isInjContour_iff p 2 |>.mp hinj).2 1 0 (by omega) (by omega)).symm
  have hF10 : p 2 ≠ p 1 := ((H.isInjContour_iff p 2 |>.mp hinj).2 2 1 (by omega) (by omega)).symm
  have hF11 : p 2 ≠ p 0 := ((H.isInjContour_iff p 2 |>.mp hinj).2 2 0 (by omega) (by omega)).symm
  have hcont := H.isContour_of_isInjContour hinj
  -- 第 0 步必为 f 步（n⁻¹ 步给 `n (p 1) = p 0 = p 2`，矛盾）
  have hF12 : p 1 = H.faceMap (p 0) := by
    have hst := (H.isContour_iff p 2).mp hcont 0 (by omega)
    rcases hst with hst | hst
    · exact hst
    · exfalso
      have h3 : H.nodeMap (p 1) = p 0 := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      exact hF11 (hF8.trans h3)
  -- 第 1 步必为 f 步（n⁻¹ 步给 `n (p 2) = p 1 = n (p 0)`，单射矛盾）
  have hF14 : p 2 = H.faceMap (p 1) := by
    have hst := (H.isContour_iff p 2).mp hcont 1 (by omega)
    rcases hst with hst | hst
    · exact hst
    · exfalso
      have h3 : H.nodeMap (p 2) = p 1 := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
      exact hF11 (H.nodeMap.injective (h3.trans h1))
  -- `f (p 2) = p 0`（`f (p 2) ∈ darts` 三选一，其余两个与单射矛盾）
  have hp2 : p 2 ∈ H.darts := by
    show p 2 ∈ (↑H.darts : Set α)
    rw [hsup]
    exact ⟨2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  have hp1 : p 1 ∈ H.darts := by
    show p 1 ∈ (↑H.darts : Set α)
    rw [hsup]
    exact ⟨1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  have hF17 : H.faceMap (p 2) = p 0 := by
    have hmem : H.faceMap (p 2) ∈ (↑H.darts : Set α) :=
      Finset.mem_coe.mpr (H.faceMap_apply_mem hp2)
    rw [hsup] at hmem
    obtain ⟨a, ha, haeq⟩ := hmem
    have ha' : a < 3 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact haeq.symm
    · exact absurd (H.faceMap.injective (haeq.symm.trans hF12)) hF11
    · exact absurd (H.faceMap.injective (haeq.symm.trans hF14)) hF10
  -- 三条轨道都充满整个 dart 集
  have hF20 : orbitMap H.faceMap (p 0) = ↑H.darts := by
    apply Set.Subset.antisymm (orbitMap_subset_of_permutesOn H.faceMap_permutes hp0)
    rw [hsup]
    rintro y ⟨a, ha, rfl⟩
    have ha' : a < 3 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact mem_orbitMap_self _ _
    · show p 1 ∈ orbitMap H.faceMap (p 0)
      rw [hF12]
      exact apply_mem_orbitMap _ _
    · exact ⟨2, by rw [pow_two, Equiv.Perm.mul_apply, ← hF12, ← hF14]⟩
  have hF21 : orbitMap H.nodeMap (p 0) = ↑H.darts := by
    apply Set.Subset.antisymm (orbitMap_subset_of_permutesOn H.nodeMap_permutes hp0)
    rw [hsup]
    rintro y ⟨a, ha, rfl⟩
    have ha' : a < 3 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact mem_orbitMap_self _ _
    · show p 1 ∈ orbitMap H.nodeMap (p 0)
      rw [h1]
      exact apply_mem_orbitMap _ _
    · exact ⟨2, by rw [pow_two, Equiv.Perm.mul_apply, ← h1, ← hF8]⟩
  -- `e (p 1) = p 2`，`e (p 2) = p 0`（`enf_apply` 的推论）
  have hE1 : H.edgeMap (p 1) = p 2 := by
    have h3 : H.edgeMap (H.nodeMap (H.faceMap (p 2))) = p 2 := H.enf_apply (p 2)
    rw [hF17, ← h1] at h3
    exact h3
  have hE2 : H.edgeMap (p 2) = p 0 := by
    have h3 : H.edgeMap (H.nodeMap (H.faceMap (p 0))) = p 0 := H.enf_apply (p 0)
    rw [← hF12, ← hF8] at h3
    exact h3
  have hF22 : orbitMap H.edgeMap (p 1) = ↑H.darts := by
    apply Set.Subset.antisymm (orbitMap_subset_of_permutesOn H.edgeMap_permutes hp1)
    rw [hsup]
    rintro y ⟨a, ha, rfl⟩
    have ha' : a < 3 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exact ⟨2, by rw [pow_two, Equiv.Perm.mul_apply, hE1, hE2]⟩
    · exact mem_orbitMap_self _ _
    · show p 2 ∈ orbitMap H.edgeMap (p 1)
      rw [← hE1]
      exact apply_mem_orbitMap _ _
  -- 一个组件、一条边、一个节点、一个面
  have hF23 : H.combComponent (p 0) = ↑H.darts := by
    apply Set.Subset.antisymm (H.combComponent_subset_darts hp0)
    rw [← hF21]
    exact H.node_subset_component (p 0)
  have hC : H.numberOfComponents = 1 := by
    show H.setOfComponents.ncard = 1
    rw [H.setOfComponents_eq_singleton hF23, Set.ncard_singleton]
  have hN : H.numberOfNodes = 1 := by
    show (setOfOrbits H.darts H.nodeMap).ncard = 1
    rw [Hypermap.PermutesOn.setOfOrbits_eq_singleton H.nodeMap_permutes hF21, Set.ncard_singleton]
  have hE : H.numberOfEdges = 1 := by
    show (setOfOrbits H.darts H.edgeMap).ncard = 1
    rw [Hypermap.PermutesOn.setOfOrbits_eq_singleton H.edgeMap_permutes hF22, Set.ncard_singleton]
  have hF : H.numberOfFaces = 1 := by
    show (setOfOrbits H.darts H.faceMap).ncard = 1
    rw [Hypermap.PermutesOn.setOfOrbits_eq_singleton H.faceMap_permutes hF20, Set.ncard_singleton]
  intro hplanar
  unfold Hypermap.Planar at hplanar
  rw [hN, hE, hF, hC, hcard] at hplanar
  omega

namespace Hypermap

variable {α : Type*} [DecidableEq α]

end Hypermap

namespace Hypermap

variable {α : Type*} [DecidableEq α]

/-- LIPYTUI 分支 (b)：`m < t` 且第 `m` 步为 f 步时，Moebius contour 迁移到 nodeWalkup。 -/
theorem isMoebiusContour_nodeWalkup_branch (H : Hypermap α) {p : ℕ → α} {k m t : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 0 < m) (_hmt : m ≤ t) (htk : t < k)
    (hpt : p t = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m)) (hlt : m < t)
    (hst : p (m + 1) = H.faceMap (p m)) :
    ∃ g : ℕ → α, (H.nodeWalkup (p m)).IsMoebiusContour g (k - 1) := by
  obtain ⟨hinj, -⟩ := hp
  have hinjp := H.isInjContour_pairwise hinj
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_nodeWalkup_eliminate hinj hm (by omega) hst
  have hdisj : ∀ i ≤ m - 1, ∀ j ≤ k - m - 1, (shiftPath p (m + 1)) j ≠ p i := by
    intro i hi j hj hcon
    have := hinjp (m + 1 + j) i (by omega) (by omega) hcon
    omega
  obtain ⟨g, hg0, hgm, hgpath, hg1, hg2⟩ :=
    (H.nodeWalkup (p m)).concatenate_two_disjoint_contours h4 h5 h6 hdisj
  have hgpath' : (H.nodeWalkup (p m)).isInjContour g (k - 1) := by
    have h1 : m - 1 + (k - m - 1) + 1 = k - 1 := by omega
    rwa [h1] at hgpath
  refine ⟨g, hgpath', m, t - 1, by omega, by omega, by omega, ?_, ?_⟩
  · have hN : (H.nodeWalkup (p m)).nodeMap (p 0) = H.nodeMap (p 0) := by
      have hne1 : p 0 ≠ p m := fun hcon => absurd (hinjp 0 m (by omega) (by omega) hcon) (by omega)
      have hne2 : p 0 ≠ H.nodeMap⁻¹ (p m) := by
        intro hcon
        have h1 : H.nodeMap (p 0) = p m := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p t = p m := hpt.trans h1
        exact absurd (hinjp t m (by omega) (by omega) h2) (by omega)
      have hne3 : p 0 ≠ H.faceMap (p m) := by
        intro hcon
        have h1 : p 0 = p (m + 1) := hcon.trans hst.symm
        exact absurd (hinjp 0 (m + 1) (by omega) (by omega) h1) (by omega)
      exact (H.nodeMap_nodeWalkup (p m) _).2.2.2 ⟨hne1, hne2, hne3⟩
    have hgt : g (t - 1) = p t := by
      have h1 := hg2 (t - m - 1) (by omega)
      rw [(by omega : (m - 1) + (t - m - 1) + 1 = t - 1)] at h1
      refine h1.trans ?_
      show p (m + 1 + (t - m - 1)) = p t
      rw [(by omega : m + 1 + (t - m - 1) = t)]
    rw [hg0, hN, hgt, hpt]
  · have hgm' : g m = p (m + 1) := by
      have h1 := hg2 0 (by omega)
      rw [(by omega : (m - 1) + 0 + 1 = m)] at h1
      refine h1.trans ?_
      show p (m + 1 + 0) = p (m + 1)
      rw [Nat.add_zero]
    have hNk : (H.nodeWalkup (p m)).nodeMap (p (m + 1)) = H.nodeMap (p m) := by
      have hne1 : H.faceMap (p m) ≠ p m := by
        rw [← hst]
        exact fun hcon => absurd (hinjp (m + 1) m (by omega) (by omega) hcon) (by omega)
      have hne2 : H.nodeMap (p m) ≠ p m := by
        rw [← hpk]
        exact fun hcon => absurd (hinjp k m (by omega) (by omega) hcon) (by omega)
      rw [hst]
      exact (H.nodeMap_nodeWalkup (p m) (p m)).2.1 ⟨hne1, hne2⟩
    have hgk : g (k - 1) = p k := by
      have h1 := hg2 (k - m - 1) (by omega)
      rw [(by omega : (m - 1) + (k - m - 1) + 1 = k - 1)] at h1
      refine h1.trans ?_
      show p (m + 1 + (k - m - 1)) = p k
      rw [(by omega : m + 1 + (k - m - 1) = k)]
    rw [hgk, hgm', hNk, hpk]

/-- LIPYTUI 分支 (c)：`m < t` 且第 `m` 步为 n⁻¹ 步时，Moebius contour 迁移到 faceWalkup。 -/
theorem isMoebiusContour_faceWalkup_branch (H : Hypermap α) {p : ℕ → α} {k m t : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 0 < m) (_hmt : m ≤ t) (htk : t < k)
    (hpt : p t = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m)) (hlt : m < t)
    (hst : p (m + 1) = H.nodeMap.symm (p m)) :
    ∃ g : ℕ → α, (H.faceWalkup (p m)).IsMoebiusContour g (k - 1) := by
  obtain ⟨hinj, -⟩ := hp
  have hinjp := H.isInjContour_pairwise hinj
  have hst' : H.nodeMap (p (m + 1)) = p m := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_faceWalkup_eliminate hinj hm (by omega) hst'
  have hdisj : ∀ i ≤ m - 1, ∀ j ≤ k - m - 1, (shiftPath p (m + 1)) j ≠ p i := by
    intro i hi j hj hcon
    have := hinjp (m + 1 + j) i (by omega) (by omega) hcon
    omega
  obtain ⟨g, hg0, hgm, hgpath, hg1, hg2⟩ :=
    (H.faceWalkup (p m)).concatenate_two_disjoint_contours h4 h5 h6 hdisj
  have hgpath' : (H.faceWalkup (p m)).isInjContour g (k - 1) := by
    have h1 : m - 1 + (k - m - 1) + 1 = k - 1 := by omega
    rwa [h1] at hgpath
  refine ⟨g, hgpath', m, t - 1, by omega, by omega, by omega, ?_, ?_⟩
  · have hN : (H.faceWalkup (p m)).nodeMap (p 0) = H.nodeMap (p 0) := by
      have hne1 : p 0 ≠ p m := fun hcon => absurd (hinjp 0 m (by omega) (by omega) hcon) (by omega)
      have hne2 : p 0 ≠ H.nodeMap.symm (p m) := by
        intro hcon
        have h1 : H.nodeMap (p 0) = p m := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p t = p m := hpt.trans h1
        exact absurd (hinjp t m (by omega) (by omega) h2) (by omega)
      exact (H.nodeMap_faceWalkup (p m) _).2.2 ⟨hne1, hne2⟩
    have hgt : g (t - 1) = p t := by
      have h1 := hg2 (t - m - 1) (by omega)
      rw [(by omega : (m - 1) + (t - m - 1) + 1 = t - 1)] at h1
      refine h1.trans ?_
      show p (m + 1 + (t - m - 1)) = p t
      rw [(by omega : m + 1 + (t - m - 1) = t)]
    rw [hg0, hN, hgt, hpt]
  · have hgm' : g m = p (m + 1) := by
      have h1 := hg2 0 (by omega)
      rw [(by omega : (m - 1) + 0 + 1 = m)] at h1
      refine h1.trans ?_
      show p (m + 1 + 0) = p (m + 1)
      rw [Nat.add_zero]
    have hNk : (H.faceWalkup (p m)).nodeMap (p (m + 1)) = H.nodeMap (p m) := by
      rw [hst]
      exact (H.nodeMap_faceWalkup (p m) (p m)).2.1
    have hgk : g (k - 1) = p k := by
      have h1 := hg2 (k - m - 1) (by omega)
      rw [(by omega : (m - 1) + (k - m - 1) + 1 = k - 1)] at h1
      refine h1.trans ?_
      show p (m + 1 + (k - m - 1)) = p k
      rw [(by omega : m + 1 + (k - m - 1) = k)]
    rw [hgk, hgm', hNk, hpk]

/-- LIPYTUI 分支 (d1)：`m = t > 1` 且第 0 步为 f 步时，Moebius contour
迁移到 `nodeWalkup (p 0)`（路径 `shiftPath p 1`，长度 `k - 1`，下标 `(m-1, m-1)`）。 -/
theorem isMoebiusContour_nodeWalkup_branch_eq_f (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 1 < m) (hmk : m < k)
    (hpm : p m = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m))
    (hst : p 1 = H.faceMap (p 0)) :
    ∃ g : ℕ → α, (H.nodeWalkup (p 0)).IsMoebiusContour g (k - 1) := by
  obtain ⟨hinj, -⟩ := hp
  have hinjp := H.isInjContour_pairwise hinj
  have h5 := H.isInjContour_nodeWalkup_shift hinj (by omega) hst
  have h5' : (H.nodeWalkup (p 0)).isInjContour (shiftPath p 1) (k - 1) := by
    have h1 : k - (0 + 1) = k - 1 := by omega
    rwa [h1] at h5
  refine ⟨shiftPath p 1, h5', m - 1, m - 1, by omega, by omega, by omega, ?_, ?_⟩
  · -- `g (m-1) = nodeMap G (g 0)`：`g 0 = p 1 = f (p 0)` 由第 2 分量求值
    have hN : (H.nodeWalkup (p 0)).nodeMap (p 1) = H.nodeMap (p 0) := by
      have hne1 : H.faceMap (p 0) ≠ p 0 := by
        rw [← hst]
        exact fun hcon => absurd (hinjp 1 0 (by omega) (by omega) hcon) (by omega)
      have hne2 : H.nodeMap (p 0) ≠ p 0 := by
        rw [← hpm]
        exact fun hcon => absurd (hinjp m 0 (by omega) (by omega) hcon) (by omega)
      rw [hst]
      exact (H.nodeMap_nodeWalkup (p 0) (p 0)).2.1 ⟨hne1, hne2⟩
    show (shiftPath p 1) (m - 1) = (H.nodeWalkup (p 0)).nodeMap ((shiftPath p 1) 0)
    show p (1 + (m - 1)) = (H.nodeWalkup (p 0)).nodeMap (p (1 + 0))
    rw [(by omega : 1 + (m - 1) = m), (by omega : (1 : ℕ) + 0 = 1), hN, hpm]
  · -- `g (k-1) = nodeMap G (g (m-1))`：`nodeMap G (p m) = n (p m)` 由第 4 分量求值
    have hN : (H.nodeWalkup (p 0)).nodeMap (p m) = H.nodeMap (p m) := by
      have hne1 : p m ≠ p 0 :=
        fun hcon => absurd (hinjp m 0 (by omega) (by omega) hcon) (by omega)
      have hne2 : p m ≠ H.nodeMap⁻¹ (p 0) := by
        intro hcon
        have h1 : H.nodeMap (p m) = p 0 := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p k = p 0 := hpk.trans h1
        exact absurd (hinjp k 0 (by omega) (by omega) h2) (by omega)
      have hne3 : p m ≠ H.faceMap (p 0) := by
        intro hcon
        have h1 : p m = p 1 := hcon.trans hst.symm
        exact absurd (hinjp m 1 (by omega) (by omega) h1) (by omega)
      exact (H.nodeMap_nodeWalkup (p 0) _).2.2.2 ⟨hne1, hne2, hne3⟩
    show (shiftPath p 1) (k - 1) = (H.nodeWalkup (p 0)).nodeMap ((shiftPath p 1) (m - 1))
    show p (1 + (k - 1)) = (H.nodeWalkup (p 0)).nodeMap (p (1 + (m - 1)))
    rw [(by omega : 1 + (k - 1) = k), (by omega : 1 + (m - 1) = m), hN, hpk]

/-- LIPYTUI 分支 (d2)：`m = t > 1` 且第 0 步为 n⁻¹ 步时，Moebius contour
迁移到 `faceWalkup (p 0)`。 -/
theorem isMoebiusContour_faceWalkup_branch_eq_n (H : Hypermap α) {p : ℕ → α} {k m : ℕ}
    (hp : H.IsMoebiusContour p k) (hm : 1 < m) (hmk : m < k)
    (hpm : p m = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p m))
    (hst : p 1 = H.nodeMap.symm (p 0)) :
    ∃ g : ℕ → α, (H.faceWalkup (p 0)).IsMoebiusContour g (k - 1) := by
  obtain ⟨hinj, -⟩ := hp
  have hinjp := H.isInjContour_pairwise hinj
  have hst' : H.nodeMap (p 1) = p 0 := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
  have h5 := H.isInjContour_faceWalkup_shift hinj (by omega) hst'
  have h5' : (H.faceWalkup (p 0)).isInjContour (shiftPath p 1) (k - 1) := by
    have h1 : k - (0 + 1) = k - 1 := by omega
    rwa [h1] at h5
  refine ⟨shiftPath p 1, h5', m - 1, m - 1, by omega, by omega, by omega, ?_, ?_⟩
  · -- `g (m-1) = nodeMap G (g 0)`：`nodeMap G (n⁻¹ (p 0)) = n (p 0)`（第 2 分量）
    have hN : (H.faceWalkup (p 0)).nodeMap (p 1) = H.nodeMap (p 0) := by
      rw [hst]
      exact (H.nodeMap_faceWalkup (p 0) (p 0)).2.1
    show (shiftPath p 1) (m - 1) = (H.faceWalkup (p 0)).nodeMap ((shiftPath p 1) 0)
    show p (1 + (m - 1)) = (H.faceWalkup (p 0)).nodeMap (p (1 + 0))
    rw [(by omega : 1 + (m - 1) = m), (by omega : (1 : ℕ) + 0 = 1), hN, hpm]
  · have hN : (H.faceWalkup (p 0)).nodeMap (p m) = H.nodeMap (p m) := by
      have hne1 : p m ≠ p 0 :=
        fun hcon => absurd (hinjp m 0 (by omega) (by omega) hcon) (by omega)
      have hne2 : p m ≠ H.nodeMap.symm (p 0) := by
        intro hcon
        have h1 : H.nodeMap (p m) = p 0 := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p k = p 0 := hpk.trans h1
        exact absurd (hinjp k 0 (by omega) (by omega) h2) (by omega)
      exact (H.nodeMap_faceWalkup (p 0) _).2.2 ⟨hne1, hne2⟩
    show (shiftPath p 1) (k - 1) = (H.faceWalkup (p 0)).nodeMap ((shiftPath p 1) (m - 1))
    show p (1 + (k - 1)) = (H.faceWalkup (p 0)).nodeMap (p (1 + (m - 1)))
    rw [(by omega : 1 + (k - 1) = k), (by omega : 1 + (m - 1) = m), hN, hpk]

/-- LIPYTUI 分支 (e1)：`m = t = 1` 且 `2 < k`、第 `k-1` 步为 f 步时，
Moebius contour 迁移到 `nodeWalkup (p (k-1))`（拼接 `p[0..k-2]` 与 `p[k]`，
下标 `(1, 1)`，长度 `k - 1`）。 -/
theorem isMoebiusContour_nodeWalkup_branch_one_f (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) (hk : 2 < k)
    (hp1 : p 1 = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p 1))
    (hst : p k = H.faceMap (p (k - 1))) :
    ∃ g : ℕ → α, (H.nodeWalkup (p (k - 1))).IsMoebiusContour g (k - 1) := by
  obtain ⟨hinj, -⟩ := hp
  have hinjp := H.isInjContour_pairwise hinj
  have hst' : p ((k - 1) + 1) = H.faceMap (p (k - 1)) := by
    rw [(by omega : k - 1 + 1 = k)]
    exact hst
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_nodeWalkup_eliminate hinj (by omega) (by omega) hst'
  have hdisj : ∀ i ≤ k - 1 - 1, ∀ j ≤ k - (k - 1) - 1, (shiftPath p ((k - 1) + 1)) j ≠ p i := by
    intro i hi j hj hcon
    have hjk : j = 0 := by omega
    rw [hjk] at hcon
    have hcon' : p k = p i := by
      have h1 : (shiftPath p ((k - 1) + 1)) 0 = p k := by
        show p ((k - 1) + 1 + 0) = p k
        rw [(by omega : (k - 1) + 1 + 0 = k)]
      rwa [h1] at hcon
    exact absurd (hinjp k i (by omega) (by omega) hcon') (by omega)
  obtain ⟨g, hg0, hgm, hgpath, hg1, hg2⟩ :=
    (H.nodeWalkup (p (k - 1))).concatenate_two_disjoint_contours h4 h5 h6 hdisj
  have hgpath' : (H.nodeWalkup (p (k - 1))).isInjContour g (k - 1) := by
    have h1 : k - 1 - 1 + (k - (k - 1) - 1) + 1 = k - 1 := by omega
    rwa [h1] at hgpath
  refine ⟨g, hgpath', 1, 1, by omega, by omega, by omega, ?_, ?_⟩
  · -- `g 1 = nodeMap G (g 0)`：`nodeMap G (p 0) = n (p 0) = p 1`（第 4 分量）
    have hN : (H.nodeWalkup (p (k - 1))).nodeMap (p 0) = H.nodeMap (p 0) := by
      have hne1 : p 0 ≠ p (k - 1) :=
        fun hcon => absurd (hinjp 0 (k - 1) (by omega) (by omega) hcon) (by omega)
      have hne2 : p 0 ≠ H.nodeMap⁻¹ (p (k - 1)) := by
        intro hcon
        have h1 : H.nodeMap (p 0) = p (k - 1) := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p 1 = p (k - 1) := hp1.trans h1
        exact absurd (hinjp 1 (k - 1) (by omega) (by omega) h2) (by omega)
      have hne3 : p 0 ≠ H.faceMap (p (k - 1)) := by
        intro hcon
        have h1 : p 0 = p k := hcon.trans hst.symm
        exact absurd (hinjp 0 k (by omega) (by omega) h1) (by omega)
      exact (H.nodeMap_nodeWalkup (p (k - 1)) _).2.2.2 ⟨hne1, hne2, hne3⟩
    have hg1' : g 1 = p 1 := hg1 1 (by omega)
    rw [hg1', hg0, hN, hp1]
  · -- `g (k-1) = nodeMap G (g 1)`：`nodeMap G (p 1) = n (p 1) = p k`（第 4 分量）
    have hN : (H.nodeWalkup (p (k - 1))).nodeMap (p 1) = H.nodeMap (p 1) := by
      have hne1 : p 1 ≠ p (k - 1) :=
        fun hcon => absurd (hinjp 1 (k - 1) (by omega) (by omega) hcon) (by omega)
      have hne2 : p 1 ≠ H.nodeMap⁻¹ (p (k - 1)) := by
        intro hcon
        have h1 : H.nodeMap (p 1) = p (k - 1) := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p k = p (k - 1) := hpk.trans h1
        exact absurd (hinjp k (k - 1) (by omega) (by omega) h2) (by omega)
      have hne3 : p 1 ≠ H.faceMap (p (k - 1)) := by
        intro hcon
        have h1 : p 1 = p k := hcon.trans hst.symm
        exact absurd (hinjp 1 k (by omega) (by omega) h1) (by omega)
      exact (H.nodeMap_nodeWalkup (p (k - 1)) _).2.2.2 ⟨hne1, hne2, hne3⟩
    have hgk : g (k - 1) = p k := by
      have h1 := hg2 (k - (k - 1) - 1) (by omega)
      rw [(by omega : (k - 1 - 1) + (k - (k - 1) - 1) + 1 = k - 1)] at h1
      refine h1.trans ?_
      show p ((k - 1) + 1 + (k - (k - 1) - 1)) = p k
      rw [(by omega : (k - 1) + 1 + (k - (k - 1) - 1) = k)]
    have hg1' : g 1 = p 1 := hg1 1 (by omega)
    rw [hgk, hg1', hN, hpk]

/-- LIPYTUI 分支 (e2)：`m = t = 1` 且 `2 < k`、第 `k-1` 步为 n⁻¹ 步时，
Moebius contour 迁移到 `faceWalkup (p (k-1))`。 -/
theorem isMoebiusContour_faceWalkup_branch_one_n (H : Hypermap α) {p : ℕ → α} {k : ℕ}
    (hp : H.IsMoebiusContour p k) (hk : 2 < k)
    (hp1 : p 1 = H.nodeMap (p 0)) (hpk : p k = H.nodeMap (p 1))
    (hst : p k = H.nodeMap.symm (p (k - 1))) :
    ∃ g : ℕ → α, (H.faceWalkup (p (k - 1))).IsMoebiusContour g (k - 1) := by
  obtain ⟨hinj, -⟩ := hp
  have hinjp := H.isInjContour_pairwise hinj
  have hst' : H.nodeMap (p k) = p (k - 1) := ((Equiv.symm_apply_eq H.nodeMap).mp hst.symm).symm
  have hst'' : H.nodeMap (p ((k - 1) + 1)) = p (k - 1) := by
    rw [(by omega : k - 1 + 1 = k)]
    exact hst'
  obtain ⟨h4, h5, h6⟩ := H.isInjContour_faceWalkup_eliminate hinj (by omega) (by omega) hst''
  have hdisj : ∀ i ≤ k - 1 - 1, ∀ j ≤ k - (k - 1) - 1, (shiftPath p ((k - 1) + 1)) j ≠ p i := by
    intro i hi j hj hcon
    have hjk : j = 0 := by omega
    rw [hjk] at hcon
    have hcon' : p k = p i := by
      have h1 : (shiftPath p ((k - 1) + 1)) 0 = p k := by
        show p ((k - 1) + 1 + 0) = p k
        rw [(by omega : (k - 1) + 1 + 0 = k)]
      rwa [h1] at hcon
    exact absurd (hinjp k i (by omega) (by omega) hcon') (by omega)
  obtain ⟨g, hg0, hgm, hgpath, hg1, hg2⟩ :=
    (H.faceWalkup (p (k - 1))).concatenate_two_disjoint_contours h4 h5 h6 hdisj
  have hgpath' : (H.faceWalkup (p (k - 1))).isInjContour g (k - 1) := by
    have h1 : k - 1 - 1 + (k - (k - 1) - 1) + 1 = k - 1 := by omega
    rwa [h1] at hgpath
  refine ⟨g, hgpath', 1, 1, by omega, by omega, by omega, ?_, ?_⟩
  · -- `g 1 = nodeMap G (g 0)`：`nodeMap G (p 0) = n (p 0) = p 1`（第 3 分量）
    have hN : (H.faceWalkup (p (k - 1))).nodeMap (p 0) = H.nodeMap (p 0) := by
      have hne1 : p 0 ≠ p (k - 1) :=
        fun hcon => absurd (hinjp 0 (k - 1) (by omega) (by omega) hcon) (by omega)
      have hne2 : p 0 ≠ H.nodeMap.symm (p (k - 1)) := by
        intro hcon
        have h1 : H.nodeMap (p 0) = p (k - 1) := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p 1 = p (k - 1) := hp1.trans h1
        exact absurd (hinjp 1 (k - 1) (by omega) (by omega) h2) (by omega)
      exact (H.nodeMap_faceWalkup (p (k - 1)) _).2.2 ⟨hne1, hne2⟩
    have hg1' : g 1 = p 1 := hg1 1 (by omega)
    rw [hg1', hg0, hN, hp1]
  · -- `g (k-1) = nodeMap G (g 1)`：`nodeMap G (p 1) = n (p 1) = p k`（第 3 分量）
    have hN : (H.faceWalkup (p (k - 1))).nodeMap (p 1) = H.nodeMap (p 1) := by
      have hne1 : p 1 ≠ p (k - 1) :=
        fun hcon => absurd (hinjp 1 (k - 1) (by omega) (by omega) hcon) (by omega)
      have hne2 : p 1 ≠ H.nodeMap.symm (p (k - 1)) := by
        intro hcon
        have h1 : H.nodeMap (p 1) = p (k - 1) := by
          rw [hcon]; exact Equiv.apply_symm_apply _ _
        have h2 : p k = p (k - 1) := hpk.trans h1
        exact absurd (hinjp k (k - 1) (by omega) (by omega) h2) (by omega)
      exact (H.nodeMap_faceWalkup (p (k - 1)) _).2.2 ⟨hne1, hne2⟩
    have hgk : g (k - 1) = p k := by
      have h1 := hg2 (k - (k - 1) - 1) (by omega)
      rw [(by omega : (k - 1 - 1) + (k - (k - 1) - 1) + 1 = k - 1)] at h1
      refine h1.trans ?_
      show p ((k - 1) + 1 + (k - (k - 1) - 1)) = p k
      rw [(by omega : (k - 1) + 1 + (k - (k - 1) - 1) = k)]
    have hg1' : g 1 = p 1 := hg1 1 (by omega)
    rw [hgk, hg1', hN, hpk]

/-- `hypermap.hl`:6080 `lemmaLIPYTUI`（组合 Jordan 曲线定理：
平面 hypermap 上不存在 Moebius contour）。 -/
theorem not_exists_isMoebiusContour_of_planar {α : Type*} [DecidableEq α]
    (H : Hypermap α) (hplanar : H.Planar) :
    ¬ ∃ p : ℕ → α, ∃ k : ℕ, H.IsMoebiusContour p k := by
  have key : ∀ n : ℕ, ∀ H : Hypermap α, H.darts.card ≤ n → H.Planar →
      ¬ ∃ p : ℕ → α, ∃ k : ℕ, H.IsMoebiusContour p k := by
    intro n
    induction n with
    | zero =>
      intro H hcard hplanar ⟨p, k, hp⟩
      obtain ⟨h2, hp0, hks⟩ := H.darts_on_Moebius_contour hp
      omega
    | succ n ihn =>
      intro H hcard hplanar ⟨p, k, hp⟩
      obtain ⟨hsub, hncard⟩ := H.Moebius_contour_points_subset_darts hp
      by_cases hfull : (fun i => p i) '' ↑(Finset.range (k + 1)) = ↑H.darts
      · -- support 全覆盖：Moebius 下标 `m ≤ t` 分类
        obtain ⟨hinj, m, t, hm0, hmt, htk, hpt, hpk⟩ := hp
        by_cases hlt : m < t
        · -- (b)/(c)：第 `m` 步分类
          have hst := (H.isContour_iff p k).mp (H.isContour_of_isInjContour hinj) m (by omega)
          have hpmd : p m ∈ H.darts :=
            Finset.mem_coe.mp (hsub ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩)
          rcases hst with hst | hst
          · obtain ⟨g, hmoe'⟩ := H.isMoebiusContour_nodeWalkup_branch
              ⟨hinj, m, t, hm0, hmt, htk, hpt, hpk⟩ hm0 hmt htk hpt hpk hlt hst
            have hplanar' := (H.planar_walkup hpmd hplanar).2.1
            have hcard' : (H.nodeWalkup (p m)).darts.card ≤ n := by
              have h1 := H.card_nodeWalkup_dart hpmd
              show (H.darts.erase (p m)).card ≤ n
              rw [Finset.card_erase_of_mem hpmd]
              omega
            exact ihn (H.nodeWalkup (p m)) hcard' hplanar' ⟨g, k - 1, hmoe'⟩
          · obtain ⟨g, hmoe'⟩ := H.isMoebiusContour_faceWalkup_branch
              ⟨hinj, m, t, hm0, hmt, htk, hpt, hpk⟩ hm0 hmt htk hpt hpk hlt hst
            have hplanar' := (H.planar_walkup hpmd hplanar).2.2
            have hcard' : (H.faceWalkup (p m)).darts.card ≤ n := by
              have h1 := H.card_faceWalkup_dart hpmd
              show (H.darts.erase (p m)).card ≤ n
              rw [Finset.card_erase_of_mem hpmd]
              omega
            exact ihn (H.faceWalkup (p m)) hcard' hplanar' ⟨g, k - 1, hmoe'⟩
        · -- m = t
          have htm : t = m := by omega
          by_cases hm1 : 1 < m
          · -- (d)：第 0 步分类
            have hpk' : p k = H.nodeMap (p t) := by rw [htm]; exact hpk
            have hst := (H.isContour_iff p k).mp (H.isContour_of_isInjContour hinj) 0 (by omega)
            have hp0d : p 0 ∈ H.darts := H.first_dart_mem_of_injContour (by omega) hinj
            rcases hst with hst | hst
            · obtain ⟨g, hmoe'⟩ := H.isMoebiusContour_nodeWalkup_branch_eq_f
                ⟨hinj, t, t, by omega, Nat.le_refl t, htk, hpt, hpk'⟩ (by omega) (by omega) hpt hpk' hst
              have hplanar' := (H.planar_walkup hp0d hplanar).2.1
              have hcard' : (H.nodeWalkup (p 0)).darts.card ≤ n := by
                have h1 := H.card_nodeWalkup_dart hp0d
                show (H.darts.erase (p 0)).card ≤ n
                rw [Finset.card_erase_of_mem hp0d]
                omega
              exact ihn (H.nodeWalkup (p 0)) hcard' hplanar' ⟨g, k - 1, hmoe'⟩
            · obtain ⟨g, hmoe'⟩ := H.isMoebiusContour_faceWalkup_branch_eq_n
                ⟨hinj, t, t, by omega, Nat.le_refl t, htk, hpt, hpk'⟩ (by omega) (by omega) hpt hpk' hst
              have hplanar' := (H.planar_walkup hp0d hplanar).2.2
              have hcard' : (H.faceWalkup (p 0)).darts.card ≤ n := by
                have h1 := H.card_faceWalkup_dart hp0d
                show (H.darts.erase (p 0)).card ≤ n
                rw [Finset.card_erase_of_mem hp0d]
                omega
              exact ihn (H.faceWalkup (p 0)) hcard' hplanar' ⟨g, k - 1, hmoe'⟩
          · -- (e)：m = 1
            have hm1' : m = 1 := by omega
            subst hm1'
            by_cases hk2 : 2 < k
            · have hst := (H.isContour_iff p k).mp (H.isContour_of_isInjContour hinj) (k - 1)
                (by omega)
              rw [(by omega : k - 1 + 1 = k)] at hst
              have hpkd : p (k - 1) ∈ H.darts :=
                Finset.mem_coe.mp (hsub ⟨k - 1,
                  Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩)
              rcases hst with hst | hst
              · obtain ⟨g, hmoe'⟩ := H.isMoebiusContour_nodeWalkup_branch_one_f
                  ⟨hinj, 1, 1, by omega, Nat.le_refl 1, by omega, htm ▸ hpt, hpk⟩ hk2 (htm ▸ hpt) hpk hst
                have hplanar' := (H.planar_walkup hpkd hplanar).2.1
                have hcard' : (H.nodeWalkup (p (k - 1))).darts.card ≤ n := by
                  have h1 := H.card_nodeWalkup_dart hpkd
                  show (H.darts.erase (p (k - 1))).card ≤ n
                  rw [Finset.card_erase_of_mem hpkd]
                  omega
                exact ihn (H.nodeWalkup (p (k - 1))) hcard' hplanar' ⟨g, k - 1, hmoe'⟩
              · obtain ⟨g, hmoe'⟩ := H.isMoebiusContour_faceWalkup_branch_one_n
                  ⟨hinj, 1, 1, by omega, Nat.le_refl 1, by omega, htm ▸ hpt, hpk⟩ hk2 (htm ▸ hpt) hpk hst
                have hplanar' := (H.planar_walkup hpkd hplanar).2.2
                have hcard' : (H.faceWalkup (p (k - 1))).darts.card ≤ n := by
                  have h1 := H.card_faceWalkup_dart hpkd
                  show (H.darts.erase (p (k - 1))).card ≤ n
                  rw [Finset.card_erase_of_mem hpkd]
                  omega
                exact ihn (H.faceWalkup (p (k - 1))) hcard' hplanar' ⟨g, k - 1, hmoe'⟩
            · -- k = 2：由 3 阶最小 Moebius hypermap 的不可平面性收尾
              have hk2' : k = 2 := by omega
              subst hk2'
              have hp' : H.IsMoebiusContour p 2 :=
                ⟨hinj, 1, 1, by omega, Nat.le_refl 1, by omega, htm ▸ hpt, hpk⟩
              have h3 : H.darts.card = 3 := by
                rw [← Set.ncard_coe_finset, ← hfull, hncard]
              exact absurd hplanar (not_planar_of_Moebius_contour_card_three H h3 ⟨p, 2, hp'⟩)
      · -- (a)：support ≠ darts：在 edgeWalkup 上消去一个 dart
        have ⟨a, haD, haout⟩ : ∃ a ∈ H.darts,
            a ∉ (fun i => p i) '' ↑(Finset.range (k + 1)) := by
          by_contra hc
          apply hfull
          apply Set.Subset.antisymm hsub
          intro x hx
          by_contra hxout
          exact hc ⟨x, Finset.mem_coe.mp hx, hxout⟩
        have hmoe' := H.isMoebiusContour_edgeWalkup_of_not_mem_support hp haout
        have hplanar' := (H.planar_walkup haD hplanar).1
        have hcard' : (H.edgeWalkup a).darts.card ≤ n := by
          have h1 := H.card_walkup_dart haD
          show (H.darts.erase a).card ≤ n
          rw [Finset.card_erase_of_mem haD]
          omega
        exact ihn (H.edgeWalkup a) hcard' hplanar' ⟨p, k, hmoe'⟩
  exact key H.darts.card H le_rfl hplanar

end Hypermap
end Kepler.Text
