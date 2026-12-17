/-
  Stage M3.2 (Gate 1): Block Surgery & Interval-Partition Helper Lemmas for `JordanPeel`.
  Factored cleanly out of `JordanPeel.lean` so every file stays well under 1,800 LOC.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO banned imports.
-/
module

public import Kepler.Graphs.StaticPeel.JordanPeelIntervals

@[expose] public section

namespace Kepler.Text.Tame.Static

open Kepler.Text
open Kepler.Text.Loop
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

private theorem getElem_eq_of_eqB {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-! ## §1 Block Surgery Lemmas -/

/-- If `B` is `BlockValid` for `D_placed` and disjoint from `listPairs F`, then `B` is
still `BlockValid` for `D_placed ++ listPairs F`. -/
theorem block_extend_disjoint {L : fgraph ℕ} {hL : GoodList L}
    {D_placed : List (ℕ × ℕ)} {F : List ℕ} {v : ℕ} {din dout : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hb : BlockValid L hL D_placed v din dout B)
    (hdisj : ∀ x ∈ B, x ∉ listPairs F) :
    BlockValid L hL (D_placed ++ listPairs F) v din dout B :=
  ⟨hb.ne_nil, hb.nodup, hb.head_eq, hb.last_eq, hb.step, fun x hx =>
    let ⟨h1, h2, h3⟩ := hb.in_rem x hx
    ⟨h1, fun h => (List.mem_append.mp h).elim h2 (hdisj x hx), h3⟩⟩

/-- Splitting a block at its **start** (`drop (pos + 1)`):
If `q = B[pos] ∈ B` with `pos + 1 < B.length`, `q` is the UNIQUE dart of `listPairs F` with `.1 = v`,
and `din' = (q.2, q.1)` (so `f(din') = n⁻¹(q)`), then `B.drop (pos + 1)` is `BlockValid` for
`D_placed ++ listPairs F` with `(din', dout)`. -/
theorem block_split_drop {L : fgraph ℕ} {hL : GoodList L}
    {D_placed : List (ℕ × ℕ)} {F : List ℕ} {v : ℕ} {din dout : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hb : BlockValid L hL D_placed v din dout B)
    {pos : ℕ} (hpos : pos + 1 < B.length)
    (huniqF : ∀ d ∈ listPairs F, d.1 = v → d = B[pos]'(by omega)) :
    let q := B[pos]'(by omega)
    BlockValid L hL (D_placed ++ listPairs F) v (q.2, q.1) dout (B.drop (pos + 1)) := by
  dsimp only
  set q := B[pos]'(by omega)
  have hne : B.drop (pos + 1) ≠ [] := List.length_pos_iff_ne_nil.mp (by simp; omega)
  refine ⟨hne, hb.nodup.drop, ?_, ?_, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, List.getElem_drop]
    rw [getElem_eq_of_eqB _ hpos (Nat.add_zero _), hb.step pos hpos]
    have hqL : q ∈ listOfDarts L := (hb.in_rem q (List.getElem_mem _)).1
    rw [nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL hqL]
  · rw [List.getLast_drop hne]; exact hb.last_eq
  · intro j hj
    simp only [List.getElem_drop]
    have hj' : (pos + 1 + j) + 1 < B.length := by simp at hj; omega
    rw [getElem_eq_of_eqB _ hj' (by omega)]
    exact hb.step (pos + 1 + j) hj'
  · intro x hx
    have hxB : x ∈ B := List.mem_of_mem_drop hx
    obtain ⟨hxL, hxRem, hxFst⟩ := hb.in_rem x hxB
    refine ⟨hxL, fun h => (List.mem_append.mp h).elim hxRem fun hxF => ?_, hxFst⟩
    have hxeq : x = q := huniqF x hxF hxFst
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop] at hkx
    have := (List.Nodup.getElem_inj_iff hb.nodup).mp (hkx.trans hxeq)
    omega

/-- Splitting a block at its **end** (`take pos`):
If `q = B[pos] ∈ B` with `0 < pos`, `q` is the UNIQUE dart of `listPairs F` with `.1 = v`,
and `n⁻¹(dout') = q`, then `B.take pos` is `BlockValid` for `D_placed ++ listPairs F`
with `(din, dout')`. -/
theorem block_split_take {L : fgraph ℕ} {hL : GoodList L}
    {D_placed : List (ℕ × ℕ)} {F : List ℕ} {v : ℕ} {din dout dout' : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hb : BlockValid L hL D_placed v din dout B)
    {pos : ℕ} (hpos0 : 0 < pos) (hpos : pos < B.length)
    (hdout' : (HL L hL).nodeMap.symm dout' = B[pos]'hpos)
    (huniqF : ∀ d ∈ listPairs F, d.1 = v → d = B[pos]'hpos) :
    BlockValid L hL (D_placed ++ listPairs F) v din dout' (B.take pos) := by
  have hlen : (B.take pos).length = pos := List.length_take_of_le (Nat.le_of_lt hpos)
  have hne : B.take pos ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  refine ⟨hne, hb.nodup.take, ?_, ?_, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, List.getElem_take, ← List.head_eq_getElem_zero hb.ne_nil]
    exact hb.head_eq
  · rw [List.getLast_eq_getElem, List.getElem_take]
    apply (HL L hL).nodeMap.symm.injective
    have hidx : (B.take pos).length - 1 + 1 = pos := by omega
    rw [hdout', ← hb.step ((B.take pos).length - 1) (by omega)]
    exact getElem_eq_of_eqB _ _ hidx
  · intro j hj
    simp only [List.getElem_take]
    exact hb.step j (by omega)
  · intro x hx
    have hxB : x ∈ B := List.mem_of_mem_take hx
    obtain ⟨hxL, hxRem, hxFst⟩ := hb.in_rem x hxB
    refine ⟨hxL, fun h => (List.mem_append.mp h).elim hxRem fun hxF => ?_, hxFst⟩
    have hxeq : x = B[pos]'hpos := huniqF x hxF hxFst
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take] at hkx
    have := (List.Nodup.getElem_inj_iff hb.nodup).mp (hkx.trans hxeq)
    omega

/-- Fresh vertex block: for a fresh vertex `v = F[j]` (no dart of `D_placed` has `.1 = v`),
with `F` congruent to `F₀ ∈ L`, `q_j = (F[j], F[(j+1)%k])` and `q_{j-1} = (F[j-1], F[j])`,
`din' = (F[(j+1)%k], F[j]) = e(q_j)` and `dout' = (F[j], F[j-1]) = e(q_{j-1}) = n(q_j)`,
the `(deg - 1)`-element `n⁻¹`-chain starting at `n⁻¹(q_j)` is `BlockValid` for `D_placed ++ listPairs F`. -/
theorem block_fresh_vertex {L : fgraph ℕ} {hL : GoodList L}
    (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {D_placed : List (ℕ × ℕ)} {F₀ F : List ℕ} (hFL : F₀ ∈ L) (hF₀nd : F₀.Nodup) (hcong : cong F F₀)
    (hFnd : F.Nodup) (hk3 : 3 ≤ F.length)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < F.length)
    (hfresh : ∀ x ∈ D_placed, x.1 ≠ F[j]'hjk) :
    let qj := (F[j]'hjk, F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)))
    let din' := (F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)), F[j]'hjk)
    let dout' := (F[j]'hjk, F[j - 1]'(by omega))
    ∃ B, BlockValid L hL (D_placed ++ listPairs F) (F[j]'hjk) din' dout' B := by
  dsimp only
  set qj := (F[j]'hjk, F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)))
  set qjm1 := (F[j - 1]'(by omega), F[j]'hjk)
  set din' := (F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)), F[j]'hjk)
  set dout' := (F[j]'hjk, F[j - 1]'(by omega))
  have hlp_iff : ∀ d, d ∈ listPairs F ↔ d ∈ listPairs F₀ := (listPairs_cong_iff hcong).1
  have hqj_F : qj ∈ listPairs F := by
    have := listPairs_getElem hjk; dsimp only [qj]; rw [← this]; exact List.getElem_mem _
  have hqjm1_F : qjm1 ∈ listPairs F := by
    have hlp := listPairs_getElem (show j - 1 < F.length by omega)
    have hm : (j - 1 + 1) % F.length = j := by rw [show j - 1 + 1 = j by omega, Nat.mod_eq_of_lt hjk]
    rw [show qjm1 = (listPairs F)[j - 1]'(by rw [listPairs_length]; omega) by
      rw [hlp]; exact Prod.ext rfl (getElem_eq_of_eqB hjk _ hm.symm)]
    exact List.getElem_mem _
  have hqj_L : qj ∈ listOfDarts L := rxMemListDarts.mpr ⟨F₀, hFL, (hlp_iff qj).mp hqj_F⟩
  have hqjm1_L : qjm1 ∈ listOfDarts L := rxMemListDarts.mpr ⟨F₀, hFL, (hlp_iff qjm1).mp hqjm1_F⟩
  have hqj_D : qj ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hqj_L
  have hdeg2 : 2 ≤ ((HL L hL).node qj).ncard := by
    have hne1 : (HL L hL).nodeMap qj ≠ qj := hRest.nodeNondegenerate qj hqj_D
    have hsub : ({qj, (HL L hL).nodeMap qj} : Set (ℕ × ℕ)) ⊆ (HL L hL).node qj := by
      rintro x (rfl | rfl)
      · exact (HL L hL).mem_node_self qj
      · exact ⟨1, by simp⟩
    have h2 := Set.ncard_le_ncard hsub (orbitMap_finite (HL L hL).nodeMap_permutes qj)
    rwa [Set.ncard_pair hne1.symm] at h2
  let deg := ((HL L hL).node qj).ncard
  let B : List (ℕ × ℕ) := (List.range (deg - 1)).map fun t => ((HL L hL).nodeMap.symm ^ (t + 1)) qj
  have hB_len : B.length = deg - 1 := by simp [B]
  have hB_ne : B ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
  have hfix_n : ((HL L hL).nodeMap ^ deg) qj = qj := (HL L hL).pow_card_node_apply_self qj
  have hfix_ns : ((HL L hL).nodeMap.symm ^ deg) qj = qj := by
    apply ((HL L hL).nodeMap ^ deg).injective
    have hmul1 : (HL L hL).nodeMap * (HL L hL).nodeMap.symm = 1 := Equiv.Perm.ext fun x => by simp
    have hmul2 : (HL L hL).nodeMap.symm * (HL L hL).nodeMap = 1 := Equiv.Perm.ext fun x => by simp
    have hmul : (HL L hL).nodeMap ^ deg * (HL L hL).nodeMap.symm ^ deg = 1 := by
      have hcomm : Commute (HL L hL).nodeMap (HL L hL).nodeMap.symm := hmul1.trans hmul2.symm
      rw [← hcomm.mul_pow, hmul1, one_pow]
    rw [← Equiv.Perm.mul_apply, hmul, Equiv.Perm.one_apply, hfix_n]
  have hns_inj : ∀ a b, a < deg → b < deg →
      ((HL L hL).nodeMap.symm ^ a) qj = ((HL L hL).nodeMap.symm ^ b) qj → a = b := by
    intro a b ha hb heq
    by_contra hne_ab
    wlog hlt : a < b generalizing a b
    · exact this b a hb ha heq.symm (Ne.symm hne_ab) (by omega)
    have h1 : ((HL L hL).nodeMap.symm ^ a) (((HL L hL).nodeMap.symm ^ (b - a)) qj) =
        ((HL L hL).nodeMap.symm ^ b) qj := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    have hfix' : ((HL L hL).nodeMap.symm ^ (b - a)) qj = qj :=
      ((HL L hL).nodeMap.symm ^ a).injective (h1.trans heq.symm)
    have hcle : (orbitMap (HL L hL).nodeMap.symm qj).ncard ≤ b - a :=
      card_orbit_le (HL L hL).nodeMap.symm (by omega) hfix'
    have horb_eq : orbitMap (HL L hL).nodeMap.symm qj = (HL L hL).node qj :=
      (HL L hL).nodeMap_permutes.orbitMap_symm qj
    rw [horb_eq] at hcle; omega
  have hfqjm1 : (HL L hL).faceMap qjm1 = qj := by
    rw [faceMap_HL_of_mem_face hL hFL ((hlp_iff qjm1).mp hqjm1_F)]
    have hmem : nextEl (listPairs F₀) qjm1 ∈ listPairs F :=
      (hlp_iff _).mpr (nextEl_mem_of_mem ((hlp_iff qjm1).mp hqjm1_F))
    have hfst : (nextEl (listPairs F₀) qjm1).1 = F[j]'hjk :=
      congrArg Prod.fst (nextElListPairsG hF₀nd ((hlp_iff qjm1).mp hqjm1_F))
    obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hmem
    have haF : a < F.length := by rw [← listPairs_length]; exact ha
    have ea := hea.symm.trans (listPairs_getElem haF)
    have hab : a = j := (List.Nodup.getElem_inj_iff hFnd).mp ((congrArg Prod.fst ea).symm.trans hfst)
    subst hab; exact ea
  have hnqj : (HL L hL).nodeMap qj = dout' := by
    rw [← hfqjm1, nodeMap_faceMap_eq_edgeMap_HL hL, edgeMap_HL hL hqjm1_L]
  refine ⟨B, hB_ne, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    have := hns_inj (a + 1) (b + 1) (by have := List.mem_range.mp ha; omega)
      (by have := List.mem_range.mp hb; omega) heq
    omega
  · rw [List.head_eq_getElem_zero]
    simp only [B, List.getElem_map, List.getElem_range, Nat.zero_add, pow_one,
      nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL hqj_L]
    rfl
  · rw [List.getLast_eq_getElem]
    simp only [B, hB_len, List.getElem_map, List.getElem_range]
    rw [show deg - 1 - 1 + 1 = deg - 1 by omega]
    apply (HL L hL).nodeMap.symm.injective
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show deg - 1 + 1 = deg by omega, hfix_ns]
    show qj = (HL L hL).nodeMap.symm dout'
    rw [← hnqj, Equiv.symm_apply_apply]
  · intro t ht
    simp only [B, List.getElem_map, List.getElem_range]
    rw [show t + 1 + 1 = (t + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have ht' : t < deg - 1 := List.mem_range.mp ht
    have hxm : ((HL L hL).nodeMap.symm ^ (t + 1)) qj ∈ (HL L hL).node qj := by
      show _ ∈ orbitMap (HL L hL).nodeMap qj
      rw [← (HL L hL).nodeMap_permutes.orbitMap_symm qj]; exact ⟨t + 1, rfl⟩
    have hxL : ((HL L hL).nodeMap.symm ^ (t + 1)) qj ∈ listOfDarts L :=
      (mem_darts_HL_iff hL).mp ((HL L hL).node_subset_darts hqj_D hxm)
    have hxfst : (((HL L hL).nodeMap.symm ^ (t + 1)) qj).1 = F[j]'hjk :=
      node_fst_eq hL hGN hqj_L hxm
    refine ⟨hxL, fun h => (List.mem_append.mp h).elim (fun hp => hfresh _ hp hxfst) (fun hF => ?_), hxfst⟩
    obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hF
    have haF : a < F.length := by rw [← listPairs_length]; exact ha
    have ea := hea.symm.trans (listPairs_getElem haF)
    have hab : a = j := (List.Nodup.getElem_inj_iff hFnd).mp ((congrArg Prod.fst ea).symm.trans hxfst)
    subst hab
    have := hns_inj (t + 1) 0 (by omega) (by omega) (by simpa using ea)
    omega

/-! ## §2 Interval Partition Structural Lemmas (`buildIntervalsAux`) -/

theorem buildIntervalsAux_mem_spec
    {C : List ℕ} {k nv : ℕ} {cs_all : List (ℕ × ℕ)} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi : ℕ),
      1 ≤ lastJ → lastJ < k → 1 ≤ lastCi → lastCi < C.length →
      (∀ t, lastJ < t → t < k → (t ∈ cs.map Prod.fst ↔ t ∈ cs_all.map Prod.fst)) →
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ p ∈ cs, p.1 < k ∧ p.2 < C.length) →
      (∀ p ∈ cs, p ∈ cs_all) →
      ((lastJ = 1 ∧ lastCi = 1) ∨ (lastJ, lastCi) ∈ cs_all) →
      ∀ r ∈ buildIntervalsAux C cs lastJ lastCi (nv + (freshIndices cs_all (lastJ + 1)).length),
        lastCi ≤ r.iStart ∧ r.iStart < r.iEnd ∧ r.iEnd < C.length ∧
        lastJ ≤ r.jStart ∧ r.jStart < r.jEnd ∧ r.jEnd < k ∧
        ¬(r.jEnd = r.jStart + 1 ∧ r.iEnd = r.iStart + 1) ∧
        ((r.jStart = 1 ∧ r.iStart = 1) ∨ (r.jStart, r.iStart) ∈ cs_all) ∧
        (r.jEnd, r.iEnd) ∈ cs_all ∧
        (∀ t, r.jStart < t → t < r.jEnd → t ∉ cs_all.map Prod.fst) ∧
        (∀ i, r.iStart < i → i < r.iEnd → i ∉ cs.map Prod.snd) ∧
        r.vStart = nv + (freshIndices cs_all (r.jStart + 1)).length ∧
        r.hole = arcSlice C r.iStart r.iEnd ++ (freshRange r.vStart (r.jEnd - r.jStart - 1)).reverse := by
  intro cs; induction cs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ r hr; simp [buildIntervalsAux] at hr
  | cons hd tl ih =>
    intro lastJ lastCi hlj1 hlj2 hlci1 hlci2 hagree hpwJ hpwCi hbd hsub hlast r hr
    rcases hd with ⟨j, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j := hpwJ_c.1 j (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    obtain ⟨hj_lt, hci_lt⟩ := hbd (j, ci) (List.mem_cons_self ..)
    have hno_between : ∀ t, lastJ < t → t < j → t ∉ cs_all.map Prod.fst := by
      intro t ht1 ht2 htin
      have htin' := (hagree t ht1 (by omega)).mpr htin
      simp only [List.map_cons, List.mem_cons] at htin'
      rcases htin' with rfl | htl
      · omega
      · have := (List.pairwise_cons.mp hpwJ_c.2).1 t htl; omega
    have hj_in_all : j ∈ cs_all.map Prod.fst := (hagree j hlj_lt hj_lt).mp (by simp)
    have hfresh_len_j : (freshIndices cs_all (j + 1)).length =
        (freshIndices cs_all (lastJ + 1)).length + (j - lastJ - 1) := by
      rw [freshIndices_len_step_contact hj_in_all]
      have h1 := freshIndices_len_between hlj1 hlj_lt hno_between (j - lastJ - 1) le_rfl
      rwa [show lastJ + 1 + (j - lastJ - 1) = j by omega] at h1
    simp only [buildIntervalsAux, List.mem_append] at hr
    rcases hr with hr1 | hr2
    · by_cases hseal : (j - lastJ - 1 == 0 && ci == lastCi + 1) = true
      · rw [if_pos hseal] at hr1; simp at hr1
      · rw [if_neg hseal] at hr1; simp only [List.mem_singleton] at hr1; subst hr1
        dsimp only
        refine ⟨le_rfl, hlci_lt, hci_lt, le_rfl, hlj_lt, hj_lt, ?_, hlast,
          hsub (j, ci) (List.mem_cons_self ..), hno_between, ?_, rfl, rfl⟩
        · intro ⟨h1, h2⟩; apply hseal; simp only [Bool.and_eq_true, beq_iff_eq]; omega
        · intro i hi1 hi2 hin
          simp only [List.map_cons, List.mem_cons] at hin
          rcases hin with rfl | htl
          · omega
          · have := (List.pairwise_cons.mp hpwCi_c.2).1 i htl; omega
    · have hnext_eq : nv + (freshIndices cs_all (lastJ + 1)).length + (j - lastJ - 1) =
          nv + (freshIndices cs_all (j + 1)).length := by omega
      rw [hnext_eq] at hr2
      have hagree' : ∀ t, j < t → t < k → (t ∈ tl.map Prod.fst ↔ t ∈ cs_all.map Prod.fst) := by
        intro t ht1 ht2; rw [← hagree t (by omega) ht2]; simp [show t ≠ j by omega]
      have hrec := ih j ci (by omega) hj_lt (by omega) hci_lt hagree' hpwJ_c.2 hpwCi_c.2
        (fun q hq => hbd q (List.mem_cons_of_mem _ hq))
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (Or.inr (hsub (j, ci) (List.mem_cons_self ..))) r hr2
      refine ⟨by omega, hrec.2.1, hrec.2.2.1, by omega, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.2.2.2.1, ?_, hrec.2.2.2.2.2.2.2.2.2.2.2.1, hrec.2.2.2.2.2.2.2.2.2.2.2.2⟩
      intro i hi1 hi2 hin
      simp only [List.map_cons, List.mem_cons] at hin
      rcases hin with rfl | htl
      · omega
      · exact hrec.2.2.2.2.2.2.2.2.2.2.1 i hi1 hi2 htl

theorem buildIntervalsAux_pairwise {C : List ℕ} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi nextV : ℕ),
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ r ∈ buildIntervalsAux C cs lastJ lastCi nextV,
        lastCi ≤ r.iStart ∧ r.iStart < r.iEnd ∧ lastJ ≤ r.jStart ∧ r.jStart < r.jEnd) ∧
      List.Pairwise (fun r₁ r₂ => r₁.iEnd ≤ r₂.iStart ∧ r₁.jEnd ≤ r₂.jStart)
        (buildIntervalsAux C cs lastJ lastCi nextV) := by
  intro cs; induction cs with
  | nil => intro _ _ _ _ _; simp [buildIntervalsAux]
  | cons hd tl ih =>
    intro lastJ lastCi nextV hpwJ hpwCi
    rcases hd with ⟨j, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j := hpwJ_c.1 j (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    obtain ⟨hbd_tl, hpw_tl⟩ := ih j ci (nextV + (j - lastJ - 1)) hpwJ_c.2 hpwCi_c.2
    simp only [buildIntervalsAux]
    by_cases hseal : (j - lastJ - 1 == 0 && ci == lastCi + 1) = true
    · rw [if_pos hseal, List.nil_append]
      exact ⟨fun r hr => let ⟨h1, h2, h3, h4⟩ := hbd_tl r hr; ⟨by omega, h2, by omega, h4⟩, hpw_tl⟩
    · rw [if_neg hseal, List.singleton_append]
      refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, hpw_tl⟩⟩
      · rcases List.mem_cons.mp hr with rfl | htl
        · exact ⟨le_rfl, hlci_lt, le_rfl, hlj_lt⟩
        · have ⟨h1, h2, h3, h4⟩ := hbd_tl r htl; exact ⟨by omega, h2, by omega, h4⟩
      · have ⟨h1, _, h3, _⟩ := hbd_tl r hr; exact ⟨h1, h3⟩

theorem buildIntervalsAux_cover_i {C : List ℕ} {cs_all : List (ℕ × ℕ)} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi nextV : ℕ),
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ p ∈ cs, p ∈ cs_all) →
      ((lastJ = 1 ∧ lastCi = 1) ∨ (lastJ, lastCi) ∈ cs_all) →
      ∀ i, lastCi ≤ i → i < (if h : cs = [] then lastCi else (cs.getLast h).2) →
        (∃ r ∈ buildIntervalsAux C cs lastJ lastCi nextV, r.iStart ≤ i ∧ i < r.iEnd) ∨
        (∃ j, ((j = 1 ∧ i = 1) ∨ (j, i) ∈ cs_all) ∧ (j + 1, i + 1) ∈ cs_all) := by
  intro cs; induction cs with
  | nil => intro lastJ lastCi _ _ _ _ _ i h1 h2; simp at h2; omega
  | cons hd tl ih =>
    intro lastJ lastCi nextV hpwJ hpwCi hsub hlast i hi1 hi2
    rcases hd with ⟨j, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j := hpwJ_c.1 j (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    by_cases hlt_ci : i < ci
    · by_cases hseal : (j - lastJ - 1 == 0 && ci == lastCi + 1) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hseal
        have hieq : i = lastCi := by omega
        have hjeq : j = lastJ + 1 := by omega
        have hcieq : ci = i + 1 := by omega
        right; refine ⟨lastJ, hieq ▸ hlast, hjeq ▸ hcieq ▸ hsub (j, ci) (List.mem_cons_self ..)⟩
      · left; refine ⟨⟨lastCi, ci, lastJ, j, nextV, arcSlice C lastCi ci ++ (freshRange nextV (j - lastJ - 1)).reverse⟩,
          ?_, hi1, hlt_ci⟩
        simp only [buildIntervalsAux, if_neg hseal, List.singleton_append, List.mem_cons, true_or]
    · have hi2' : i < (if h : tl = [] then ci else (tl.getLast h).2) := by
        cases tl with
        | nil => simp at hi2; omega
        | cons t0 ts =>
          simp only [List.cons_ne_nil, ↓reduceDIte] at hi2 ⊢
          rwa [List.getLast_cons (List.cons_ne_nil t0 ts)] at hi2
      have hrec := ih j ci (nextV + (j - lastJ - 1)) hpwJ_c.2 hpwCi_c.2
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (Or.inr (hsub (j, ci) (List.mem_cons_self ..))) i (by omega) hi2'
      rcases hrec with ⟨r, hr, hri1, hri2⟩ | hsealed
      · left; exact ⟨r, by simp only [buildIntervalsAux, List.mem_append]; right; exact hr, hri1, hri2⟩
      · right; exact hsealed

theorem buildIntervalsAux_cover_j {C : List ℕ} {cs_all : List (ℕ × ℕ)} :
    ∀ (cs : List (ℕ × ℕ)) (lastJ lastCi nextV : ℕ),
      List.Pairwise (· < ·) (lastJ :: cs.map Prod.fst) →
      List.Pairwise (· < ·) (lastCi :: cs.map Prod.snd) →
      (∀ p ∈ cs, p ∈ cs_all) →
      ((lastJ = 1 ∧ lastCi = 1) ∨ (lastJ, lastCi) ∈ cs_all) →
      ∀ j, lastJ ≤ j → j < (if h : cs = [] then lastJ else (cs.getLast h).1) →
        (∃ r ∈ buildIntervalsAux C cs lastJ lastCi nextV, r.jStart ≤ j ∧ j < r.jEnd) ∨
        (∃ i, ((j = 1 ∧ i = 1) ∨ (j, i) ∈ cs_all) ∧ (j + 1, i + 1) ∈ cs_all) := by
  intro cs; induction cs with
  | nil => intro lastJ lastCi _ _ _ _ _ j h1 h2; simp at h2; omega
  | cons hd tl ih =>
    intro lastJ lastCi nextV hpwJ hpwCi hsub hlast j hj1 hj2
    rcases hd with ⟨j1, ci⟩
    have hpwJ_c := List.pairwise_cons.mp hpwJ
    have hpwCi_c := List.pairwise_cons.mp hpwCi
    have hlj_lt : lastJ < j1 := hpwJ_c.1 j1 (by simp)
    have hlci_lt : lastCi < ci := hpwCi_c.1 ci (by simp)
    by_cases hlt_j1 : j < j1
    · by_cases hseal : (j1 - lastJ - 1 == 0 && ci == lastCi + 1) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hseal
        have hjeq : j = lastJ := by omega
        have hj1eq : j1 = j + 1 := by omega
        have hcieq : ci = lastCi + 1 := by omega
        right; refine ⟨lastCi, hjeq ▸ hlast, hj1eq ▸ hcieq ▸ hsub (j1, ci) (List.mem_cons_self ..)⟩
      · left; refine ⟨⟨lastCi, ci, lastJ, j1, nextV, arcSlice C lastCi ci ++ (freshRange nextV (j1 - lastJ - 1)).reverse⟩,
          ?_, hj1, hlt_j1⟩
        simp only [buildIntervalsAux, if_neg hseal, List.singleton_append, List.mem_cons, true_or]
    · have hj2' : j < (if h : tl = [] then j1 else (tl.getLast h).1) := by
        cases tl with
        | nil => simp at hj2; omega
        | cons t0 ts =>
          simp only [List.cons_ne_nil, ↓reduceDIte] at hj2 ⊢
          rwa [List.getLast_cons (List.cons_ne_nil t0 ts)] at hj2
      have hrec := ih j1 ci (nextV + (j1 - lastJ - 1)) hpwJ_c.2 hpwCi_c.2
        (fun q hq => hsub q (List.mem_cons_of_mem _ hq))
        (Or.inr (hsub (j1, ci) (List.mem_cons_self ..))) j (by omega) hj2'
      rcases hrec with ⟨r, hr, hrj1, hrj2⟩ | hsealed
      · left; exact ⟨r, by simp only [buildIntervalsAux, List.mem_append]; right; exact hr, hrj1, hrj2⟩
      · right; exact hsealed

/-! ## §3 Helper: `F` has no symmetric dart pair (`no_sym_in_face`) -/

theorem no_sym_in_face {F : List ℕ} (hnd : F.Nodup) (hk3 : 3 ≤ F.length) :
    ∀ d ∈ listPairs F, (d.2, d.1) ∉ listPairs F := by
  intro d hd hrev
  obtain ⟨i, hi, he1⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j, hj, he2⟩ := List.mem_iff_getElem.mp hrev
  have hiF : i < F.length := by rw [← listPairs_length]; exact hi
  have hjF : j < F.length := by rw [← listPairs_length]; exact hj
  have e1 := he1.symm.trans (listPairs_getElem hiF)
  have e2 := he2.symm.trans (listPairs_getElem hjF)
  have h1 : F[j]'hjF = F[(i + 1) % F.length]'(Nat.mod_lt _ (by omega)) :=
    (congrArg Prod.fst e2).symm.trans (congrArg Prod.snd e1)
  have h2 : F[i]'hiF = F[(j + 1) % F.length]'(Nat.mod_lt _ (by omega)) :=
    (congrArg Prod.fst e1).symm.trans (congrArg Prod.snd e2)
  have hj_eq : j = (i + 1) % F.length := (List.Nodup.getElem_inj_iff hnd).mp h1
  have hi_eq : i = (j + 1) % F.length := (List.Nodup.getElem_inj_iff hnd).mp h2
  have h2mod : (i + 2) % F.length = i := by
    have hadd : (i + 2) % F.length = ((i + 1) % F.length + 1) % F.length := by
      rw [show i + 2 = (i + 1) + 1 by omega, Nat.add_mod (i + 1) 1,
        Nat.add_mod ((i + 1) % F.length) 1, Nat.mod_mod]
    rw [hadd, ← hj_eq, ← hi_eq]
  by_cases hwrap : i + 2 < F.length
  · rw [Nat.mod_eq_of_lt hwrap] at h2mod; omega
  · have : (i + 2) % F.length = i + 2 - F.length := by
      have hsub : i + 2 = (i + 2 - F.length) + F.length := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end Kepler.Text.Tame.Static
