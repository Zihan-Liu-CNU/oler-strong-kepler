/-
  Pre-Pruning Hole/Face Occurrence Invariants & `validPeelSpecsAux` Bounds
  (`Kepler.Graphs.StaticCert.SoundPrePrune`).
  Split out from `SoundFastEq.lean` to keep every tracked module < 2,000 LOC.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.SoundFastEq

@[expose] public section

set_option maxHeartbeats 2000000

namespace Kepler.Graphs.StaticCert

open Kepler.Graphs

/-! ### Pre-Pruning Lower Bounds on `applyPeelSpec` (`c0` & `c1`) -/

private theorem applyContactsFast_invariants (C : List ℕ) (cs : List (ℕ × ℕ))
    (lastCi nextV : ℕ) (faceAcc : List ℕ) (holesAcc : List (List ℕ)) :
    let res := applyContactsFast C cs lastCi nextV faceAcc holesAcc
    res.1 = (specInfo cs lastCi 0).1 ∧
    res.2.2.1.length = faceAcc.length + (specInfo cs lastCi 0).2 ∧
    (∀ x ∈ faceAcc, x ∈ res.2.2.1) ∧
    (∀ h ∈ holesAcc, h ∈ res.2.2.2) := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => simp [applyContactsFast, specInfo]
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩
    simp only [applyContactsFast, specInfo]
    have hih := ih ci (nextV + p)
      (appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C ci])
      (if Nat.beq p 0 && Nat.beq ci (lastCi + 1) then holesAcc
       else appendFast holesAcc [appendFast (arcSliceFast C lastCi ci) (freshRangeRevAux nextV p [])])
    have hflen : (appendFast (appendFast faceAcc (freshRangeFastAux nextV p)) [natGet C ci]).length =
        faceAcc.length + p + 1 := by
      rw [appendFast_eq, appendFast_eq, freshRangeFastAux_eq]
      simp [freshRange, Nat.add_assoc]
    have hinfo_fst : ∀ a, (specInfo rest ci a).1 = (specInfo rest ci 0).1 := fun a => by
      rw [specInfo_fst_eq, specInfo_fst_eq]
    have hinfo_add : ∀ a, (specInfo rest ci a).2 = a + (specInfo rest ci 0).2 := by
      intro a; rw [specInfo_eq_extraLen, specInfo_eq_extraLen, Nat.zero_add]
    refine ⟨by rw [hinfo_fst]; exact hih.1, ?_, ?_, ?_⟩
    · rw [hih.2.1, hflen, hinfo_add (0 + p + 1)]; omega
    · intro x hx
      apply hih.2.2.1
      rw [appendFast_eq, appendFast_eq]
      exact List.mem_append_left _ (List.mem_append_left _ hx)
    · intro h hh
      apply hih.2.2.2
      split
      · exact hh
      · rw [appendFast_eq]; exact List.mem_append_left _ hh

theorem applyPeelSpecFastC_newFace_props (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec) :
    let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
    ∃ nf, child.finals = nf :: P.finals ∧
      nf.length = 2 + (specInfo sp.contacts 1 0).2 + sp.pClose ∧
      c0 ∈ nf ∧ c1 ∈ nf := by
  unfold applyPeelSpecFastC
  dsimp only
  have hinv := applyContactsFast_invariants C sp.contacts 1 P.nv [c0, c1] []
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [appendFast_eq, freshRangeFastAux_eq, List.length_append, hinv.2.1]
    simp [freshRange]
  · rw [appendFast_eq]; exact List.mem_append_left _ (hinv.2.2.1 c0 (by simp))
  · rw [appendFast_eq]; exact List.mem_append_left _ (hinv.2.2.1 c1 (by simp))

private theorem mem_arcSliceFast_start {C : List ℕ} {iStart iEnd : ℕ}
    (hs : iStart < C.length) (hle : iStart ≤ iEnd) :
    natGet C iStart ∈ arcSliceFast C iStart iEnd := by
  cases C with
  | nil => simp at hs
  | cons a rest =>
    rw [arcSliceFast_eq, natGet_eq_getElem hs]
    unfold arcSlice
    have htak1 : List.take 1 (a :: rest) = [a] := rfl
    rw [htak1]
    have hlt_ext : iStart < ((a :: rest) ++ [a]).length := by
      rw [List.length_append, List.length_singleton]; omega
    have htake : 0 < (((a :: rest) ++ [a]).drop iStart |>.take (iEnd - iStart + 1)).length := by
      rw [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
    have hmem := List.getElem_mem htake
    simp only [List.getElem_take, List.getElem_drop, Nat.add_zero] at hmem
    have heq : ((a :: rest) ++ [a])[iStart]'hlt_ext = (a :: rest)[iStart]'hs :=
      List.getElem_append_left hs
    rw [← heq]
    exact hmem

private theorem mem_arcSliceFast_end_wrap {C : List ℕ} {lastCi : ℕ}
    (hpos : 0 < C.length) (hlc : lastCi < C.length) :
    natGet C 0 ∈ arcSliceFast C lastCi C.length := by
  cases C with
  | nil => simp at hpos
  | cons a rest =>
    rw [arcSliceFast_eq, natGet_eq_getElem hpos]
    unfold arcSlice
    have htak1 : List.take 1 (a :: rest) = [a] := rfl
    rw [htak1]
    have hidx : (a :: rest).length - lastCi < (((a :: rest) ++ [a]).drop lastCi |>.take ((a :: rest).length - lastCi + 1)).length := by
      rw [List.length_take, List.length_drop, List.length_append, List.length_singleton]; omega
    have hmem := List.getElem_mem hidx
    simp only [List.getElem_take, List.getElem_drop] at hmem
    have hsum : lastCi + ((a :: rest).length - lastCi) = (a :: rest).length := by omega
    have hlen_ext : lastCi + ((a :: rest).length - lastCi) < ((a :: rest) ++ [a]).length := by
      rw [List.length_append, List.length_singleton]; omega
    have heq : ((a :: rest) ++ [a])[lastCi + ((a :: rest).length - lastCi)]'hlen_ext = (a :: rest)[0]'hpos := by
      have h1 : ((a :: rest) ++ [a])[lastCi + ((a :: rest).length - lastCi)]'hlen_ext =
          ((a :: rest) ++ [a])[(a :: rest).length]'(by rw [List.length_append, List.length_singleton]; omega) := by
        congr 1
      rw [h1, List.getElem_append_right (le_refl _)]; simp
    rw [← heq]
    exact hmem

theorem applyPeelSpecFastC_c0_hOcc_ge (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hpos : 0 < C.length) (hc0 : c0 = natGet C 0)
    (hlc : (specInfo sp.contacts 1 0).1 < C.length) :
    let lastCi := (specInfo sp.contacts 1 0).1
    let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
    vCountHolesAux c0 holesRest 0 + (if c0Open then 1 else 0) ≤
      vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c0 := by
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  have hinv := applyContactsFast_invariants C sp.contacts 1 P.nv [c0, c1] []
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add]
  rw [hinv.1]
  by_cases hcl : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = true
  · simp [hcl]
  · have hclf : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = false :=
      Bool.eq_false_iff.mpr hcl
    simp only [hclf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_left,
      appendFast_eq, List.filter_append, List.length_append]
    have hmem : c0 ∈ appendFast (arcSliceFast C (specInfo sp.contacts 1 0).1 m)
        (freshRangeRevAux (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 sp.pClose []) := by
      rw [appendFast_eq, hm, hc0]
      exact List.mem_append_left _ (mem_arcSliceFast_end_wrap hpos hlc)
    simp [appendFast_eq] at hmem ⊢
    simp [hmem]

theorem applyPeelSpecFastC_c1_hOcc_ge (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hm2 : 2 ≤ C.length) (hc1 : c1 = natGet C 1)
    (hfirst : ∀ ci p rest, sp.contacts = (ci, p) :: rest → 1 < ci ∧ ci < m) :
    vCountHolesAux c1 holesRest 0 + (if specC1Open m sp then 1 else 0) ≤
      vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c1 := by
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add]
  cases hcs : sp.contacts with
  | nil =>
    simp only [specC1Open, hcs, applyContactsFast]
    by_cases hcl : (Nat.beq sp.pClose 0 && Nat.beq m 2) = true
    · simp [hcl]
    · have hclf : (Nat.beq sp.pClose 0 && Nat.beq m 2) = false := Bool.eq_false_iff.mpr hcl
      simp only [hclf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_left, appendFast_eq]
      have hmem : c1 ∈ appendFast (arcSliceFast C 1 m) (freshRangeRevAux P.nv sp.pClose []) := by
        rw [appendFast_eq, hc1]
        exact List.mem_append_left _ (mem_arcSliceFast_start (by omega) (by omega))
      simp [appendFast_eq] at hmem ⊢
      simp [hmem]
  | cons cp rest =>
    rcases cp with ⟨ci, p⟩
    have ⟨hci1, hcim⟩ := hfirst ci p rest hcs
    by_cases h20 : ci = 2 ∧ p = 0
    · rcases h20 with ⟨rfl, rfl⟩; simp [specC1Open, hcs]
    · have hopen : specC1Open m sp = true := by
        unfold specC1Open; rw [hcs]
        cases ci with
        | zero => omega
        | succ n =>
          cases n with
          | zero => omega
          | succ n' =>
            cases n' with
            | zero =>
              cases p with
              | zero => exact absurd ⟨rfl, rfl⟩ h20
              | succ _ => rfl
            | succ _ => rfl
      have hnot20 : (Nat.beq p 0 && Nat.beq ci 2) = false := by
        cases hb : Nat.beq p 0 && Nat.beq ci 2
        · rfl
        · simp only [Bool.and_eq_true, Nat.beq_eq] at hb
          exact absurd ⟨hb.2, hb.1⟩ h20
      rw [hopen, if_pos rfl]
      simp only [hcs, applyContactsFast, hnot20, Bool.false_eq_true, ↓reduceIte, Nat.add_le_add_iff_left]
      set sh := appendFast (arcSliceFast C 1 ci) (freshRangeRevAux P.nv p [])
      have hinv := applyContactsFast_invariants C rest ci (P.nv + p)
        (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv p)) [natGet C ci])
        (appendFast [] [sh])
      have hsh_in : sh ∈ (applyContactsFast C rest ci (P.nv + p)
          (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv p)) [natGet C ci])
          (appendFast [] [sh])).2.2.2 := hinv.2.2.2 sh (by simp [appendFast_eq])
      have hc1_sh : c1 ∈ sh := by
        dsimp only [sh]; rw [appendFast_eq, hc1]
        exact List.mem_append_left _ (mem_arcSliceFast_start (by omega) (by omega))
      refine List.length_pos_of_mem (List.mem_filter.mpr ⟨?_, decide_eq_true hc1_sh⟩)
      split
      · exact hsh_in
      · rw [appendFast_eq]; exact List.mem_append_left _ hsh_in

private theorem mem_arcSliceFast_indices {C : List ℕ} {iStart iEnd v : ℕ}
    (hle : iStart ≤ iEnd) (hiEnd : iEnd ≤ C.length) (hv : v ∈ arcSliceFast C iStart iEnd) :
    (∃ (j : ℕ) (hj : j < C.length), iStart ≤ j ∧ j ≤ iEnd ∧ C[j]'hj = v) ∨
    (iEnd = C.length ∧ ∃ h0 : 0 < C.length, C[0]'h0 = v) := by
  rw [arcSliceFast_eq] at hv
  unfold arcSlice at hv
  cases C with
  | nil => simp at hv
  | cons a rest =>
    have htak1 : List.take 1 (a :: rest) = [a] := rfl
    rw [htak1] at hv
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
    rw [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hk
    rw [List.getElem_take, List.getElem_drop] at hget
    by_cases hlt : iStart + k < (a :: rest).length
    · left
      refine ⟨iStart + k, hlt, by omega, by omega, ?_⟩
      rw [List.getElem_append_left hlt] at hget
      exact hget
    · right
      have heq_len : iStart + k = (a :: rest).length := by omega
      refine ⟨by omega, by simp, ?_⟩
      have h1 : ((a :: rest) ++ [a])[iStart + k]'(by rw [List.length_append, List.length_singleton]; omega) =
          ((a :: rest) ++ [a])[(a :: rest).length]'(by rw [List.length_append, List.length_singleton]; omega) := by
        congr 1
      rw [h1, List.getElem_append_right (le_refl _)] at hget
      simpa using hget

private theorem freshRangeRevAux_ge {lo start n : ℕ} {acc : List ℕ} {v : ℕ}
    (hlo : lo ≤ start) (hv : v ∈ freshRangeRevAux start n acc) (hacc : ∀ x ∈ acc, lo ≤ x) : lo ≤ v := by
  induction n generalizing start acc with
  | zero => exact hacc v hv
  | succ k ih =>
    simp only [freshRangeRevAux] at hv
    exact ih (by omega) hv (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact hlo
      · exact hacc x hxr)

private theorem applyContactsFast_subholes_mem (C : List ℕ) (nv0 lo : ℕ) (cs : List (ℕ × ℕ))
    (lastCi nextV : ℕ) (faceAcc : List ℕ) (holesAcc : List (List ℕ))
    (hlo : lo ≤ lastCi) (hnv : nv0 ≤ nextV)
    (hcs : ∀ c ∈ cs, lastCi < c.1 ∧ c.1 < C.length)
    (hpw : cs.Pairwise (fun a b => a.1 < b.1))
    (hacc : ∀ sh ∈ holesAcc, ∀ v ∈ sh, (∃ (j : ℕ) (hj : j < C.length), lo ≤ j ∧ C[j]'hj = v) ∨ nv0 ≤ v) :
    (lo ≤ (applyContactsFast C cs lastCi nextV faceAcc holesAcc).1) ∧
    (nv0 ≤ (applyContactsFast C cs lastCi nextV faceAcc holesAcc).2.1) ∧
    ∀ sh ∈ (applyContactsFast C cs lastCi nextV faceAcc holesAcc).2.2.2,
      ∀ v ∈ sh, (∃ (j : ℕ) (hj : j < C.length), lo ≤ j ∧ C[j]'hj = v) ∨ nv0 ≤ v := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => exact ⟨hlo, hnv, hacc⟩
  | cons cp rest ih =>
    rcases cp with ⟨ci, p⟩
    have ⟨hci_gt, hci_lt⟩ := hcs (ci, p) List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    simp only [applyContactsFast]
    refine ih ci (nextV + p) _ _ (by omega) (by omega)
      (fun c hc => ⟨hpw.1 c hc, (hcs c (List.mem_cons_of_mem _ hc)).2⟩) hpw.2 ?_
    intro sh hsh v hv
    split at hsh
    · exact hacc sh hsh v hv
    · rw [appendFast_eq] at hsh
      rcases List.mem_append.mp hsh with hsh1 | hsh2
      · exact hacc sh hsh1 v hv
      · rw [List.mem_singleton.mp hsh2, appendFast_eq] at hv
        rcases List.mem_append.mp hv with harc | hfr
        · rcases mem_arcSliceFast_indices (by omega) (by omega) harc with ⟨j, hj, hj1, _, rfl⟩ | ⟨heq, _⟩
          · exact Or.inl ⟨j, hj, by omega, rfl⟩
          · omega
        · exact Or.inr (freshRangeRevAux_ge hnv hfr (fun _ h => by cases h))

theorem validPeelSpecsAux_contacts_pw {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ} {m : ℕ} :
    ∀ {fuel lastCi curLen curFresh : ℕ} {sp : PeelSpec},
      sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh →
      (∀ c ∈ sp.contacts, lastCi < c.1 ∧ c.1 < m) ∧ sp.contacts.Pairwise (fun a b => a.1 < b.1) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [validPeelSpecsAux] at h
  | succ f ih =>
    intro lastCi curLen curFresh sp hmem
    unfold validPeelSpecsAux at hmem
    dsimp only at hmem
    rcases List.mem_append.mp hmem with hclose | hcont
    · by_cases hcond1 : (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) = true
      · rw [if_pos hcond1] at hclose
        by_cases hmp1 : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts - (P.nv + curFresh))
        · rw [if_pos hmp1] at hclose
          simp only [List.mem_filterMap, List.mem_range] at hclose
          rcases hclose with ⟨dp, _, hsp⟩
          set minP := if curLen < 3 then 3 - curLen else 0
          set p := minP + dp
          by_cases hnoedge : (p == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
          · rw [if_pos hnoedge] at hsp; cases hsp
          · rw [if_neg hnoedge] at hsp
            simp only [Option.some.injEq] at hsp; subst hsp
            exact ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
        · rw [if_neg hmp1] at hclose; simp at hclose
      · rw [if_neg hcond1] at hclose; simp at hclose
    · split at hcont
      · simp only [List.mem_flatMap, List.mem_range] at hcont
        rcases hcont with ⟨dci, hdci, p, _, hsp⟩
        split at hsp
        · simp at hsp
        · simp only [List.mem_map] at hsp
          rcases hsp with ⟨sp', hsp', rfl⟩
          have hlt_next : lastCi + 1 + dci < m := by omega
          obtain ⟨hall, hpw⟩ := ih hsp'
          refine ⟨fun c hc => ?_, List.pairwise_cons.mpr ⟨fun c hc => (hall c hc).1, hpw⟩⟩
          rcases List.mem_cons.mp hc with rfl | hcr
          · exact ⟨by omega, hlt_next⟩
          · exact ⟨by have := (hall c hcr).1; omega, (hall c hcr).2⟩
      · simp at hcont

theorem applyPeelSpecFastC_c0_hOcc_eq_of_closed (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hpos : 0 < C.length) (hnd : C.Nodup)
    (hc0 : c0 = natGet C 0) (hc0_lt : c0 < P.nv)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hclosed : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = true) :
    vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c0 = vCountHolesAux c0 holesRest 0 := by
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  have hinv := applyContactsFast_invariants C sp.contacts 1 P.nv [c0, c1] []
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add]
  rw [hinv.1, if_pos hclosed]
  have hsub := (applyContactsFast_subholes_mem C P.nv 1 sp.contacts 1 P.nv [c0, c1] []
    (le_refl 1) (le_refl P.nv) hcs hpw (fun _ h => by cases h)).2.2
  have hzero : (List.filter (fun h => decide (c0 ∈ h))
      (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.2.2).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro sh hsh hmem
    have hc0_in : c0 ∈ sh := of_decide_eq_true hmem
    rcases hsub sh hsh c0 hc0_in with ⟨j, hj, hj1, hget⟩ | hge
    · rw [hc0, natGet_eq_getElem hpos] at hget
      have := (List.Nodup.getElem_inj_iff hnd).mp hget
      omega
    · omega
  rw [hzero, Nat.add_zero]

theorem applyPeelSpecFastC_c1_hOcc_eq_of_closed (P : PeelState) (C : List ℕ) (m : ℕ)
    (holesRest : List (List ℕ)) (c0 c1 : ℕ) (sp : PeelSpec)
    (hm : m = C.length) (hm3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hc1 : c1 = natGet C 1) (hc1_lt : c1 < P.nv)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hclosed : specC1Open m sp = false) :
    vCountHoles (applyPeelSpecFastC P C m holesRest c0 c1 sp) c1 = vCountHolesAux c1 holesRest 0 := by
  have hcons : ∃ rest, sp.contacts = (2, 0) :: rest := by
    unfold specC1Open at hclosed
    cases h : sp.contacts with
    | nil =>
      rw [h] at hclosed
      have hne : Nat.beq m 2 = false := by
        cases hb : Nat.beq m 2; rfl; have := Nat.beq_eq.mp hb; omega
      simp [hne] at hclosed
    | cons cp rest =>
      rcases cp with ⟨ci, p⟩
      rw [h] at hclosed
      cases ci with
      | zero => simp at hclosed
      | succ n =>
        cases n with
        | zero => simp at hclosed
        | succ n' =>
          cases n' with
          | zero =>
            cases p with
            | zero => exact ⟨rest, rfl⟩
            | succ _ => simp at hclosed
          | succ _ => simp at hclosed
  obtain ⟨rest, hcs_eq⟩ := hcons
  rw [hcs_eq, List.pairwise_cons] at hpw
  have hrest_cs : ∀ c ∈ rest, 2 < c.1 ∧ c.1 < C.length := fun c hc =>
    ⟨hpw.1 c hc, (hcs c (hcs_eq ▸ List.mem_cons_of_mem _ hc)).2⟩
  unfold vCountHoles applyPeelSpecFastC
  dsimp only
  rw [appendFast_eq, vCountHolesAux_eq, vCountHolesAux_eq, List.filter_append, List.length_append]
  simp only [Nat.zero_add, hcs_eq, applyContactsFast]
  have hskip : (Nat.beq 0 0 && Nat.beq 2 (1 + 1)) = true := rfl
  simp only [hskip, ↓reduceIte, Nat.add_zero]
  have hsub_all := applyContactsFast_subholes_mem C P.nv 2 rest 2 P.nv
    (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []
    (le_refl 2) (le_refl P.nv) hrest_cs hpw.2 (fun _ h => by cases h)
  have hnot_in : ∀ sh ∈ (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).2.2.2, c1 ∉ sh := by
    intro sh hsh hc1_in
    rcases hsub_all.2.2 sh hsh c1 hc1_in with ⟨j, hj, hj2, hget⟩ | hge
    · rw [hc1, natGet_eq_getElem (by omega)] at hget
      have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
    · omega
  have hlc_lt : (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).1 < C.length := by
    have hinv := applyContactsFast_invariants C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []
    rw [hinv.1, specInfo_fst_eq]
    have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ), init < C.length → (∀ c ∈ l, c.1 < C.length) →
        l.foldl (fun _ x => x.1) init < C.length := by
      intro l; induction l with
      | nil => intro init hi _; exact hi
      | cons x xs ih => intro init _ hl; exact ih x.1 (hl x List.mem_cons_self) (fun c hc => hl c (List.mem_cons_of_mem _ hc))
    exact hfold rest 2 (by omega) (fun c hc => (hrest_cs c hc).2)
  have hnot_close : c1 ∉ appendFast (arcSliceFast C (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).1 m)
      (freshRangeRevAux (applyContactsFast C rest 2 P.nv
      (appendFast (appendFast [c0, c1] (freshRangeFastAux P.nv 0)) [natGet C 2]) []).2.1 sp.pClose []) := by
    rw [appendFast_eq]
    intro hc1_in
    rcases List.mem_append.mp hc1_in with harc | hfr
    · rcases mem_arcSliceFast_indices (by omega) (by omega) harc with ⟨j, hj, hj_ge, _, hget⟩ | ⟨_, h0, hget⟩
      · rw [hc1, natGet_eq_getElem (by omega)] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
      · rw [hc1, natGet_eq_getElem (by omega)] at hget
        have := (List.Nodup.getElem_inj_iff hnd).mp hget; omega
    · have := freshRangeRevAux_ge hsub_all.2.1 hfr (fun _ h => by cases h); omega
  rw [Nat.add_eq_left, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro sh hsh hmem
  have hc1_in : c1 ∈ sh := of_decide_eq_true hmem
  split at hsh
  · exact hnot_in sh hsh hc1_in
  · rw [appendFast_eq] at hsh
    rcases List.mem_append.mp hsh with h1 | h2
    · exact hnot_in sh h1 hc1_in
    · rw [List.mem_singleton.mp h2] at hc1_in
      exact hnot_close hc1_in

theorem validPeelSpecsAux_contacts_bounds {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ} {m : ℕ} :
    ∀ {fuel lastCi curLen curFresh : ℕ} {sp : PeelSpec},
      sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh →
      lastCi < m →
      (specInfo sp.contacts lastCi 0).1 < m ∧
      ∀ ci p rest, sp.contacts = (ci, p) :: rest → lastCi < ci ∧ ci < m := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [validPeelSpecsAux] at h
  | succ f ih =>
    intro lastCi curLen curFresh sp hmem hlc
    unfold validPeelSpecsAux at hmem
    dsimp only at hmem
    rcases List.mem_append.mp hmem with hclose | hcont
    · by_cases hcond1 : (decide (curLen ≤ maxFace) && decide (P.nv + curFresh ≤ maxVerts)) = true
      · rw [if_pos hcond1] at hclose
        by_cases hmp1 : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts - (P.nv + curFresh))
        · rw [if_pos hmp1] at hclose
          simp only [List.mem_filterMap, List.mem_range] at hclose
          rcases hclose with ⟨dp, _, hsp⟩
          set minP := if curLen < 3 then 3 - curLen else 0
          set p := minP + dp
          by_cases hnoedge : (p == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
          · rw [if_pos hnoedge] at hsp; cases hsp
          · rw [if_neg hnoedge] at hsp
            simp only [Option.some.injEq] at hsp; subst hsp
            exact ⟨hlc, fun _ _ _ h => by simp at h⟩
        · rw [if_neg hmp1] at hclose; simp at hclose
      · rw [if_neg hcond1] at hclose; simp at hclose
    · split at hcont
      · rename_i hcond
        simp only [List.mem_flatMap, List.mem_range] at hcont
        rcases hcont with ⟨dci, hdci, p, _, hsp⟩
        split at hsp
        · simp at hsp
        · simp only [List.mem_map] at hsp
          rcases hsp with ⟨sp', hsp', rfl⟩
          have hlt_next : lastCi + 1 + dci < m := by omega
          have hih := ih hsp' hlt_next
          refine ⟨?_, ?_⟩
          · rw [specInfo_fst_eq]; simp only [List.foldl_cons]
            rw [← specInfo_fst_eq]; exact hih.1
          · intro ci' p' rest' hcons
            injection hcons with hpair _
            injection hpair with hci_eq _
            subst hci_eq; exact ⟨by omega, hlt_next⟩
      · simp at hcont

theorem validPeelSpecsAux_len_le {maxF maxV : ℕ} {P : PeelState} {C : List ℕ}
    {fuel lastCi curLen curFresh : ℕ} {sp' : PeelSpec}
    (h : sp' ∈ validPeelSpecsAux maxF maxV P C C.length fuel lastCi curLen curFresh) :
    curLen + (specInfo sp'.contacts 1 0).2 + sp'.pClose ≤ maxF := by
  induction fuel generalizing lastCi curLen curFresh sp' with
  | zero => simp [validPeelSpecsAux] at h
  | succ f ih =>
    unfold validPeelSpecsAux at h; dsimp only at h
    rcases List.mem_append.mp h with hcl | hco
    · by_cases hc1 : (decide (curLen ≤ maxF) && decide (P.nv + curFresh ≤ maxV)) = true
      · rw [if_pos hc1] at hcl
        by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxF - curLen ≤ maxV - (P.nv + curFresh) then maxF - curLen else maxV - (P.nv + curFresh))
        · rw [if_pos hmp] at hcl
          simp only [List.mem_filterMap, List.mem_range] at hcl
          rcases hcl with ⟨dp, hdp, hfm⟩
          set minP := if curLen < 3 then 3 - curLen else 0
          by_cases hne : (minP + dp == 0 && decide (lastCi + 1 < C.length) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
          · rw [if_pos hne] at hfm; cases hfm
          · rw [if_neg hne] at hfm; simp only [Option.some.injEq] at hfm; subst hfm
            simp only [specInfo]
            have hclm : curLen ≤ maxF := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1; exact hc1.1
            have hminP : minP = if curLen < 3 then 3 - curLen else 0 := rfl
            by_cases h3 : curLen < 3
            · simp only [if_pos h3] at hmp hdp hminP ⊢
              by_cases hle : maxF - curLen ≤ maxV - (P.nv + curFresh)
              · simp only [if_pos hle] at hmp hdp; omega
              · simp only [if_neg hle] at hmp hdp; omega
            · simp only [if_neg h3] at hmp hdp hminP ⊢
              by_cases hle : maxF - curLen ≤ maxV - (P.nv + curFresh)
              · simp only [if_pos hle] at hmp hdp; omega
              · simp only [if_neg hle] at hmp hdp; omega
        · rw [if_neg hmp] at hcl; simp at hcl
      · rw [if_neg hc1] at hcl; simp at hcl
    · split at hco
      · simp only [List.mem_flatMap, List.mem_range] at hco
        rcases hco with ⟨dci, _, p, _, hsm⟩
        split at hsm
        · simp at hsm
        · simp only [List.mem_map] at hsm
          rcases hsm with ⟨sp2, hsp2, rfl⟩
          have := ih hsp2
          have hinfo : (specInfo ((lastCi + 1 + dci, p) :: sp2.contacts) 1 0).2 =
              p + 1 + (specInfo sp2.contacts 1 0).2 := by
            rw [specInfo_eq_extraLen, specInfo_eq_extraLen]; simp
          dsimp only; rw [hinfo]; omega
      · simp at hco


end Kepler.Graphs.StaticCert
