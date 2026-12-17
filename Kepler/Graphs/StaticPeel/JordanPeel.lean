/-
  Stage M3.2 (Gate 1): Complete StaticPeel Topological Step & Completeness Theorem.
  Proves `staticPeel_step` and `staticPeel_complete` (universally quantified over ANY
  `(holeIdx, rot)` choice!) using `JordanPeelBase`, `JordanPeelTopo`, and `JordanPeelIntervals`.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`, ZERO banned imports.
-/
module

public import Kepler.Graphs.StaticPeel.JordanPeelBlocks

@[expose] public section

namespace Kepler.Text.Tame.Static

open Kepler.Text
open Kepler.Text.Loop
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Graphs.StaticCert

set_option maxHeartbeats 2000000

private theorem getElem_eq_of_eqP {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem blockValid_of_mem_iff {L : fgraph ℕ} {hL : GoodList L}
    {D₁ D₂ : List (ℕ × ℕ)} (hiff : ∀ x, x ∈ D₁ ↔ x ∈ D₂)
    {v : ℕ} {din dout : ℕ × ℕ} {B : List (ℕ × ℕ)}
    (hb : BlockValid L hL D₁ v din dout B) :
    BlockValid L hL D₂ v din dout B :=
  ⟨hb.ne_nil, hb.nodup, hb.head_eq, hb.last_eq, hb.step, fun x hx =>
    let ⟨h1, h2, h3⟩ := hb.in_rem x hx
    ⟨h1, fun h => h2 ((hiff x).mpr h), h3⟩⟩

private theorem length_filter_add_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : p a <;> simp [h] <;> omega

private theorem cong_sym_P {α : Type*} {a b : List α} (h : cong a b) : cong b a := by
  rcases h with ⟨n, rfl⟩
  by_cases ha : a = []
  · subst ha; exact ⟨0, rfl⟩
  · have hpos : 0 < a.length := List.length_pos_iff_ne_nil.mpr ha
    refine ⟨a.length - n % a.length, ?_⟩
    rw [List.rotate_rotate]
    have hmod : (n + (a.length - n % a.length)) % a.length = 0 := by
      have h1 : n = a.length * (n / a.length) + n % a.length := (Nat.div_add_mod n a.length).symm
      have hlt : n % a.length < a.length := Nat.mod_lt n hpos
      have h2 : n + (a.length - n % a.length) = a.length * (n / a.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    rw [← List.rotate_mod, hmod, List.rotate_zero]

/-! ## §4 Main Topological Step Theorem (`staticPeel_step`) -/

/-- **GATE 1 MAIN STEP THEOREM (`staticPeel_step`)**:
Given `Embeds P L hL φ`, ANY valid hole index `holeIdx < P.holes.length`, ANY rotation `rot`,
and bounds `∀ F ∈ L, F.length ≤ maxFace` and `L.flatten.dedup.length ≤ maxVerts` (or simply
`∀ S : Finset ℕ, (∀ v ∈ S, v ∈ L.flatten) → S.card ≤ maxVerts`), there exists a successor
`P' ∈ staticPeelSuccs maxFace maxVerts P holeIdx rot` and an extended embedding `φ'` such that
`Embeds P' L hL φ'` and `P'.finals.length = P.finals.length + 1` (and `(placedDarts P φ).length < (placedDarts P' φ').length`)! -/
theorem staticPeel_step
    {maxFace maxVerts : ℕ} {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hmaxV : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤ maxVerts)
    {holeIdx : ℕ} (hholeIdx : holeIdx < P.holes.length) (rot : ℕ) :
    ∃ P' ∈ staticPeelSuccs maxFace maxVerts P holeIdx rot,
      ∃ φ', (∀ v < P.nv, φ' v = φ v) ∧ Embeds P' L hL φ' ∧ (placedDarts P φ).length < (placedDarts P' φ').length := by
  -- 1. Extract the chosen hole `C0 = P.holes[holeIdx]`, rotate to `C = rotateList C0 rot`, `hc = C.map φ`.
  set C0 := P.holes[holeIdx]'hholeIdx
  have hC0_mem : C0 ∈ P.holes := List.getElem_mem hholeIdx
  set C := rotateList C0 rot
  set hc := C.map φ
  have hC0_hv : HoleValid L hL (placedDarts P φ) (C0.map φ) := hemb.holes_valid C0 hC0_mem
  have hhc_eq_rot : hc = (C0.map φ).rotate rot := by
    simp only [hc, C, rotateList_eq_rotate, List.map_rotate]
  have hhc_hv : HoleValid L hL (placedDarts P φ) hc := hhc_eq_rot ▸ holeValid_rotate hC0_hv rot
  have ⟨hm3, hhc_nd, _⟩ := hhc_hv
  have hC_len : C.length = hc.length := by simp [hc]
  have hC_lt : ∀ v ∈ C, v < P.nv := by
    intro v hv
    rw [show C = C0.rotate rot from rotateList_eq_rotate C0 rot, List.mem_rotate] at hv
    exact hemb.holes_verts C0 hC0_mem v hv
  have hcong_hc : cong (C0.map φ) hc := ⟨rot, hhc_eq_rot⟩
  have hhc_bdry : ∀ d ∈ listPairs hc, d ∈ holeDarts P φ := by
    intro d hd
    have hd0 : d ∈ listPairs (C0.map φ) := (listPairs_cong_iff hcong_hc).1 d |>.mpr hd
    exact List.mem_flatten.mpr ⟨listPairs (C0.map φ), List.mem_map.mpr ⟨C0, hC0_mem, rfl⟩, hd0⟩
  obtain ⟨Bs, hBs_len, hBs_bv, hBs_cyc⟩ := holeLoop_of_valid hhc_hv
  -- 2. Find the UNIQUE unplaced face `F ∈ L` containing `d₀ = (hc[0], hc[1])`, and rotate `F` to `F_rot`!
  set d₀ : ℕ × ℕ := (hc[0]'(by omega), hc[1]'(by omega))
  have hd₀_lp : d₀ ∈ listPairs hc := by
    have hlp := listPairs_getElem (show 0 < hc.length by omega)
    rw [show d₀ = (listPairs hc)[0]'(by rw [listPairs_length]; omega) by
      rw [hlp]; exact Prod.ext rfl (getElem_eq_of_eqP _ _ (Nat.mod_eq_of_lt (by omega)).symm)]
    exact List.getElem_mem _
  have hd₀_hole : d₀ ∈ holeDarts P φ := hhc_bdry d₀ hd₀_lp
  have hd₀_bdry := (hemb.holes_eq_bdry d₀).mp hd₀_hole
  obtain ⟨F, hFL, hd₀_F⟩ := rxMemListDarts.mp hd₀_bdry.1
  have hFnd : F.Nodup := hUniq F hFL
  have hF_rem : ∀ d ∈ listPairs F, d ∉ placedDarts P φ := by
    intro d hd hdp
    -- If any dart of `F` were in `placedDarts P φ`, then by `placedDarts_faceMap_closed` ALL darts of `F` (including `d₀`) would be!
    have hd0_in_face : d₀ ∈ (HL L hL).face d := by
      rw [face_HL_eq_listPairs hL hFL hFnd hd]; exact hd₀_F
    obtain ⟨r, hr⟩ := hd0_in_face
    have hpow : ∀ m, ((HL L hL).faceMap ^ m) d ∈ placedDarts P φ := by
      intro m; induction m with
      | zero => simpa using hdp
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact placedDarts_faceMap_closed hUniq hemb ih
    exact hd₀_bdry.2.1 (hr ▸ hpow r)
  -- Rotate `F` so that `F_rot[0] = hc[0]` and `F_rot[1] = hc[1]`!
  obtain ⟨rF, hrF, hrF_eq⟩ := List.mem_iff_getElem.mp hd₀_F
  have hrF_lt : rF < F.length := by rw [← listPairs_length]; exact hrF
  set F_rot := F.rotate rF
  have hFrot_len : F_rot.length = F.length := List.length_rotate F rF
  have hFrot_nd : F_rot.Nodup := List.nodup_rotate.mpr hFnd
  have hcong_F : cong F F_rot := ⟨rF, rfl⟩
  have hcong_F_sym : cong F_rot F := cong_sym_P hcong_F
  have hFrot_lp : ∀ d, d ∈ listPairs F_rot ↔ d ∈ listPairs F :=
    (listPairs_cong_iff hcong_F_sym).1
  have hk3 : 3 ≤ F_rot.length := by
    rw [hFrot_len]
    have hD0 : d₀ ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hd₀_bdry.1
    have hge3 := hRest.2.2.2.2.2.2.2.2 d₀ hD0
    rw [face_HL_eq_listPairs hL hFL hFnd hd₀_F] at hge3
    have hcard : ({x | x ∈ listPairs F} : Set (ℕ × ℕ)).ncard = (listPairs F).length := by
      have hcoe : ({x | x ∈ listPairs F} : Set (ℕ × ℕ)) = ↑(listPairs F).toFinset := by ext x; simp
      rw [hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup
        (flatten_nodup_mem hL.1 (List.mem_map.mpr ⟨F, hFL, rfl⟩))]
    rw [hcard, listPairs_length] at hge3; exact hge3
  have hk_max : F_rot.length ≤ maxFace := hFrot_len ▸ hmaxF F hFL
  have hFrot_0 : F_rot[0]'(by omega) = hc[0]'(by omega) := by
    simp only [F_rot, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt hrF_lt]
    exact congrArg Prod.fst (hrF_eq.symm.trans (listPairs_getElem hrF_lt)).symm
  have hFrot_1 : F_rot[1]'(by omega) = hc[1]'(by omega) := by
    simp only [F_rot, List.getElem_rotate]
    have hmod : (1 + rF) % F.length = (rF + 1) % F.length := congrArg (· % F.length) (by omega)
    rw [getElem_eq_of_eqP _ (Nat.mod_lt _ (by omega)) hmod]
    exact congrArg Prod.snd (hrF_eq.symm.trans (listPairs_getElem hrF_lt)).symm
  -- Define `q : ℕ → ℕ × ℕ` as the darts of `F_rot`!
  let q : ℕ → ℕ × ℕ := fun i =>
    if hi : i < F_rot.length then (F_rot[i]'hi, F_rot[(i + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) else d₀
  have hq_inF : ∀ i < F_rot.length, q i ∈ listPairs F := by
    intro i hi
    rw [← hFrot_lp]
    have hlp := listPairs_getElem hi
    rw [show q i = (listPairs F_rot)[i]'(by rw [listPairs_length]; exact hi) by
      simp only [q, dif_pos hi]; exact hlp.symm]
    exact List.getElem_mem _
  have hq_fst : ∀ i (hi : i < F_rot.length), (q i).1 = F_rot[i]'hi := fun i hi => by simp [q, dif_pos hi]
  have hq_inj : ∀ i₁ < F_rot.length, ∀ i₂ < F_rot.length, q i₁ = q i₂ → i₁ = i₂ := by
    intro i₁ h1 i₂ h2 heq
    have := congrArg Prod.fst heq
    rw [hq_fst i₁ h1, hq_fst i₂ h2] at this
    exact (List.Nodup.getElem_inj_iff hFrot_nd).mp this
  have hq_step : ∀ i < F_rot.length, q ((i + 1) % F_rot.length) = (HL L hL).faceMap (q i) := by
    intro i hi
    have hmem : (HL L hL).faceMap (q i) ∈ listPairs F_rot := by
      rw [hFrot_lp, faceMap_HL_of_mem_face hL hFL (hq_inF i hi)]; exact nextEl_mem_of_mem (hq_inF i hi)
    have hfst : ((HL L hL).faceMap (q i)).1 = F_rot[(i + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) := by
      rw [faceMap_HL_of_mem_face hL hFL (hq_inF i hi)]
      have hqi_eq : q i = (F_rot[i]'hi, F_rot[(i + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) := by
        simp [q, dif_pos hi]
      have hqi_F' : (F_rot[i]'hi, F_rot[(i + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs F :=
        hqi_eq ▸ hq_inF i hi
      rw [hqi_eq, nextElListPairsG hFnd hqi_F']
    obtain ⟨a, ha, hea⟩ := List.mem_iff_getElem.mp hmem
    have haF : a < F_rot.length := by rw [← listPairs_length]; exact ha
    have ea := hea.symm.trans (listPairs_getElem haF)
    have hab : a = (i + 1) % F_rot.length := (List.Nodup.getElem_inj_iff hFrot_nd).mp ((congrArg Prod.fst ea).symm.trans hfst)
    subst hab
    rw [ea]; simp only [q, dif_pos haF]
  have hq_step_lt : ∀ i, i + 1 < F_rot.length → q (i + 1) = (HL L hL).faceMap (q i) := by
    intro i hi; have := hq_step i (by omega); rwa [Nat.mod_eq_of_lt hi] at this
  have hq0_eq : q 0 = d₀ := by
    simp only [q, dif_pos (by omega : 0 < F_rot.length), d₀]
    exact Prod.ext hFrot_0 (by rw [getElem_eq_of_eqP _ (by omega : 1 < F_rot.length) (Nat.mod_eq_of_lt (by omega)), hFrot_1])
  have hq0_in_B0 : q 0 ∈ Bs[0]'(by omega) := by
    rw [hq0_eq]
    have hlast := (hBs_bv 0 (by omega)).last_eq
    have hd0 : (hc[0]'(by omega), hc[(0 + 1) % hc.length]'(Nat.mod_lt _ (by omega))) = d₀ :=
      Prod.ext rfl (getElem_eq_of_eqP _ _ (Nat.mod_eq_of_lt (by omega)))
    rw [← hd0, ← hlast]; exact List.getLast_mem _
  -- 3. Apply **Goal 1 (`contact_in_sector`)**: EVERY vertex of `F_rot` touching `placedDarts P φ` lands in `Bs.flatten` (hence in `hc`!)!
  have hq_contact_blk : ∀ j (hj : j < F_rot.length),
      (∃ y ∈ placedDarts P φ, y.1 = F_rot[j]'hj) →
      ∃ (ci : ℕ) (hci : ci < hc.length), F_rot[j]'hj = hc[ci]'hci ∧ q j ∈ Bs[ci]'(by omega) := by
    intro j hj ⟨y, hyp, hyf⟩
    have hq_in_Bs : q j ∈ Bs.flatten := by
      by_cases hj0 : j = 0
      · subst hj0; exact List.mem_flatten.mpr ⟨Bs[0]'(by omega), List.getElem_mem _, hq0_in_B0⟩
      · exact contact_in_sector hGN hRest hemb hm3 hhc_nd hhc_bdry hBs_len hBs_bv hBs_cyc
          (fun i hi => hq_step_lt i (by omega))
          (List.mem_flatten.mpr ⟨Bs[0]'(by omega), List.getElem_mem _, hq0_in_B0⟩)
          (rxMemListDarts.mpr ⟨F, hFL, hq_inF j hj⟩)
          (hF_rem _ (hq_inF j hj))
          ⟨y, hyp, by rw [hq_fst j hj]; exact hyf⟩
    obtain ⟨blk, hblk, hqblk⟩ := List.mem_flatten.mp hq_in_Bs
    obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hblk
    have hci_hc : ci < hc.length := by omega
    have hfst := (hBs_bv ci hci_hc).in_rem (q j) hqblk |>.2.2
    rw [hq_fst j hj] at hfst
    exact ⟨ci, hci_hc, hfst, hqblk⟩
  -- Helper: every `hc[i]` has a dart in `placedDarts P φ` with `.1 = hc[i]`.
  have hhc_placed : ∀ (i : ℕ) (hi : i < hc.length), ∃ y ∈ placedDarts P φ, y.1 = hc[i]'hi := by
    intro i hi
    let din := (hc[(i + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[i]'hi)
    have hlp : din ∈ listPairs hc := by
      have h1 := listPairs_getElem (Nat.mod_lt (i + hc.length - 1) (by omega : 0 < hc.length))
      have hmod : ((i + hc.length - 1) % hc.length + 1) % hc.length = i := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i + hc.length - 1 + 1 = i + hc.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [show din = (listPairs hc)[(i + hc.length - 1) % hc.length]'(by rw [listPairs_length]; exact Nat.mod_lt _ (by omega)) by
        rw [h1]; exact Prod.ext rfl (getElem_eq_of_eqP hi _ hmod.symm)]
      exact List.getElem_mem _
    exact ⟨(din.2, din.1), ((hemb.holes_eq_bdry din).mp (hhc_bdry din hlp)).2.2, rfl⟩
  -- In particular, `q 1 ∈ Bs[1]`!
  have hq1_in_B1 : q 1 ∈ Bs[1]'(by omega) := by
    obtain ⟨ci, hci, heq, hblk⟩ := hq_contact_blk 1 (by omega) (by rw [hFrot_1]; exact hhc_placed 1 (by omega))
    rw [hFrot_1] at heq
    have hci1 : ci = 1 := (List.Nodup.getElem_inj_iff hhc_nd).mp heq.symm
    subst hci1; exact hblk
  -- 4. Extract contacts `cs := extractContactsAux hc F_rot F_rot.length` and prove strictly increasing `ci` (Goal 2)!
  set cs := extractContactsAux hc F_rot F_rot.length
  have hcs_mem : ∀ p, p ∈ cs ↔ ∃ (hj1 : 2 ≤ p.1) (hj3 : p.1 < F_rot.length),
      F_rot[p.1]'hj3 ∈ hc ∧ p.2 = hc.idxOf (F_rot[p.1]'hj3) := by
    intro p; rw [extractContactsAux_mem]; constructor
    · rintro ⟨h1, _, h3, h4, h5⟩; exact ⟨h1, h3, h4, h5⟩
    · rintro ⟨h1, h3, h4, h5⟩; exact ⟨h1, h3, h3, h4, h5⟩
  have hcs_fst_iff : ∀ j (hj : j < F_rot.length), 2 ≤ j →
      (j ∈ cs.map Prod.fst ↔ F_rot[j]'hj ∈ hc) := by
    intro j hj hj2; constructor
    · intro h; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, _, hmem, _⟩ := (hcs_mem p).mp hp; exact hmem
    · intro hmem
      exact List.mem_map.mpr ⟨(j, hc.idxOf (F_rot[j]'hj)), (hcs_mem _).mpr ⟨hj2, hj, hmem, rfl⟩, rfl⟩
  have hcs_fresh : ∀ j (hj : j < F_rot.length), 2 ≤ j → j ∉ cs.map Prod.fst →
      ∀ y ∈ placedDarts P φ, y.1 ≠ F_rot[j]'hj := by
    intro j hj hj2 hnot y hyp hyf
    obtain ⟨ci, hci, heq, _⟩ := hq_contact_blk j hj ⟨y, hyp, hyf⟩
    exact hnot ((hcs_fst_iff j hj hj2).mpr (heq ▸ List.getElem_mem hci))
  have hcs_match : ∀ p ∈ cs, ∃ (h1 : p.1 < F_rot.length) (h2 : p.2 < C.length),
      2 ≤ p.1 ∧ 2 ≤ p.2 ∧ φ (C[p.2]'h2) = F_rot[p.1]'h1 ∧ q p.1 ∈ Bs[p.2]'(by omega) := by
    intro p hp
    obtain ⟨hj2, hjlt, hmem, hidx⟩ := (hcs_mem p).mp hp
    have hci_lt : p.2 < hc.length := by rw [hidx]; exact List.idxOf_lt_length_of_mem hmem
    have hget_hc : hc[p.2]'hci_lt = F_rot[p.1]'hjlt := by
      simp only [hidx]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
    have hci_ge2 : 2 ≤ p.2 := by
      by_contra hlt2
      have h01 : p.2 = 0 ∨ p.2 = 1 := by omega
      rcases h01 with h0 | h1
      · have : F_rot[p.1]'hjlt = F_rot[0]'(by omega) := by
          rw [hFrot_0, ← hget_hc]; exact getElem_eq_of_eqP _ _ h0
        have := (List.Nodup.getElem_inj_iff hFrot_nd).mp this; omega
      · have : F_rot[p.1]'hjlt = F_rot[1]'(by omega) := by
          rw [hFrot_1, ← hget_hc]; exact getElem_eq_of_eqP _ _ h1
        have := (List.Nodup.getElem_inj_iff hFrot_nd).mp this; omega
    obtain ⟨ci', hci', heq', hblk'⟩ := hq_contact_blk p.1 hjlt (hget_hc ▸ hhc_placed p.2 hci_lt)
    have hci_eq : ci' = p.2 := (List.Nodup.getElem_inj_iff hhc_nd).mp (heq'.symm.trans hget_hc.symm)
    subst hci_eq
    refine ⟨hjlt, by omega, hj2, hci_ge2, ?_, hblk'⟩
    have : hc[p.2]'hci_lt = φ (C[p.2]'(by omega)) := by simp [hc]
    exact this.symm.trans hget_hc
  have hpwJ : List.Pairwise (· < ·) (1 :: cs.map Prod.fst) := by
    rw [List.pairwise_cons]
    refine ⟨fun a ha => ?_, extractContactsAux_fst_strict F_rot.length⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, hj2, _, _, _⟩ := hcs_match p hp; omega
  -- **Goal 2 (`no_crossing_contacts`)** implies `List.Pairwise (· < ·) (1 :: cs.map Prod.snd)`!
  have hpwCi : List.Pairwise (· < ·) (1 :: cs.map Prod.snd) := by
    rw [List.pairwise_cons]
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, _, hci2, _, _⟩ := hcs_match p hp; omega
    · -- Prove by contradiction: if `cs` is NOT strictly increasing in `.2`, pick the FIRST adjacent pair `(j_a, c_a), (j_b, c_b)`?
      -- Even better: prove for any `u < v < cs.length`, `(cs[u]).2 < (cs[v]).2` by induction on `v`!
      rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      simp only [List.length_map] at hu hv
      simp only [List.getElem_map]
      -- First prove adjacent indices `t` and `t+1` satisfy `cs[t].2 < cs[t+1].2` using `no_crossing_contacts`?
      -- WAIT: `no_crossing_contacts` says: if `jt < jt1 < jend` with NO contacts between `jt` and `jt1`, and `it < imid < it1`, then `q jend` CANNOT hit `hc[imid]`!
      -- Let's apply that cleanly by strong induction on `v`: assume `cs[0].2 < cs[1].2 < ... < cs[v-1].2`.
      -- Look at `c_v := (cs[v]).2`. It is `≠` all earlier `c_0, ..., c_{v-1}` (by `F_rot.Nodup`) and `≥ 2`.
      -- Suppose `c_v < c_{v-1}`. Look at the chain `1 = i_{-1} < c_0 < c_1 < ... < c_{v-1}` (for `v = 0`, impossible since `u < v`).
      -- Since `1 < c_v < c_{v-1}`, there is a unique gap `(i_t, i_{t+1})` with `i_t < c_v < i_{t+1}` where `(j_t, i_t)` and `(j_{t+1}, i_{t+1})` are consecutive contacts (with `(-1)` being `(1, 1)`!)!
      -- Between `j_t` and `j_{t+1}` there are NO contacts (so all intermediate vertices are fresh!), and `j_t < j_{t+1} < j_v`, and `i_t < c_v < i_{t+1}`!
      -- Apply `no_crossing_contacts` → `False`!!
      have hall_inc : ∀ w (hw : w < cs.length), ∀ (t : ℕ) (htw : t < w), (cs[t]'(by omega)).2 < (cs[w]'hw).2 := by
        intro w
        induction w using Nat.strong_induction_on with
        | ind w ih =>
          intro hw t htw
          -- First prove `(cs[w - 1]).2 < (cs[w]).2`, which together with `ih (w - 1)` gives everything!
          suffices hstep : (cs[w - 1]'(by omega)).2 < (cs[w]'hw).2 by
            by_cases hteq : t = w - 1
            · subst hteq; exact hstep
            · exact lt_trans (ih (w - 1) (by omega) (by omega) t (by omega)) hstep
          have hne_prev : ∀ (s : ℕ) (hsw : s < w), (cs[s]'(by omega)).2 ≠ (cs[w]'hw).2 := by
            intro s hsw heq
            have hm_s := hcs_match (cs[s]'(by omega)) (List.getElem_mem _)
            have hm_w := hcs_match (cs[w]'hw) (List.getElem_mem _)
            obtain ⟨hs1, hs2, _, _, hsf, _⟩ := hm_s
            obtain ⟨hw1, hw2, _, _, hwf, _⟩ := hm_w
            have hF_eq : F_rot[(cs[s]'(by omega)).1]'hs1 = F_rot[(cs[w]'hw).1]'hw1 := by
              rw [← hsf, ← hwf]; exact congrArg φ (getElem_eq_of_eqP hs2 hw2 heq)
            have hj_eq : (cs[s]'(by omega)).1 = (cs[w]'hw).1 := (List.Nodup.getElem_inj_iff hFrot_nd).mp hF_eq
            have hlt_j : (cs[s]'(by omega)).1 < (cs[w]'hw).1 := by
              have := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwJ).2) s w (by simp; omega) (by simp; omega) hsw
              simpa using this
            omega
          by_contra hge
          have hcv_lt : (cs[w]'hw).2 < (cs[w - 1]'(by omega)).2 := by
            have := hne_prev (w - 1) (by omega); omega
          obtain ⟨hjw1, hcw2, _, hcw_ge2, hcw_f, _⟩ := hcs_match (cs[w]'hw) (List.getElem_mem _)
          -- Define the augmented sequence of contacts: index `0` is `(1, 1)`, index `s + 1` is `cs[s]` for `s < w`.
          let aug : ℕ → ℕ × ℕ := fun idx => if idx = 0 then (1, 1) else cs.getD (idx - 1) (1, 1)
          have haug_0 : aug 0 = (1, 1) := rfl
          have haug_succ : ∀ s (hs : s < cs.length), aug (s + 1) = cs[s]'hs := fun s hs => by
            simp [aug, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
          have haug_w : aug w = cs[w - 1]'(by omega) := by
            conv_lhs => rw [show w = (w - 1) + 1 by omega]
            exact haug_succ (w - 1) (by omega)
          -- Find the smallest `m ≤ w` with `(cs[w]).2 < (aug m).2`!
          have hex_m : ∃ m, m ≤ w ∧ (cs[w]'hw).2 < (aug m).2 := ⟨w, le_rfl, by rw [haug_w]; exact hcv_lt⟩
          let m := Nat.find hex_m
          have hm_spec : m ≤ w ∧ (cs[w]'hw).2 < (aug m).2 := Nat.find_spec hex_m
          have hm_pos : 0 < m := by
            by_contra hm0; have hm0' : m = 0 := by omega
            have := hm_spec.2; rw [hm0', haug_0] at this; dsimp only at this; omega
          have hm_prev_le : (aug (m - 1)).2 ≤ (cs[w]'hw).2 := by
            have hnot := Nat.find_min hex_m (show m - 1 < m by omega)
            by_contra hgt; exact hnot ⟨by omega, by omega⟩
          have haug_prev_eq : m ≠ 1 → aug (m - 1) = cs[m - 2]'(by omega) := fun hm1 => by
            conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
            exact haug_succ (m - 2) (by omega)
          have haug_m_eq : aug m = cs[m - 1]'(by omega) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            exact haug_succ (m - 1) (by omega)
          have hm_prev_lt : (aug (m - 1)).2 < (cs[w]'hw).2 := by
            by_cases hm1 : m = 1
            · have h0 : aug (m - 1) = (1, 1) := by rw [hm1]; rfl
              rw [h0]; omega
            · rw [haug_prev_eq hm1] at hm_prev_le ⊢
              have := hne_prev (m - 2) (by omega); omega
          set jt := (aug (m - 1)).1
          set it := (aug (m - 1)).2
          set jt1 := (aug m).1
          set it1 := (aug m).2
          obtain ⟨hjt1_lt, hit1_lt, hjt1_ge2, hit1_ge2, _, hqt1_blk⟩ :=
            hcs_match (cs[m - 1]'(by omega)) (List.getElem_mem _)
          have hjt_ge1 : 1 ≤ jt := by
            dsimp only [jt]
            by_cases hm1 : m = 1
            · have h0 : aug (m - 1) = (1, 1) := by rw [hm1]; rfl
              rw [h0]
            · rw [haug_prev_eq hm1]
              have := (hcs_match (cs[m - 2]'(by omega)) (List.getElem_mem _)).2.2.1; omega
          have hjt_lt_jt1 : jt < jt1 := by
            dsimp only [jt, jt1]; rw [haug_m_eq]
            by_cases hm1 : m = 1
            · have h0 : aug (m - 1) = (1, 1) := by rw [hm1]; rfl
              rw [h0]; omega
            · rw [haug_prev_eq hm1]
              have := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwJ).2) (m - 2) (m - 1)
                (by simp; omega) (by simp; omega) (by omega)
              simpa using this
          have hjt1_lt_jw : jt1 < (cs[w]'hw).1 := by
            dsimp only [jt1]; rw [haug_m_eq]
            have := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwJ).2) (m - 1) w
              (by simp; omega) (by simp; omega) (by omega)
            simpa using this
          have hit_Bs : it < Bs.length := by
            dsimp only [it]; by_cases hm1 : m = 1
            · have h0 : aug (m - 1) = (1, 1) := by rw [hm1]; rfl
              rw [h0]; omega
            · rw [haug_prev_eq hm1]; have := (hcs_match (cs[m - 2]'(by omega)) (List.getElem_mem _)).2.1; omega
          have hqt_blk : q jt ∈ Bs[it]'hit_Bs := by
            by_cases hm1 : m = 1
            · have hjt1_e : jt = 1 := by dsimp only [jt]; rw [hm1]; rfl
              have hit1_e : it = 1 := by dsimp only [it]; rw [hm1]; rfl
              rw [getElem_eq_of_eqP _ (by omega : 1 < Bs.length) hit1_e, hjt1_e]; exact hq1_in_B1
            · have hjt_e : jt = (cs[m - 2]'(by omega)).1 := congrArg Prod.fst (haug_prev_eq hm1)
              have hit_e : it = (cs[m - 2]'(by omega)).2 := congrArg Prod.snd (haug_prev_eq hm1)
              rw [getElem_eq_of_eqP _ (by have := (hcs_match (cs[m - 2]'(by omega)) (List.getElem_mem _)).2.1; omega) hit_e, hjt_e]
              exact (hcs_match (cs[m - 2]'(by omega)) (List.getElem_mem _)).2.2.2.2.2
          have hit1_Bs : it1 < Bs.length := by dsimp only [it1]; rw [haug_m_eq]; omega
          have hqt1_blk' : q jt1 ∈ Bs[it1]'hit1_Bs := by
            have hj_e : jt1 = (cs[m - 1]'(by omega)).1 := congrArg Prod.fst haug_m_eq
            have hi_e : it1 = (cs[m - 1]'(by omega)).2 := congrArg Prod.snd haug_m_eq
            rw [getElem_eq_of_eqP _ (by omega) hi_e, hj_e]; exact hqt1_blk
          have hfresh_gap : ∀ j, jt < j → j < jt1 → ∀ x ∈ placedDarts P φ, x.1 ≠ (q j).1 := by
            intro j hj1 hj2 x hx
            have hj_lt : j < F_rot.length := by omega
            rw [hq_fst j hj_lt]
            apply hcs_fresh j hj_lt (by omega) _ x hx
            intro hjin
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hjin
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
            have hj_pw := List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwJ).2
            have hidx_lt : idx < m - 1 := by
              by_contra hge_idx
              rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hge_idx) with rfl | hgt_idx
              · dsimp only [jt1] at hj2; rw [haug_m_eq] at hj2; omega
              · have := hj_pw (m - 1) idx (by simp; omega) (by simp; omega) hgt_idx
                simp only [List.getElem_map] at this
                dsimp only [jt1] at hj2; rw [haug_m_eq] at hj2; omega
            by_cases hm1 : m = 1
            · omega
            · by_cases hidx_eq : idx = m - 2
              · subst hidx_eq; dsimp only [jt] at hj1
                rw [show m - 1 = (m - 2) + 1 by omega, haug_succ (m - 2) (by omega)] at hj1; omega
              · have := hj_pw idx (m - 2) (by simp; omega) (by simp; omega) (by omega)
                simp only [List.getElem_map] at this
                dsimp only [jt] at hj1
                rw [show m - 1 = (m - 2) + 1 by omega, haug_succ (m - 2) (by omega)] at hj1; omega
          have hqend_fst : (q (cs[w]'hw).1).1 = hc[(cs[w]'hw).2]'(by omega) := by
            rw [hq_fst _ hjw1, ← hcw_f]; simp [hc]
          exact no_crossing_contacts hUniq hGN hRest hemb hm3 hhc_nd hhc_bdry hBs_len hBs_bv hBs_cyc
            hFL hF_rem hjt_lt_jt1 hjt1_lt_jw (hFrot_len ▸ hjw1)
            (fun i hi => hq_inF i (hFrot_len.symm ▸ hi))
            (fun i₁ h1 i₂ h2 => hq_inj i₁ (hFrot_len.symm ▸ h1) i₂ (hFrot_len.symm ▸ h2))
            (fun i hi => hq_step_lt i (by omega))
            hm_prev_lt hm_spec.2 (by dsimp only [it1]; rw [haug_m_eq]; omega)
            hqt_blk hqt1_blk'
            hfresh_gap hqend_fst
      exact hall_inc v hv u huv
  -- 5. Build `sp := buildPeelSpec F_rot.length cs` and prove `sp ∈ validPeelSpecs maxFace maxVerts P C`!
  set sp := buildPeelSpec F_rot.length cs
  -- Prove `P.nv + (freshIndices cs F_rot.length).length ≤ maxVerts` via `hmaxV`!
  set freshI := freshIndices cs F_rot.length
  set freshV := freshVertList F_rot cs
  set φ' : ℕ → ℕ := fun v => if v < P.nv then φ v else freshV.getD (v - P.nv) 0
  have hφ'_old : ∀ v < P.nv, φ' v = φ v := fun v hv => by simp [φ', hv]
  have hφ'_fresh : ∀ (j : ℕ) (_ : 2 ≤ j) (hj : j < F_rot.length), j ∉ cs.map Prod.fst →
      φ' (P.nv + (freshIndices cs j).length) = F_rot[j]'hj := by
    intro j hj2 hj hnot
    simp only [φ', show ¬(P.nv + (freshIndices cs j).length < P.nv) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    obtain ⟨hlt, hget⟩ := freshVertList_getElem_of_fresh (F_rot := F_rot) hj2 hj hnot
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hget
  have hφ'_fresh_at : ∀ (v : ℕ) (hv1 : ¬(v < P.nv)) (hsub : v - P.nv < freshI.length),
      φ' v = F_rot[freshI[v - P.nv]'hsub]'(mem_freshIndices.mp (List.getElem_mem hsub)).1 := by
    intro v hv1 hsub
    have h1 := mem_freshIndices.mp (List.getElem_mem hsub)
    simp only [φ', hv1, ↓reduceIte]
    have hlt_fv : v - P.nv < freshV.length := by simpa [freshV, freshVertList] using hsub
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_fv, Option.getD_some]
    simp only [freshV, freshVertList, List.getElem_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1.1]; rfl
  have hinj_fresh : Set.InjOn φ' {v | v < P.nv + freshI.length} := by
    intro a ha b hb hab
    simp only [Set.mem_setOf_eq] at ha hb
    by_cases ha_old : a < P.nv
    · by_cases hb_old : b < P.nv
      · rw [hφ'_old a ha_old, hφ'_old b hb_old] at hab; exact hemb.inj ha_old hb_old hab
      · exfalso
        have hsub : b - P.nv < freshI.length := by omega
        have h1 := mem_freshIndices.mp (List.getElem_mem hsub)
        obtain ⟨y, hyp, hyf⟩ := hemb.verts_covered a ha_old
        exact hcs_fresh _ h1.1 h1.2.1 h1.2.2 y hyp
          (hyf.trans ((hφ'_old a ha_old).symm.trans (hab.trans (hφ'_fresh_at b hb_old hsub))))
    · by_cases hb_old : b < P.nv
      · exfalso
        have hsub : a - P.nv < freshI.length := by omega
        have h1 := mem_freshIndices.mp (List.getElem_mem hsub)
        obtain ⟨y, hyp, hyf⟩ := hemb.verts_covered b hb_old
        exact hcs_fresh _ h1.1 h1.2.1 h1.2.2 y hyp
          (hyf.trans ((hφ'_old b hb_old).symm.trans (hab.symm.trans (hφ'_fresh_at a ha_old hsub))))
      · have hsa : a - P.nv < freshI.length := by omega
        have hsb : b - P.nv < freshI.length := by omega
        rw [hφ'_fresh_at a ha_old hsa, hφ'_fresh_at b hb_old hsb] at hab
        have hij := (List.Nodup.getElem_inj_iff hFrot_nd).mp hab
        have hsub_eq := (List.Nodup.getElem_inj_iff (freshIndices_nodup cs F_rot.length)).mp hij
        omega
  have hnv'_le : P.nv + freshI.length ≤ maxVerts := by
    let vs := (List.range (P.nv + freshI.length)).map φ'
    have hvs_len : vs.length = P.nv + freshI.length := by simp [vs]
    rw [← hvs_len]
    apply hmaxV vs
    · rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      exact hinj_fresh (List.mem_range.mp ha) (List.mem_range.mp hb) hab
    · intro v hv
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hv
      have hidx' := List.mem_range.mp hidx
      by_cases hold : idx < P.nv
      · rw [hφ'_old idx hold]
        obtain ⟨d, hd, hdf⟩ := hemb.verts_covered idx hold
        exact ⟨d, placedDarts_subset_listOfDarts hemb hd, hdf⟩
      · have hs : idx - P.nv < freshI.length := by omega
        have h1 := mem_freshIndices.mp (List.getElem_mem hs)
        rw [hφ'_fresh_at idx hold hs]
        exact ⟨q (freshI[idx - P.nv]'hs), rxMemListDarts.mpr ⟨F, hFL, hq_inF _ h1.1⟩, hq_fst _ h1.1⟩
  -- Apply `applyContacts_master` to connect `applyPeelSpec` with `F_rot` and `allIntervals`!
  have hface_init : ([C.getD 0 0, C.getD 1 0]).map φ' = F_rot.take 2 := by
    have h0 : C.getD 0 0 = C[0]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have h1 : C.getD 1 0 = C[1]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [List.map_cons, List.map_singleton, h0, h1, hφ'_old _ (hC_lt _ (List.getElem_mem _)),
      hφ'_old _ (hC_lt _ (List.getElem_mem _))]
    have hc0 : φ (C[0]'(by omega)) = F_rot[0]'(by omega) := by rw [hFrot_0]; simp [hc]
    have hc1 : φ (C[1]'(by omega)) = F_rot[1]'(by omega) := by rw [hFrot_1]; simp [hc]
    rw [hc0, hc1]
    apply List.ext_getElem (by simp; omega)
    intro i hi1 hi2; rcases i with _ | i
    · simp
    · rcases i with _ | i
      · simp
      · simp at hi1
  have hmaster := applyContacts_master C φ φ' F_rot P.nv cs hφ'_old hC_lt hφ'_fresh cs 1 1
    [C.getD 0 0, C.getD 1 0] [] le_rfl (by omega) le_rfl (by omega)
    (fun _ _ _ => Iff.rfl) hpwJ hpwCi
    (fun p hp => let ⟨h1, h2, _, _, h3, _⟩ := hcs_match p hp; ⟨h1, h2, h3⟩)
    hface_init
    (fun v hv => by
      simp only [freshIndices_le_two cs le_rfl, List.length_nil, Nat.add_zero]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < C.length)]
        exact hC_lt _ (List.getElem_mem _)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < C.length)]
        exact hC_lt _ (List.getElem_mem _))
  dsimp only at hmaster
  simp only [freshIndices_le_two cs le_rfl, List.length_nil, Nat.add_zero] at hmaster
  set endJ := if h : cs = [] then 1 else (cs.getLast h).1
  set endCi := if h : cs = [] then 1 else (cs.getLast h).2
  have hendJ_lt : endJ < F_rot.length := by
    dsimp only [endJ]; split
    · omega
    · next hne => exact (hcs_match _ (List.getLast_mem hne)).1
  have hendCi_lt : endCi < C.length := by
    dsimp only [endCi]; split
    · omega
    · next hne => exact (hcs_match _ (List.getLast_mem hne)).2.1
  have hendJ_ge1 : 1 ≤ endJ := by
    dsimp only [endJ]; split
    · omega
    · next hne => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (by omega) (hcs_match _ (List.getLast_mem hne)).2.2.1)
  have hendCi_ge1 : 1 ≤ endCi := by
    dsimp only [endCi]; split
    · omega
    · next hne => exact Nat.le_of_lt (Nat.lt_of_lt_of_le (by omega) (hcs_match _ (List.getLast_mem hne)).2.2.2.1)
  have hno_after : ∀ t, endJ < t → t < F_rot.length → t ∉ cs.map Prod.fst := by
    intro t ht1 ht2 htin
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp htin
    have hne : cs ≠ [] := List.ne_nil_of_mem hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    dsimp only [endJ] at ht1; rw [dif_neg hne] at ht1
    rw [List.getLast_eq_getElem] at ht1
    by_cases hlast : idx = cs.length - 1
    · subst hlast; omega
    · have := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwJ).2) idx (cs.length - 1)
        (by simp; omega) (by simp; omega) (by omega)
      simp only [List.getElem_map] at this; omega
  have hfresh_tot_len : freshI.length = (freshIndices cs (endJ + 1)).length + (F_rot.length - endJ - 1) := by
    have h1 := freshIndices_len_between hendJ_ge1 hendJ_lt hno_after (F_rot.length - endJ - 1) le_rfl
    rwa [show endJ + 1 + (F_rot.length - endJ - 1) = F_rot.length by omega] at h1
  have hsum_fresh : ((buildSpecContacts 1 cs).map Prod.snd).sum + (F_rot.length - endJ - 1) = freshI.length := by
    have h1 : (freshIndices cs (endJ + 1)).length = ((buildSpecContacts 1 cs).map Prod.snd).sum := by
      have hm_a := hmaster.2.1
      have hm_b := hmaster.2.2.1
      omega
    omega
  have htot_len : 2 + cs.length + freshI.length = F_rot.length := by
    -- Partition `[2, F_rot.length)` into `cs.map Prod.fst` (all in `[2, F_rot.length)`, `Nodup`) and `freshI`!
    have hcs_nodup : (cs.map Prod.fst).Nodup :=
      (List.pairwise_cons.mp hpwJ).2.imp (fun h => Nat.ne_of_lt h)
    have hcard_eq : (List.range F_rot.length).length =
        ((List.range F_rot.length).filter (fun t => decide (2 ≤ t) && !(cs.map Prod.fst).contains t)).length +
        ((List.range F_rot.length).filter (fun t => !(decide (2 ≤ t) && !(cs.map Prod.fst).contains t))).length := by
      exact (length_filter_add_not _ (List.range F_rot.length)).symm
    have hcomp_perm : ((List.range F_rot.length).filter (fun t => !(decide (2 ≤ t) && !(cs.map Prod.fst).contains t))).Perm
        (0 :: 1 :: cs.map Prod.fst) := by
      rw [List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)]
      · intro x
        simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq,
          List.mem_cons]
        constructor
        · rintro ⟨hxlt, h1 | h2⟩
          · omega
          · right; right; exact h2
        · rintro (rfl | rfl | hmem)
          · exact ⟨by omega, Or.inl (by omega)⟩
          · exact ⟨by omega, Or.inl (by omega)⟩
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
            exact ⟨(hcs_match p hp).1, Or.inr hmem⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hcs_nodup⟩⟩
        · intro h; simp only [List.mem_cons] at h
          rcases h with h | h
          · omega
          · obtain ⟨p, hp, hp0⟩ := List.mem_map.mp h; have := (hcs_match p hp).2.2.1; omega
        · intro h; obtain ⟨p, hp, hp1⟩ := List.mem_map.mp h; have := (hcs_match p hp).2.2.1; omega
    have hlen2 := hcomp_perm.length_eq
    simp only [List.length_cons, List.length_map] at hlen2
    rw [List.length_range] at hcard_eq
    change F_rot.length = freshI.length + _ at hcard_eq
    omega
  -- Prove `sp ∈ validPeelSpecs maxFace maxVerts P C` using `mem_validPeelSpecsAux` + **Goal 3 (`no_duplicate_chord`)**!
  have hsp_valid : sp ∈ validPeelSpecs maxFace maxVerts P C := by
    unfold validPeelSpecs
    refine mem_validPeelSpecsAux (m := C.length) maxFace 1 2 0 sp ?_ (by omega) (by omega) (by omega) ?_ ?_
    · simp only [sp, buildPeelSpec, buildSpecContacts_length]; omega
    · intro i hi
      simp only [sp, buildPeelSpec, buildSpecContacts_length] at hi
      simp only [sp, buildPeelSpec, buildSpecContacts_getElem 1 cs i hi]
      obtain ⟨hj_lt, hci_lt, hj2, hci2, hmatch_i, hq_blk_i⟩ := hcs_match (cs[i]'hi) (List.getElem_mem hi)
      -- Split on `i = 0` vs `i > 0` for `prevJ` and `prevCi`:
      have hprev_props :
          let prevCi := if h0 : i = 0 then 1 else ((buildSpecContacts 1 cs)[i - 1]'(by rw [buildSpecContacts_length]; omega)).1
          let prevJ := if h0 : i = 0 then 1 else (cs[i - 1]'(by omega)).1
          prevCi < (cs[i]'hi).2 ∧ prevJ < (cs[i]'hi).1 ∧
          (∃ (hprevCi : prevCi < C.length) (hprevJ : prevJ < F_rot.length),
            φ (C[prevCi]'hprevCi) = F_rot[prevJ]'hprevJ ∧
            q prevJ ∈ Bs[prevCi]'(by omega)) := by
        by_cases h0 : i = 0
        · subst h0; simp only [↓reduceDIte]
          refine ⟨by omega, by omega, by omega, by omega, ?_, hq1_in_B1⟩
          rw [hFrot_1]; simp [hc]
        · simp only [h0, ↓reduceDIte, buildSpecContacts_getElem 1 cs (i - 1) (by omega)]
          obtain ⟨hpj_lt, hpci_lt, _, _, hpmatch, hpblk⟩ := hcs_match (cs[i - 1]'(by omega)) (List.getElem_mem _)
          have h1 := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwCi).2) (i - 1) i
            (by simp; omega) (by simp; omega) (by omega)
          have h2 := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwJ).2) (i - 1) i
            (by simp; omega) (by simp; omega) (by omega)
          simp only [List.getElem_map] at h1 h2
          exact ⟨h1, h2, hpci_lt, hpj_lt, hpmatch, hpblk⟩
      obtain ⟨hprevCi_lt, hprevJ_lt, hprevCi_bd, hprevJ_bd, hprev_m, hprev_blk⟩ := hprev_props
      refine ⟨hprevCi_lt, hci_lt, fun hp0 hgap => ?_⟩
      -- `hp0`: `(cs[i]).1 - prevJ - 1 = 0`, so `(cs[i]).1 = prevJ + 1`!
      -- Thus `q prevJ = (F_rot[prevJ], F_rot[prevJ + 1]) = (φ C[prevCi], φ C[(cs[i]).2]) ∈ Bs[prevCi]`!
      -- Apply `no_duplicate_chord`!
      set prevCi := if h0 : i = 0 then 1 else ((buildSpecContacts 1 cs)[i - 1]'(by rw [buildSpecContacts_length]; omega)).1
      set prevJ := if h0 : i = 0 then 1 else (cs[i - 1]'(by omega)).1
      have hjeq : (cs[i]'hi).1 = prevJ + 1 := by omega
      have hget_prev : C.getD prevCi 0 = C[prevCi]'hprevCi_bd := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hprevCi_bd]; rfl
      have hget_cur : C.getD (cs[i]'hi).2 0 = C[(cs[i]'hi).2]'hci_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci_lt]; rfl
      rw [hget_prev, hget_cur]
      have hq_eq : q prevJ = (φ (C[prevCi]'hprevCi_bd), φ (C[(cs[i]'hi).2]'hci_lt)) := by
        simp only [q, dif_pos hprevJ_bd]
        refine Prod.ext hprev_m.symm ?_
        rw [hmatch_i]
        exact getElem_eq_of_eqP _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; exact hjeq.symm)
      have hne_next : φ (C[(cs[i]'hi).2]'hci_lt) ≠ hc[(prevCi + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
        intro h
        have h1 : hc[(cs[i]'hi).2]'(by omega) = hc[(prevCi + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
          simpa [hc] using h
        have := (List.Nodup.getElem_inj_iff hhc_nd).mp h1
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      exact no_duplicate_chord hUniq hemb hm3 (by omega : prevCi < hc.length)
        (hBs_bv prevCi (by omega)) (hC_lt _ (List.getElem_mem hprevCi_bd))
        (hC_lt _ (List.getElem_mem hci_lt)) (hq_eq ▸ hprev_blk) hne_next
    · dsimp only [sp, buildPeelSpec]
      have hlastC_eq : (if hne : buildSpecContacts 1 cs = [] then 1 else ((buildSpecContacts 1 cs).getLast hne).1) = endCi := by
        dsimp only [endCi]
        by_cases hcs_nil : cs = []
        · have hb_nil : buildSpecContacts 1 cs = [] := by rw [hcs_nil]; rfl
          rw [dif_pos hb_nil, dif_pos hcs_nil]
        · have hne' : buildSpecContacts 1 cs ≠ [] :=
            List.length_pos_iff_ne_nil.mp (by rw [buildSpecContacts_length]; exact List.length_pos_iff_ne_nil.mpr hcs_nil)
          rw [dif_neg hne', dif_neg hcs_nil, List.getLast_eq_getElem, List.getLast_eq_getElem]
          have hlen_eq : (buildSpecContacts 1 cs).length - 1 = cs.length - 1 := by rw [buildSpecContacts_length]
          rw [getElem_eq_of_eqP _ (by rw [buildSpecContacts_length]; exact Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hcs_nil) Nat.one_pos) hlen_eq,
            buildSpecContacts_getElem 1 cs (cs.length - 1) (Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hcs_nil) Nat.one_pos)]
      have hendJ_def : (if h : cs = [] then 1 else (cs.getLast h).1) = endJ := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [buildSpecContacts_length, hendJ_def, hsum_fresh]; omega
      · rw [buildSpecContacts_length, hendJ_def, hsum_fresh]; omega
      · rw [hendJ_def, hsum_fresh]; omega
      · rw [hendJ_def]; intro hp0 hgap
        have hgap' : endCi + 1 < C.length := by
          have : (if hne : buildSpecContacts 1 cs = [] then 1 else ((buildSpecContacts 1 cs).getLast hne).1) = endCi := hlastC_eq
          convert hgap using 2; exact this.symm
        suffices hgoal : hasEdge P (C.getD endCi 0) (C.getD 0 0) = false by
          convert hgoal using 3; exact hlastC_eq
        clear hgap; rename' hgap' => hgap
        -- Closing chord check: `F_rot.length - endJ - 1 = 0`, so `endJ + 1 = F_rot.length`!
        -- Thus `q endJ = (F_rot[endJ], F_rot[0]) = (φ C[endCi], φ C[0]) ∈ Bs[endCi]`!
        have hget_end : C.getD endCi 0 = C[endCi]'hendCi_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hendCi_lt]; rfl
        have hget_0 : C.getD 0 0 = C[0]'(by omega) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        rw [hget_end, hget_0]
        have hend_m : φ (C[endCi]'hendCi_lt) = F_rot[endJ]'hendJ_lt ∧ q endJ ∈ Bs[endCi]'(by omega) := by
          dsimp only [endJ, endCi]
          by_cases hcs_nil : cs = []
          · simp only [hcs_nil, ↓reduceDIte]
            exact ⟨by rw [hFrot_1]; simp [hc], hq1_in_B1⟩
          · simp only [hcs_nil, ↓reduceDIte]
            have hm := hcs_match (cs.getLast hcs_nil) (List.getLast_mem hcs_nil)
            exact ⟨hm.2.2.2.2.1, hm.2.2.2.2.2⟩
        have hq_eq : q endJ = (φ (C[endCi]'hendCi_lt), φ (C[0]'(by omega))) := by
          simp only [q, dif_pos hendJ_lt]
          refine Prod.ext hend_m.1.symm ?_
          have hm0 : (endJ + 1) % F_rot.length = 0 := by rw [show endJ + 1 = F_rot.length by omega, Nat.mod_self]
          rw [getElem_eq_of_eqP _ (by omega : 0 < F_rot.length) hm0, hFrot_0]; simp [hc]
        have hne_next : φ (C[0]'(by omega)) ≠ hc[(endCi + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
          intro h
          have h1 : hc[0]'(by omega) = hc[(endCi + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by simpa [hc] using h
          have := (List.Nodup.getElem_inj_iff hhc_nd).mp h1
          rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        exact no_duplicate_chord hUniq hemb hm3 (by omega : endCi < hc.length)
          (hBs_bv endCi (by omega)) (hC_lt _ (List.getElem_mem hendCi_lt))
          (hC_lt _ (List.getElem_mem _)) (hq_eq ▸ hend_m.2) hne_next
  -- 6. Set `P' := applyPeelSpec P holeIdx rot sp` and prove `P' ∈ staticPeelSuccs ...` and `Embeds P' L hL φ'`!
  have hgetD_hole : P.holes.getD holeIdx [] = C0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hholeIdx]; rfl
  set P' := applyPeelSpec P holeIdx rot sp
  have hP'_mem : P' ∈ staticPeelSuccs maxFace maxVerts P holeIdx rot := by
    unfold staticPeelSuccs
    rw [hgetD_hole]
    exact List.mem_map.mpr ⟨sp, hsp_valid, rfl⟩
  -- Unpack `P'` using `hmaster`!
  set res := applyContacts C (buildSpecContacts 1 cs) 1 P.nv [C.getD 0 0, C.getD 1 0] []
  set pClose := F_rot.length - endJ - 1
  set newFace := res.2.2.1 ++ freshRange res.2.1 pClose
  set subHoles := if pClose == 0 && C.length == res.1 + 1 then res.2.2.2
    else res.2.2.2 ++ [arcSlice C res.1 C.length ++ (freshRange res.2.1 pClose).reverse]
  set recs := allIntervals C F_rot.length P.nv cs
  have hsp_pClose : sp.pClose = pClose := rfl
  have hsp_contacts : sp.contacts = buildSpecContacts 1 cs := rfl
  have hP'_nv : P'.nv = P.nv + freshI.length := by
    have h1 : P'.nv = res.2.1 + pClose := by
      simp only [P', applyPeelSpec, hgetD_hole, hsp_pClose]; rfl
    have := hmaster.2.1; omega
  have hP'_finals : P'.finals = newFace :: P.finals := by
    simp only [P', applyPeelSpec, hgetD_hole, hsp_pClose]; rfl
  have hP'_holes : P'.holes = P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1) ++ subHoles := by
    have h1 : P'.holes = P.holes.eraseIdx holeIdx ++ subHoles := by
      simp only [P', applyPeelSpec, hgetD_hole, hsp_pClose]; rfl
    rw [h1, List.eraseIdx_eq_take_drop_succ]
  have hsubHoles_eq : subHoles = recs.map SubHoleRec.hole := by
    dsimp only [subHoles, recs, allIntervals]
    have hm1 : res.1 = endCi := hmaster.1
    have hm2 : res.2.1 = P.nv + ((buildSpecContacts 1 cs).map Prod.snd).sum := hmaster.2.2.1
    have hm3' : res.2.2.2 = (buildIntervalsAux C cs 1 1 P.nv).map SubHoleRec.hole := by
      simpa using hmaster.2.2.2.2.2
    rw [hm1, hm2, hm3', List.map_append]
    by_cases hs : (pClose == 0 && C.length == endCi + 1) = true
    · rw [if_pos hs, if_pos hs]; simp
    · rw [if_neg hs, if_neg hs]; simp only [List.map_cons, List.map_nil, pClose]; rfl
  -- Prove `newFace.map φ' = F_rot`!
  have hfreshClose_map : (freshRange res.2.1 pClose).map φ' = (F_rot.drop (endJ + 1)).take pClose := by
    apply List.ext_getElem (by simp [freshRange]; omega)
    intro r hr1 hr2
    have hrp : r < pClose := by simpa [freshRange] using hr1
    simp only [freshRange, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
      List.getElem_take, List.getElem_drop]
    have hlen_r := freshIndices_len_between hendJ_ge1 hendJ_lt hno_after r (by omega)
    have hidx_eq : r + res.2.1 = P.nv + (freshIndices cs (endJ + 1 + r)).length := by
      have := hmaster.2.1; omega
    rw [hidx_eq]
    exact hφ'_fresh (endJ + 1 + r) (by omega) (by omega) (hno_after (endJ + 1 + r) (by omega) (by omega))
  have hnewFace_map : newFace.map φ' = F_rot := by
    have hm4 : res.2.2.1.map φ' = F_rot.take (endJ + 1) := hmaster.2.2.2.1
    rw [List.map_append, hm4, hfreshClose_map]
    have htake : (F_rot.drop (endJ + 1)).take pClose = F_rot.drop (endJ + 1) :=
      List.take_of_length_le (by simp; omega)
    rw [htake, List.take_append_drop]
  have hnewFace_lt : ∀ v ∈ newFace, v < P'.nv := by
    intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    · have := hmaster.2.2.2.2.1 v h1; omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
      have := List.mem_range.mp hr; have := hmaster.2.1; omega
  -- `placedDarts P' φ' = listPairs F_rot ++ placedDarts P φ`!
  have hplaced_eq : placedDarts P' φ' = listPairs F_rot ++ placedDarts P φ := by
    simp only [placedDarts, hP'_finals, List.map_cons, List.flatten_cons, hnewFace_map]
    congr 1; congr 1
    apply List.map_congr_left
    intro f hf
    have hfeq : f.map φ' = f.map φ :=
      List.map_congr_left fun v hv => hφ'_old v (hemb.finals_verts f hf v hv)
    rw [hfeq]
  have hplaced_comm : ∀ x, x ∈ placedDarts P φ ++ listPairs F_rot ↔ x ∈ listPairs F_rot ++ placedDarts P φ :=
    fun x => by simp [List.mem_append, or_comm]
  -- Properties of every `r ∈ recs`:
  have hrecs_spec : ∀ r ∈ recs,
      1 ≤ r.iStart ∧ r.iStart < r.iEnd ∧ r.iEnd ≤ C.length ∧
      1 ≤ r.jStart ∧ r.jStart < r.jEnd ∧ r.jEnd ≤ F_rot.length ∧
      ¬(r.jEnd = r.jStart + 1 ∧ r.iEnd = r.iStart + 1) ∧
      ((r.jStart = 1 ∧ r.iStart = 1) ∨ (r.jStart, r.iStart) ∈ cs) ∧
      ((r.jEnd = F_rot.length ∧ r.iEnd = C.length) ∨ (r.jEnd, r.iEnd) ∈ cs) ∧
      (∀ t, r.jStart < t → t < r.jEnd → t ∉ cs.map Prod.fst) ∧
      (∀ i, r.iStart < i → i < r.iEnd → i ∉ cs.map Prod.snd) ∧
      r.vStart = P.nv + (freshIndices cs (r.jStart + 1)).length ∧
      r.hole = arcSlice C r.iStart r.iEnd ++ (freshRange r.vStart (r.jEnd - r.jStart - 1)).reverse := by
    intro r hr
    simp only [recs, allIntervals, List.mem_append] at hr
    rcases hr with hinit | hcl
    · have h1 := buildIntervalsAux_mem_spec (k := F_rot.length) (nv := P.nv) (cs_all := cs)
        cs 1 1 le_rfl (by omega) le_rfl (by omega) (fun _ _ _ => Iff.rfl) hpwJ hpwCi
        (fun p hp => ⟨(hcs_match p hp).1, (hcs_match p hp).2.1⟩) (fun _ h => h) (Or.inl ⟨rfl, rfl⟩)
      simp only [freshIndices_le_two cs le_rfl, List.length_nil, Nat.add_zero] at h1
      have h2 := h1 r hinit
      exact ⟨h2.1, h2.2.1, Nat.le_of_lt h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, Nat.le_of_lt h2.2.2.2.2.2.1,
        h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, Or.inr h2.2.2.2.2.2.2.2.2.1,
        h2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.1,
        h2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · by_cases hseal : (pClose == 0 && C.length == endCi + 1) = true
      · rw [if_pos hseal] at hcl; simp at hcl
      · rw [if_neg hseal] at hcl; simp only [List.mem_singleton] at hcl; subst hcl; dsimp only
        have hstart : (endJ = 1 ∧ endCi = 1) ∨ (endJ, endCi) ∈ cs := by
          dsimp only [endJ, endCi]
          by_cases hnil : cs = []
          · simp [hnil]
          · simp only [hnil, ↓reduceDIte]; right; exact List.getLast_mem hnil
        have hno_ci : ∀ i, endCi < i → i < C.length → i ∉ cs.map Prod.snd := by
          intro i hi1 _ hiin
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hiin
          have hne : cs ≠ [] := List.ne_nil_of_mem hp
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
          dsimp only [endCi] at hi1; rw [dif_neg hne, List.getLast_eq_getElem] at hi1
          by_cases hlast : idx = cs.length - 1
          · subst hlast; omega
          · have := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwCi).2) idx (cs.length - 1)
              (by simp; omega) (by simp; omega) (by omega)
            simp only [List.getElem_map] at this; omega
        refine ⟨hendCi_ge1, hendCi_lt, le_rfl, hendJ_ge1, hendJ_lt, le_rfl, ?_, hstart, Or.inl ⟨rfl, rfl⟩,
          hno_after, hno_ci, ?_, rfl⟩
        · intro ⟨h1, h2⟩; apply hseal; simp only [Bool.and_eq_true, beq_iff_eq]; omega
        · have hm_a : res.2.1 = P.nv + (freshIndices cs (endJ + 1)).length := hmaster.2.1
          have hm_b : res.2.1 = P.nv + ((buildSpecContacts 1 cs).map Prod.snd).sum := hmaster.2.2.1
          exact hm_b.symm.trans hm_a
  -- Helper: mapped hole `r.hole.map φ'` equals `arcSlice hc r.iStart r.iEnd ++ ((F_rot.drop (r.jStart + 1)).take p_r).reverse`!
  have hrec_map : ∀ (r : SubHoleRec) (hr : r ∈ recs),
      r.hole.map φ' = arcSlice hc r.iStart r.iEnd ++
        ((F_rot.drop (r.jStart + 1)).take (r.jEnd - r.jStart - 1)).reverse ∧
      (∀ v ∈ r.hole, v < P'.nv) ∧
      F_rot[r.jStart]'(by have := hrecs_spec r hr; omega) = hc[r.iStart]'(by have := hrecs_spec r hr; omega) ∧
      F_rot[r.jEnd % F_rot.length]'(Nat.mod_lt _ (by omega)) = hc[r.iEnd % hc.length]'(Nat.mod_lt _ (by omega)) := by
    intro r hr
    obtain ⟨hi1, hi2, hi3, hj1, hj2, hj3, hunseal, hst, hen, hnoJ, hnoI, hvst, hhole⟩ := hrecs_spec r hr
    set pr := r.jEnd - r.jStart - 1
    have hfr_map : (freshRange r.vStart pr).map φ' = (F_rot.drop (r.jStart + 1)).take pr := by
      apply List.ext_getElem (by simp [freshRange]; omega)
      intro a ha1 ha2
      have hap : a < pr := by simpa [freshRange] using ha1
      simp only [freshRange, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
        List.getElem_take, List.getElem_drop]
      have hlen_a := freshIndices_len_between hj1 hj2 hnoJ a (by omega)
      rw [show a + r.vStart = P.nv + (freshIndices cs (r.jStart + 1 + a)).length by omega]
      exact hφ'_fresh (r.jStart + 1 + a) (by omega) (by omega) (hnoJ (r.jStart + 1 + a) (by omega) (by omega))
    have harc_lt : ∀ v ∈ arcSlice C r.iStart r.iEnd, v < P.nv := by
      intro v hv
      have : v ∈ C := by
        unfold arcSlice at hv
        have := List.mem_of_mem_take hv
        have := List.mem_of_mem_drop this
        rcases List.mem_append.mp this with h1 | h2
        · exact h1
        · exact List.mem_of_mem_take h2
      exact hC_lt v this
    have harc_map : (arcSlice C r.iStart r.iEnd).map φ' = arcSlice hc r.iStart r.iEnd := by
      rw [List.map_congr_left (fun v hv => hφ'_old v (harc_lt v hv)), arcSlice_map]
    have hmatch1 : F_rot[r.jStart]'(by omega) = hc[r.iStart]'(by omega) := by
      rcases hst with ⟨h1, h2⟩ | hmem
      · rw [getElem_eq_of_eqP _ (by omega : 1 < F_rot.length) h1,
          getElem_eq_of_eqP _ (by omega : 1 < hc.length) h2]; exact hFrot_1
      · have hm := (hcs_match _ hmem).2.2.2.2.1; rw [← hm]; simp [hc]
    have hmatch2 : F_rot[r.jEnd % F_rot.length]'(Nat.mod_lt _ (by omega)) =
        hc[r.iEnd % hc.length]'(Nat.mod_lt _ (by omega)) := by
      rcases hen with ⟨h1, h2⟩ | hmem
      · rw [getElem_eq_of_eqP _ (by omega : 0 < F_rot.length) (by rw [h1, Nat.mod_self]),
          getElem_eq_of_eqP _ (by omega : 0 < hc.length) (by rw [h2, ← hC_len, Nat.mod_self])]
        exact hFrot_0
      · have hm := (hcs_match _ hmem).2.2.2.2.1
        have hlt1 := (hcs_match _ hmem).1
        have hlt2 := (hcs_match _ hmem).2.1
        rw [getElem_eq_of_eqP _ hlt1 (Nat.mod_eq_of_lt hlt1),
          getElem_eq_of_eqP _ (by omega) (Nat.mod_eq_of_lt (by omega)), ← hm]; simp [hc]
    refine ⟨?_, ?_, hmatch1, hmatch2⟩
    · rw [hhole, List.map_append, harc_map, List.map_reverse, hfr_map]
    · intro v hv
      rw [hhole] at hv
      rcases List.mem_append.mp hv with h1 | h2
      · have := harc_lt v h1; omega
      · rw [List.mem_reverse] at h2
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
        have ha' := List.mem_range.mp ha
        have hlen_end := freshIndices_len_between hj1 hj2 hnoJ pr le_rfl
        have hle_tot : (freshIndices cs r.jEnd).length ≤ freshI.length := by
          dsimp only [freshI]; rw [freshIndices_split (a := r.jEnd) (b := F_rot.length) hj3]; simp
        rw [show r.jStart + 1 + pr = r.jEnd by omega] at hlen_end; omega
  -- Helper: `listPairs F_rot` is completely disjoint from EVERY block of EVERY other hole `h' ≠ C0`!
  have hother_holes_split : P.holes.Perm (C0 :: (P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1))) := by
    have h1 : P.holes = P.holes.take holeIdx ++ C0 :: P.holes.drop (holeIdx + 1) := by
      have := List.take_append_drop holeIdx P.holes
      rw [List.drop_eq_getElem_cons hholeIdx] at this; exact this.symm
    conv_lhs => rw [h1]
    exact List.perm_middle
  have hother_disj_F : ∀ h' ∈ P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1),
      ∀ (i : ℕ) (hi : i < (h'.map φ).length) (B : List (ℕ × ℕ)),
      BlockValid L hL (placedDarts P φ) ((h'.map φ)[i]'hi)
        ((h'.map φ)[(i + (h'.map φ).length - 1) % (h'.map φ).length]'(Nat.mod_lt _ (by omega)), (h'.map φ)[i]'hi)
        ((h'.map φ)[i]'hi, (h'.map φ)[(i + 1) % (h'.map φ).length]'(Nat.mod_lt _ (by omega))) B →
      ∀ x ∈ B, x ∉ listPairs F_rot := by
    intro h' hh' i hi B hbv x hxB hxF
    have hh'_P : h' ∈ P.holes := hother_holes_split.symm.subset (List.mem_cons_of_mem _ hh')
    -- `x ∈ listPairs F_rot`, so `x = q j` for some `j < F_rot.length`.
    obtain ⟨j, hj, hxj⟩ := List.mem_iff_getElem.mp hxF
    have hjF : j < F_rot.length := by rw [← listPairs_length]; exact hj
    have hx_eq : x = q j := by
      rw [← hxj, listPairs_getElem hjF]; simp [q, dif_pos hjF]
    -- `x.1 = (h'.map φ)[i]` has a dart in `placedDarts P φ`!
    have hdout_h' : ((h'.map φ)[i]'hi, (h'.map φ)[(i + 1) % (h'.map φ).length]'(Nat.mod_lt _ (by omega))) ∈
        listPairs (h'.map φ) := by
      have hlp := listPairs_getElem hi
      rw [show ((h'.map φ)[i]'hi, (h'.map φ)[(i + 1) % (h'.map φ).length]'(Nat.mod_lt _ (by omega))) =
          (listPairs (h'.map φ))[i]'(by rw [listPairs_length]; exact hi) from hlp.symm]
      exact List.getElem_mem _
    have hdin_h' : ((h'.map φ)[(i + (h'.map φ).length - 1) % (h'.map φ).length]'(Nat.mod_lt _ (by omega)),
        (h'.map φ)[i]'hi) ∈ listPairs (h'.map φ) := by
      have hlp := listPairs_getElem (Nat.mod_lt (i + (h'.map φ).length - 1) (by omega : 0 < (h'.map φ).length))
      have hm : ((i + (h'.map φ).length - 1) % (h'.map φ).length + 1) % (h'.map φ).length = i := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show i + (h'.map φ).length - 1 + 1 = i + (h'.map φ).length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [show ((h'.map φ)[(i + (h'.map φ).length - 1) % (h'.map φ).length]'(Nat.mod_lt _ (by omega)),
          (h'.map φ)[i]'hi) = (listPairs (h'.map φ))[(i + (h'.map φ).length - 1) % (h'.map φ).length]'(by
          rw [listPairs_length]; exact Nat.mod_lt _ (by omega)) by
        rw [hlp]; exact Prod.ext rfl (getElem_eq_of_eqP hi _ hm.symm)]
      exact List.getElem_mem _
    have hy_placed : ∃ y ∈ placedDarts P φ, y.1 = F_rot[j]'hjF := by
      have hbd := (hemb.holes_eq_bdry _).mp (List.mem_flatten.mpr ⟨listPairs (h'.map φ), List.mem_map.mpr ⟨h', hh'_P, rfl⟩, hdin_h'⟩)
      refine ⟨_, hbd.2.2, ?_⟩
      have hxf := (hbv.in_rem x hxB).2.2
      rw [hx_eq, hq_fst j hjF] at hxf; exact hxf.symm
    obtain ⟨ci, hci, _, hq_Bci⟩ := hq_contact_blk j hjF hy_placed
    have hdout_C : (hc[ci]'hci, hc[(ci + 1) % hc.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs hc := by
      have hlp := listPairs_getElem hci
      rw [show (hc[ci]'hci, hc[(ci + 1) % hc.length]'(Nat.mod_lt _ (by omega))) =
          (listPairs hc)[ci]'(by rw [listPairs_length]; exact hci) from hlp.symm]
      exact List.getElem_mem _
    -- The two `d_out` darts are DIFFERENT (by `hemb.holes_darts_nodup`, since `h'` is in the remaining holes, distinct from `C0`)!
    have hne_dout : (hc[ci]'hci, hc[(ci + 1) % hc.length]'(Nat.mod_lt _ (by omega))) ≠
        ((h'.map φ)[i]'hi, (h'.map φ)[(i + 1) % (h'.map φ).length]'(Nat.mod_lt _ (by omega))) := by
      intro heq
      have hnd_perm : (listPairs (C0.map φ) ++ ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map
          fun h => listPairs (h.map φ)).flatten).Nodup := by
        have hperm : (P.holes.map fun h => listPairs (h.map φ)).flatten.Perm
            (listPairs (C0.map φ) ++ ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map
              fun h => listPairs (h.map φ)).flatten) := by
          have := (hother_holes_split.map fun h => listPairs (h.map φ)).flatten
          simpa using this
        exact hperm.nodup_iff.mp hemb.holes_darts_nodup
      have h1 : (hc[ci]'hci, hc[(ci + 1) % hc.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs (C0.map φ) :=
        ((listPairs_cong_iff hcong_hc).1 _).mpr hdout_C
      have h2 : (hc[ci]'hci, hc[(ci + 1) % hc.length]'(Nat.mod_lt _ (by omega))) ∈
          ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten :=
        List.mem_flatten.mpr ⟨listPairs (h'.map φ), List.mem_map.mpr ⟨h', hh', rfl⟩, heq ▸ hdout_h'⟩
      exact (List.nodup_append.mp hnd_perm).2.2 _ h1 _ h2 rfl
    exact blocks_disjoint_of_ne_last hUniq hemb (hBs_bv ci hci) hbv
      ((hemb.holes_eq_bdry _).mp (hhc_bdry _ hdout_C)).2.2
      ((hemb.holes_eq_bdry _).mp (List.mem_flatten.mpr ⟨listPairs (h'.map φ), List.mem_map.mpr ⟨h', hh'_P, rfl⟩, hdout_h'⟩)).2.2
      hne_dout (q j) hq_Bci (hx_eq ▸ hxB)
  -- Helper: `d ∈ (subHoles.map (fun h => listPairs (h.map φ'))).flatten` exact characterization!
  have hsub_darts_iff : ∀ d : ℕ × ℕ,
      d ∈ (subHoles.map fun h => listPairs (h.map φ')).flatten ↔
        (d ∈ listPairs hc ∧ d ∉ listPairs F_rot) ∨
        ((d.2, d.1) ∈ listPairs F_rot ∧ d ∉ placedDarts P φ) := by
    intro d
    rw [hsubHoles_eq, List.map_map, List.mem_flatten]
    constructor
    · rintro ⟨lp, hlp, hdlp⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hlp
      dsimp only [Function.comp_apply] at hdlp
      obtain ⟨hi1, hi2, hi3, hj1, hj2, hj3, hunseal, hst, hen, hnoJ, hnoI, hvst, hhole⟩ := hrecs_spec r hr
      obtain ⟨hrmap, _, hmatch1, hmatch2⟩ := hrec_map r hr
      rw [hrmap] at hdlp
      have hiff := (subHole_listPairs_iff hm3 hk3 hi1 hi2 (by omega) hj1 hj2 hj3 hmatch1 hmatch2 hunseal).2 d |>.mp hdlp
      rcases hiff with ⟨i, hi_lo, hi_hi, rfl⟩ | ⟨j, hj_lo, hj_hi, rfl⟩
      · left
        have hlp_hc : (hc[i]'(by omega), hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs hc := by
          have := listPairs_getElem (show i < hc.length by omega)
          rw [← this]; exact List.getElem_mem _
        refine ⟨hlp_hc, fun hF => ?_⟩
        -- If `(hc[i], hc[(i+1)%m]) ∈ listPairs F_rot`, find `j` with `q j = (hc[i], hc[(i+1)%m])`.
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hF
        have hidxF : idx < F_rot.length := by rw [← listPairs_length]; exact hidx
        have heq := hidx_eq.symm.trans (listPairs_getElem hidxF)
        have hf1 : F_rot[idx]'hidxF = hc[i]'(by omega) := (congrArg Prod.fst heq).symm
        have hf2 : F_rot[(idx + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) =
            hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := (congrArg Prod.snd heq).symm
        -- `idx ≠ 0` since `i ≥ 1` and `hc.Nodup`.
        have hidx_ne0 : idx ≠ 0 := by
          intro h0; subst h0; rw [hFrot_0] at hf1
          have := (List.Nodup.getElem_inj_iff hhc_nd).mp hf1; omega
        -- Check `i = r.iStart` vs `r.iStart < i`:
        have hi_eq_st : i = r.iStart := by
          by_contra hne_st
          have hidx_ne1 : idx ≠ 1 := by
            intro h1; subst h1; rw [hFrot_1] at hf1
            have := (List.Nodup.getElem_inj_iff hhc_nd).mp hf1; omega
          have hmem_cs : (idx, i) ∈ cs := by
            have := (hcs_mem (idx, i)).mpr ⟨by omega, hidxF, hf1 ▸ List.getElem_mem _, by
              rw [hf1, List.Nodup.idxOf_getElem hhc_nd]⟩
            exact this
          exact hnoI i (by omega) hi_hi (List.mem_map.mpr ⟨(idx, i), hmem_cs, rfl⟩)
        subst hi_eq_st
        -- Now `F_rot[idx] = hc[r.iStart] = F_rot[r.jStart]`, so `idx = r.jStart`!
        have hidx_eq_jst : idx = r.jStart := (List.Nodup.getElem_inj_iff hFrot_nd).mp (hf1.trans hmatch1.symm)
        subst hidx_eq_jst
        -- And `F_rot[(r.jStart + 1) % k] = hc[(r.iStart + 1) % m] ∈ hc`!
        by_cases hwrap : r.jStart + 1 = F_rot.length
        · have hjend_eq : r.jEnd = r.jStart + 1 := by omega
          rw [getElem_eq_of_eqP _ (by omega : 0 < F_rot.length) (by rw [hwrap, Nat.mod_self]), hFrot_0] at hf2
          have hmod0 : (r.iStart + 1) % hc.length = 0 := (List.Nodup.getElem_inj_iff hhc_nd).mp hf2.symm
          have hiend_eq : r.iEnd = r.iStart + 1 := by
            have : r.iStart + 1 = hc.length := by
              by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega
            omega
          exact hunseal ⟨hjend_eq, hiend_eq⟩
        · have hlt_k : r.jStart + 1 < F_rot.length := by omega
          rw [getElem_eq_of_eqP _ hlt_k (Nat.mod_eq_of_lt hlt_k)] at hf2
          have hj1_in : r.jStart + 1 ∈ cs.map Prod.fst :=
            (hcs_fst_iff (r.jStart + 1) hlt_k (by omega)).mpr (hf2 ▸ List.getElem_mem _)
          have hjend_eq : r.jEnd = r.jStart + 1 := by
            by_contra hne; exact hnoJ (r.jStart + 1) (by omega) (by omega) hj1_in
          have hci_next : r.iEnd = r.iStart + 1 := by
            have hm2' : F_rot[r.jEnd]'(by omega) = hc[r.iEnd % hc.length]'(Nat.mod_lt _ (by omega)) := by
              rw [← getElem_eq_of_eqP (Nat.mod_lt r.jEnd (by omega)) (by omega : r.jEnd < F_rot.length) (Nat.mod_eq_of_lt (by omega))]; exact hmatch2
            have h1 : hc[r.iEnd % hc.length]'(Nat.mod_lt _ (by omega)) =
                hc[(r.iStart + 1) % hc.length]'(Nat.mod_lt _ (by omega)) :=
              hm2'.symm.trans (by rw [getElem_eq_of_eqP (by omega) hlt_k hjend_eq]; exact hf2)
            have h2 := (List.Nodup.getElem_inj_iff hhc_nd).mp h1
            by_cases hfull : r.iEnd = hc.length
            · rw [hfull, Nat.mod_self] at h2
              by_cases hfull2 : r.iStart + 1 = hc.length
              · omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          exact hunseal ⟨hjend_eq, hci_next⟩
      · right
        have hq_in : (F_rot[j]'(by omega), F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs F_rot := by
          have := listPairs_getElem (show j < F_rot.length by omega)
          rw [← this]; exact List.getElem_mem _
        refine ⟨hq_in, fun hp => ?_⟩
        -- If `e(q j) ∈ placedDarts P φ`, then `q j ∈ holeDarts P φ`!
        have hqj_L : (F_rot[j]'(by omega), F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) ∈ listOfDarts L :=
          rxMemListDarts.mpr ⟨F, hFL, (hFrot_lp _).mp hq_in⟩
        have hqj_hole : (F_rot[j]'(by omega), F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) ∈ holeDarts P φ :=
          (hemb.holes_eq_bdry _).mpr ⟨hqj_L, hF_rem _ ((hFrot_lp _).mp hq_in), hp⟩
        -- `q j` CANNOT lie in any other hole `h' ≠ C0` (by `hother_disj_F`), so `q j ∈ listPairs hc`!
        have hqj_hc : (F_rot[j]'(by omega), F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs hc := by
          obtain ⟨lp', hlp', hdlp'⟩ := List.mem_flatten.mp hqj_hole
          obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hlp'
          have hh'_split := hother_holes_split.subset hh'
          rcases List.mem_cons.mp hh'_split with rfl | hother
          · exact ((listPairs_cong_iff hcong_hc).1 _).mp hdlp'
          · exfalso
            obtain ⟨idx', hidx', hidx'_eq⟩ := List.mem_iff_getElem.mp hdlp'
            have hidx'_lt : idx' < (h'.map φ).length := by rw [← listPairs_length]; exact hidx'
            obtain ⟨B', hB'⟩ := (hemb.holes_valid h' hh').2.2 ⟨idx', hidx'_lt⟩
            have hlast_eq : B'.getLast hB'.ne_nil = (F_rot[j]'(by omega), F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) := by
              rw [hB'.last_eq, ← listPairs_getElem hidx'_lt]; exact hidx'_eq
            exact hother_disj_F h' hother idx' hidx'_lt B' hB' _ (List.getLast_mem _) (hlast_eq ▸ hq_in)
        -- So `F_rot[j] ∈ hc` and `F_rot[(j+1)%k] ∈ hc`! Since `j ∈ [r.jStart, r.jEnd)` and no contact lies in `(r.jStart, r.jEnd)`:
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hqj_hc
        have hidx_hc : idx < hc.length := by rw [← listPairs_length]; exact hidx
        have heq := hidx_eq.symm.trans (listPairs_getElem hidx_hc)
        have hf1 : hc[idx]'hidx_hc = F_rot[j]'(by omega) := (congrArg Prod.fst heq).symm
        have hf2 : hc[(idx + 1) % hc.length]'(Nat.mod_lt _ (by omega)) =
            F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) := (congrArg Prod.snd heq).symm
        have hj_eq_st : j = r.jStart := by
          by_contra hne_st
          have hj_in : j ∈ cs.map Prod.fst := (hcs_fst_iff j (by omega) (by omega)).mpr (hf1 ▸ List.getElem_mem hidx_hc)
          exact hnoJ j (by omega) hj_hi hj_in
        subst hj_eq_st
        have hidx_eq_st : idx = r.iStart := (List.Nodup.getElem_inj_iff hhc_nd).mp (hf1.trans hmatch1)
        subst hidx_eq_st
        by_cases hwrap : r.jStart + 1 = F_rot.length
        · have hjend_eq : r.jEnd = r.jStart + 1 := by omega
          rw [getElem_eq_of_eqP _ (by omega : 0 < F_rot.length) (by rw [hwrap, Nat.mod_self]), hFrot_0] at hf2
          have hmod0 : (r.iStart + 1) % hc.length = 0 := (List.Nodup.getElem_inj_iff hhc_nd).mp hf2
          have hiend_eq : r.iEnd = r.iStart + 1 := by
            have : r.iStart + 1 = hc.length := by
              by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega
            omega
          exact hunseal ⟨hjend_eq, hiend_eq⟩
        · have hlt_k : r.jStart + 1 < F_rot.length := by omega
          rw [getElem_eq_of_eqP _ hlt_k (Nat.mod_eq_of_lt hlt_k)] at hf2
          have hj1_in : r.jStart + 1 ∈ cs.map Prod.fst :=
            (hcs_fst_iff (r.jStart + 1) hlt_k (by omega)).mpr (hf2 ▸ List.getElem_mem _)
          have hjend_eq : r.jEnd = r.jStart + 1 := by
            by_contra hne; exact hnoJ (r.jStart + 1) (by omega) (by omega) hj1_in
          have hiend_eq : r.iEnd = r.iStart + 1 := by
            have hm2' : F_rot[r.jEnd]'(by omega) = hc[r.iEnd % hc.length]'(Nat.mod_lt _ (by omega)) := by
              rw [← getElem_eq_of_eqP (Nat.mod_lt r.jEnd (by omega)) (by omega : r.jEnd < F_rot.length) (Nat.mod_eq_of_lt (by omega))]; exact hmatch2
            have h1 : hc[r.iEnd % hc.length]'(Nat.mod_lt _ (by omega)) =
                hc[(r.iStart + 1) % hc.length]'(Nat.mod_lt _ (by omega)) :=
              hm2'.symm.trans (by rw [getElem_eq_of_eqP (by omega) hlt_k hjend_eq]; exact hf2.symm)
            have h2 := (List.Nodup.getElem_inj_iff hhc_nd).mp h1
            by_cases hfull : r.iEnd = hc.length
            · rw [hfull, Nat.mod_self] at h2
              by_cases hfull2 : r.iStart + 1 = hc.length
              · omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
          exact hunseal ⟨hjend_eq, hiend_eq⟩
    · rintro (⟨hd_hc, hd_notF⟩ | ⟨hd_revF, hd_notP⟩)
      · obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hd_hc
        have hi_hc : i < hc.length := by rw [← listPairs_length]; exact hi
        have hd_eq : d = (hc[i]'hi_hc, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega))) :=
          hi_eq.symm.trans (listPairs_getElem hi_hc)
        have hi_ge1 : 1 ≤ i := by
          by_contra hi0; have hi0' : i = 0 := by omega
          apply hd_notF; rw [hd_eq]
          have : (hc[i]'hi_hc, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega))) = d₀ := by
            subst hi0'; exact Prod.ext rfl (getElem_eq_of_eqP _ _ (Nat.mod_eq_of_lt (by omega)))
          rw [this, hFrot_lp]; exact hd₀_F
        -- Find interval covering `i ∈ [1, hc.length)` via `buildIntervalsAux_cover_i` + closing interval!
        have hex_r : ∃ r ∈ recs, r.iStart ≤ i ∧ i < r.iEnd := by
          by_cases hlt_end : i < endCi
          · have hcov := buildIntervalsAux_cover_i (C := C) (cs_all := cs) cs 1 1 P.nv hpwJ hpwCi
              (fun _ h => h) (Or.inl ⟨rfl, rfl⟩) i hi_ge1 hlt_end
            rcases hcov with ⟨r, hr, h1, h2⟩ | ⟨j, hst, hnxt⟩
            · exact ⟨r, by simp only [recs, allIntervals, List.mem_append]; left; exact hr, h1, h2⟩
            · exfalso; apply hd_notF; rw [hd_eq]
              have hj_lt_F : j < F_rot.length := by
                rcases hst with ⟨rfl, _⟩ | hm
                · omega
                · exact (hcs_match _ hm).1
              have h1 : F_rot[j]'hj_lt_F = hc[i]'hi_hc := by
                rcases hst with ⟨rfl, rfl⟩ | hm
                · exact hFrot_1
                · rw [← (hcs_match _ hm).2.2.2.2.1]; simp [hc]
              have h2 : F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) =
                  hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
                have hm := hcs_match _ hnxt
                rw [getElem_eq_of_eqP _ hm.1 (Nat.mod_eq_of_lt hm.1), ← hm.2.2.2.2.1]
                have : (i + 1) % hc.length = i + 1 := Nat.mod_eq_of_lt (by omega)
                rw [getElem_eq_of_eqP _ (by omega) this]; simp [hc]
              rw [← h1, ← h2]
              have hlp := listPairs_getElem hj_lt_F
              rw [← hlp]; exact List.getElem_mem _
          · by_cases hseal : (pClose == 0 && C.length == endCi + 1) = true
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hseal
              have hi_eq_end : i = endCi := by omega
              apply hd_notF; rw [hd_eq]
              have h1 : F_rot[endJ]'hendJ_lt = hc[i]'hi_hc := by
                subst hi_eq_end; dsimp only [endJ, endCi]
                by_cases hnil : cs = []
                · simp only [hnil, ↓reduceDIte]; exact hFrot_1
                · simp only [hnil, ↓reduceDIte]; rw [← (hcs_match _ (List.getLast_mem hnil)).2.2.2.2.1]; simp [hc]
              have h2 : F_rot[(endJ + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) =
                  hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
                rw [getElem_eq_of_eqP _ (by omega : 0 < F_rot.length) (by rw [show endJ + 1 = F_rot.length by omega, Nat.mod_self]),
                  getElem_eq_of_eqP _ (by omega : 0 < hc.length) (by rw [show i + 1 = hc.length by omega, Nat.mod_self])]
                exact hFrot_0
              rw [← h1, ← h2]
              have hlp := listPairs_getElem hendJ_lt; rw [← hlp]; exact List.getElem_mem _
            · refine ⟨⟨endCi, C.length, endJ, F_rot.length, P.nv + ((buildSpecContacts 1 cs).map Prod.snd).sum,
                arcSlice C endCi C.length ++ (freshRange (P.nv + ((buildSpecContacts 1 cs).map Prod.snd).sum) pClose).reverse⟩,
                ?_, by dsimp only; omega, by dsimp only; omega⟩
              simp only [recs, allIntervals, List.mem_append]; right; rw [if_neg hseal]; exact List.mem_singleton_self _
        obtain ⟨r, hr, hri1, hri2⟩ := hex_r
        obtain ⟨hi1, hi2, hi3, hj1, hj2, hj3, hunseal, _, _, _, _, _, _⟩ := hrecs_spec r hr
        obtain ⟨hrmap, _, hmatch1, hmatch2⟩ := hrec_map r hr
        refine ⟨listPairs (r.hole.map φ'), List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
        rw [hrmap, (subHole_listPairs_iff hm3 hk3 hi1 hi2 (by omega) hj1 hj2 hj3 hmatch1 hmatch2 hunseal).2]
        left; exact ⟨i, hri1, hri2, hd_eq⟩
      · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hd_revF
        have hjF : j < F_rot.length := by rw [← listPairs_length]; exact hj
        have hdeq : (d.2, d.1) = (F_rot[j]'hjF, F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega))) :=
          hj_eq.symm.trans (listPairs_getElem hjF)
        have hd_eq : d = (F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)), F_rot[j]'hjF) :=
          Prod.ext (congrArg Prod.snd hdeq) (congrArg Prod.fst hdeq)
        have hj_ge1 : 1 ≤ j := by
          by_contra hj0; have hj0' : j = 0 := by omega
          apply hd_notP; rw [hd_eq]
          have : (F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)), F_rot[j]'hjF) = (d₀.2, d₀.1) := by
            subst hj0'; exact Prod.ext (by rw [getElem_eq_of_eqP _ (by omega : 1 < F_rot.length) (Nat.mod_eq_of_lt (by omega)), hFrot_1]) hFrot_0
          rw [this]; exact hd₀_bdry.2.2
        have hex_r : ∃ r ∈ recs, r.jStart ≤ j ∧ j < r.jEnd := by
          by_cases hlt_end : j < endJ
          · have hcov := buildIntervalsAux_cover_j (C := C) (cs_all := cs) cs 1 1 P.nv hpwJ hpwCi
              (fun _ h => h) (Or.inl ⟨rfl, rfl⟩) j hj_ge1 hlt_end
            rcases hcov with ⟨r, hr, h1, h2⟩ | ⟨i, hst, hnxt⟩
            · exact ⟨r, by simp only [recs, allIntervals, List.mem_append]; left; exact hr, h1, h2⟩
            · exfalso; apply hd_notP; rw [hd_eq]
              have hi_hc : i < hc.length := by
                rcases hst with ⟨_, rfl⟩ | hm
                · omega
                · exact Nat.lt_of_lt_of_eq (hcs_match _ hm).2.1 hC_len
              have h1 : F_rot[j]'hjF = hc[i]'hi_hc := by
                rcases hst with ⟨rfl, rfl⟩ | hm
                · exact hFrot_1
                · rw [← (hcs_match _ hm).2.2.2.2.1]; simp [hc]
              have h2 : F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) =
                  hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
                have hm := hcs_match _ hnxt
                have hm2_hc : i + 1 < hc.length := Nat.lt_of_lt_of_eq hm.2.1 hC_len
                rw [getElem_eq_of_eqP _ hm.1 (Nat.mod_eq_of_lt hm.1), ← hm.2.2.2.2.1]
                rw [getElem_eq_of_eqP _ hm2_hc (Nat.mod_eq_of_lt hm2_hc)]; simp [hc]
              rw [h1, h2]
              have hlp : (hc[i]'hi_hc, hc[(i + 1) % hc.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs hc := by
                have := listPairs_getElem hi_hc; rw [← this]; exact List.getElem_mem _
              exact ((hemb.holes_eq_bdry _).mp (hhc_bdry _ hlp)).2.2
          · by_cases hseal : (pClose == 0 && C.length == endCi + 1) = true
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hseal
              have hj_eq_end : j = endJ := by omega
              apply hd_notP; rw [hd_eq]
              have h1 : F_rot[j]'hjF = hc[endCi]'(by omega) := by
                subst hj_eq_end; dsimp only [endJ, endCi]
                by_cases hnil : cs = []
                · simp only [hnil, ↓reduceDIte]; exact hFrot_1
                · simp only [hnil, ↓reduceDIte]; rw [← (hcs_match _ (List.getLast_mem hnil)).2.2.2.2.1]; simp [hc]
              have h2 : F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) =
                  hc[(endCi + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
                rw [getElem_eq_of_eqP _ (by omega : 0 < F_rot.length) (by rw [show j + 1 = F_rot.length by omega, Nat.mod_self]),
                  getElem_eq_of_eqP _ (by omega : 0 < hc.length) (by rw [show endCi + 1 = hc.length by omega, Nat.mod_self])]
                exact hFrot_0
              rw [h1, h2]
              have hlp : (hc[endCi]'(by omega), hc[(endCi + 1) % hc.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs hc := by
                have := listPairs_getElem (show endCi < hc.length by omega); rw [← this]; exact List.getElem_mem _
              exact ((hemb.holes_eq_bdry _).mp (hhc_bdry _ hlp)).2.2
            · refine ⟨⟨endCi, C.length, endJ, F_rot.length, P.nv + ((buildSpecContacts 1 cs).map Prod.snd).sum,
                arcSlice C endCi C.length ++ (freshRange (P.nv + ((buildSpecContacts 1 cs).map Prod.snd).sum) pClose).reverse⟩,
                ?_, by dsimp only; omega, by dsimp only; omega⟩
              simp only [recs, allIntervals, List.mem_append]; right; rw [if_neg hseal]; exact List.mem_singleton_self _
        obtain ⟨r, hr, hrj1, hrj2⟩ := hex_r
        obtain ⟨hi1, hi2, hi3, hj1, hj2, hj3, hunseal, _, _, _, _, _, _⟩ := hrecs_spec r hr
        obtain ⟨hrmap, _, hmatch1, hmatch2⟩ := hrec_map r hr
        refine ⟨listPairs (r.hole.map φ'), List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
        rw [hrmap, (subHole_listPairs_iff hm3 hk3 hi1 hi2 (by omega) hj1 hj2 hj3 hmatch1 hmatch2 hunseal).2]
        right; exact ⟨j, hrj1, hrj2, hd_eq⟩
  -- Prove `Embeds P' L hL φ'`!
  refine ⟨P', hP'_mem, φ', hφ'_old, ?_, ?_⟩
  · -- Build `Embeds P' L hL φ'` field by field!
    have hinj' : Set.InjOn φ' {v | v < P'.nv} := by rw [hP'_nv]; exact hinj_fresh
    -- Helper: `r.hole.map φ'` is `Nodup` for every `r ∈ recs`:
    have hrec_nodup : ∀ r ∈ recs, (r.hole.map φ').Nodup := by
      intro r hr
      obtain ⟨hi1, hi2, hi3, hj1, hj2, hj3, _, _, _, hnoJ, _, _, _⟩ := hrecs_spec r hr
      obtain ⟨hrmap, _, _, _⟩ := hrec_map r hr
      rw [hrmap, List.nodup_append]
      have harc_nd : (arcSlice hc r.iStart r.iEnd).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ hab
        have hhc_ne' : hc ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
        have hlen : (arcSlice hc r.iStart r.iEnd).length = r.iEnd - r.iStart + 1 :=
          arcSlice_length (C := hc) (by omega) (by omega) hhc_ne'
        have hi3' : r.iEnd ≤ hc.length := hC_len ▸ hi3
        have ha' : a < r.iEnd - r.iStart + 1 := by omega
        have hb' : b < r.iEnd - r.iStart + 1 := by omega
        have hga : (arcSlice hc r.iStart r.iEnd)[a]'ha_lt = hc[(r.iStart + a) % hc.length]'(Nat.mod_lt _ (by omega)) :=
          arcSlice_getElem (by omega) (by omega) hhc_ne' ha_lt
        have hgb : (arcSlice hc r.iStart r.iEnd)[b]'hb_lt = hc[(r.iStart + b) % hc.length]'(Nat.mod_lt _ (by omega)) :=
          arcSlice_getElem (by omega) (by omega) hhc_ne' hb_lt
        have hmod := (List.Nodup.getElem_inj_iff hhc_nd).mp (hga.symm.trans (hab.trans hgb))
        by_cases ha_top : r.iStart + a = hc.length
        · by_cases hb_top : r.iStart + b = hc.length
          · exact Fin.ext (by dsimp only; omega)
          · rw [ha_top, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hb_top : r.iStart + b = hc.length
          · rw [hb_top, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact Fin.ext (by dsimp only; omega)
      have hfr_nd : ((F_rot.drop (r.jStart + 1)).take (r.jEnd - r.jStart - 1)).reverse.Nodup :=
        List.nodup_reverse.mpr (hFrot_nd.drop.take)
      refine ⟨harc_nd, hfr_nd, fun a ha b hb hab => ?_⟩
      subst hab
      rw [List.mem_reverse] at hb
      obtain ⟨t, ht, hta⟩ := List.mem_iff_getElem.mp hb
      rw [List.getElem_take, List.getElem_drop] at hta
      have ht_lt : t < r.jEnd - r.jStart - 1 := by simp at ht; omega
      have ha_hc : a ∈ hc := by
        unfold arcSlice at ha
        rcases List.mem_append.mp (List.mem_of_mem_drop (List.mem_of_mem_take ha)) with h1 | h2
        · exact h1
        · exact List.mem_of_mem_take h2
      have hnot := hnoJ (r.jStart + 1 + t) (by omega) (by omega)
      exact hnot ((hcs_fst_iff (r.jStart + 1 + t) (by omega) (by omega)).mpr (hta ▸ ha_hc))
    -- Helper: `holeDarts P' φ'` decomposition!
    have hrem_holes_eq : ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ')).flatten =
        ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten := by
      congr 1; apply List.map_congr_left; intro h hh
      have hhP : h ∈ P.holes := hother_holes_split.symm.subset (List.mem_cons_of_mem _ hh)
      rw [List.map_congr_left (fun v hv => hφ'_old v (hemb.holes_verts h hhP v hv))]
    have hholes'_eq : holeDarts P' φ' =
        ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten ++
        (subHoles.map fun h => listPairs (h.map φ')).flatten := by
      rw [holeDarts, hP'_holes, List.map_append, List.flatten_append, hrem_holes_eq]
    have hrem_holes_nd : (((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten).Nodup ∧
        (∀ d ∈ listPairs hc, d ∉ ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten) := by
      have hperm : (holeDarts P φ).Perm (listPairs (C0.map φ) ++
          ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten) := by
        have := (hother_holes_split.map fun h => listPairs (h.map φ)).flatten
        simpa [holeDarts] using this
      have hnd := List.nodup_append.mp (hperm.nodup_iff.mp hemb.holes_darts_nodup)
      refine ⟨hnd.2.1, fun d hd hrem => ?_⟩
      have hd0 : d ∈ listPairs (C0.map φ) := ((listPairs_cong_iff hcong_hc).1 d).mpr hd
      exact hnd.2.2 d hd0 d hrem rfl
    refine ⟨hinj', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `finals_verts`
      intro f hf v hv
      rw [hP'_finals, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hnewFace_lt v hv
      · have := hemb.finals_verts f hf v hv; omega
    · -- `holes_verts`
      intro h hh v hv
      rw [hP'_holes, List.mem_append] at hh
      rcases hh with hrem | hsub
      · have hhP := hother_holes_split.symm.subset (List.mem_cons_of_mem _ hrem)
        have := hemb.holes_verts h hhP v hv; omega
      · rw [hsubHoles_eq] at hsub
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hsub
        exact (hrec_map r hr).2.1 v hv
    · -- `finals_nodup`
      intro f hf
      rw [hP'_finals, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact List.Nodup.of_map φ' (hnewFace_map ▸ hFrot_nd)
      · exact hemb.finals_nodup f hf
    · -- `finals_ne_nil`
      rw [hP'_finals]; simp
    · -- `finals_in_L`
      intro f hf
      rw [hP'_finals, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨F, hFL, hnewFace_map ▸ hcong_F_sym⟩
      · rw [List.map_congr_left (fun v hv => hφ'_old v (hemb.finals_verts f hf v hv))]
        exact hemb.finals_in_L f hf
    · -- `finals_darts_nodup`
      rw [hplaced_eq, List.nodup_append]
      refine ⟨?_, hemb.finals_darts_nodup, fun a ha b hb hab => ?_⟩
      · have hfst : (listPairs F_rot).map Prod.fst = F_rot := by
          apply List.ext_getElem (by simp [listPairs_length])
          intro i _ hi2; rw [List.getElem_map, listPairs_getElem hi2]
        exact List.Nodup.of_map Prod.fst (by rw [hfst]; exact hFrot_nd)
      · subst hab; exact hF_rem a ((hFrot_lp a).mp ha) hb
    · -- `holes_nodup`
      rw [hholes'_eq, List.nodup_append]
      refine ⟨hrem_holes_nd.1, ?_, fun a ha b hb hab => ?_⟩
      · -- `(subHoles.map (fun h => listPairs (h.map φ'))).flatten` is `Nodup`!
        rw [hsubHoles_eq, List.map_map, List.nodup_flatten]
        refine ⟨fun lp hlp => ?_, ?_⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hlp
          have hfst : (listPairs (r.hole.map φ')).map Prod.fst = r.hole.map φ' := by
            apply List.ext_getElem (by simp [listPairs_length])
            intro i _ hi2; rw [List.getElem_map, listPairs_getElem hi2]
          exact List.Nodup.of_map Prod.fst (by dsimp only [Function.comp_apply]; rw [hfst]; exact hrec_nodup r hr)
        · -- Pairwise disjointness of `listPairs (r.hole.map φ')` over `r ∈ recs`!
          have hpw_recs : List.Pairwise (fun r₁ r₂ => r₁.iEnd ≤ r₂.iStart ∧ r₁.jEnd ≤ r₂.jStart) recs := by
            dsimp only [recs, allIntervals]
            obtain ⟨hbd_init, hpw_init⟩ := buildIntervalsAux_pairwise (C := C) cs 1 1 P.nv hpwJ hpwCi
            rw [List.pairwise_append]
            refine ⟨hpw_init, ?_, fun r₁ hr₁ r₂ hr₂ => ?_⟩
            · by_cases hs : (pClose == 0 && C.length == endCi + 1) = true
              · rw [if_pos hs]; simp
              · rw [if_neg hs]; simp
            · by_cases hseal : (pClose == 0 && C.length == endCi + 1) = true
              · rw [if_pos hseal] at hr₂; simp at hr₂
              · rw [if_neg hseal] at hr₂; simp only [List.mem_singleton] at hr₂; subst hr₂
                have h1 := buildIntervalsAux_mem_spec (k := F_rot.length) (nv := P.nv) (cs_all := cs)
                  cs 1 1 le_rfl (by omega) le_rfl (by omega) (fun _ _ _ => Iff.rfl) hpwJ hpwCi
                  (fun p hp => ⟨(hcs_match p hp).1, (hcs_match p hp).2.1⟩) (fun _ h => h) (Or.inl ⟨rfl, rfl⟩)
                simp only [freshIndices_le_two cs le_rfl, List.length_nil, Nat.add_zero] at h1
                have hr1_mem := (h1 r₁ hr₁).2.2.2.2.2.2.2.2.1
                have hne : cs ≠ [] := List.ne_nil_of_mem hr1_mem
                obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hr1_mem
                dsimp only [endJ, endCi]; simp only [hne, ↓reduceDIte, List.getLast_eq_getElem]
                by_cases hlast : idx = cs.length - 1
                · subst hlast
                  have h1 : (cs[cs.length - 1]'hidx).2 = r₁.iEnd := congrArg Prod.snd heq
                  have h2 : (cs[cs.length - 1]'hidx).1 = r₁.jEnd := congrArg Prod.fst heq
                  exact ⟨by omega, by omega⟩
                · have hci_lt := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwCi).2) idx (cs.length - 1)
                    (by simp; omega) (by simp; omega) (by omega)
                  have hj_lt := (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp hpwJ).2) idx (cs.length - 1)
                    (by simp; omega) (by simp; omega) (by omega)
                  simp only [List.getElem_map] at hci_lt hj_lt
                  have h1 : (cs[idx]'hidx).2 = r₁.iEnd := congrArg Prod.snd heq
                  have h2 : (cs[idx]'hidx).1 = r₁.jEnd := congrArg Prod.fst heq
                  exact ⟨by omega, by omega⟩
          rw [List.pairwise_map]
          refine hpw_recs.imp_of_mem fun {r₁ r₂} hr₁ hr₂ ⟨hi_le, hj_le⟩ d hd₁ hd₂ => ?_
          obtain ⟨hi1₁, hi2₁, hi3₁, hj1₁, hj2₁, hj3₁, hun₁, _, _, _, _, _, _⟩ := hrecs_spec r₁ hr₁
          obtain ⟨hi1₂, hi2₂, hi3₂, hj1₂, hj2₂, hj3₂, hun₂, _, _, _, _, _, _⟩ := hrecs_spec r₂ hr₂
          obtain ⟨hm1, _, hm1a, hm1b⟩ := hrec_map r₁ hr₁
          obtain ⟨hm2, _, hm2a, hm2b⟩ := hrec_map r₂ hr₂
          dsimp only [Function.comp_apply] at hd₁ hd₂
          rw [hm1] at hd₁; rw [hm2] at hd₂
          have h1 := (subHole_listPairs_iff hm3 hk3 hi1₁ hi2₁ (by omega) hj1₁ hj2₁ hj3₁ hm1a hm1b hun₁).2 d |>.mp hd₁
          have h2 := (subHole_listPairs_iff hm3 hk3 hi1₂ hi2₂ (by omega) hj1₂ hj2₂ hj3₂ hm2a hm2b hun₂).2 d |>.mp hd₂
          rcases h1 with ⟨i₁, hi1a, hi1b, hdeq1⟩ | ⟨j₁, hj1a, hj1b, hdeq1⟩
          · rcases h2 with ⟨i₂, hi2a, hi2b, hdeq2⟩ | ⟨j₂, hj2a, hj2b, hdeq2⟩
            · have := (List.Nodup.getElem_inj_iff hhc_nd).mp (congrArg Prod.fst (hdeq1.symm.trans hdeq2)); omega
            · -- `d ∈ listPairs hc` and `(d.2, d.1) ∈ listPairs F_rot`! Impossible because `d ∈ holeDarts P φ ⇒ (d.2, d.1) ∈ placedDarts P φ` contradicting `hF_rem`!
              have hd_hc : d ∈ listPairs hc := by
                rw [hdeq1]; have := listPairs_getElem (show i₁ < hc.length by omega); rw [← this]; exact List.getElem_mem _
              have hrev_F : (d.2, d.1) ∈ listPairs F_rot := by
                rw [hdeq2]; have := listPairs_getElem (show j₂ < F_rot.length by omega); rw [← this]; exact List.getElem_mem _
              exact hF_rem (d.2, d.1) ((hFrot_lp _).mp hrev_F) ((hemb.holes_eq_bdry d).mp (hhc_bdry d hd_hc)).2.2
          · rcases h2 with ⟨i₂, hi2a, hi2b, hdeq2⟩ | ⟨j₂, hj2a, hj2b, hdeq2⟩
            · have hd_hc : d ∈ listPairs hc := by
                rw [hdeq2]; have := listPairs_getElem (show i₂ < hc.length by omega); rw [← this]; exact List.getElem_mem _
              have hrev_F : (d.2, d.1) ∈ listPairs F_rot := by
                rw [hdeq1]; have := listPairs_getElem (show j₁ < F_rot.length by omega); rw [← this]; exact List.getElem_mem _
              exact hF_rem (d.2, d.1) ((hFrot_lp _).mp hrev_F) ((hemb.holes_eq_bdry d).mp (hhc_bdry d hd_hc)).2.2
            · have := (List.Nodup.getElem_inj_iff hFrot_nd).mp (congrArg Prod.snd (hdeq1.symm.trans hdeq2)); omega
      · -- Disjointness of `rem_holes` and `subHoles`!
        subst hab
        rcases (hsub_darts_iff a).mp hb with ⟨ha_hc, _⟩ | ⟨harev_F, _⟩
        · exact hrem_holes_nd.2 a ha_hc ha
        · -- `a ∈ rem_holes ⊆ holeDarts P φ ⇒ (a.2, a.1) ∈ placedDarts P φ`, contradicting `hF_rem`!
          have ha_hole : a ∈ holeDarts P φ := by
            obtain ⟨lp, hlp, halp⟩ := List.mem_flatten.mp ha
            obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hlp
            exact List.mem_flatten.mpr ⟨listPairs (h'.map φ),
              List.mem_map.mpr ⟨h', hother_holes_split.symm.subset (List.mem_cons_of_mem _ hh'), rfl⟩, halp⟩
          exact hF_rem (a.2, a.1) ((hFrot_lp _).mp harev_F) ((hemb.holes_eq_bdry a).mp ha_hole).2.2
    · -- `holes_eq_bdry`
      intro d
      rw [hholes'_eq, List.mem_append, hsub_darts_iff, hplaced_eq, List.mem_append, List.mem_append]
      have hhole_decomp : d ∈ holeDarts P φ ↔
          d ∈ ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten ∨
          d ∈ listPairs hc := by
        have hperm : (holeDarts P φ).Perm (listPairs (C0.map φ) ++
            ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten) := by
          have := (hother_holes_split.map fun h => listPairs (h.map φ)).flatten; simpa [holeDarts] using this
        rw [hperm.mem_iff, List.mem_append, (listPairs_cong_iff hcong_hc).1 d |>.symm, or_comm]
      have hrem_notF : ∀ x ∈ ((P.holes.take holeIdx ++ P.holes.drop (holeIdx + 1)).map fun h => listPairs (h.map φ)).flatten,
          x ∉ listPairs F_rot := by
        intro x hx hxF
        obtain ⟨lp, hlp, hxlp⟩ := List.mem_flatten.mp hx
        obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hlp
        have hh'P := hother_holes_split.symm.subset (List.mem_cons_of_mem _ hh')
        obtain ⟨idx', hidx', hidx'_eq⟩ := List.mem_iff_getElem.mp hxlp
        have hidx'_lt : idx' < (h'.map φ).length := by rw [← listPairs_length]; exact hidx'
        obtain ⟨B', hB'⟩ := (hemb.holes_valid h' hh'P).2.2 ⟨idx', hidx'_lt⟩
        have hlast_eq : B'.getLast hB'.ne_nil = x := by rw [hB'.last_eq, ← listPairs_getElem hidx'_lt]; exact hidx'_eq
        exact hother_disj_F h' hh' idx' hidx'_lt B' hB' x (hlast_eq ▸ List.getLast_mem _) hxF
      constructor
      · rintro (hrem | (⟨hhc_d, hnotF⟩ | ⟨hrevF, hnotP⟩))
        · have hb := (hemb.holes_eq_bdry d).mp (hhole_decomp.mpr (Or.inl hrem))
          exact ⟨hb.1, fun h => h.elim (hrem_notF d hrem) hb.2.1, Or.inr hb.2.2⟩
        · have hb := (hemb.holes_eq_bdry d).mp (hhole_decomp.mpr (Or.inr hhc_d))
          exact ⟨hb.1, fun h => h.elim hnotF hb.2.1, Or.inr hb.2.2⟩
        · have hrev_L : (d.2, d.1) ∈ listOfDarts L := rxMemListDarts.mpr ⟨F, hFL, (hFrot_lp _).mp hrevF⟩
          exact ⟨hL.2.2 (d.2, d.1) hrev_L,
            fun h => h.elim (fun hF => no_sym_in_face hFrot_nd hk3 (d.2, d.1) hrevF hF) hnotP,
            Or.inl hrevF⟩
      · rintro ⟨hdL, hnotP', hrevF | hrevP⟩
        · exact Or.inr (Or.inr ⟨hrevF, fun h => hnotP' (Or.inr h)⟩)
        · have hbd : d ∈ holeDarts P φ :=
            (hemb.holes_eq_bdry d).mpr ⟨hdL, fun h => hnotP' (Or.inr h), hrevP⟩
          rcases hhole_decomp.mp hbd with hrem | hhc_d
          · exact Or.inl hrem
          · exact Or.inr (Or.inl ⟨hhc_d, fun h => hnotP' (Or.inl h)⟩)
    · -- `holes_valid`
      intro h hh
      rw [hplaced_eq]
      rw [hP'_holes, List.mem_append] at hh
      rcases hh with hrem | hsub
      · have hhP := hother_holes_split.symm.subset (List.mem_cons_of_mem _ hrem)
        have hmap_eq : h.map φ' = h.map φ :=
          List.map_congr_left fun v hv => hφ'_old v (hemb.holes_verts h hhP v hv)
        rw [hmap_eq]
        have hv := hemb.holes_valid h hhP
        refine ⟨hv.1, hv.2.1, fun i => ?_⟩
        obtain ⟨B, hB⟩ := hv.2.2 i
        exact ⟨B, blockValid_of_mem_iff hplaced_comm (block_extend_disjoint hB (hother_disj_F h hrem i.val i.isLt B hB))⟩
      · rw [hsubHoles_eq] at hsub
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hsub
        obtain ⟨hi1, hi2, hi3, hj1, hj2, hj3, hunseal, hst, hen, hnoJ, hnoI, hvst, hhole⟩ := hrecs_spec r hr
        obtain ⟨hrmap, _, hmatch1, hmatch2⟩ := hrec_map r hr
        have hsh_spec := subHole_listPairs_iff hm3 hk3 hi1 hi2 (by omega) hj1 hj2 hj3 hmatch1 hmatch2 hunseal
        set p_r := r.jEnd - r.jStart - 1
        set freshArc := (F_rot.drop (r.jStart + 1)).take p_r
        set sh := arcSlice hc r.iStart r.iEnd ++ freshArc.reverse
        have hsh_eq : r.hole.map φ' = sh := hrmap
        have hhc_ne : hc ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
        have harc_len : (arcSlice hc r.iStart r.iEnd).length = r.iEnd - r.iStart + 1 :=
          arcSlice_length (by omega) (by omega) hhc_ne
        have hfr_len : freshArc.length = p_r := by simp [freshArc]; omega
        have hsh_len : sh.length = (r.iEnd - r.iStart + 1) + p_r := by
          rw [List.length_append, harc_len, List.length_reverse, hfr_len]
        have hsh_get_arc : ∀ t (ht : t < r.iEnd - r.iStart + 1),
            sh[t]'(by omega) = hc[(r.iStart + t) % hc.length]'(Nat.mod_lt _ (by omega)) := by
          intro t ht
          simp only [sh, List.getElem_append_left (by omega : t < (arcSlice hc r.iStart r.iEnd).length)]
          exact arcSlice_getElem (by omega) (by omega) hhc_ne (by omega)
        have hsh_get_fr : ∀ a (ha : a < p_r),
            sh[(r.iEnd - r.iStart + 1) + a]'(by omega) = F_rot[r.jEnd - 1 - a]'(by omega) := by
          intro a ha
          simp only [sh, List.getElem_append_right (by omega : (arcSlice hc r.iStart r.iEnd).length ≤ (r.iEnd - r.iStart + 1) + a)]
          rw [getElem_eq_of_eqP _ (by rw [List.length_reverse, hfr_len]; exact ha) (by omega),
            List.getElem_reverse, List.getElem_take, List.getElem_drop]
          exact getElem_eq_of_eqP _ _ (by rw [hfr_len]; omega)
        -- Helper: unique dart of `listPairs F_rot` starting at `F_rot[j]` is `q j`!
        have huniqF : ∀ j (hj : j < F_rot.length) d, d ∈ listPairs F_rot → d.1 = F_rot[j]'hj → d = q j := by
          intro j hj d hd hfst
          obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hd
          have hidxF : idx < F_rot.length := by rw [← listPairs_length]; exact hidx
          have heq := hidx_eq.symm.trans (listPairs_getElem hidxF)
          have := (List.Nodup.getElem_inj_iff hFrot_nd).mp ((congrArg Prod.fst heq).symm.trans hfst)
          subst this; rw [heq]; simp [q, dif_pos hidxF]
        rw [hsh_eq]
        refine ⟨hsh_spec.1, hsh_eq ▸ hrec_nodup r hr, fun idx => ?_⟩
        -- 4 cases for corner `t = idx.val` of `sh`:
        set t := idx.val
        have ht_lt : t < sh.length := idx.isLt
        by_cases ht0 : t = 0
        · -- Case A: START corner `t = 0` (`sh[0] = hc[r.iStart] = F_rot[r.jStart]`): `block_split_drop`!
          have hst_blk : q r.jStart ∈ Bs[r.iStart]'(by omega) := by
            rcases hst with ⟨h1, h2⟩ | hm
            · rw [h1, getElem_eq_of_eqP _ (by omega : 1 < Bs.length) h2]; exact hq1_in_B1
            · exact (hcs_match _ hm).2.2.2.2.2
          obtain ⟨pos, hpos, hBpos⟩ := List.mem_iff_getElem.mp hst_blk
          -- Prove `pos + 1 < Bs[r.iStart].length`, i.e., `q r.jStart ≠ d_out(r.iStart)`!
          have hpos1 : pos + 1 < (Bs[r.iStart]'(by omega)).length := by
            by_contra hlast
            have hpos_last : pos = (Bs[r.iStart]'(by omega)).length - 1 := by omega
            have hq_last : q r.jStart = (hc[r.iStart]'(by omega), hc[(r.iStart + 1) % hc.length]'(Nat.mod_lt _ (by omega))) := by
              rw [← hBpos, getElem_eq_of_eqP hpos (by omega) hpos_last,
                ← List.getLast_eq_getElem (hBs_bv r.iStart (by omega)).ne_nil]
              exact (hBs_bv r.iStart (by omega)).last_eq
            have hsnd : F_rot[(r.jStart + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)) =
                hc[(r.iStart + 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
              have := congrArg Prod.snd hq_last; simpa [q, dif_pos (by omega : r.jStart < F_rot.length)] using this
            by_cases hwrap : r.jStart + 1 = F_rot.length
            · rw [getElem_eq_of_eqP _ (by omega : 0 < F_rot.length) (by rw [hwrap, Nat.mod_self]), hFrot_0] at hsnd
              have hmod0 := (List.Nodup.getElem_inj_iff hhc_nd).mp hsnd.symm
              have : r.iStart + 1 = hc.length := by
                by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hmod0; omega
              exact hunseal ⟨by omega, by omega⟩
            · have hlt_k : r.jStart + 1 < F_rot.length := by omega
              rw [getElem_eq_of_eqP _ hlt_k (Nat.mod_eq_of_lt hlt_k)] at hsnd
              have hj1_in : r.jStart + 1 ∈ cs.map Prod.fst :=
                (hcs_fst_iff (r.jStart + 1) hlt_k (by omega)).mpr (hsnd ▸ List.getElem_mem _)
              have hjend_eq : r.jEnd = r.jStart + 1 := by
                by_contra hne; exact hnoJ (r.jStart + 1) (by omega) (by omega) hj1_in
              have hiend_eq : r.iEnd = r.iStart + 1 := by
                have hm2' : F_rot[r.jEnd]'(by omega) = hc[r.iEnd % hc.length]'(Nat.mod_lt _ (by omega)) := by
                  rw [← getElem_eq_of_eqP (Nat.mod_lt r.jEnd (by omega)) (by omega : r.jEnd < F_rot.length) (Nat.mod_eq_of_lt (by omega))]; exact hmatch2
                have h2 := (List.Nodup.getElem_inj_iff hhc_nd).mp (hm2'.symm.trans (by rw [getElem_eq_of_eqP (by omega) hlt_k hjend_eq]; exact hsnd))
                by_cases hfull : r.iEnd = hc.length
                · rw [hfull, Nat.mod_self] at h2
                  by_cases hfull2 : r.iStart + 1 = hc.length
                  · omega
                  · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
                · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact hunseal ⟨hjend_eq, hiend_eq⟩
          have hbv_drop := block_split_drop (F := F_rot) (hBs_bv r.iStart (by omega)) hpos1 (fun d hd hfst => by
            rw [hBpos]; exact huniqF r.jStart (by omega) d hd (hfst.trans hmatch1.symm))
          refine ⟨(Bs[r.iStart]'(by omega)).drop (pos + 1), ?_⟩
          -- Match `(sh[t], din, dout)` with `(hc[r.iStart], (q.2, q.1), dout(r.iStart))`!
          have hv_eq : sh[t]'ht_lt = hc[r.iStart]'(by omega) := by
            rw [getElem_eq_of_eqP ht_lt (by omega : 0 < sh.length) ht0, hsh_get_arc 0 (by omega)]
            exact getElem_eq_of_eqP _ _ (by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)])
          have hdout_eq : (sh[t]'ht_lt, sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega))) =
              (hc[r.iStart]'(by omega), hc[(r.iStart + 1) % hc.length]'(Nat.mod_lt _ (by omega))) := by
            refine Prod.ext hv_eq ?_
            have h1 : (t + 1) % sh.length = 1 := by rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : 1 < sh.length) h1,
              hsh_get_arc 1 (by omega)]
          have hdin_eq : (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt) =
              (((Bs[r.iStart]'(by omega))[pos]'(by omega)).2, ((Bs[r.iStart]'(by omega))[pos]'(by omega)).1) := by
            rw [hBpos]
            simp only [q, dif_pos (by omega : r.jStart < F_rot.length)]
            refine Prod.ext ?_ (hv_eq.trans hmatch1.symm)
            have hlast_m : (t + sh.length - 1) % sh.length = sh.length - 1 := by
              rw [ht0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            rw [getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : sh.length - 1 < sh.length) hlast_m]
            by_cases hp0 : p_r = 0
            · have hm1 : (r.iStart + (r.iEnd - r.iStart)) % hc.length = r.iEnd % hc.length :=
                congrArg (· % hc.length) (by omega)
              rw [getElem_eq_of_eqP (by omega) (by omega : r.iEnd - r.iStart < sh.length) (by omega),
                hsh_get_arc (r.iEnd - r.iStart) (by omega),
                getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hm1, ← hmatch2]
              exact getElem_eq_of_eqP _ _ (congrArg (· % F_rot.length) (by omega))
            · rw [getElem_eq_of_eqP (by omega) (by omega : (r.iEnd - r.iStart + 1) + (p_r - 1) < sh.length) (by omega),
                hsh_get_fr (p_r - 1) (by omega)]
              exact getElem_eq_of_eqP _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          exact blockValid_of_mem_iff hplaced_comm (by
            change BlockValid L hL (placedDarts P φ ++ listPairs F_rot) (sh[t]'ht_lt)
              (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt)
              (sh[t]'ht_lt, sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega))) _
            rw [hdout_eq, hdin_eq, hv_eq]; exact hbv_drop)
        · by_cases ht_arc : t < r.iEnd - r.iStart
          · -- Case B: INTERIOR ARC corner `0 < t < r.iEnd - r.iStart` (`sh[t] = hc[r.iStart + t]`): untouched block `Bs[r.iStart + t]`!
            set ci := r.iStart + t
            have hci_hc : ci < hc.length := by omega
            have hdisj : ∀ x ∈ Bs[ci]'(by omega), x ∉ listPairs F_rot := by
              intro x hxB hxF
              obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hxF
              have hjF : j < F_rot.length := by rw [← listPairs_length]; exact hj
              have hxfst : F_rot[j]'hjF = hc[ci]'hci_hc :=
                (congrArg Prod.fst (hjeq.symm.trans (listPairs_getElem hjF))).symm.trans
                  ((hBs_bv ci hci_hc).in_rem x hxB).2.2
              have hj_ge2 : 2 ≤ j := by
                by_contra hlt2
                rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
                · rw [hFrot_0] at hxfst; have := (List.Nodup.getElem_inj_iff hhc_nd).mp hxfst; omega
                · rw [hFrot_1] at hxfst; have := (List.Nodup.getElem_inj_iff hhc_nd).mp hxfst; omega
              have hmem_cs : (j, ci) ∈ cs := (hcs_mem (j, ci)).mpr
                ⟨hj_ge2, hjF, hxfst ▸ List.getElem_mem hci_hc, by rw [hxfst, List.Nodup.idxOf_getElem hhc_nd]⟩
              exact hnoI ci (by omega) (by omega) (List.mem_map.mpr ⟨(j, ci), hmem_cs, rfl⟩)
            have hbv_ext := block_extend_disjoint (hBs_bv ci hci_hc) hdisj
            refine ⟨Bs[ci]'(by omega), ?_⟩
            have hv_eq : sh[t]'ht_lt = hc[ci]'hci_hc := by
              rw [hsh_get_arc t (by omega)]; exact getElem_eq_of_eqP _ _ (Nat.mod_eq_of_lt hci_hc)
            have hdin_eq : (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt) =
                (hc[(ci + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[ci]'hci_hc) := by
              refine Prod.ext ?_ hv_eq
              rw [getElem_eq_of_eqP _ (by omega : t - 1 < sh.length)
                (by rw [show t + sh.length - 1 = (t - 1) + sh.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]),
                hsh_get_arc (t - 1) (by omega)]
              exact getElem_eq_of_eqP _ _ (by
                rw [show ci + hc.length - 1 = (r.iStart + (t - 1)) + hc.length by omega, Nat.add_mod_right])
            have hdout_eq : (sh[t]'ht_lt, sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega))) =
                (hc[ci]'hci_hc, hc[(ci + 1) % hc.length]'(Nat.mod_lt _ (by omega))) := by
              refine Prod.ext hv_eq ?_
              rw [getElem_eq_of_eqP _ (by omega : t + 1 < sh.length) (Nat.mod_eq_of_lt (by omega)),
                hsh_get_arc (t + 1) (by omega)]
              exact getElem_eq_of_eqP _ _ (congrArg (· % hc.length) (by omega))
            exact blockValid_of_mem_iff hplaced_comm (by
              change BlockValid L hL (placedDarts P φ ++ listPairs F_rot) (sh[t]'ht_lt)
                (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt)
                (sh[t]'ht_lt, sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega))) _
              rw [hdin_eq, hdout_eq, hv_eq]; exact hbv_ext)
          · by_cases ht_end : t = r.iEnd - r.iStart
            · -- Case C: END corner `t = r.iEnd - r.iStart` (`sh[t] = hc[r.iEnd % m] = F_rot[r.jEnd % k]`): `block_split_take`!
              set ciE := r.iEnd % hc.length
              set jE := r.jEnd % F_rot.length
              have hciE_lt : ciE < hc.length := Nat.mod_lt _ (by omega)
              have hjE_lt : jE < F_rot.length := Nat.mod_lt _ (by omega)
              have hen_blk : q jE ∈ Bs[ciE]'(by omega) := by
                rcases hen with ⟨h1, h2⟩ | hm
                · have hjE0 : jE = 0 := by dsimp only [jE]; rw [h1, Nat.mod_self]
                  have hciE0 : ciE = 0 := by dsimp only [ciE]; rw [h2, ← hC_len, Nat.mod_self]
                  rw [hjE0, getElem_eq_of_eqP _ (by omega : 0 < Bs.length) hciE0]; exact hq0_in_B0
                · have h1 := (hcs_match _ hm).1
                  have h2 := (hcs_match _ hm).2.1
                  have hjE_eq : jE = r.jEnd := Nat.mod_eq_of_lt h1
                  have hciE_eq : ciE = r.iEnd := Nat.mod_eq_of_lt (by omega)
                  rw [hjE_eq, getElem_eq_of_eqP _ (by omega : r.iEnd < Bs.length) hciE_eq]; exact (hcs_match _ hm).2.2.2.2.2
              obtain ⟨pos, hpos, hBpos⟩ := List.mem_iff_getElem.mp hen_blk
              -- Prove `0 < pos`, i.e., `q jE ≠ f(d_in(ciE))`!
              have hpos0 : 0 < pos := by
                by_contra hp0; have hp0' : pos = 0 := by omega
                have hq_head : q jE = (HL L hL).faceMap
                    (hc[(ciE + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[ciE]'hciE_lt) := by
                  rw [← hBpos, getElem_eq_of_eqP hpos (by omega : 0 < (Bs[ciE]'(by omega)).length) hp0',
                    ← List.head_eq_getElem_zero (hBs_bv ciE hciE_lt).ne_nil]
                  exact (hBs_bv ciE hciE_lt).head_eq
                have hfq_prev : (HL L hL).faceMap (q (r.jEnd - 1)) = q jE := by
                  have h1 := hq_step (r.jEnd - 1) (by omega)
                  rw [show r.jEnd - 1 + 1 = r.jEnd by omega] at h1
                  exact h1.symm
                have hq_eq_din := (HL L hL).faceMap.injective (hfq_prev.trans hq_head)
                have hfst : F_rot[r.jEnd - 1]'(by omega) = hc[(ciE + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)) := by
                  have := congrArg Prod.fst hq_eq_din; rwa [hq_fst (r.jEnd - 1) (by omega)] at this
                have hprev_ci : (ciE + hc.length - 1) % hc.length = r.iEnd - 1 := by
                  by_cases hfull : r.iEnd = hc.length
                  · have : ciE = 0 := by dsimp only [ciE]; rw [hfull, Nat.mod_self]
                    rw [this, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
                  · have : ciE = r.iEnd := Nat.mod_eq_of_lt (by omega)
                    rw [this, show r.iEnd + hc.length - 1 = (r.iEnd - 1) + hc.length by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hjend_eq : r.jEnd = r.jStart + 1 := by
                  by_contra hne
                  have hj_in : r.jEnd - 1 ∈ cs.map Prod.fst :=
                    (hcs_fst_iff (r.jEnd - 1) (by omega) (by omega)).mpr (hfst.symm ▸ List.getElem_mem _)
                  exact hnoJ (r.jEnd - 1) (by omega) (by omega) hj_in
                have h1 : hc[r.iStart]'(by omega) = hc[r.iEnd - 1]'(by omega) := by
                  rw [← hmatch1, getElem_eq_of_eqP (by omega) (by omega : r.jEnd - 1 < F_rot.length) (by omega),
                    hfst]
                  exact getElem_eq_of_eqP _ _ hprev_ci
                have := (List.Nodup.getElem_inj_iff hhc_nd).mp h1
                exact hunseal ⟨hjend_eq, by omega⟩
              set dout' := (sh[t]'ht_lt, sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega)))
              have hdout'_eq : dout' = (F_rot[jE]'hjE_lt, F_rot[r.jEnd - 1]'(by omega)) := by
                refine Prod.ext ?_ ?_
                · change sh[t]'ht_lt = F_rot[jE]'hjE_lt
                  have hm1 : (r.iStart + (r.iEnd - r.iStart)) % hc.length = ciE := congrArg (· % hc.length) (by omega)
                  rw [getElem_eq_of_eqP ht_lt (by omega : r.iEnd - r.iStart < sh.length) ht_end,
                    hsh_get_arc (r.iEnd - r.iStart) (by omega),
                    getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) hciE_lt hm1]
                  exact hmatch2.symm
                · change sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega)) = F_rot[r.jEnd - 1]'(by omega)
                  by_cases hp0 : p_r = 0
                  · have hwrap : (t + 1) % sh.length = 0 := by rw [show t + 1 = sh.length by omega, Nat.mod_self]
                    rw [getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : 0 < sh.length) hwrap, hsh_get_arc 0 (by omega),
                      getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : r.iStart < hc.length) (by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]),
                      ← hmatch1]
                    exact getElem_eq_of_eqP _ _ (by omega)
                  · have hm1 : (t + 1) % sh.length = (r.iEnd - r.iStart + 1) + 0 := by
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                    rw [getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : (r.iEnd - r.iStart + 1) + 0 < sh.length) hm1,
                      hsh_get_fr 0 (by omega)]
                    exact getElem_eq_of_eqP _ _ (by omega)
              have hns_dout' : (HL L hL).nodeMap.symm dout' = (Bs[ciE]'(by omega))[pos]'hpos := by
                rw [hBpos, hdout'_eq]
                have hqprev_eq : (F_rot[r.jEnd - 1]'(by omega), F_rot[jE]'hjE_lt) = q (r.jEnd - 1) := by
                  simp only [q, dif_pos (by omega : r.jEnd - 1 < F_rot.length)]
                  exact Prod.ext rfl (getElem_eq_of_eqP _ _ (by dsimp only [jE]; congr 1; omega))
                have hqprev_L : q (r.jEnd - 1) ∈ listOfDarts L :=
                  rxMemListDarts.mpr ⟨F, hFL, hq_inF (r.jEnd - 1) (by omega)⟩
                have hdout'_L : (F_rot[jE]'hjE_lt, F_rot[r.jEnd - 1]'(by omega)) ∈ listOfDarts L :=
                  hL.2.2 _ (hqprev_eq.symm ▸ hqprev_L)
                rw [nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL hdout'_L, hqprev_eq]
                have h1 := hq_step (r.jEnd - 1) (by omega)
                rw [show r.jEnd - 1 + 1 = r.jEnd by omega] at h1
                exact h1.symm
              have hbv_take := block_split_take (F := F_rot) (hBs_bv ciE hciE_lt) hpos0 hpos hns_dout'
                (fun d hd hfst => by rw [hBpos]; exact huniqF jE hjE_lt d hd (hfst.trans hmatch2.symm))
              refine ⟨(Bs[ciE]'(by omega)).take pos, ?_⟩
              have hv_eq : sh[t]'ht_lt = hc[ciE]'hciE_lt := by
                rw [getElem_eq_of_eqP ht_lt (by omega : r.iEnd - r.iStart < sh.length) ht_end,
                  hsh_get_arc (r.iEnd - r.iStart) (by omega)]
                exact getElem_eq_of_eqP _ _ (congrArg (· % hc.length) (by omega))
              have hdin_eq : (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt) =
                  (hc[(ciE + hc.length - 1) % hc.length]'(Nat.mod_lt _ (by omega)), hc[ciE]'hciE_lt) := by
                refine Prod.ext ?_ hv_eq
                rw [getElem_eq_of_eqP _ (by omega : t - 1 < sh.length)
                  (by rw [show t + sh.length - 1 = (t - 1) + sh.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]),
                  hsh_get_arc (t - 1) (by omega)]
                have hmod_eq : (r.iStart + (t - 1)) % hc.length = (ciE + hc.length - 1) % hc.length := by
                  by_cases hfull : r.iEnd = hc.length
                  · have : ciE = 0 := by dsimp only [ciE]; rw [hfull, Nat.mod_self]
                    rw [this, Nat.zero_add]; congr 1; omega
                  · have : ciE = r.iEnd := Nat.mod_eq_of_lt (by omega)
                    rw [this, show r.iEnd + hc.length - 1 = (r.iStart + (t - 1)) + hc.length by omega, Nat.add_mod_right]
                exact getElem_eq_of_eqP _ _ hmod_eq
              exact blockValid_of_mem_iff hplaced_comm (by
                change BlockValid L hL (placedDarts P φ ++ listPairs F_rot) (sh[t]'ht_lt)
                  (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt) dout' _
                rw [hdin_eq, hv_eq]; exact hbv_take)
            · -- Case D: FRESH VERTEX corner `t > r.iEnd - r.iStart` (`sh[t] = F_rot[j]`): `block_fresh_vertex`!
              set a := t - (r.iEnd - r.iStart + 1)
              have ha_lt : a < p_r := by omega
              set j := r.jEnd - 1 - a
              have hj_gt : r.jStart < j := by omega
              have hj_lt : j < r.jEnd := by omega
              have hfresh_j : ∀ x ∈ placedDarts P φ, x.1 ≠ F_rot[j]'(by omega) :=
                hcs_fresh j (by omega) (by omega) (hnoJ j hj_gt hj_lt)
              have hv_eq : sh[t]'ht_lt = F_rot[j]'(by omega) := by
                rw [getElem_eq_of_eqP ht_lt (by omega : (r.iEnd - r.iStart + 1) + a < sh.length) (by omega)]
                exact hsh_get_fr a ha_lt
              have hdin_eq : (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt) =
                  (F_rot[(j + 1) % F_rot.length]'(Nat.mod_lt _ (by omega)), F_rot[j]'(by omega)) := by
                refine Prod.ext ?_ hv_eq
                rw [getElem_eq_of_eqP _ (by omega : t - 1 < sh.length)
                  (by rw [show t + sh.length - 1 = (t - 1) + sh.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])]
                by_cases ha0 : a = 0
                · have hm1 : (r.iStart + (r.iEnd - r.iStart)) % hc.length = r.iEnd % hc.length :=
                    congrArg (· % hc.length) (by omega)
                  rw [getElem_eq_of_eqP (by omega) (by omega : r.iEnd - r.iStart < sh.length) (by omega),
                    hsh_get_arc (r.iEnd - r.iStart) (by omega),
                    getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hm1, ← hmatch2]
                  exact getElem_eq_of_eqP _ _ (congrArg (· % F_rot.length) (by omega))
                · rw [getElem_eq_of_eqP (by omega) (by omega : (r.iEnd - r.iStart + 1) + (a - 1) < sh.length) (by omega),
                    hsh_get_fr (a - 1) (by omega)]
                  exact getElem_eq_of_eqP _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
              have hdout_eq : (sh[t]'ht_lt, sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega))) =
                  (F_rot[j]'(by omega), F_rot[j - 1]'(by omega)) := by
                refine Prod.ext hv_eq ?_
                by_cases halast : a + 1 = p_r
                · have hwrap : (t + 1) % sh.length = 0 := by rw [show t + 1 = sh.length by omega, Nat.mod_self]
                  rw [getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : 0 < sh.length) hwrap, hsh_get_arc 0 (by omega),
                    getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : r.iStart < hc.length) (by rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]),
                    ← hmatch1]
                  exact getElem_eq_of_eqP _ _ (by omega)
                · have hm1 : (t + 1) % sh.length = (r.iEnd - r.iStart + 1) + (a + 1) := by
                    rw [Nat.mod_eq_of_lt (by omega)]; omega
                  rw [getElem_eq_of_eqP (Nat.mod_lt _ (by omega)) (by omega : (r.iEnd - r.iStart + 1) + (a + 1) < sh.length) hm1,
                    hsh_get_fr (a + 1) (by omega)]
                  exact getElem_eq_of_eqP _ _ (by omega)
              obtain ⟨B, hB⟩ := block_fresh_vertex hGN hRest hFL hFnd hcong_F_sym hFrot_nd hk3 (by omega : 1 ≤ j) (by omega : j < F_rot.length) hfresh_j
              exact ⟨B, blockValid_of_mem_iff hplaced_comm (by
                change BlockValid L hL (placedDarts P φ ++ listPairs F_rot) (sh[t]'ht_lt)
                  (sh[(t + sh.length - 1) % sh.length]'(Nat.mod_lt _ (by omega)), sh[t]'ht_lt)
                  (sh[t]'ht_lt, sh[(t + 1) % sh.length]'(Nat.mod_lt _ (by omega))) B
                rw [hdin_eq, hdout_eq, hv_eq]; exact hB)⟩
    · -- `verts_covered`
      intro v hv
      rw [hP'_nv] at hv
      rw [hplaced_eq]
      by_cases hold : v < P.nv
      · rw [hφ'_old v hold]
        obtain ⟨d, hd, hdf⟩ := hemb.verts_covered v hold
        exact ⟨d, List.mem_append_right _ hd, hdf⟩
      · have hs : v - P.nv < freshI.length := by omega
        have h1 := mem_freshIndices.mp (List.getElem_mem hs)
        rw [hφ'_fresh_at v hold hs]
        exact ⟨q (freshI[v - P.nv]'hs), List.mem_append_left _ ((hFrot_lp _).mpr (hq_inF _ h1.1)), hq_fst _ h1.1⟩
    · -- `placed_conn`: 1-step `nodeMap.symm` bridge in BOTH directions via `d₀ ∈ listPairs F_rot` and `e(d₀) ∈ placedDarts P φ`!
      rw [hplaced_eq]
      have hdp_in : (d₀.2, d₀.1) ∈ placedDarts P φ := hd₀_bdry.2.2
      have hd₀_inF : d₀ ∈ listPairs F_rot := (hFrot_lp d₀).mpr hd₀_F
      have hF_conn : ∀ a ∈ listPairs F_rot, ∀ b ∈ listPairs F_rot,
          ∃ (p : ℕ → ℕ × ℕ) (k : ℕ), (HL L hL).isContour p k ∧ p 0 = a ∧ p k = b ∧
            ∀ i ≤ k, p i ∈ listPairs F_rot ++ placedDarts P φ := by
        intro a ha b hb
        have hbf : b ∈ (HL L hL).face a := by
          rw [face_HL_eq_listPairs hL hFL hFnd ((hFrot_lp a).mp ha)]; exact (hFrot_lp b).mp hb
        obtain ⟨k, rfl⟩ := hbf
        refine ⟨fun i => ((HL L hL).faceMap ^ i) a, k, ?_, by simp, rfl, fun i _ => List.mem_append_left _ ?_⟩
        · rw [(HL L hL).isContour_iff]; intro i _; left; rw [pow_succ', Equiv.Perm.mul_apply]
        · rw [hFrot_lp]
          have hmem : ((HL L hL).faceMap ^ i) a ∈ (HL L hL).face a := ⟨i, rfl⟩
          rwa [face_HL_eq_listPairs hL hFL hFnd ((hFrot_lp a).mp ha)] at hmem
      have hP_conn : ∀ a ∈ placedDarts P φ, ∀ b ∈ placedDarts P φ,
          ∃ (p : ℕ → ℕ × ℕ) (k : ℕ), (HL L hL).isContour p k ∧ p 0 = a ∧ p k = b ∧
            ∀ i ≤ k, p i ∈ listPairs F_rot ++ placedDarts P φ := by
        intro a ha b hb
        obtain ⟨p, k, hpc, hp0, hpk, hstay⟩ := hemb.placed_conn a ha b hb
        exact ⟨p, k, hpc, hp0, hpk, fun i hi => List.mem_append_right _ (hstay i hi)⟩
      have hns_d₀ : (HL L hL).nodeMap.symm d₀ ∈ placedDarts P φ := by
        rw [nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL hd₀_bdry.1]
        exact placedDarts_faceMap_closed hUniq hemb hdp_in
      have hns_dp : (HL L hL).nodeMap.symm (d₀.2, d₀.1) ∈ listPairs F_rot := by
        rw [nodeMap_symm_eq_faceMap_edgeMap_HL hL, edgeMap_HL hL (placedDarts_subset_listOfDarts hemb hdp_in)]
        rw [hFrot_lp, faceMap_HL_of_mem_face hL hFL hd₀_F]; exact nextEl_mem_of_mem hd₀_F
      have hstep_ns : ∀ u v, u ∈ listPairs F_rot ++ placedDarts P φ →
          v = (HL L hL).nodeMap.symm u → v ∈ listPairs F_rot ++ placedDarts P φ →
          ∃ (p : ℕ → ℕ × ℕ) (k : ℕ), (HL L hL).isContour p k ∧ p 0 = u ∧ p k = v ∧
            ∀ i ≤ k, p i ∈ listPairs F_rot ++ placedDarts P φ := by
        intro u v hu hv hvm
        refine ⟨fun i => if i = 0 then u else v, 1, ?_, by simp, by simp, fun i hi => by
          by_cases h0 : i = 0 <;> simp [h0, hu, hvm]⟩
        rw [(HL L hL).isContour_iff]; intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; right; simpa using hv
      intro x hx y hy
      rcases List.mem_append.mp hx with hxF | hxP
      · rcases List.mem_append.mp hy with hyF | hyP
        · exact hF_conn x hxF y hyF
        · obtain ⟨p1, k1, hc1, h10, h1k, hs1⟩ := hF_conn x hxF d₀ hd₀_inF
          obtain ⟨p2, k2, hc2, h20, h2k, hs2⟩ := hstep_ns d₀ _ (List.mem_append_left _ hd₀_inF) rfl (List.mem_append_right _ hns_d₀)
          obtain ⟨p3, k3, hc3, h30, h3k, hs3⟩ := hP_conn _ hns_d₀ y hyP
          have hcc12 := isContour_concat hc1 hc2 (h1k.trans h20.symm)
          set p12 := fun i => if i ≤ k1 then p1 i else p2 (i - k1)
          have hs12 : ∀ i ≤ k1 + k2, p12 i ∈ listPairs F_rot ++ placedDarts P φ := fun i hi => by
            dsimp only [p12]; split
            · exact hs1 i ‹_›
            · exact hs2 (i - k1) (by omega)
          have hcc123 := isContour_concat hcc12.1 hc3 (hcc12.2.2.1.trans (h2k.trans h30.symm))
          set p123 := fun i => if i ≤ k1 + k2 then p12 i else p3 (i - (k1 + k2))
          have hs123 : ∀ i ≤ k1 + k2 + k3, p123 i ∈ listPairs F_rot ++ placedDarts P φ := fun i hi => by
            dsimp only [p123]; split
            · exact hs12 i ‹_›
            · exact hs3 (i - (k1 + k2)) (by omega)
          exact ⟨p123, k1 + k2 + k3, hcc123.1, hcc123.2.1.trans (hcc12.2.1.trans h10), hcc123.2.2.1.trans h3k, hs123⟩
      · rcases List.mem_append.mp hy with hyF | hyP
        · obtain ⟨p1, k1, hc1, h10, h1k, hs1⟩ := hP_conn x hxP (d₀.2, d₀.1) hdp_in
          obtain ⟨p2, k2, hc2, h20, h2k, hs2⟩ := hstep_ns (d₀.2, d₀.1) _ (List.mem_append_right _ hdp_in) rfl (List.mem_append_left _ hns_dp)
          obtain ⟨p3, k3, hc3, h30, h3k, hs3⟩ := hF_conn _ hns_dp y hyF
          have hcc12 := isContour_concat hc1 hc2 (h1k.trans h20.symm)
          set p12 := fun i => if i ≤ k1 then p1 i else p2 (i - k1)
          have hs12 : ∀ i ≤ k1 + k2, p12 i ∈ listPairs F_rot ++ placedDarts P φ := fun i hi => by
            dsimp only [p12]; split
            · exact hs1 i ‹_›
            · exact hs2 (i - k1) (by omega)
          have hcc123 := isContour_concat hcc12.1 hc3 (hcc12.2.2.1.trans (h2k.trans h30.symm))
          set p123 := fun i => if i ≤ k1 + k2 then p12 i else p3 (i - (k1 + k2))
          have hs123 : ∀ i ≤ k1 + k2 + k3, p123 i ∈ listPairs F_rot ++ placedDarts P φ := fun i hi => by
            dsimp only [p123]; split
            · exact hs12 i ‹_›
            · exact hs3 (i - (k1 + k2)) (by omega)
          exact ⟨p123, k1 + k2 + k3, hcc123.1, hcc123.2.1.trans (hcc12.2.1.trans h10), hcc123.2.2.1.trans h3k, hs123⟩
        · exact hP_conn x hxP y hyP
  · -- Strictly more placed darts!
    rw [hplaced_eq, List.length_append, listPairs_length]; omega

/-! ## §5 Completeness & Backwards-Induction Theorem (`staticPeel_complete`) -/

/-- Reachability of a closed state under ANY deterministic `(holeIdx, rot)` selection strategy `choose`. -/
inductive StaticPeelReachable (maxFace maxVerts : ℕ) (choose : PeelState → ℕ × ℕ) : PeelState → PeelState → Prop
  | refl (P : PeelState) : StaticPeelReachable maxFace maxVerts choose P P
  | step {P P' Q : PeelState}
      (hnonempty : P.holes ≠ [])
      (hidx : (choose P).1 < P.holes.length)
      (hmem : P' ∈ staticPeelSuccs maxFace maxVerts P (choose P).1 (choose P).2)
      (hrest : StaticPeelReachable maxFace maxVerts choose P' Q) :
      StaticPeelReachable maxFace maxVerts choose P Q

/-- Every embedded `PeelState` reaches a closed state `Q` (`Q.holes = []`, `iso_fgraph Q.finals L`)
under ANY valid hole/rotation strategy `choose`! -/
theorem staticPeel_complete_from
    {maxFace maxVerts : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hmaxV : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤ maxVerts)
    (choose : PeelState → ℕ × ℕ)
    (hchoose : ∀ P, P.holes ≠ [] → (choose P).1 < P.holes.length) :
    ∀ (rem : ℕ) (P : PeelState) (φ : ℕ → ℕ),
      Embeds P L hL φ →
      (listOfDarts L).length - (placedDarts P φ).length ≤ rem →
      ∃ Q, StaticPeelReachable maxFace maxVerts choose P Q ∧ Q.holes = [] ∧ iso_fgraph Q.finals L := by
  intro rem
  induction rem with
  | zero =>
    intro P φ hemb hrem0
    by_cases hnil : P.holes = []
    · exact ⟨P, .refl P, hnil, embeds_holes_nil_iso hUniq hRest hemb hnil⟩
    · exfalso
      obtain ⟨P', _, φ', _, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF hmaxV (hchoose P hnil) (choose P).2
      have hle' : (placedDarts P' φ').length ≤ (listOfDarts L).length :=
        List.Subperm.length_le (List.subperm_of_subset hemb'.finals_darts_nodup (fun _ h => placedDarts_subset_listOfDarts hemb' h))
      omega
  | succ rem ih =>
    intro P φ hemb hrem
    by_cases hnil : P.holes = []
    · exact ⟨P, .refl P, hnil, embeds_holes_nil_iso hUniq hRest hemb hnil⟩
    · have hidx := hchoose P hnil
      obtain ⟨P', hP'_mem, φ', _, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF hmaxV hidx (choose P).2
      have hle' : (placedDarts P' φ').length ≤ (listOfDarts L).length :=
        List.Subperm.length_le (List.subperm_of_subset hemb'.finals_darts_nodup (fun _ h => placedDarts_subset_listOfDarts hemb' h))
      obtain ⟨Q, hreach, hQnil, hQiso⟩ := ih P' φ' hemb' (by omega)
      exact ⟨Q, .step hnil hidx hP'_mem hreach, hQnil, hQiso⟩

/-- **GATE 1 COMPLETENESS THEOREM (`staticPeel_complete`)**:
For ANY restricted planar `fgraph` `L` with a face `F₀ ∈ L` of length `k₀` (`3 ≤ k₀`),
`∀ F ∈ L, F.length ≤ maxFace`, vertex count `≤ maxVerts`, and ANY valid `(holeIdx, rot)` strategy `choose`,
`seedState k₀` reaches a closed state `Q` (`Q.holes = []`) isomorphic (`iso_fgraph Q.finals L`) to `L`! -/
theorem staticPeel_complete
    {maxFace maxVerts : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    {F₀ : List ℕ} (hF₀ : F₀ ∈ L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hmaxV : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤ maxVerts)
    (choose : PeelState → ℕ × ℕ)
    (hchoose : ∀ P, P.holes ≠ [] → (choose P).1 < P.holes.length) :
    ∃ Q, StaticPeelReachable maxFace maxVerts choose (seedState F₀.length) Q ∧
      Q.holes = [] ∧ iso_fgraph Q.finals L := by
  obtain ⟨φ, hemb⟩ := staticPeel_seed hL hUniq hGN hRest hF₀
  exact staticPeel_complete_from hUniq hGN hRest hmaxF hmaxV choose hchoose
    (listOfDarts L).length (seedState F₀.length) φ hemb (Nat.sub_le _ _)

end Kepler.Text.Tame.Static
