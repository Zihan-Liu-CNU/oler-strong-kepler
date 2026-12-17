/-
  Stage M3.4: Complete Soundness of the Pure-Kernel `StaticPeel` Iso-DAG Checker
  (`Kepler.Graphs.StaticCert.Sound`).
  Proves `checkPackedStaticDag_sound`: every packed pure-kernel certificate (`Tri S7` & `Quad S7`)
  soundly implies `Certified maxFace arch root` in True Standard Three.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.SoundBase
public import Kepler.Graphs.StaticCert.SoundPrePrune

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Graphs.StaticCert

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static
open TQBase

/-! ## §5 Stack Machine Invariant (`StackAllDone`) & `checkPackedStaticDag_sound` -/

private def AllCertTable (maxFace : ℕ) (arch : List (List (List ℕ))) (tbl : StaticCertMap) : Prop :=
  ∀ slot Q, tbl.get slot = some Q → Certified maxFace arch Q

private def StackAllDone (maxFace : ℕ) (arch : List (List (List ℕ))) : List StaticDagFrame → Prop
  | [] => True
  | .todo P :: rest => Certified maxFace arch P ∧ StackAllDone maxFace arch rest
  | .commit _ P :: rest => Certified maxFace arch P → StackAllDone maxFace arch rest

private theorem pushTodos_sound {maxFace : ℕ} {arch : List (List (List ℕ))}
    {Ps : List PeelState} {rest : List StaticDagFrame}
    (h : StackAllDone maxFace arch (pushTodos Ps rest)) :
    (∀ Q ∈ Ps, Certified maxFace arch Q) ∧ StackAllDone maxFace arch rest := by
  induction Ps with
  | nil => exact ⟨fun _ hq => absurd hq (List.not_mem_nil), h⟩
  | cons Q tl ih =>
    simp only [pushTodos, StackAllDone] at h
    obtain ⟨htl, hrest⟩ := ih h.2
    refine ⟨fun X hX => ?_, hrest⟩
    rcases List.mem_cons.mp hX with rfl | hXt
    · exact h.1
    · exact htl X hXt

private theorem vCountFinals_cons_mem_len_s {v : ℕ} {nf : List ℕ} {fs : List (List ℕ)}
    (hv : v ∈ nf) :
    vCountFinalsAux v (nf :: fs) 0 0 0 0 =
      let c := vCountFinalsAux v fs 0 0 0 0
      match nf.length with
      | 3 => ⟨c.t + 1, c.q, c.r5, c.r6⟩
      | 4 => ⟨c.t, c.q + 1, c.r5, c.r6⟩
      | 5 => ⟨c.t, c.q, c.r5 + 1, c.r6⟩
      | 6 => ⟨c.t, c.q, c.r5, c.r6 + 1⟩
      | _ => c := by
  rw [vCountFinalsAux_eq, vCountFinalsAux_eq]
  simp only [Nat.zero_add, List.filter_cons]
  match hlen : nf.length with
  | 3 => simp [hv]
  | 4 => simp [hv]
  | 5 => simp [hv]
  | 6 => simp [hv]
  | 0 | 1 | 2 | _ + 7 => simp [hv, hlen]

private theorem faceSqSum_cons_len_s (nf : List ℕ) (fs : List (List ℕ)) :
    faceSqSum (nf :: fs) = faceSqSum fs + squanderFaceFast (listLenAux nf 0) := by
  rw [faceSqSum_eq, faceSqSum_eq, listLenAux_eq, Nat.zero_add, squanderFaceFast_eq]
  simp only [List.map_cons, List.sum_cons]; omega

private theorem embeds_nv_le_15 {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (ht10 : tame10F L) : P.nv ≤ 15 := by
  have himg_nd : ((List.range P.nv).map φ).Nodup :=
    List.Nodup.map_on (fun a ha b hb hab => hemb.inj (List.mem_range.mp ha) (List.mem_range.mp hb) hab)
      List.nodup_range
  have hsub : ∀ x ∈ (List.range P.nv).map φ, x ∈ vertsF L := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact mem_vertsF_of_lt_nv hemb (List.mem_range.mp hv)
  have hlen : ((List.range P.nv).map φ).length ≤ (vertsF L).length :=
    (List.toFinset_card_of_nodup himg_nd).symm.trans_le
      ((Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))).trans
        (List.toFinset_card_le (vertsF L)))
  rw [List.length_map, List.length_range] at hlen
  have := ht10.2
  omega

private theorem embeds_vCount_lt_16 {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (ht : tameTightS7_fgraph L)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (v : ℕ) :
    (vCountFinalsAux v P.finals 0 0 0 0).t < 16 ∧
    (vCountFinalsAux v P.finals 0 0 0 0).q < 16 ∧
    (vCountFinalsAux v P.finals 0 0 0 0).r5 < 16 ∧
    (vCountFinalsAux v P.finals 0 0 0 0).r6 < 16 := by
  by_cases hv : v < P.nv
  · have hdeg := ht.2.2.2.1 (φ v) (mem_vertsF_of_lt_nv hemb hv)
    have hsplit := facesAtF_perm_split hUniq hemb hv
    have hpl_le : (P.finals.filter fun f => decide (v ∈ f)).length ≤ (facesAtF L (φ v)).length := by
      have hlen := hsplit.length_eq
      rw [List.length_append, List.length_map] at hlen
      omega
    have hfilt_le : ∀ k, (P.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length ≤
        (P.finals.filter fun f => decide (v ∈ f)).length := by
      intro k
      have : ∀ (l : List (List ℕ)), (l.filter fun f => decide (v ∈ f ∧ f.length = k)).length ≤
          (l.filter fun f => decide (v ∈ f)).length := by
        intro l; induction l with
        | nil => simp
        | cons a rest ih =>
          simp only [List.filter_cons]
          by_cases h1 : v ∈ a <;> by_cases h2 : a.length = k <;>
            simp only [h1, h2, and_self, and_false, false_and, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact this P.finals
    rw [vCountFinalsAux_eq]; simp only [Nat.zero_add]
    have h3 := hfilt_le 3; have h4 := hfilt_le 4; have h5 := hfilt_le 5; have h6 := hfilt_le 6
    unfold degF at hdeg
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have hzero : ∀ k, (P.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length = 0 := by
      intro k; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro f hf hmem
      exact hv (hemb.finals_verts f hf v (of_decide_eq_true hmem).1)
    rw [vCountFinalsAux_eq]; simp only [Nat.zero_add, hzero]; omega

private theorem minVWeightTQFast_le_tgt (q d : ℕ) : minVWeightTQFast q d ≤ 15410 := by
  match q with
  | 0 | 1 | 2 | 3 => simp only [minVWeightTQFast]; repeat (split <;> try omega)
  | _ + 4 => simp [minVWeightTQFast]

private theorem minVWeightTQFast_mono (q : ℕ) {d1 d2 : ℕ} (hle : d1 ≤ d2) :
    minVWeightTQFast q d1 ≤ minVWeightTQFast q d2 := by
  match q with
  | 0 =>
    simp only [minVWeightTQFast]
    by_cases h1 : d1 ≤ 5 <;> by_cases h2 : d2 ≤ 5 <;>
      by_cases e1 : d1 = 6 <;> by_cases e2 : d2 = 6 <;>
      simp [Nat.ble_eq, Nat.beq_eq, h1, h2, e1, e2] <;> omega
  | 1 =>
    simp only [minVWeightTQFast]
    by_cases h1 : d1 ≤ 4 <;> by_cases h2 : d2 ≤ 4 <;>
      by_cases e15 : d1 = 5 <;> by_cases e25 : d2 = 5 <;>
      by_cases e16 : d1 = 6 <;> by_cases e26 : d2 = 6 <;>
      simp [Nat.ble_eq, Nat.beq_eq, h1, h2, e15, e25, e16, e26] <;> omega
  | 2 =>
    simp only [minVWeightTQFast]
    by_cases h1 : d1 ≤ 4 <;> by_cases h2 : d2 ≤ 4 <;>
      by_cases e15 : d1 = 5 <;> by_cases e25 : d2 = 5 <;>
      simp [Nat.ble_eq, Nat.beq_eq, h1, h2, e15, e25] <;> omega
  | 3 =>
    simp only [minVWeightTQFast]
    by_cases h1 : d1 ≤ 4 <;> by_cases h2 : d2 ≤ 4 <;>
      by_cases e15 : d1 = 5 <;> by_cases e25 : d2 = 5 <;>
      simp [Nat.ble_eq, Nat.beq_eq, h1, h2, e15, e25] <;> omega
  | _ + 4 => simp [minVWeightTQFast]

private theorem minVertexWeight_mono_hOcc {maxFace : ℕ} (hmax4 : maxFace ≤ 4)
    {c : VCountP} (hr5 : c.r5 = 0) (hr6 : c.r6 = 0) {h1 h2 : ℕ} (hpos : 1 ≤ h1) (hle : h1 ≤ h2)
    (nmq : Bool) :
    minVertexWeight maxFace c h1 nmq ≤ minVertexWeight maxFace c h2 nmq := by
  have h1ne : Nat.beq h1 0 = false := by cases hb : Nat.beq h1 0; rfl; have := Nat.eq_of_beq_eq_true hb; omega
  have h2ne : Nat.beq h2 0 = false := by cases hb : Nat.beq h2 0; rfl; have := Nat.eq_of_beq_eq_true hb; omega
  have hcond : (Nat.ble maxFace 4 && Nat.beq c.r5 0 && Nat.beq c.r6 0) = true := by
    simp [Nat.ble_eq, Nat.beq_eq, hmax4, hr5, hr6]
  unfold minVertexWeight; dsimp only
  by_cases h2gt : 7 < c.t + c.q + c.r5 + c.r6 + h2
  · simp only [Nat.blt_eq.mpr h2gt, ↓reduceIte]
    split
    · exact le_refl _
    · simp only [h1ne, hcond, Bool.false_eq_true, ↓reduceIte]
      exact minVWeightTQFast_le_tgt _ _
  · have h1gt : ¬ (7 < c.t + c.q + c.r5 + c.r6 + h1) := by omega
    have h1f : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + h1) = false := by
      cases hb : Nat.blt 7 _; rfl; exact absurd (Nat.blt_eq.mp hb) h1gt
    have h2f : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + h2) = false := by
      cases hb : Nat.blt 7 _; rfl; exact absurd (Nat.blt_eq.mp hb) h2gt
    simp only [h1f, h2f, h1ne, h2ne, hcond, Bool.false_eq_true, ↓reduceIte]
    exact minVWeightTQFast_mono c.q (by omega)

/-! ### GMP Farkas Soundness (`pruneFarkasGmpTQ_sound`) -/

private theorem buildDualGmpTQ_eq_pack (duals : List (ℕ × ℕ)) (acc : ℕ)
    (hduals : ∀ e ∈ duals, e.1 < 16) :
    buildDualGmpTQ duals acc =
      acc + pack16Val (fun v => ((duals.filter fun e => decide (e.1 = v)).map Prod.snd).sum) 16 := by
  induction duals generalizing acc with
  | nil =>
    have hp0 : pack16Val (fun _ => 0) 16 = 0 := by decide
    simp [buildDualGmpTQ, hp0]
  | cons e rest ih =>
    rcases e with ⟨v, y⟩
    have hv16 : v < 16 := hduals (v, y) List.mem_cons_self
    have hrest := fun x hx => hduals x (List.mem_cons_of_mem _ hx)
    simp only [buildDualGmpTQ]
    rw [ih _ hrest, pow16v_eq]
    have hfn : (fun w => (((v, y) :: rest).filter (fun e => decide (e.1 = w))).map Prod.snd |>.sum) =
        (fun w => if w = v then ((rest.filter (fun e => decide (e.1 = w))).map Prod.snd |>.sum) + y
                  else ((rest.filter (fun e => decide (e.1 = w))).map Prod.snd |>.sum)) := by
      funext w
      by_cases hvw : w = v
      · subst hvw; simp; omega
      · have hne : v ≠ w := Ne.symm hvw
        simp [hvw, hne]
    rw [hfn, pack16Val_add_single hv16]
    ring

private theorem dualSumOnList_eq_sum_nodup {f : List ℕ} (hnd : f.Nodup) (duals : List (ℕ × ℕ)) (acc : ℕ) :
    dualSumOnList f duals acc =
      acc + (f.map fun v => ((duals.filter fun e => decide (e.1 = v)).map Prod.snd).sum).sum := by
  induction duals generalizing acc with
  | nil =>
    have h0 : ∀ l : List ℕ, (l.map fun _ => 0).sum = 0 := fun l => by induction l <;> simp [*]
    simp [dualSumOnList, h0]
  | cons e rest ih =>
    rcases e with ⟨v, y⟩
    simp only [dualSumOnList]
    have hstep : ∀ (l : List ℕ), l.Nodup →
        (l.map fun w => ((((v, y) :: rest).filter fun e => decide (e.1 = w)).map Prod.snd).sum).sum =
        (l.map fun w => ((rest.filter fun e => decide (e.1 = w)).map Prod.snd).sum).sum +
        if v ∈ l then y else 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons a tl ihtl =>
        rw [List.nodup_cons] at hl
        rw [List.map_cons, List.sum_cons, ihtl hl.2, List.map_cons, List.sum_cons]
        by_cases hva : v = a
        · subst hva
          have hmem : v ∈ v :: tl := List.mem_cons_self
          rw [if_pos hmem, if_neg hl.1]
          have hf1 : List.filter (fun e : ℕ × ℕ => decide (e.1 = v)) ((v, y) :: rest) =
              (v, y) :: List.filter (fun e : ℕ × ℕ => decide (e.1 = v)) rest := by
            simp [List.filter_cons]
          rw [hf1, List.map_cons, List.sum_cons]; omega
        · have hf0 : List.filter (fun e : ℕ × ℕ => decide (e.1 = a)) ((v, y) :: rest) =
              List.filter (fun e : ℕ × ℕ => decide (e.1 = a)) rest := by
            simp [List.filter_cons, hva]
          rw [hf0]
          by_cases hvtl : v ∈ tl
          · rw [if_pos (List.mem_cons_of_mem _ hvtl), if_pos hvtl]; omega
          · have hnc : v ∉ a :: tl := fun h => by rcases List.mem_cons.mp h with rfl | h2; exact hva rfl; exact hvtl h2
            rw [if_neg hnc, if_neg hvtl]; omega
    by_cases hv : v ∈ f
    · rw [if_pos ((natContains_eq v f).mpr hv), ih, hstep f hnd, if_pos hv]; omega
    · have hvf : natContains v f = false := by
        cases hb : natContains v f; rfl; exact absurd ((natContains_eq v f).mp hb) hv
      rw [if_neg (by simp [hvf]), ih, hstep f hnd, if_neg hv]; omega

private theorem unpackMaskDuals_bounds (v0 fuel mask : ℕ) :
    (unpackMaskDuals v0 fuel mask).length ≤ fuel ∧
    ∀ e ∈ unpackMaskDuals v0 fuel mask, v0 ≤ e.1 ∧ e.1 < v0 + fuel ∧ e.2 = 1 := by
  induction fuel generalizing v0 mask with
  | zero => simp [unpackMaskDuals]
  | succ k ih =>
    simp only [unpackMaskDuals]
    split
    · simp
    · split
      · obtain ⟨hl, hall⟩ := ih (v0 + 1) (Nat.div mask 2)
        refine ⟨by simp; omega, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hr
        · exact ⟨le_refl _, by omega, rfl⟩
        · have := hall e hr; exact ⟨by omega, by omega, this.2.2⟩
      · obtain ⟨hl, hall⟩ := ih (v0 + 1) (Nat.div mask 2)
        exact ⟨by omega, fun e he => by have := hall e he; exact ⟨by omega, by omega, this.2.2⟩⟩

private theorem unpackSmallDuals_bounds (fuel code : ℕ) :
    (unpackSmallDuals fuel code).length ≤ fuel ∧
    ∀ e ∈ unpackSmallDuals fuel code, e.1 < 16 ∧ e.2 < 256 := by
  induction fuel generalizing code with
  | zero => simp [unpackSmallDuals]
  | succ k ih =>
    simp only [unpackSmallDuals]
    split
    · simp
    · obtain ⟨hl, hall⟩ := ih (Nat.div code 4096)
      refine ⟨by simp; omega, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hr
      · constructor
        · change (code % 4096) % 16 < 16; omega
        · change (code % 4096) / 16 < 256; omega
      · exact hall e hr

private theorem sum_filter_le_len_mul {duals : List (ℕ × ℕ)} {B : ℕ}
    (hb : ∀ e ∈ duals, e.2 ≤ B) (v : ℕ) :
    ((duals.filter fun e => decide (e.1 = v)).map Prod.snd).sum ≤ duals.length * B := by
  induction duals with
  | nil => simp
  | cons e rest ih =>
    have hre := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have he := hb e List.mem_cons_self
    simp only [List.filter_cons, List.length_cons]
    split <;> simp <;> nlinarith

private theorem pruneFarkasGmpTQ_sound {maxFace : ℕ} (hmax4 : maxFace ≤ 4) {P : PeelState}
    {D : ℕ} {duals : List (ℕ × ℕ)}
    (hd_lt : ∀ e ∈ duals, e.1 < 16)
    (hd_sum : ∀ v < 16, ((duals.filter fun e => decide (e.1 = v)).map Prod.snd).sum < 65536)
    (hpr : pruneFarkasGmpTQ maxFace P D duals = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  have hnv15 : P.nv ≤ 15 := embeds_nv_le_15 hemb ht.2.1
  have hfs_props : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16 := by
    intro f hf
    have hFL := (faceOfFinal_spec hemb hf).1
    have hlen := length_faceOfFinal hemb hf
    have h9 := ht.1 _ hFL
    exact ⟨by omega, by omega, hemb.finals_nodup f hf, fun x hx => by have := hemb.finals_verts f hf x hx; omega⟩
  have hfs_le4 : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 4 := by
    intro f hf
    have hFL := (faceOfFinal_spec hemb hf).1
    have hlen := length_faceOfFinal hemb hf
    have h9 := ht.1 _ hFL
    have hm := hmaxF _ hFL
    omega
  have hscan := scanFinalsGmp_eq hfs_props (fun v _ => embeds_vCount_lt_16 hUniq ht hemb v)
  have heq_farkas : pruneFarkasGmpTQ maxFace P D duals = pruneFarkas maxFace P D duals := by
    unfold pruneFarkasGmpTQ pruneFarkas
    split
    · rfl
    · simp only [hscan.1]
      have hsum_eq : ∀ (ds : List (ℕ × ℕ)) (acc : ℕ),
          sumDualRhsGmpTQ maxFace P (Nat.ble squanderTarget (faceSqSum P.finals + 2058)) (scanFinalsGmp P.finals 0 0).2 ds acc =
          sumDualRhs maxFace P (Nat.ble squanderTarget (faceSqSum P.finals + 2058)) ds acc := by
        intro ds; induction ds with
        | nil => intro _; rfl
        | cons e rest ih =>
          intro acc; rcases e with ⟨v, y⟩
          simp only [sumDualRhsGmpTQ, sumDualRhs]
          by_cases hv : Nat.ble P.nv v = true
          · rw [if_pos hv, if_pos hv]
          · rw [if_neg hv, if_neg hv]
            have hvlt : v < P.nv := by
              by_contra hge; exact hv (Nat.ble_eq.mpr (by omega))
            rw [hscan.2 v (by omega)]
            exact ih _
      rw [hsum_eq duals 0]
      cases sumDualRhs maxFace P (Nat.ble squanderTarget (faceSqSum P.finals + 2058)) duals 0 with
      | none => rfl
      | some rhs0 =>
        dsimp only
        have hdual_pack := buildDualGmpTQ_eq_pack duals 0 hd_lt
        rw [Nat.zero_add] at hdual_pack
        have hfin_eq : ∀ (fs : List (List ℕ)) (acc : ℕ),
            (∀ f ∈ fs, 3 ≤ f.length ∧ f.length ≤ 4 ∧ f.Nodup ∧ ∀ x ∈ f, x < 16) →
            checkFinalsDualGmpTQ D (buildDualGmpTQ duals 0) fs acc =
            checkFinalsDual D duals fs acc := by
          intro fs; induction fs with
          | nil => intro _ _; rfl
          | cons f rest ih =>
            intro acc hfa
            have ⟨hlo, hhi, hnd, hlt⟩ := hfa f List.mem_cons_self
            have hre := fun g hg => hfa g (List.mem_cons_of_mem _ hg)
            match f with
            | [a, b, c] =>
              simp only [checkFinalsDualGmpTQ, checkFinalsDual, listLenAux, squanderFaceFast, Nat.mul_zero, Nat.add_zero]
              rw [hdual_pack, getDual16_pack16Val (hlt a (by simp)) hd_sum,
                  getDual16_pack16Val (hlt b (by simp)) hd_sum,
                  getDual16_pack16Val (hlt c (by simp)) hd_sum]
              have hcs : dualSumOnList [a, b, c] duals 0 =
                  ((duals.filter fun e => decide (e.1 = a)).map Prod.snd).sum +
                  ((duals.filter fun e => decide (e.1 = b)).map Prod.snd).sum +
                  ((duals.filter fun e => decide (e.1 = c)).map Prod.snd).sum := by
                rw [dualSumOnList_eq_sum_nodup hnd]; simp; omega
              rw [hcs, ← hdual_pack]
              split
              · rfl
              · exact ih _ hre
            | [a, b, c, d] =>
              simp only [checkFinalsDualGmpTQ, checkFinalsDual, listLenAux, squanderFaceFast]
              rw [hdual_pack, getDual16_pack16Val (hlt a (by simp)) hd_sum,
                  getDual16_pack16Val (hlt b (by simp)) hd_sum,
                  getDual16_pack16Val (hlt c (by simp)) hd_sum,
                  getDual16_pack16Val (hlt d (by simp)) hd_sum]
              have hcs : dualSumOnList [a, b, c, d] duals 0 =
                  ((duals.filter fun e => decide (e.1 = a)).map Prod.snd).sum +
                  ((duals.filter fun e => decide (e.1 = b)).map Prod.snd).sum +
                  ((duals.filter fun e => decide (e.1 = c)).map Prod.snd).sum +
                  ((duals.filter fun e => decide (e.1 = d)).map Prod.snd).sum := by
                rw [dualSumOnList_eq_sum_nodup hnd]; simp; omega
              rw [hcs, ← hdual_pack]
              split
              · rfl
              · exact ih _ hre
            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ =>
              simp at hlo hhi; try omega
        rw [hfin_eq P.finals rhs0 (fun f hf => ⟨(hfs_le4 f hf).1, (hfs_le4 f hf).2, (hfs_props f hf).2.2.1, (hfs_props f hf).2.2.2⟩)]
  rw [heq_farkas] at hpr
  exact pruneFarkas_sound hmax4 hpr hUniq hGN hRest ht hmaxF hemb

/-! ### Pre-Pruning Stack Invariant (`pushSpecsPrePruned_stack`) -/

private theorem pushSpecsPrePruned_stack {maxFace : ℕ} {arch : List (List (List ℕ))}
    {P : PeelState} {C : List ℕ} {m : ℕ} {holesRest : List (List ℕ)} {c0 c1 : ℕ}
    {k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o : Bool}
    {sps : List PeelSpec} {rest : List StaticDagFrame}
    (h : StackAllDone maxFace arch
      (pushSpecsPrePruned P C m holesRest c0 c1
        k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o sps rest)) :
    StackAllDone maxFace arch rest ∧
    ∀ sp ∈ sps,
      let (lastCi, extraLen) := specInfo sp.contacts 1 0
      let k := 2 + extraLen + sp.pClose
      let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
      let c1Open := specC1Open m sp
      let killed :=
        match k with
        | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
        | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
        | _ => false
      let child := applyPeelSpecFastC P C m holesRest c0 c1 sp
      let closedBad := match child.holes with | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv | _ => false
      killed = false → closedBad = false → Certified maxFace arch child := by
  induction sps with
  | nil => exact ⟨h, fun _ hmem => nomatch hmem⟩
  | cons sp tl ih =>
    simp only [pushSpecsPrePruned] at h
    set lastCi := (specInfo sp.contacts 1 0).1
    set extraLen := (specInfo sp.contacts 1 0).2
    set k := 2 + extraLen + sp.pClose
    set c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
    set c1Open := specC1Open m sp
    set killed := match k with
      | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
      | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
      | _ => false
    by_cases hk : killed = true
    · change StackAllDone maxFace arch (if killed = true then _ else _) at h
      rw [if_pos hk] at h
      obtain ⟨hrest, htl⟩ := ih h
      refine ⟨hrest, fun sp' hmem hk' hcb' => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Bool.noConfusion (hk.symm.trans hk')
      · exact htl sp' hmem' hk' hcb'
    · change StackAllDone maxFace arch (if killed = true then _ else _) at h
      rw [if_neg hk] at h
      set child := applyPeelSpecFastC P C m holesRest c0 c1 sp
      set closedBad := match child.holes with | [] => Nat.blt child.nv 13 || Nat.blt 15 child.nv | _ => false
      by_cases hcb : closedBad = true
      · change StackAllDone maxFace arch (if closedBad = true then _ else _) at h
        rw [if_pos hcb] at h
        obtain ⟨hrest, htl⟩ := ih h
        refine ⟨hrest, fun sp' hmem hk' hcb' => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact Bool.noConfusion (hcb.symm.trans hcb')
        · exact htl sp' hmem' hk' hcb'
      · change StackAllDone maxFace arch (if closedBad = true then _ else _) at h
        rw [if_neg hcb] at h
        simp only [StackAllDone] at h
        obtain ⟨hrest, htl⟩ := ih h.2
        refine ⟨hrest, fun sp' hmem hk' hcb' => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact h.1
        · exact htl sp' hmem' hk' hcb'

private theorem prePrune_kill_absurd {maxFace : ℕ} (hmax4 : maxFace ≤ 4)
    {P : PeelState} {C : List ℕ} {m : ℕ} {holesRest : List (List ℕ)} {c0 c1 : ℕ} {sp : PeelSpec}
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ' : ℕ → ℕ}
    (hm : m = C.length) (hm3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hc0 : c0 = natGet C 0) (hc1 : c1 = natGet C 1)
    (hcs : ∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length)
    (hpw : sp.contacts.Pairwise (fun a b => a.1 < b.1))
    (hlc : (specInfo sp.contacts 1 0).1 < C.length)
    (hemb' : Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ')
    (hk_kill :
      let k := 2 + (specInfo sp.contacts 1 0).2 + sp.pClose
      let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1))
      let c1Open := specC1Open m sp
      let hRest0 := vCountHolesAux c0 holesRest 0
      let hRest1 := vCountHolesAux c1 holesRest 0
      match k with
      | 3 =>
        (Nat.blt c0 P.nv && checkPruneKnown maxFace (faceSqSum P.finals)
          ⟨(vCountFinals P c0).t + 1, (vCountFinals P c0).q, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩
          (if c0Open then hRest0 + 1 else hRest0)) ||
        (Nat.blt c1 P.nv && checkPruneKnown maxFace (faceSqSum P.finals)
          ⟨(vCountFinals P c1).t + 1, (vCountFinals P c1).q, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩
          (if c1Open then hRest1 + 1 else hRest1)) = true
      | 4 =>
        (Nat.blt c0 P.nv && checkPruneKnown maxFace (faceSqSum P.finals + 2058)
          ⟨(vCountFinals P c0).t, (vCountFinals P c0).q + 1, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩
          (if c0Open then hRest0 + 1 else hRest0)) ||
        (Nat.blt c1 P.nv && checkPruneKnown maxFace (faceSqSum P.finals + 2058)
          ⟨(vCountFinals P c1).t, (vCountFinals P c1).q + 1, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩
          (if c1Open then hRest1 + 1 else hRest1)) = true
      | _ => False) : False := by
  set child := applyPeelSpecFastC P C m holesRest c0 c1 sp
  obtain ⟨nf, hfin, hnflen, hc0_nf, hc1_nf⟩ := applyPeelSpecFastC_newFace_props P C m holesRest c0 c1 sp
  have hnv_le : P.nv ≤ child.nv := by
    have haux : ∀ (cs : List (ℕ × ℕ)) (lc nv : ℕ) (fa : List ℕ) (ha : List (List ℕ)),
        nv ≤ (applyContactsFast C cs lc nv fa ha).2.1 := by
      intro cs; induction cs with
      | nil => intro _ _ _ _; exact le_refl _
      | cons cp rest ih =>
        intro lc nv fa ha; rcases cp with ⟨ci, p⟩
        simp only [applyContactsFast]
        exact Nat.le_trans (Nat.le_add_right nv p) (ih ci (nv + p) _ _)
    have := haux sp.contacts 1 P.nv [c0, c1] []
    show P.nv ≤ (applyContactsFast C sp.contacts 1 P.nv [c0, c1] []).2.1 + sp.pClose
    omega
  have hr56_zero : ∀ v, (vCountFinals child v).r5 = 0 ∧ (vCountFinals child v).r6 = 0 := by
    intro v
    have hfl : ∀ f ∈ child.finals, f.length ≤ 4 := fun f hf => by
      have hFL := (faceOfFinal_spec hemb' hf).1
      have hle := length_faceOfFinal hemb' hf
      have := hmaxF _ hFL; omega
    have hz : ∀ k, 5 ≤ k → (child.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length = 0 := by
      intro k hk; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro f hf hm; have := hfl f hf; have := (of_decide_eq_true hm).2; omega
    unfold vCountFinals; rw [vCountFinalsAux_eq]
    exact ⟨by dsimp only; rw [Nat.zero_add, hz 5 (by omega)], by dsimp only; rw [Nat.zero_add, hz 6 (by omega)]⟩
  have hkill_v : ∀ (v hCheck : ℕ),
      v < P.nv →
      (vCountHoles child v = hCheck ∨ (1 ≤ hCheck ∧ hCheck ≤ vCountHoles child v)) →
      checkPruneKnown maxFace (faceSqSum child.finals) (vCountFinals child v) hCheck = true →
      False := by
    intro v hCheck hvlt hocc hck
    apply pruneSingleV_sound hmax4 (P := child) (v := v) _ hUniq hGN hRest ht hmaxF hemb'
    unfold pruneSingleV
    rw [singleVScanFinals_eq]
    have hnb : Nat.ble child.nv v = false := by
      cases hb : Nat.ble child.nv v; rfl; have := Nat.ble_eq.mp hb; omega
    rw [if_neg (by simp [hnb])]
    dsimp only
    unfold checkPruneKnown at hck
    have hck_le := Nat.ble_eq.mp hck
    apply Nat.ble_eq.mpr
    have hmono : minVertexWeight maxFace (vCountFinals child v) hCheck
        (Nat.ble squanderTarget (faceSqSum child.finals + 2058)) ≤
        minVertexWeight maxFace (vCountFinals child v) (vCountHoles child v)
        (Nat.ble squanderTarget (faceSqSum child.finals + 2058)) := by
      rcases hocc with heq | ⟨hpos, hle⟩
      · rw [heq]
      · exact minVertexWeight_mono_hOcc hmax4 (hr56_zero v).1 (hr56_zero v).2 hpos hle _
    exact le_trans hck_le (Nat.add_le_add_left hmono _)
  have hc0_occ : ∀ (hopen : Bool),
      hopen = !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) →
      c0 < P.nv →
      vCountHoles child c0 = (if hopen then vCountHolesAux c0 holesRest 0 + 1 else vCountHolesAux c0 holesRest 0) ∨
      (1 ≤ (if hopen then vCountHolesAux c0 holesRest 0 + 1 else vCountHolesAux c0 holesRest 0) ∧
       (if hopen then vCountHolesAux c0 holesRest 0 + 1 else vCountHolesAux c0 holesRest 0) ≤ vCountHoles child c0) := by
    intro hopen hh hc0lt
    cases hopen with
    | true =>
      right
      refine ⟨by simp, ?_⟩
      have hge := applyPeelSpecFastC_c0_hOcc_ge P C m holesRest c0 c1 sp hm (by omega) hc0 hlc
      dsimp only at hge
      rw [← hh] at hge
      simpa using hge
    | false =>
      left
      have hcl : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) = true := by
        cases hb : (Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1))
        · rw [hb] at hh; simp at hh
        · rfl
      simpa using applyPeelSpecFastC_c0_hOcc_eq_of_closed P C m holesRest c0 c1 sp hm (by omega) hnd hc0 hc0lt hcs hpw hcl
  have hc1_occ : ∀ (hopen : Bool),
      hopen = specC1Open m sp →
      c1 < P.nv →
      vCountHoles child c1 = (if hopen then vCountHolesAux c1 holesRest 0 + 1 else vCountHolesAux c1 holesRest 0) ∨
      (1 ≤ (if hopen then vCountHolesAux c1 holesRest 0 + 1 else vCountHolesAux c1 holesRest 0) ∧
       (if hopen then vCountHolesAux c1 holesRest 0 + 1 else vCountHolesAux c1 holesRest 0) ≤ vCountHoles child c1) := by
    intro hopen hh hc1lt
    cases hopen with
    | true =>
      right
      refine ⟨by simp, ?_⟩
      have hge := applyPeelSpecFastC_c1_hOcc_ge P C m holesRest c0 c1 sp hm (by omega) hc1
        (fun ci p rest hcons => by
          have := hcs (ci, p) (hcons ▸ List.mem_cons_self); omega)
      rw [← hh] at hge
      simpa using hge
    | false =>
      left
      simpa using applyPeelSpecFastC_c1_hOcc_eq_of_closed P C m holesRest c0 c1 sp hm hm3 hnd hc1 hc1lt hcs hpw hh.symm
  dsimp only at hk_kill
  generalize hk_eq : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose = k at hk_kill hnflen
  match k with
  | 3 =>
    have hfsq3 : faceSqSum child.finals = faceSqSum P.finals := by
      rw [hfin, faceSqSum_cons_len_s, listLenAux_eq, Nat.zero_add, hnflen]; rfl
    have hc0_v : vCountFinals child c0 = ⟨(vCountFinals P c0).t + 1, (vCountFinals P c0).q, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩ := by
      unfold vCountFinals; rw [hfin, vCountFinals_cons_mem_len_s hc0_nf, hnflen]
      rfl
    have hc1_v : vCountFinals child c1 = ⟨(vCountFinals P c1).t + 1, (vCountFinals P c1).q, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩ := by
      unfold vCountFinals; rw [hfin, vCountFinals_cons_mem_len_s hc1_nf, hnflen]
      rfl
    rcases Bool.or_eq_true_iff.mp hk_kill with h0 | h1
    · obtain ⟨h0a, h0b⟩ := Bool.and_eq_true_iff.mp h0
      have hc0lt := Nat.blt_eq.mp h0a
      exact hkill_v c0 _ hc0lt (hc0_occ _ rfl hc0lt) (by rw [hfsq3, hc0_v]; exact h0b)
    · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
      have hc1lt := Nat.blt_eq.mp h1a
      exact hkill_v c1 _ hc1lt (hc1_occ _ rfl hc1lt) (by rw [hfsq3, hc1_v]; exact h1b)
  | 4 =>
    have hfsq4 : faceSqSum child.finals = faceSqSum P.finals + 2058 := by
      rw [hfin, faceSqSum_cons_len_s, listLenAux_eq, Nat.zero_add, hnflen]; rfl
    have hc0_v : vCountFinals child c0 = ⟨(vCountFinals P c0).t, (vCountFinals P c0).q + 1, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩ := by
      unfold vCountFinals; rw [hfin, vCountFinals_cons_mem_len_s hc0_nf, hnflen]
      rfl
    have hc1_v : vCountFinals child c1 = ⟨(vCountFinals P c1).t, (vCountFinals P c1).q + 1, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩ := by
      unfold vCountFinals; rw [hfin, vCountFinals_cons_mem_len_s hc1_nf, hnflen]
      rfl
    rcases Bool.or_eq_true_iff.mp hk_kill with h0 | h1
    · obtain ⟨h0a, h0b⟩ := Bool.and_eq_true_iff.mp h0
      have hc0lt := Nat.blt_eq.mp h0a
      exact hkill_v c0 _ hc0lt (hc0_occ _ rfl hc0lt) (by rw [hfsq4, hc0_v]; exact h0b)
    · obtain ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
      have hc1lt := Nat.blt_eq.mp h1a
      exact hkill_v c1 _ hc1lt (hc1_occ _ rfl hc1lt) (by rw [hfsq4, hc1_v]; exact h1b)
  | 0 | 1 | 2 | _ + 5 => exact False.elim hk_kill

private theorem drainCommits_sound {maxFace : ℕ} {arch : List (List (List ℕ))}
    {st : List StaticDagFrame} {tbl : StaticCertMap}
    (htbl : AllCertTable maxFace arch tbl)
    (hrest : AllCertTable maxFace arch (drainCommits st tbl).2 →
      StackAllDone maxFace arch (drainCommits st tbl).1) :
    StackAllDone maxFace arch st := by
  induction st generalizing tbl with
  | nil => exact trivial
  | cons fr rest ih =>
    cases fr with
    | todo P => exact hrest htbl
    | commit slot P =>
      intro hP
      have htbl' : AllCertTable maxFace arch (tbl.set slot P) := by
        intro s Q hget
        rcases StaticCertMap.get_set_mem hget with rfl | hold
        · exact hP
        · exact htbl s Q hold
      exact ih htbl' hrest

private theorem checkPackedStaticStep_sound
    {maxFace : ℕ} {arch : ArchTree} {archDepth : ℕ}
    {w : ℕ} {P : PeelState} {rest : List StaticDagFrame} {tbl : StaticCertMap}
    {cont : List StaticDagFrame → StaticCertMap → Bool}
    (htbl : AllCertTable maxFace (arch.toListAux []) tbl)
    (hcont : ∀ st' tbl', AllCertTable maxFace (arch.toListAux []) tbl' →
      cont st' tbl' = true → StackAllDone maxFace (arch.toListAux []) st')
    (hok : checkPackedStaticStep maxFace arch archDepth w P rest tbl cont = true) :
    Certified maxFace (arch.toListAux []) P ∧ StackAllDone maxFace (arch.toListAux []) rest := by
  unfold checkPackedStaticStep at hok
  dsimp only at hok
  -- Case split on `tag = Nat.mod w 8`
  split at hok
  · -- tag = 0: split without commit
    split at hok
    · rename_i hidx_b
      have hidx : Nat.mod (Nat.div w 8) 16 < P.holes.length := by
        have := Nat.blt_eq.mp hidx_b; simpa [listLenAux_eq] using this
      obtain ⟨hsuccs, hrest⟩ := pushTodos_sound (hcont _ _ htbl hok)
      refine ⟨fun hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb => ?_, hrest⟩
      obtain ⟨P', hP'_mem, φ', hemb'⟩ := staticPeel_step_eff hmax4 hUniq hGN hRest ht hmaxF hemb hidx
      rw [← staticPeelSuccsFast_eq] at hP'_mem
      exact hsuccs P' hP'_mem hmax4 L hL hUniq hGN hRest ht hmaxF φ' hemb'
    · exact Bool.noConfusion hok
  · split at hok
    · -- tag = 1: split with commit (v3.1 pre-build c0/c1 pruning + GMP adjacency + effMaxF clamping)
      split at hok
      · rename_i hidx_b
        set hi := Nat.mod (Nat.div w 8) 16
        set rot := Nat.mod (Nat.div (Nat.div w 8) 16) 16
        set slot := Nat.div (Nat.div w 8) 256
        have hidx : hi < P.holes.length := by
          have := Nat.blt_eq.mp hidx_b; simpa [listLenAux_eq] using this
        set h0 := match listGetOpt P.holes hi with | some h => h | none => []
        set C := rotateFast h0 rot
        set m := listLenAux C 0
        set c0 := natGet C 0
        set c1 := natGet C 1
        set holesRest := eraseIdxFast P.holes hi
        rw [twoVScanFinals_eq] at hok
        dsimp only at hok
        have hfsq_def : faceSqSumAux P.finals 0 = faceSqSum P.finals := rfl
        have hvc0_def : ∀ v, vCountFinalsAux v P.finals 0 0 0 0 = vCountFinals P v := fun _ => rfl
        rw [hfsq_def, hvc0_def, hvc0_def] at hok
        set effMaxF := if Nat.ble 4 maxFace && Nat.ble squanderTarget (faceSqSum P.finals + 2058) then 3 else maxFace
        have heff_eq : effMaxF = effSplitMaxFace maxFace P := rfl
        set c0Ok := Nat.blt c0 P.nv
        set c1Ok := Nat.blt c1 P.nv
        set hRest0 := vCountHolesAux c0 holesRest 0
        set hRest1 := vCountHolesAux c1 holesRest 0
        set k3_0c := c0Ok && checkPruneKnown maxFace (faceSqSum P.finals) ⟨(vCountFinals P c0).t + 1, (vCountFinals P c0).q, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩ hRest0
        set k3_0o := c0Ok && checkPruneKnown maxFace (faceSqSum P.finals) ⟨(vCountFinals P c0).t + 1, (vCountFinals P c0).q, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩ (hRest0 + 1)
        set k3_1c := c1Ok && checkPruneKnown maxFace (faceSqSum P.finals) ⟨(vCountFinals P c1).t + 1, (vCountFinals P c1).q, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩ hRest1
        set k3_1o := c1Ok && checkPruneKnown maxFace (faceSqSum P.finals) ⟨(vCountFinals P c1).t + 1, (vCountFinals P c1).q, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩ (hRest1 + 1)
        set k4_0c := if Nat.ble 4 effMaxF then c0Ok && checkPruneKnown maxFace (faceSqSum P.finals + 2058) ⟨(vCountFinals P c0).t, (vCountFinals P c0).q + 1, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩ hRest0 else false
        set k4_0o := if Nat.ble 4 effMaxF then c0Ok && checkPruneKnown maxFace (faceSqSum P.finals + 2058) ⟨(vCountFinals P c0).t, (vCountFinals P c0).q + 1, (vCountFinals P c0).r5, (vCountFinals P c0).r6⟩ (hRest0 + 1) else false
        set k4_1c := if Nat.ble 4 effMaxF then c1Ok && checkPruneKnown maxFace (faceSqSum P.finals + 2058) ⟨(vCountFinals P c1).t, (vCountFinals P c1).q + 1, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩ hRest1 else false
        set k4_1o := if Nat.ble 4 effMaxF then c1Ok && checkPruneKnown maxFace (faceSqSum P.finals + 2058) ⟨(vCountFinals P c1).t, (vCountFinals P c1).q + 1, (vCountFinals P c1).r5, (vCountFinals P c1).r6⟩ (hRest1 + 1) else false
        have hstep_prep :
            ∀ (hmax4 : maxFace ≤ 4) (L : fgraph ℕ) (hL : GoodList L)
              (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
              (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) (φ : ℕ → ℕ) (hemb : Embeds P L hL φ),
            ∃ (sp : PeelSpec) (φ' : ℕ → ℕ),
              sp ∈ validPeelSpecs effMaxF 15 P C ∧
              Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ' ∧
              m = C.length ∧ 3 ≤ C.length ∧ C.Nodup ∧
              (∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16) ∧
              (∀ x ∈ C, x < 16) ∧
              (∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length) ∧
              sp.contacts.Pairwise (fun a b => a.1 < b.1) ∧
              (specInfo sp.contacts 1 0).1 < C.length := by
          intro hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb
          obtain ⟨P', hP'_mem, φ', hemb'⟩ := staticPeel_step_eff hmax4 hUniq hGN hRest ht hmaxF hemb hidx (rot := rot)
          have h0_eq : h0 = P.holes.getD hi [] := by
            dsimp only [h0]; rw [listGetOpt_eq, List.getD_eq_getElem?_getD]; cases P.holes[hi]? <;> rfl
          have hC_eq : C = rotateList (P.holes.getD hi []) rot := by
            dsimp only [C]; rw [rotateFast_eq, h0_eq]
          have hm_eq : m = C.length := by dsimp only [m]; rw [listLenAux_eq, Nat.zero_add]
          have h0_mem : h0 ∈ P.holes := by
            rw [h0_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
          obtain ⟨hlen_h0, hnd_h0, _⟩ := hemb.holes_valid h0 h0_mem
          rw [List.length_map] at hlen_h0
          have hnd_h0' : h0.Nodup := List.Nodup.of_map φ hnd_h0
          have hC_perm : C.Perm h0 := by
            rw [hC_eq, ← h0_eq]; unfold rotateList
            have hne : (h0.length == 0) = false := by cases hh : h0.length; omega; rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact List.perm_append_comm.trans (by rw [List.take_append_drop])
          have hC_len : C.length = h0.length := hC_perm.length_eq
          have hC_nd : C.Nodup := hC_perm.nodup_iff.mpr hnd_h0'
          have hnv15 : P.nv ≤ 15 := embeds_nv_le_15 hemb ht.2.1
          have hfs_p : ∀ f ∈ P.finals, 3 ≤ f.length ∧ f.length ≤ 6 ∧ ∀ x ∈ f, x < 16 := fun f hf => by
            have hFL := (faceOfFinal_spec hemb hf).1
            have hl := length_faceOfFinal hemb hf
            have h9 := ht.1 _ hFL
            exact ⟨by omega, by omega, fun x hx => by have := hemb.finals_verts f hf x hx; omega⟩
          have hC_lt : ∀ x ∈ C, x < 16 := fun x hx => by
            have := hemb.holes_verts h0 h0_mem x (hC_perm.subset hx); omega
          unfold staticPeelSuccs at hP'_mem
          rw [← heff_eq, ← hC_eq] at hP'_mem
          obtain ⟨sp, hsp_mem, rfl⟩ := List.mem_map.mp hP'_mem
          have happ : applyPeelSpec P hi rot sp = applyPeelSpecFastC P C m holesRest c0 c1 sp := by
            exact (applyPeelSpecFastC_eq P hi rot sp).symm
          rw [happ] at hemb'
          have ⟨hcs, hpw⟩ := validPeelSpecsAux_contacts_pw hsp_mem
          have hlc := (validPeelSpecsAux_contacts_bounds hsp_mem (by omega)).1
          exact ⟨sp, φ', hsp_mem, hemb', hm_eq, by omega, hC_nd, hfs_p, hC_lt,
            fun c hc => by have := hcs c hc; omega, hpw, by omega⟩
        have hkill_of_k : ∀ {L : fgraph ℕ} {hL : GoodList L} (hmax4 : maxFace ≤ 4)
            (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
            (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ' : ℕ → ℕ} {sp : PeelSpec},
            m = C.length → 3 ≤ C.length → C.Nodup →
            (∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length) →
            sp.contacts.Pairwise (fun a b => a.1 < b.1) →
            (specInfo sp.contacts 1 0).1 < C.length →
            Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ' →
            (let lastCi := (specInfo sp.contacts 1 0).1
             let k := 2 + (specInfo sp.contacts 1 0).2 + sp.pClose
             let c0Open := !(Nat.beq sp.pClose 0 && Nat.beq m (lastCi + 1))
             let c1Open := specC1Open m sp
             match k with
             | 3 => (if c0Open then k3_0o else k3_0c) || (if c1Open then k3_1o else k3_1c)
             | 4 => (if c0Open then k4_0o else k4_0c) || (if c1Open then k4_1o else k4_1c)
             | _ => false) = true → False := by
          intro L hL hmax4 hUniq hGN hRest ht hmaxF φ' sp hm_eq hm3 hnd hcs hpw hlc hemb' hkilled
          apply prePrune_kill_absurd hmax4 hUniq hGN hRest ht hmaxF hm_eq hm3 hnd rfl rfl hcs hpw hlc hemb'
          dsimp only at hkilled ⊢
          generalize hk_eq : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose = k at hkilled ⊢
          match k with
          | 3 =>
            cases hc0o : !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) <;>
              cases hc1o : specC1Open m sp <;>
              simpa [hc0o, hc1o, k3_0c, k3_0o, k3_1c, k3_1o, c0Ok, c1Ok, hRest0, hRest1] using hkilled
          | 4 =>
            by_cases h4e : Nat.ble 4 effMaxF = true
            · cases hc0o : !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) <;>
                cases hc1o : specC1Open m sp <;>
                simpa [hc0o, hc1o, k4_0c, k4_0o, k4_1c, k4_1o, c0Ok, c1Ok, hRest0, hRest1, h4e] using hkilled
            · simp [k4_0c, k4_0o, k4_1c, k4_1o, h4e] at hkilled
          | 0 | 1 | 2 | _ + 5 => exact Bool.noConfusion hkilled
        have hkill4_of_all : ∀ {L : fgraph ℕ} {hL : GoodList L} (hmax4 : maxFace ≤ 4)
            (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
            (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ' : ℕ → ℕ} {sp : PeelSpec},
            m = C.length → 3 ≤ C.length → C.Nodup →
            (∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length) →
            sp.contacts.Pairwise (fun a b => a.1 < b.1) →
            (specInfo sp.contacts 1 0).1 < C.length →
            Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ' →
            2 + (specInfo sp.contacts 1 0).2 + sp.pClose = 4 →
            ((k4_0c && k4_0o) || (k4_1c && k4_1o)) = true → False := by
          intro L hL hmax4 hUniq hGN hRest ht hmaxF φ' sp hm_eq hm3 hnd hcs hpw hlc hemb' hk4 hall
          apply hkill_of_k hmax4 hUniq hGN hRest ht hmaxF hm_eq hm3 hnd hcs hpw hlc hemb'
          dsimp only; rw [hk4]
          rcases Bool.or_eq_true_iff.mp hall with h0 | h1
          · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h0
            cases !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) <;> simp [ha, hb]
          · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
            cases specC1Open m sp <;> simp [ha, hb]
        have hkill3_of_all : ∀ {L : fgraph ℕ} {hL : GoodList L} (hmax4 : maxFace ≤ 4)
            (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
            (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ' : ℕ → ℕ} {sp : PeelSpec},
            m = C.length → 3 ≤ C.length → C.Nodup →
            (∀ c ∈ sp.contacts, 1 < c.1 ∧ c.1 < C.length) →
            sp.contacts.Pairwise (fun a b => a.1 < b.1) →
            (specInfo sp.contacts 1 0).1 < C.length →
            Embeds (applyPeelSpecFastC P C m holesRest c0 c1 sp) L hL φ' →
            2 + (specInfo sp.contacts 1 0).2 + sp.pClose = 3 →
            ((k3_0c && k3_0o) || (k3_1c && k3_1o)) = true → False := by
          intro L hL hmax4 hUniq hGN hRest ht hmaxF φ' sp hm_eq hm3 hnd hcs hpw hlc hemb' hk3 hall
          apply hkill_of_k hmax4 hUniq hGN hRest ht hmaxF hm_eq hm3 hnd hcs hpw hlc hemb'
          dsimp only; rw [hk3]
          rcases Bool.or_eq_true_iff.mp hall with h0 | h1
          · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h0
            cases !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) <;> simp [ha, hb]
          · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h1
            cases specC1Open m sp <;> simp [ha, hb]
        -- Normalize tuple `let (k4_0c, ...)` in `hok`
        set kill4All := (k4_0c && k4_0o) || (k4_1c && k4_1o)
        set effMaxF2 := if Nat.beq effMaxF 4 && kill4All then 3 else effMaxF
        have hok' :
            (if (Nat.beq effMaxF2 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o))) = true then
              cont (.commit slot P :: rest) tbl
             else
              cont (pushSpecsPrePruned P C m holesRest c0 c1
                k3_0c k3_0o k3_1c k3_1o k4_0c k4_0o k4_1c k4_1o
                (validSpecsGmp effMaxF2 15 P.nv (buildAdjGmp P.finals 0) C m effMaxF2 1 2 0 [])
                (.commit slot P :: rest)) tbl) = true := by
          by_cases h4e : Nat.ble 4 effMaxF = true
          · simp only [effMaxF2, kill4All, k4_0c, k4_0o, k4_1c, k4_1o, h4e, ↓reduceIte]
            simp only [h4e, ↓reduceIte] at hok
            exact hok
          · have h4f : Nat.ble 4 effMaxF = false := Bool.eq_false_iff.mpr h4e
            simp only [effMaxF2, kill4All, k4_0c, k4_0o, k4_1c, k4_1o, h4f, Bool.false_eq_true, ↓reduceIte]
            simp only [h4f, Bool.false_eq_true, ↓reduceIte] at hok
            exact hok
        clear hok
        by_cases hkill3 : (Nat.beq effMaxF2 3 && ((k3_0c && k3_0o) || (k3_1c && k3_1o))) = true
        · rw [if_pos hkill3] at hok'
          have hcommit : Certified maxFace (arch.toListAux []) P → StackAllDone maxFace (arch.toListAux []) rest :=
            hcont _ _ htbl hok'
          have hP : Certified maxFace (arch.toListAux []) P := by
            intro hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb
            exfalso
            obtain ⟨sp, φ', hsp_mem, hemb', hm_eq, hm3, hnd, _, _, hcs, hpw, hlc⟩ :=
              hstep_prep hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb
            obtain ⟨nf, hfin, hnflen, _, _⟩ := applyPeelSpecFastC_newFace_props P C m holesRest c0 c1 sp
            have hFL := (faceOfFinal_spec hemb' (by rw [hfin]; exact List.mem_cons_self)).1
            have hnf_le := length_faceOfFinal hemb' (by rw [hfin]; exact List.mem_cons_self)
            have h9 := ht.1 _ hFL; have hm := hmaxF _ hFL
            obtain ⟨heff2_3, hk3all⟩ := Bool.and_eq_true_iff.mp hkill3
            have heff2_3' := Nat.eq_of_beq_eq_true heff2_3
            have hcases : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose = 3 ∨
                2 + (specInfo sp.contacts 1 0).2 + sp.pClose = 4 := by omega
            rcases hcases with hk3 | hk4
            · exact hkill3_of_all hmax4 hUniq hGN hRest ht hmaxF hm_eq hm3 hnd hcs hpw hlc hemb' hk3 hk3all
            · by_cases hcl4 : (Nat.beq effMaxF 4 && kill4All) = true
              · exact hkill4_of_all hmax4 hUniq hGN hRest ht hmaxF hm_eq hm3 hnd hcs hpw hlc hemb' hk4 (Bool.and_eq_true_iff.mp hcl4).2
              · have heff_3 : effMaxF = 3 := by dsimp only [effMaxF2] at heff2_3'; rw [if_neg hcl4] at heff2_3'; exact heff2_3'
                rw [heff_3] at hsp_mem
                have hle3 : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose ≤ 3 := by
                  have haux : ∀ {fuel lastCi curLen curFresh : ℕ} {sp' : PeelSpec},
                      sp' ∈ validPeelSpecsAux 3 15 P C C.length fuel lastCi curLen curFresh →
                      curLen + (specInfo sp'.contacts 1 0).2 + sp'.pClose ≤ 3 := by
                    intro fuel; induction fuel with
                    | zero => intro _ _ _ _ h; simp [validPeelSpecsAux] at h
                    | succ f ih =>
                      intro lc cl cf sp' hm'
                      unfold validPeelSpecsAux at hm'; dsimp only at hm'
                      rcases List.mem_append.mp hm' with hcl | hco
                      · by_cases hc1 : (decide (cl ≤ 3) && decide (P.nv + cf ≤ 15)) = true
                        · rw [if_pos hc1] at hcl
                          by_cases hmp : (if cl < 3 then 3 - cl else 0) ≤
                              (if 3 - cl ≤ 15 - (P.nv + cf) then 3 - cl else 15 - (P.nv + cf))
                          · rw [if_pos hmp] at hcl
                            simp only [List.mem_filterMap, List.mem_range] at hcl
                            rcases hcl with ⟨dp, hdp, hfm⟩
                            set minP := if cl < 3 then 3 - cl else 0
                            by_cases hne : (minP + dp == 0 && decide (lc + 1 < C.length) && hasEdge P (C.getD lc 0) (C.getD 0 0)) = true
                            · rw [if_pos hne] at hfm; cases hfm
                            · rw [if_neg hne] at hfm; simp only [Option.some.injEq] at hfm; subst hfm
                              simp only [specInfo]
                              have hcl3 : cl ≤ 3 := by
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1; exact hc1.1
                              have hminP : minP = if cl < 3 then 3 - cl else 0 := rfl
                              by_cases h3 : cl < 3
                              · simp only [if_pos h3] at hdp hminP ⊢; split at hdp <;> omega
                              · simp only [if_neg h3] at hdp hminP ⊢; split at hdp <;> omega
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
                            have hinfo : (specInfo ((lc + 1 + dci, p) :: sp2.contacts) 1 0).2 =
                                p + 1 + (specInfo sp2.contacts 1 0).2 := by
                              rw [specInfo_eq_extraLen, specInfo_eq_extraLen]; simp
                            dsimp only; rw [hinfo]; omega
                        · simp at hco
                  exact haux hsp_mem
                omega
          exact ⟨hP, hcommit hP⟩
        · rw [if_neg hkill3] at hok'
          obtain ⟨hcommit, hstack⟩ := pushSpecsPrePruned_stack (hcont _ _ htbl hok')
          have hP : Certified maxFace (arch.toListAux []) P := by
            intro hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb
            obtain ⟨sp, φ', hsp_mem, hemb', hm_eq, hm3, hnd, hfs_p, hC_lt, hcs, hpw, hlc⟩ :=
              hstep_prep hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb
            obtain ⟨nf, hfin, hnflen, _, _⟩ := applyPeelSpecFastC_newFace_props P C m holesRest c0 c1 sp
            have hFL := (faceOfFinal_spec hemb' (by rw [hfin]; exact List.mem_cons_self)).1
            have hnf_le := length_faceOfFinal hemb' (by rw [hfin]; exact List.mem_cons_self)
            have h9 := ht.1 _ hFL; have hm := hmaxF _ hFL
            have hsp_in2 : sp ∈ validPeelSpecs effMaxF2 15 P C := by
              by_cases hcl4 : (Nat.beq effMaxF 4 && kill4All) = true
              · have heff2_eq : effMaxF2 = 3 := by dsimp only [effMaxF2]; rw [if_pos hcl4]
                rw [heff2_eq]
                have hk_cases : 2 + (specInfo sp.contacts 1 0).2 + sp.pClose = 3 ∨
                    2 + (specInfo sp.contacts 1 0).2 + sp.pClose = 4 := by omega
                rcases hk_cases with hk3 | hk4
                · exact mem_validPeelSpecs_of_le (by have := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hcl4).1; omega) hsp_mem (by omega)
                · exact False.elim (hkill4_of_all hmax4 hUniq hGN hRest ht hmaxF hm_eq hm3 hnd hcs hpw hlc hemb' hk4 (Bool.and_eq_true_iff.mp hcl4).2)
              · have heff2_eq : effMaxF2 = effMaxF := by dsimp only [effMaxF2]; rw [if_neg hcl4]
                rw [heff2_eq]; exact hsp_mem
            have hsp_gmp : sp ∈ validSpecsGmp effMaxF2 15 P.nv (buildAdjGmp P.finals 0) C m effMaxF2 1 2 0 [] := by
              rw [validSpecsGmp_eq effMaxF2 15 P C m hm_eq hfs_p hC_lt effMaxF2 1 2 0 (by omega) [],
                  validPeelSpecsFast_eq, List.append_nil, hm_eq]
              exact hsp_in2
            have hcert_sp := hstack sp hsp_gmp
            dsimp only at hcert_sp
            by_cases hkilled :
                (match 2 + (specInfo sp.contacts 1 0).2 + sp.pClose with
                 | 3 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then k3_0o else k3_0c) ||
                        (if specC1Open m sp then k3_1o else k3_1c)
                 | 4 => (if !(Nat.beq sp.pClose 0 && Nat.beq m ((specInfo sp.contacts 1 0).1 + 1)) then k4_0o else k4_0c) ||
                        (if specC1Open m sp then k4_1o else k4_1c)
                 | _ => false) = true
            · exact False.elim (hkill_of_k hmax4 hUniq hGN hRest ht hmaxF hm_eq hm3 hnd hcs hpw hlc hemb' hkilled)
            · have hkf : _ = false := Bool.eq_false_iff.mpr hkilled
              by_cases hcb : (match (applyPeelSpecFastC P C m holesRest c0 c1 sp).holes with
                  | [] => Nat.blt (applyPeelSpecFastC P C m holesRest c0 c1 sp).nv 13 ||
                          Nat.blt 15 (applyPeelSpecFastC P C m holesRest c0 c1 sp).nv
                  | _ => false) = true
              · exfalso
                cases hch : (applyPeelSpecFastC P C m holesRest c0 c1 sp).holes with
                | cons _ _ => rw [hch] at hcb; exact Bool.noConfusion hcb
                | nil =>
                  rw [hch] at hcb
                  obtain ⟨_, _, hvlen⟩ := holes_nil_all_placed hUniq hRest hemb' hch
                  have h10a := ht.2.1.1; have h10b := ht.2.1.2
                  rcases Bool.or_eq_true_iff.mp hcb with h1 | h2
                  · have := Nat.blt_eq.mp h1; omega
                  · have := Nat.blt_eq.mp h2; omega
              · exact hcert_sp hkf (Bool.eq_false_iff.mpr hcb) hmax4 L hL hUniq hGN hRest ht hmaxF φ' hemb'
          exact ⟨hP, hcommit hP⟩
      · exact Bool.noConfusion hok
    · split at hok
      · -- tag = 2: sub ∈ {0, 1, 2, 3}
        split at hok
        · -- sub = 0: faceSqSum ≥ squanderTarget
          split at hok
          · rename_i hsq_b
            refine ⟨fun _ L hL hUniq _ _ ht _ φ hemb => ?_, hcont _ _ htbl hok⟩
            exfalso
            obtain ⟨wF, hadm, hw_lt⟩ := ht.2.2.2.2.2
            have hle := Nat.ble_eq.mp hsq_b
            have hpl := faceSqSum_le_placed_w hemb hadm.1
            have hpL := ((perm_L_finals_unplaced hUniq hemb).map wF).sum_eq
            rw [List.map_append, List.sum_append, List.map_map] at hpL
            simp only [Function.comp_def] at hpL
            omega
          · exact Bool.noConfusion hok
        · split at hok
          · -- sub = 1: closed nv ∉ [13, 15]
            cases hph : P.holes with
            | cons _ _ => rw [hph] at hok; exact Bool.noConfusion hok
            | nil =>
              rw [hph] at hok; dsimp only at hok
              split at hok
              · rename_i hnv_b
                refine ⟨fun _ L hL hUniq _ hRest ht _ φ hemb => ?_, hcont _ _ htbl hok⟩
                exfalso
                obtain ⟨_, _, hvlen⟩ := holes_nil_all_placed hUniq hRest hemb hph
                have h10a := ht.2.1.1
                have h10b := ht.2.1.2
                rcases Bool.or_eq_true_iff.mp hnv_b with h1 | h2
                · have := Nat.blt_eq.mp h1; omega
                · have := Nat.blt_eq.mp h2; omega
              · exact Bool.noConfusion hok
          · split at hok
            · -- sub = 2: pruneSingleV
              split at hok
              · rename_i hpr
                exact ⟨fun hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb =>
                  False.elim (pruneSingleV_sound hmax4 hpr hUniq hGN hRest ht hmaxF hemb),
                  hcont _ _ htbl hok⟩
              · exact Bool.noConfusion hok
            · -- sub = 3: prunePairV
              split at hok
              · rename_i hpr
                exact ⟨fun hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb =>
                  False.elim (prunePairV_sound hmax4 hpr hUniq hGN hRest ht hmaxF hemb),
                  hcont _ _ htbl hok⟩
              · exact Bool.noConfusion hok
      · split at hok
        · -- tag = 3: pruneFarkasGmpTQ mask
          split at hok
          · rename_i hpr
            have ⟨hlen, hall⟩ := unpackMaskDuals_bounds 0 16 (Nat.div w 8)
            exact ⟨fun hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb =>
              False.elim (pruneFarkasGmpTQ_sound hmax4
                (fun e he => by have := hall e he; omega)
                (fun v _ => by have := sum_filter_le_len_mul (B := 1) (fun e he => by rw [(hall e he).2.2]) v; omega)
                hpr hUniq hGN hRest ht hmaxF hemb),
              hcont _ _ htbl hok⟩
          · exact Bool.noConfusion hok
        · split at hok
          · -- tag = 4: pruneFarkasGmpTQ small
            split at hok
            · rename_i hpr
              have ⟨hlen, hall⟩ := unpackSmallDuals_bounds 16 (Nat.div (Nat.div w 8) 64)
              exact ⟨fun hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb =>
                False.elim (pruneFarkasGmpTQ_sound hmax4
                  (fun e he => (hall e he).1)
                  (fun v _ => by have := sum_filter_le_len_mul (B := 255) (fun e he => by have := (hall e he).2; omega) v; omega)
                  hpr hUniq hGN hRest ht hmaxF hemb),
                hcont _ _ htbl hok⟩
            · exact Bool.noConfusion hok
          · split at hok
            · -- tag = 5: pruneFarkas large
              split at hok
              · rename_i hpr
                exact ⟨fun hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb =>
                  False.elim (pruneFarkas_sound hmax4 hpr hUniq hGN hRest ht hmaxF hemb),
                  hcont _ _ htbl hok⟩
              · exact Bool.noConfusion hok
            · split at hok
              · -- tag = 6: Iso-DAG merge (`checkPeelIsoBits`, supporting BOTH `mir = false` and `mir = true`!)
                cases hget : tbl.get (Nat.mod (Nat.div (Nat.div w 8) 2) 1048576) with
                | none => rw [hget] at hok; exact Bool.noConfusion hok
                | some target =>
                  rw [hget] at hok; dsimp only at hok
                  split at hok
                  · rename_i hiso
                    have htarg : Certified maxFace (arch.toListAux []) target := htbl _ _ hget
                    refine ⟨fun hmax4 L hL hUniq hGN hRest ht hmaxF φ hemb => ?_, hcont _ _ htbl hok⟩
                    rw [checkPeelIsoBits_eq_checkPeelIso P target _ _ _ _ hemb.finals_verts hemb.holes_verts] at hiso
                    rcases embeds_of_checkPeelIso hiso hUniq hGN hemb with ⟨_, φ', hemb'⟩ | ⟨_, φ', hemb'⟩
                    · exact htarg hmax4 L hL hUniq hGN hRest ht hmaxF φ' hemb'
                    · have hmaxF_rev : ∀ F ∈ L.map List.reverse, F.length ≤ maxFace := by
                        intro F hF; obtain ⟨F0, hF0, rfl⟩ := List.mem_map.mp hF
                        simpa using hmaxF F0 hF0
                      obtain ⟨a, ha_mem, hiso_rev⟩ := htarg hmax4 (L.map List.reverse) (goodList_reverse hL)
                        (allUniq_reverse hUniq) (goodListNodesStatic_reverse hL hUniq hGN)
                        (staticIsRestricted_reverse hL hUniq hGN hRest) (tameTightS7_fgraph_reverse ht)
                        hmaxF_rev φ' hemb'
                      exact ⟨a, ha_mem, iso_fgraph_reverse_left hiso_rev⟩
                  · exact Bool.noConfusion hok
              · -- tag = 7: Archive leaf (`checkArchLeaf`, supporting BOTH `mir = false` and `mir = true`!)
                split at hok
                · rename_i hleaf
                  refine ⟨fun _ L hL hUniq _ hRest _ _ φ hemb => ?_, hcont _ _ htbl hok⟩
                  obtain ⟨a, hget, hiso⟩ := iso_fgraph_of_checkArchLeaf hleaf hUniq hRest hemb
                  exact ⟨a, archTree_getAt_mem hget, hiso⟩
                · exact Bool.noConfusion hok

private theorem checkPackedStaticLoop_sound
    {maxFace : ℕ} {arch : ArchTree} {archDepth : ℕ}
    (ps : List ℕ) :
    ∀ (st : List StaticDagFrame) (tbl : StaticCertMap),
      AllCertTable maxFace (arch.toListAux []) tbl →
      checkPackedStaticLoop maxFace arch archDepth ps st tbl = true →
      StackAllDone maxFace (arch.toListAux []) st := by
  induction ps with
  | nil =>
    intro st tbl htbl hok
    simp only [checkPackedStaticLoop] at hok
    refine drainCommits_sound htbl fun _ => ?_
    cases hdr : drainCommits st tbl with
    | mk st' tbl' =>
      rw [hdr] at hok
      cases st' with
      | nil => exact trivial
      | cons _ _ => exact Bool.noConfusion hok
  | cons w ws ih =>
    intro st tbl htbl hok
    cases st with
    | nil => simp [checkPackedStaticLoop] at hok
    | cons fr rest =>
      cases fr with
      | todo P =>
        simp only [checkPackedStaticLoop] at hok
        exact checkPackedStaticStep_sound htbl (ih) hok
      | commit slot P =>
        simp only [checkPackedStaticLoop] at hok
        refine drainCommits_sound (st := .commit slot P :: rest) htbl fun htbl' => ?_
        simp only [drainCommits] at htbl' ⊢
        cases hdr : drainCommits rest (tbl.set slot P) with
        | mk st' tbl' =>
          rw [hdr] at hok htbl'
          cases st' with
          | nil => exact Bool.noConfusion hok
          | cons fr' rest' =>
            cases fr' with
            | todo Q => exact checkPackedStaticStep_sound htbl' (ih) hok
            | commit _ _ => exact Bool.noConfusion hok

/-- **Main Pure-Kernel Certificate Soundness Theorem (`checkPackedStaticDag_sound`)**:
If every seed entry in `seeds` is `Certified` and `checkPackedStaticDag` returns `true`
(verified by `decide +kernel`), then `root` is `Certified`! -/
theorem checkPackedStaticDag_sound
    {maxFace : ℕ} {arch : ArchTree} {archDepth : ℕ}
    {seeds : List (ℕ × PeelState)} {root : PeelState} {ps : List ℕ}
    (hseeds : ∀ e ∈ seeds, Certified maxFace (arch.toListAux []) e.2)
    (hok : checkPackedStaticDag maxFace arch archDepth seeds root ps = true) :
    Certified maxFace (arch.toListAux []) root := by
  have htbl : AllCertTable maxFace (arch.toListAux []) (StaticCertMap.ofList seeds) := by
    intro slot Q hget
    obtain ⟨e, he, rfl⟩ := StaticCertMap.get_ofList_mem hget
    exact hseeds e he
  exact (checkPackedStaticLoop_sound ps [.todo root] (StaticCertMap.ofList seeds) htbl hok).1

/-- Term-mode helper combining `checkPackedStaticDag_sound` with `arch.toListAux [] = archList`. -/
theorem checkPackedStaticDag_sound_arch
    {maxFace : ℕ} {arch : ArchTree} {archDepth : ℕ} {archList : List (List (List ℕ))}
    (harch : arch.toListAux [] = archList)
    {seeds : List (ℕ × PeelState)} {root : PeelState} {ps : List ℕ}
    (hseeds : ∀ e ∈ seeds, Certified maxFace archList e.2)
    (hok : checkPackedStaticDag maxFace arch archDepth seeds root ps = true) :
    Certified maxFace archList root := by
  rw [← harch] at hseeds ⊢
  exact checkPackedStaticDag_sound hseeds hok

theorem forall_seeds_nil {maxFace : ℕ} {arch : List (List (List ℕ))} :
    ∀ e ∈ ([] : List (ℕ × PeelState)), Certified maxFace arch e.2 :=
  fun _ h => nomatch h

theorem forall_seeds_cons {maxFace : ℕ} {arch : List (List (List ℕ))}
    {s : ℕ} {P : PeelState} {rest : List (ℕ × PeelState)}
    (hP : Certified maxFace arch P)
    (hrest : ∀ e ∈ rest, Certified maxFace arch e.2) :
    ∀ e ∈ (s, P) :: rest, Certified maxFace arch e.2 :=
  fun e he => by
    rcases List.mem_cons.mp he with rfl | hr
    · exact hP
    · exact hrest e hr

end Kepler.Graphs.StaticCert
