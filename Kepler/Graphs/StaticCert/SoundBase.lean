/-
  Stage M3.4 Base: Placed/Unplaced Partition & TQ Pruner Soundness
  (`Kepler.Graphs.StaticCert.SoundBase`).
  Proves `checkPackedStaticDag_sound`: every packed pure-kernel certificate (`Tri S7` & `Quad S7`)
  soundly implies `Certified maxFace arch root` in True Standard Three.
  ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `native_decide`.
-/
module

public import Kepler.Graphs.StaticCert.SoundFastEq
public import Kepler.Graphs.StaticPeel.JordanPeel

@[expose] public section

set_option maxHeartbeats 4000000

namespace Kepler.Graphs.StaticCert

open Classical
open Kepler.Text
open Kepler.Assembly
open Kepler.Graphs
open Kepler.Text.Tame.Static

/-! ## §1 `Certified` Predicate & Placed / Unplaced Face Partition -/

/-- A `PeelState` `P` is `Certified` for `(maxFace, arch)` if (for `maxFace ≤ 4`) every tame,
restricted planar `fgraph` `L` with face lengths `≤ maxFace` that embeds `P` is isomorphic
(`inIso`) to some archive graph in `arch`. -/
def Certified (maxFace : ℕ) (arch : List (List (List ℕ))) (P : PeelState) : Prop :=
  maxFace ≤ 4 →
  ∀ (L : fgraph ℕ) (hL : GoodList L),
    AllUniq L → GoodListNodesStatic L hL → StaticIsRestricted (HL L hL) →
    tameTightS7_fgraph L → (∀ F ∈ L, F.length ≤ maxFace) →
    ∀ (φ : ℕ → ℕ), Embeds P L hL φ → inIso L {a | a ∈ arch}

namespace TQBase

private theorem list_perm_filter_partition {α : Type*} (p : α → Bool) (l : List α) :
    l.Perm (l.filter p ++ l.filter (fun x => !p x)) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact ih.cons a
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact (ih.cons a).trans List.perm_middle.symm

noncomputable def isPlacedPred (P : PeelState) (φ : ℕ → ℕ) (F : List ℕ) : Bool :=
  decide (∃ f ∈ P.finals, cong (f.map φ) F)

private noncomputable def placedFaces (P : PeelState) (φ : ℕ → ℕ) (L : fgraph ℕ) : List (List ℕ) :=
  L.filter (isPlacedPred P φ)

noncomputable def unplacedFaces (P : PeelState) (φ : ℕ → ℕ) (L : fgraph ℕ) : List (List ℕ) :=
  L.filter (fun F => !isPlacedPred P φ F)

private theorem mem_placedFaces_iff {P : PeelState} {φ : ℕ → ℕ} {L : fgraph ℕ} {F : List ℕ} :
    F ∈ placedFaces P φ L ↔ F ∈ L ∧ ∃ f ∈ P.finals, cong (f.map φ) F := by
  simp [placedFaces, isPlacedPred]

private theorem mem_unplacedFaces_iff {P : PeelState} {φ : ℕ → ℕ} {L : fgraph ℕ} {F : List ℕ} :
    F ∈ unplacedFaces P φ L ↔ F ∈ L ∧ ∀ f ∈ P.finals, ¬ cong (f.map φ) F := by
  simp [unplacedFaces, isPlacedPred]

private theorem perm_placed_unplaced (P : PeelState) (φ : ℕ → ℕ) (L : fgraph ℕ) :
    L.Perm (placedFaces P φ L ++ unplacedFaces P φ L) :=
  list_perm_filter_partition (isPlacedPred P φ) L

noncomputable def faceOfFinal (_P : PeelState) (L : fgraph ℕ) (φ : ℕ → ℕ) (f : List ℕ) : List ℕ :=
  if h : ∃ F ∈ L, cong (f.map φ) F then h.choose else []

theorem faceOfFinal_spec {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {f : List ℕ} (hf : f ∈ P.finals) :
    faceOfFinal P L φ f ∈ L ∧ cong (f.map φ) (faceOfFinal P L φ f) := by
  have hex : ∃ F ∈ L, cong (f.map φ) F := hemb.finals_in_L f hf
  simpa [faceOfFinal, hex] using hex.choose_spec

private theorem mem_of_mem_listPairs {F : List ℕ} {d : ℕ × ℕ} (hd : d ∈ listPairs F) :
    d.1 ∈ F ∧ d.2 ∈ F := by
  obtain ⟨h1, h2⟩ := List.of_mem_zip hd
  refine ⟨h1, ?_⟩
  rcases List.mem_append.mp h2 with h2a | h2b
  · exact List.mem_of_mem_drop h2a
  · exact List.mem_of_mem_take h2b

private theorem face_eq_of_mem_listPairs {L : fgraph ℕ} (hL : GoodList L)
    {F₁ F₂ : List ℕ} (h₁ : F₁ ∈ L) (h₂ : F₂ ∈ L) {d : ℕ × ℕ}
    (hd₁ : d ∈ listPairs F₁) (hd₂ : d ∈ listPairs F₂) : F₁ = F₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  by_contra hne
  have hij : i ≠ j := fun h => hne (by subst h; rfl)
  have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hL.1).2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact hdisj i j (by simp [hi]) (by simp [hj]) hlt (by simpa using hd₁) (by simpa using hd₂)
  · exact hdisj j i (by simp [hj]) (by simp [hi]) hgt (by simpa using hd₂) (by simpa using hd₁)

private theorem cong_eq_of_allUniq {L : fgraph ℕ} (hL : GoodList L) (_hUniq : AllUniq L)
    {F₁ F₂ : List ℕ} (h₁ : F₁ ∈ L) (h₂ : F₂ ∈ L) (hc : cong F₁ F₂) : F₁ = F₂ := by
  have hne : F₁ ≠ [] := hL.2.1 F₁ h₁
  have hlp_pos : 0 < (listPairs F₁).length := by rw [listPairs_length]; exact List.length_pos_of_ne_nil hne
  have hd_mem : (listPairs F₁)[0]'hlp_pos ∈ listPairs F₁ := List.getElem_mem hlp_pos
  have hd_in2 : (listPairs F₁)[0]'hlp_pos ∈ listPairs F₂ := ((listPairs_cong_iff hc).1 _).mp hd_mem
  exact face_eq_of_mem_listPairs hL h₁ h₂ hd_mem hd_in2

private theorem finals_map_faceOfFinal_nodup {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (_hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    (P.finals.map (faceOfFinal P L φ)).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  simp only [List.getElem_map] at hij
  by_contra hne
  have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hi : i.val < P.finals.length := by simpa using i.isLt
  have hj : j.val < P.finals.length := by simpa using j.isLt
  have hfi : P.finals[i.val]'hi ∈ P.finals := List.getElem_mem hi
  have hfj : P.finals[j.val]'hj ∈ P.finals := List.getElem_mem hj
  obtain ⟨hFiL, hci⟩ := faceOfFinal_spec hemb hfi
  obtain ⟨hFjL, hcj⟩ := faceOfFinal_spec hemb hfj
  have hFne : (P.finals[i.val]'hi).map φ ≠ [] := by
    intro hnil
    have hlen := cong_length hci
    rw [hnil, List.length_nil] at hlen
    exact (hL.2.1 _ hFiL) (List.eq_nil_of_length_eq_zero hlen.symm)
  have hlp_len : 0 < (listPairs ((P.finals[i.val]'hi).map φ)).length := by
    rw [listPairs_length]; exact List.length_pos_of_ne_nil hFne
  set d := (listPairs ((P.finals[i.val]'hi).map φ))[0]'hlp_len
  have hdi : d ∈ listPairs ((P.finals[i.val]'hi).map φ) := List.getElem_mem hlp_len
  have hdj : d ∈ listPairs ((P.finals[j.val]'hj).map φ) := by
    have hdF : d ∈ listPairs (faceOfFinal P L φ (P.finals[i.val]'hi)) := ((listPairs_cong_iff hci).1 d).mp hdi
    rw [hij] at hdF
    exact ((listPairs_cong_iff hcj).1 d).mpr hdF
  have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hemb.finals_darts_nodup).2
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · exact hdisj i.val j.val (by simp [hi]) (by simp [hj]) hlt (by simpa using hdi) (by simpa using hdj)
  · exact hdisj j.val i.val (by simp [hj]) (by simp [hi]) hgt (by simpa using hdj) (by simpa using hdi)

private theorem perm_finals_placedFaces {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    (P.finals.map (faceOfFinal P L φ)).Perm (placedFaces P φ L) := by
  have hnd1 : (P.finals.map (faceOfFinal P L φ)).Nodup := finals_map_faceOfFinal_nodup hUniq hemb
  have hndL : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne
    have hFne : L[i.val]'i.isLt ≠ [] := hL.2.1 _ (List.getElem_mem i.isLt)
    have hlp : 0 < (listPairs (L[i.val]'i.isLt)).length := by
      rw [listPairs_length]; exact List.length_pos_of_ne_nil hFne
    set d := (listPairs (L[i.val]'i.isLt))[0]'hlp
    have hdi : d ∈ listPairs (L[i.val]'i.isLt) := List.getElem_mem hlp
    dsimp only at hij
    have hdj : d ∈ listPairs (L[j.val]'j.isLt) := by rw [← hij]; exact hdi
    have hdisj := List.pairwise_iff_getElem.mp (List.nodup_flatten.mp hL.1).2
    have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
    · exact hdisj i.val j.val (by simp [i.isLt]) (by simp [j.isLt]) hlt (by simpa using hdi) (by simpa using hdj)
    · exact hdisj j.val i.val (by simp [j.isLt]) (by simp [i.isLt]) hgt (by simpa using hdj) (by simpa using hdi)
  have hnd2 : (placedFaces P φ L).Nodup := hndL.filter _
  refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun F => ?_
  rw [List.mem_map, mem_placedFaces_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hFL, hc⟩ := faceOfFinal_spec hemb hf
    exact ⟨hFL, f, hf, hc⟩
  · rintro ⟨hFL, f, hf, hc⟩
    obtain ⟨hFL', hc'⟩ := faceOfFinal_spec hemb hf
    exact ⟨f, hf, cong_eq_of_allUniq hL hUniq hFL' hFL (cong_trans (cong_sym hc') hc)⟩

theorem perm_L_finals_unplaced {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    L.Perm (P.finals.map (faceOfFinal P L φ) ++ unplacedFaces P φ L) :=
  (perm_placed_unplaced P φ L).trans ((perm_finals_placedFaces hUniq hemb).symm.append_right _)

private theorem mem_faceOfFinal_iff {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {f : List ℕ} (hf : f ∈ P.finals)
    {v : ℕ} (hv : v < P.nv) :
    φ v ∈ faceOfFinal P L φ f ↔ v ∈ f := by
  obtain ⟨_, hc⟩ := faceOfFinal_spec hemb hf
  rw [← cong_mem hc, List.mem_map]
  constructor
  · rintro ⟨u, hu, huq⟩
    have huv : u = v := hemb.inj (hemb.finals_verts f hf u hu) hv huq
    exact huv ▸ hu
  · intro hvf; exact ⟨v, hvf, rfl⟩

theorem length_faceOfFinal {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {f : List ℕ} (hf : f ∈ P.finals) :
    (faceOfFinal P L φ f).length = f.length := by
  obtain ⟨_, hc⟩ := faceOfFinal_spec hemb hf
  simpa using (cong_length hc).symm

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem faceSqSum_le_placed_w {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {w : List ℕ → ℕ} (hadm1 : admissible1F w L) :
    faceSqSum P.finals ≤ (P.finals.map fun f => w (faceOfFinal P L φ f)).sum := by
  rw [faceSqSum_eq]
  refine list_sum_map_le P.finals _ _ fun f hf => ?_
  obtain ⟨hFL, _⟩ := faceOfFinal_spec hemb hf
  rw [← length_faceOfFinal hemb hf]
  exact hadm1 _ hFL

private theorem unplaced_len_le3_of_noMoreQuads {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {w : List ℕ → ℕ} (hadm1 : admissible1F w L) (hw_lt : (L.map w).sum < squanderTarget)
    (hnmq : squanderTarget ≤ faceSqSum P.finals + 2058)
    {F : List ℕ} (hFu : F ∈ unplacedFaces P φ L) : F.length ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ F.length := by omega
  have hsq : 2058 ≤ squanderFace F.length := by
    unfold squanderFace squanderTarget
    rcases Nat.lt_or_ge F.length 7 with hlt | hge
    · interval_cases F.length <;> simp
    · have h3 : Nat.beq F.length 3 = false := by cases h : Nat.beq F.length 3; rfl; exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      have h4 : Nat.beq F.length 4 = false := by cases h : Nat.beq F.length 4; rfl; exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      have h5 : Nat.beq F.length 5 = false := by cases h : Nat.beq F.length 5; rfl; exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      have h6 : Nat.beq F.length 6 = false := by cases h : Nat.beq F.length 6; rfl; exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      simp [h3, h4, h5, h6]
  have hFL : F ∈ L := (mem_unplacedFaces_iff.mp hFu).1
  have hF_le : w F ≤ ((unplacedFaces P φ L).map w).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hFu)
  have hsum : (L.map w).sum = (P.finals.map (fun f => w (faceOfFinal P L φ f))).sum +
      ((unplacedFaces P φ L).map w).sum := by
    have hp := (perm_L_finals_unplaced hUniq hemb).map w
    rw [hp.sum_eq, List.map_append, List.sum_append, List.map_map]; rfl
  have hpl := faceSqSum_le_placed_w hemb hadm1
  have hFw : squanderFace F.length ≤ w F := hadm1 F hFL
  omega

private theorem mem_vertsF_iff {L : fgraph ℕ} {x : ℕ} :
    x ∈ vertsF L ↔ ∃ F ∈ L, x ∈ F := by
  simp [vertsF, List.mem_eraseDups, List.mem_flatten]

private theorem vertsF_nodup (L : fgraph ℕ) : (vertsF L).Nodup := by
  unfold vertsF
  have hloop : ∀ (l acc : List ℕ), acc.Nodup → (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    intro l; induction l with
    | nil => intro acc hacc; simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hacc
    | cons a rest ih =>
      intro acc hacc
      unfold List.eraseDupsBy.loop
      split
      · exact ih acc hacc
      · rename_i hnot
        refine ih (a :: acc) (List.nodup_cons.mpr ⟨fun ha => ?_, hacc⟩)
        have htrue : (acc.any fun x2 => a == x2) = true := List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
        exact Bool.noConfusion (hnot.symm.trans htrue)
  simpa [List.eraseDups, List.eraseDupsBy] using hloop L.flatten [] List.nodup_nil

theorem mem_vertsF_of_lt_nv {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {v : ℕ} (hv : v < P.nv) :
    φ v ∈ vertsF L := by
  obtain ⟨d, hd, hd1⟩ := hemb.verts_covered v hv
  obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp (placedDarts_subset_listOfDarts hemb hd)
  exact mem_vertsF_iff.mpr ⟨F, hFL, hd1 ▸ (mem_of_mem_listPairs hdF).1⟩

private theorem maxV_of_tame10 {L : fgraph ℕ} (ht10 : tame10F L) :
    ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤ 15 := by
  intro vs hnd hsub
  have hsub_v : ∀ v ∈ vs, v ∈ vertsF L := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := hsub v hv
    obtain ⟨F, hFL, hdF⟩ := rxMemListDarts.mp hd
    exact mem_vertsF_iff.mpr ⟨F, hFL, (mem_of_mem_listPairs hdF).1⟩
  exact le_trans (List.Subperm.length_le (List.subperm_of_subset hnd hsub_v)) ht10.2

theorem holes_nil_all_placed {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hRest : StaticIsRestricted (HL L hL))
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (hnil : P.holes = []) :
    (∀ d ∈ listOfDarts L, d ∈ placedDarts P φ) ∧
    unplacedFaces P φ L = [] ∧
    (vertsF L).length = P.nv := by
  have hhd_nil : holeDarts P φ = [] := by simp [holeDarts, hnil]
  have he_closed : ∀ d ∈ placedDarts P φ, (HL L hL).edgeMap d ∈ placedDarts P φ := by
    intro d hd
    have hdL := placedDarts_subset_listOfDarts hemb hd
    rw [edgeMap_HL hL hdL]
    by_contra hnot
    have hbdry : (d.2, d.1) ∈ holeDarts P φ :=
      (hemb.holes_eq_bdry (d.2, d.1)).mpr ⟨hL.2.2 d hdL, hnot, hd⟩
    rw [hhd_nil] at hbdry; simp at hbdry
  have hf_closed : ∀ d ∈ placedDarts P φ, (HL L hL).faceMap d ∈ placedDarts P φ :=
    fun d hd => placedDarts_faceMap_closed hUniq hemb hd
  have hn_closed : ∀ d ∈ placedDarts P φ, (HL L hL).nodeMap d ∈ placedDarts P φ := by
    intro d hd
    have hdL := placedDarts_subset_listOfDarts hemb hd
    have hfi : (HL L hL).faceMap.symm d ∈ placedDarts P φ := by
      have h1 : (HL L hL).faceMap ((HL L hL).faceMap.symm d) ∈ placedDarts P φ := by simpa using hd
      exact (placedDarts_faceMap_iff hUniq hemb ((mem_darts_HL_iff hL).mp
        ((HL L hL).faceMap_permutes.symm.apply_mem ((mem_darts_HL_iff hL).mpr hdL)))).mp h1
    have hnef : (HL L hL).nodeMap d = (HL L hL).edgeMap ((HL L hL).faceMap.symm d) := by
      have := nodeMap_faceMap_eq_edgeMap_HL hL ((HL L hL).faceMap.symm d); simpa using this
    rw [hnef]; exact he_closed _ hfi
  obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil P.finals hemb.finals_ne_nil
  obtain ⟨F₀, hF₀L, hcong₀⟩ := hemb.finals_in_L f₀ hf₀
  have hF₀ne : F₀ ≠ [] := hL.2.1 F₀ hF₀L
  have hlp₀_ne : listPairs (f₀.map φ) ≠ [] :=
    List.length_pos_iff_ne_nil.mp (by rw [listPairs_length, (listPairs_cong_iff hcong₀).2]; exact List.length_pos_iff_ne_nil.mpr hF₀ne)
  obtain ⟨x₀, hx₀p⟩ := List.exists_mem_of_ne_nil _ hlp₀_ne
  have hx₀ : x₀ ∈ placedDarts P φ := List.mem_flatten.mpr ⟨listPairs (f₀.map φ), List.mem_map.mpr ⟨f₀, hf₀, rfl⟩, hx₀p⟩
  have hx₀D : x₀ ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr (placedDarts_subset_listOfDarts hemb hx₀)
  have hall_darts : ∀ d ∈ listOfDarts L, d ∈ placedDarts P φ := by
    intro d hd
    have hdD : d ∈ (HL L hL).darts := (mem_darts_HL_iff hL).mpr hd
    have hcomp_eq : (HL L hL).combComponent x₀ = (HL L hL).combComponent d := by
      have h1 : (HL L hL).combComponent x₀ ∈ (HL L hL).setOfComponents := ⟨x₀, hx₀D, rfl⟩
      have h2 : (HL L hL).combComponent d ∈ (HL L hL).setOfComponents := ⟨d, hdD, rfl⟩
      obtain ⟨C, hC⟩ := Set.ncard_eq_one.mp hRest.connected
      rw [hC] at h1 h2
      exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
    have hin : d ∈ (HL L hL).combComponent x₀ := hcomp_eq ▸ (HL L hL).mem_combComponent_self d
    obtain ⟨p, k, hp0, hpk, hp⟩ := hin
    have hstay : ∀ i ≤ k, p i ∈ placedDarts P φ := by
      intro i; induction i with
      | zero => intro _; rw [hp0]; exact hx₀
      | succ i ih =>
        intro hik
        have hst := ((HL L hL).isPath_succ p i).mp ((HL L hL).isPath_mono hp hik) |>.2
        rcases hst with h | h | h
        · rw [h]; exact he_closed _ (ih (by omega))
        · rw [h]; exact hn_closed _ (ih (by omega))
        · rw [h]; exact hf_closed _ (ih (by omega))
    rw [← hpk]; exact hstay k (le_refl k)
  have hunp : unplacedFaces P φ L = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun F hF => ?_
    obtain ⟨hFL, hnot⟩ := mem_unplacedFaces_iff.mp hF
    have hFne : F ≠ [] := hL.2.1 F hFL
    have hlp_pos : 0 < (listPairs F).length := by rw [listPairs_length]; exact List.length_pos_of_ne_nil hFne
    set d := (listPairs F)[0]'hlp_pos
    have hdF : d ∈ listPairs F := List.getElem_mem hlp_pos
    have hdP : d ∈ placedDarts P φ := hall_darts d (rxMemListDarts.mpr ⟨F, hFL, hdF⟩)
    obtain ⟨lp, hlp, hdlp⟩ := List.mem_flatten.mp hdP
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlp
    obtain ⟨F', hF'L, hc'⟩ := hemb.finals_in_L f hf
    have hdF' : d ∈ listPairs F' := ((listPairs_cong_iff hc').1 d).mp hdlp
    have hFeq : F = F' := face_eq_of_mem_listPairs hL hFL hF'L hdF hdF'
    exact hnot f hf (hFeq ▸ hc')
  have hvlen : (vertsF L).length = P.nv := by
    let img := (List.range P.nv).map φ
    have himg_nd : img.Nodup :=
      List.Nodup.map_on (fun a ha b hb hab => hemb.inj (List.mem_range.mp ha) (List.mem_range.mp hb) hab) List.nodup_range
    have hperm : (vertsF L).Perm img := by
      refine (List.perm_ext_iff_of_nodup (vertsF_nodup L) himg_nd).mpr fun x => ?_
      rw [mem_vertsF_iff, List.mem_map]
      constructor
      · rintro ⟨F, hFL, hxF⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxF
        have hdF : (F[k]'hk, F[(k + 1) % F.length]'(Nat.mod_lt _ (by omega))) ∈ listPairs F := by
          rw [← listPairs_getElem hk]; exact List.getElem_mem _
        have hdP := hall_darts _ (rxMemListDarts.mpr ⟨F, hFL, hdF⟩)
        obtain ⟨lp, hlp, hdlp⟩ := List.mem_flatten.mp hdP
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlp
        obtain ⟨u, hu, huq⟩ := List.mem_map.mp (mem_of_mem_listPairs hdlp).1
        exact ⟨u, List.mem_range.mpr (hemb.finals_verts f hf u hu), huq⟩
      · rintro ⟨u, hu, rfl⟩
        exact mem_vertsF_iff.mp (mem_vertsF_of_lt_nv hemb (List.mem_range.mp hu))
    rw [hperm.length_eq, List.length_map, List.length_range]
  exact ⟨hall_darts, hunp, hvlen⟩

/-! ## §2 Hole-Ownership Partition of Unplaced Faces (`hole_partition_of_embeds`) -/

private theorem mem_arcSlice_sub {C : List ℕ} {iStart iEnd v : ℕ}
    (hv : v ∈ arcSlice C iStart iEnd) : v ∈ C := by
  unfold arcSlice at hv
  have h1 := List.mem_of_mem_drop (List.mem_of_mem_take hv)
  rcases List.mem_append.mp h1 with hC | hT
  · exact hC
  · exact List.mem_of_mem_take hT

private theorem mem_arcSlice_of_range {C : List ℕ} {iStart iEnd k : ℕ}
    (h1 : iStart ≤ k) (h2 : k ≤ iEnd) (hk : k < C.length) :
    C[k]'hk ∈ arcSlice C iStart iEnd := by
  unfold arcSlice
  have hidx : k - iStart < (((C ++ C.take 1).drop iStart).take (iEnd - iStart + 1)).length := by
    rw [List.length_take, List.length_drop, List.length_append]; omega
  have hget : (((C ++ C.take 1).drop iStart).take (iEnd - iStart + 1))[k - iStart]'hidx = C[k]'hk := by
    rw [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega)]
    congr 1; omega
  rw [← hget]
  exact List.getElem_mem hidx

private theorem freshRange_ge {start n v : ℕ} (hv : v ∈ freshRange start n) : start ≤ v := by
  unfold freshRange at hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  omega

private theorem applyContacts_props_aux (nv0 : ℕ) {C : List ℕ} {cs : List (ℕ × ℕ)} {lastCi nextV : ℕ}
    {faceAcc : List ℕ} {holesAcc : List (List ℕ)}
    (hnv : nv0 ≤ nextV)
    (hface : ∀ u ∈ faceAcc, u ∈ C ∨ nv0 ≤ u)
    (hholes : ∀ sh ∈ holesAcc, ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u)
    (hcs : ∀ c ∈ cs, c.1 < C.length) :
    let res := applyContacts C cs lastCi nextV faceAcc holesAcc
    nextV ≤ res.2.1 ∧
    (∀ u ∈ res.2.2.1, u ∈ C ∨ nv0 ≤ u) ∧
    (∀ sh ∈ res.2.2.2, ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u) ∧
    (∀ k (hk : k < C.length), lastCi < k → k ≤ res.1 →
      C[k]'hk ∈ res.2.2.1 ∨ ∃ sh ∈ res.2.2.2, C[k]'hk ∈ sh) ∧
    (∀ u ∈ faceAcc, u ∈ res.2.2.1) ∧
    (∀ sh ∈ holesAcc, sh ∈ res.2.2.2) := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil =>
    refine ⟨le_refl _, hface, hholes, fun k hk h1 h2 => ?_, fun _ h => h, fun _ h => h⟩
    simp only [applyContacts] at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    have hnc_lt : nextCi < C.length := hcs (nextCi, p) List.mem_cons_self
    have htl_cs : ∀ c ∈ tl, c.1 < C.length := fun c hc => hcs c (List.mem_cons_of_mem _ hc)
    let fresh := freshRange nextV p
    let faceAcc' := faceAcc ++ fresh ++ [C.getD nextCi 0]
    let holesAcc' :=
      if p == 0 && nextCi == lastCi + 1 then holesAcc
      else holesAcc ++ [arcSlice C lastCi nextCi ++ fresh.reverse]
    have hnc_eq : C.getD nextCi 0 = C[nextCi]'hnc_lt := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnc_lt]; rfl
    have hnc_mem : C.getD nextCi 0 ∈ C := hnc_eq ▸ List.getElem_mem hnc_lt
    have hface' : ∀ u ∈ faceAcc', u ∈ C ∨ nv0 ≤ u := by
      intro u hu
      simp only [faceAcc', List.mem_append, List.mem_singleton] at hu
      rcases hu with (hu | hu) | rfl
      · exact hface u hu
      · exact Or.inr (le_trans hnv (freshRange_ge hu))
      · exact Or.inl hnc_mem
    have hholes' : ∀ sh ∈ holesAcc', ∀ u ∈ sh, u ∈ C ∨ nv0 ≤ u := by
      intro sh hsh u hu
      dsimp only [holesAcc'] at hsh
      split at hsh
      · exact hholes sh hsh u hu
      · rcases List.mem_append.mp hsh with hsh1 | hsh2
        · exact hholes sh hsh1 u hu
        · rw [List.mem_singleton.mp hsh2] at hu
          rcases List.mem_append.mp hu with ha | hf
          · exact Or.inl (mem_arcSlice_sub ha)
          · exact Or.inr (le_trans hnv (freshRange_ge (List.mem_reverse.mp hf)))
    have hih := ih (lastCi := nextCi) (nextV := nextV + p) (by omega) hface' hholes' htl_cs
    rcases hih with ⟨hnv', hf_res, hh_res, hcov, hsub_f, hsub_h⟩
    refine ⟨Nat.le_trans (Nat.le_add_right nextV p) hnv', hf_res, hh_res, ?_, ?_, ?_⟩
    · intro k hk hgt hle
      by_cases hk_le : k ≤ nextCi
      · by_cases hk_eq : k = nextCi
        · subst hk_eq
          left; apply hsub_f
          rw [← hnc_eq]; simp [faceAcc']
        · have hne_skip : ¬(p == 0 && nextCi == lastCi + 1) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]; omega
          right
          refine ⟨arcSlice C lastCi nextCi ++ fresh.reverse, ?_, ?_⟩
          · apply hsub_h; simp [holesAcc', hne_skip]
          · exact List.mem_append_left _ (mem_arcSlice_of_range (by omega) hk_le hk)
      · exact hcov k hk (by omega) hle
    · intro u hu; apply hsub_f; exact List.mem_append_left _ (List.mem_append_left _ hu)
    · intro sh hsh; apply hsub_h
      dsimp only [holesAcc']; split
      · exact hsh
      · exact List.mem_append_left _ hsh

private theorem validPeelSpecsAux_contacts_lt {maxFace maxVerts : ℕ} {P : PeelState} {C : List ℕ}
    {m fuel lastCi curLen curFresh : ℕ} {sp : PeelSpec}
    (hsp : sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh) :
    ∀ c ∈ sp.contacts, c.1 < m := by
  induction fuel generalizing lastCi curLen curFresh sp with
  | zero => simp [validPeelSpecsAux] at hsp
  | succ f ih =>
    unfold validPeelSpecsAux at hsp
    dsimp only at hsp
    rcases List.mem_append.mp hsp with hcl | hco
    · split at hcl
      · by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
            (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts - (P.nv + curFresh))
        · rw [if_pos hmp] at hcl
          obtain ⟨dp, _, hfm⟩ := List.mem_filterMap.mp hcl
          by_cases he : ((if curLen < 3 then 3 - curLen else 0) + dp == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
          · rw [if_pos he] at hfm; cases hfm
          · rw [if_neg he] at hfm; cases hfm; intro c hc; cases hc
        · rw [if_neg hmp] at hcl; cases hcl
      · cases hcl
    · split at hco
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨dci, hdci, hco1⟩ := List.mem_flatMap.mp hco
        obtain ⟨p, _, hco2⟩ := List.mem_flatMap.mp hco1
        split at hco2
        · cases hco2
        · obtain ⟨sp', hsp', rfl⟩ := List.mem_map.mp hco2
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hct
          · rw [List.mem_range] at hdci; omega
          · exact ih hsp' c hct
      · cases hco

private theorem peel_step_verts_cover {maxFace maxVerts : ℕ} {P P' : PeelState}
    {h₀ : List ℕ} {rest : List (List ℕ)}
    (hph : P.holes = h₀ :: rest) (hge2 : 2 ≤ h₀.length)
    (hmem : P' ∈ staticPeelSuccs maxFace maxVerts P 0 0) :
    P.nv ≤ P'.nv ∧
    (∃ newFace subHoles,
      P'.finals = newFace :: P.finals ∧
      P'.holes = rest ++ subHoles ∧
      (∀ u ∈ newFace, u ∈ h₀ ∨ P.nv ≤ u) ∧
      (∀ sh ∈ subHoles, ∀ u ∈ sh, u ∈ h₀ ∨ P.nv ≤ u) ∧
      (∀ v ∈ h₀, v ∈ newFace ∨ ∃ sh ∈ subHoles, v ∈ sh)) := by
  unfold staticPeelSuccs at hmem
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hmem
  have hC : rotateList (P.holes.getD 0 []) 0 = h₀ := by
    rw [hph]; simp only [List.getD_cons_zero, rotateList]
    have hne0 : (h₀.length == 0) = false := by
      cases hb : (h₀.length == 0); rfl; exact absurd (beq_iff_eq.mp hb) (by omega)
    simp [hne0]
  rw [hC] at hsp
  have hcs_lt : ∀ c ∈ sp.contacts, c.1 < h₀.length := validPeelSpecsAux_contacts_lt hsp
  unfold applyPeelSpec
  dsimp only
  rw [hC, hph, List.eraseIdx_zero]
  set res := applyContacts h₀ sp.contacts 1 P.nv [h₀.getD 0 0, h₀.getD 1 0] []
  have hc0 : h₀.getD 0 0 = h₀[0]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hc1 : h₀.getD 1 0 = h₀[1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hinit_f : ∀ u ∈ [h₀.getD 0 0, h₀.getD 1 0], u ∈ h₀ ∨ P.nv ≤ u := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact Or.inl (hc0 ▸ List.getElem_mem (by omega))
    · exact Or.inl (hc1 ▸ List.getElem_mem (by omega))
  obtain ⟨hnv_le, hf_res, hh_res, hcov, hsub_f, hsub_h⟩ :=
    applyContacts_props_aux P.nv (lastCi := 1) (holesAcc := []) (le_refl P.nv) hinit_f (fun _ h => nomatch h) hcs_lt
  refine ⟨Nat.le_trans hnv_le (Nat.le_add_right _ _), _, _, rfl, rfl, ?_, ?_, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact hf_res u h1
    · exact Or.inr (le_trans hnv_le (freshRange_ge h2))
  · intro sh hsh u hu
    split at hsh
    · exact hh_res sh hsh u hu
    · rcases List.mem_append.mp hsh with hsh1 | hsh2
      · exact hh_res sh hsh1 u hu
      · rw [List.mem_singleton.mp hsh2] at hu
        rcases List.mem_append.mp hu with ha | hf
        · exact Or.inl (mem_arcSlice_sub ha)
        · exact Or.inr (le_trans hnv_le (freshRange_ge (List.mem_reverse.mp hf)))
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    by_cases hk0 : k = 0
    · subst hk0; left; apply List.mem_append_left; apply hsub_f; rw [← hc0]; exact List.mem_cons_self
    · by_cases hk1 : k = 1
      · subst hk1; left; apply List.mem_append_left; apply hsub_f; rw [← hc1]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · by_cases hkle : k ≤ res.1
        · rcases hcov k hk (by omega) hkle with hf | ⟨sh, hsh, hvsh⟩
          · exact Or.inl (List.mem_append_left _ hf)
          · right; refine ⟨sh, ?_, hvsh⟩
            split
            · exact hsh
            · exact List.mem_append_left _ hsh
        · have hne_skip : ¬(sp.pClose == 0 && h₀.length == res.1 + 1) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq]; omega
          right
          refine ⟨arcSlice h₀ res.1 h₀.length ++ (freshRange res.2.1 sp.pClose).reverse, ?_, ?_⟩
          · simp [hne_skip]
          · exact List.mem_append_left _ (mem_arcSlice_of_range (by omega) (by omega) hk)

/-- **Hole-Ownership Partition Theorem**: For EVERY embedded `PeelState` `P`, the unplaced faces
of `L` partition into `P.holes.length` sublists `H_faces` (one per hole) such that:
- every vertex `v ∈ P.holes[j]` is incident to at least one face `F ∈ H_faces[j]`, AND
- conversely, for every `F ∈ H_faces[j]` and every `v < P.nv`, `φ v ∈ F → v ∈ P.holes[j]`. -/
private theorem hole_partition_of_embeds_aux
    {maxFace maxVerts : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    (hmaxV : ∀ (vs : List ℕ), vs.Nodup → (∀ v ∈ vs, ∃ d ∈ listOfDarts L, d.1 = v) → vs.length ≤ maxVerts) :
    ∀ (rem : ℕ) (P : PeelState) (φ : ℕ → ℕ),
      Embeds P L hL φ →
      (listOfDarts L).length - (placedDarts P φ).length ≤ rem →
      ∃ H_faces : List (List (List ℕ)),
        H_faces.length = P.holes.length ∧
        (unplacedFaces P φ L).Perm H_faces.flatten ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
          ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈ H_faces[j]'hj' →
          ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) := by
  have hbase : ∀ (P : PeelState) (φ : ℕ → ℕ), Embeds P L hL φ → P.holes = [] →
      ∃ H_faces : List (List (List ℕ)),
        H_faces.length = P.holes.length ∧
        (unplacedFaces P φ L).Perm H_faces.flatten ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
          ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
        (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈ H_faces[j]'hj' →
          ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) := by
    intro P φ hemb hnil
    obtain ⟨_, hunp, _⟩ := holes_nil_all_placed hUniq hRest hemb hnil
    exact ⟨[], by simp [hnil], by simp [hunp], fun j hj => by simp [hnil] at hj, fun j hj => by simp [hnil] at hj⟩
  intro rem
  induction rem with
  | zero =>
    intro P φ hemb hrem0
    by_cases hnil : P.holes = []
    · exact hbase P φ hemb hnil
    · exfalso
      have hidx : 0 < P.holes.length := List.length_pos_of_ne_nil hnil
      obtain ⟨P', _, φ', _, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF hmaxV hidx 0
      have hle' : (placedDarts P' φ').length ≤ (listOfDarts L).length :=
        List.Subperm.length_le (List.subperm_of_subset hemb'.finals_darts_nodup (fun _ h => placedDarts_subset_listOfDarts hemb' h))
      omega
  | succ rem ih =>
    intro P φ hemb hrem
    by_cases hnil : P.holes = []
    · exact hbase P φ hemb hnil
    · have hidx : 0 < P.holes.length := List.length_pos_of_ne_nil hnil
      obtain ⟨P', hP'_mem, φ', hφ_eq, hemb', hgt⟩ := staticPeel_step hUniq hGN hRest hemb hmaxF hmaxV hidx 0
      have hle' : (placedDarts P' φ').length ≤ (listOfDarts L).length :=
        List.Subperm.length_le (List.subperm_of_subset hemb'.finals_darts_nodup (fun _ h => placedDarts_subset_listOfDarts hemb' h))
      obtain ⟨H', hH'_len, hH'_perm, hH'_cov, hH'_own⟩ := ih P' φ' hemb' (by omega)
      cases hph : P.holes with
      | nil => exact absurd hph hnil
      | cons h₀ rest =>
        have hh₀_ge2 : 2 ≤ h₀.length := by
          have hv0 := hemb.holes_valid h₀ (by rw [hph]; exact List.mem_cons_self)
          have hge3 : 3 ≤ (h₀.map φ).length := hv0.1
          simp only [List.length_map] at hge3; omega
        obtain ⟨hnv_le, newFace, subHoles, hP'_fin, hP'_hol, hnf_v, hsh_v, hcov0⟩ :=
          peel_step_verts_cover hph hh₀_ge2 hP'_mem
        let F₀ := faceOfFinal P' L φ' newFace
        have hnf_in : newFace ∈ P'.finals := by rw [hP'_fin]; exact List.mem_cons_self
        let H_rest := H'.take rest.length
        let H_sub := H'.drop rest.length
        have hH'_split : H' = H_rest ++ H_sub := (List.take_append_drop rest.length H').symm
        have hH_rest_len : H_rest.length = rest.length := by
          rw [List.length_take, hH'_len, hP'_hol, List.length_append]; omega
        have hH_sub_len : H_sub.length = subHoles.length := by
          rw [List.length_drop, hH'_len, hP'_hol, List.length_append]; omega
        have hunp_perm : (unplacedFaces P φ L).Perm (F₀ :: unplacedFaces P' φ' L) := by
          have hp1 := perm_L_finals_unplaced hUniq hemb
          have hp2 := perm_L_finals_unplaced hUniq hemb'
          have hfin_eq : P'.finals.map (faceOfFinal P' L φ') = F₀ :: P.finals.map (faceOfFinal P L φ) := by
            rw [hP'_fin, List.map_cons]; congr 1
            apply List.map_congr_left
            intro f hf
            have hmf : f.map φ' = f.map φ := List.map_congr_left fun u hu => hφ_eq u (hemb.finals_verts f hf u hu)
            obtain ⟨hFL1, hc1⟩ := faceOfFinal_spec hemb' (by rw [hP'_fin]; exact List.mem_cons_of_mem _ hf)
            obtain ⟨hFL2, hc2⟩ := faceOfFinal_spec hemb hf
            rw [hmf] at hc1
            exact cong_eq_of_allUniq hL hUniq hFL1 hFL2 (cong_trans (cong_sym hc1) hc2)
          rw [hfin_eq, List.cons_append] at hp2
          have hp3 : (P.finals.map (faceOfFinal P L φ) ++ unplacedFaces P φ L).Perm
              (P.finals.map (faceOfFinal P L φ) ++ (F₀ :: unplacedFaces P' φ' L)) :=
            hp1.symm.trans (hp2.trans List.perm_middle.symm)
          exact (List.perm_append_left_iff _).mp hp3
        refine ⟨(F₀ :: H_sub.flatten) :: H_rest, ?_, ?_, ?_, ?_⟩
        · simp [hH_rest_len]
        · refine hunp_perm.trans ?_
          simp only [List.flatten_cons, List.cons_append]
          refine List.Perm.cons F₀ (hH'_perm.trans ?_)
          rw [hH'_split, List.flatten_append]
          exact List.perm_append_comm
        · intro j hj hj' v hv
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hv ⊢
            rcases hcov0 v hv with hvnf | ⟨sh, hsh, hvsh⟩
            · refine ⟨F₀, List.mem_cons_self, ?_⟩
              have hv_lt : v < P.nv := hemb.holes_verts h₀ (by rw [hph]; exact List.mem_cons_self) v hv
              rw [← hφ_eq v hv_lt]
              exact (mem_faceOfFinal_iff hemb' hnf_in (by omega)).mpr hvnf
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hsh
              have hk' : rest.length + k < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
              have hv_sh' : v ∈ P'.holes[rest.length + k]'hk' := by
                simpa [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)] using hvsh
              obtain ⟨F, hFH', hFv⟩ := hH'_cov (rest.length + k) hk' (by omega) v hv_sh'
              have hv_lt : v < P.nv := hemb.holes_verts h₀ (by rw [hph]; exact List.mem_cons_self) v hv
              rw [hφ_eq v hv_lt] at hFv
              refine ⟨F, List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨H'[rest.length + k]'(by omega), ?_, hFH'⟩), hFv⟩
              have hk_sub : k < H_sub.length := by omega
              have hget : H_sub[k]'hk_sub = H'[rest.length + k]'(by omega) := List.getElem_drop
              rw [← hget]; exact List.getElem_mem hk_sub
          | succ j' =>
            simp only [List.getElem_cons_succ] at hv ⊢
            have hj'_rest : j' < rest.length := by simp at hj; omega
            have hj'_P' : j' < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
            have hv' : v ∈ P'.holes[j']'hj'_P' := by
              simpa [hP'_hol, List.getElem_append_left hj'_rest] using hv
            obtain ⟨F, hFH', hFv⟩ := hH'_cov j' hj'_P' (by omega) v hv'
            have hv_lt : v < P.nv := hemb.holes_verts _ (by rw [hph]; exact List.mem_cons_of_mem _ (List.getElem_mem hj'_rest)) v hv
            rw [hφ_eq v hv_lt] at hFv
            exact ⟨F, by simpa [H_rest, List.getElem_take] using hFH', hFv⟩
        · intro j hj hj' F hF v hv hFv
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hF ⊢
            rcases List.mem_cons.mp hF with rfl | hFsub
            · have hvnf : v ∈ newFace :=
                (mem_faceOfFinal_iff hemb' hnf_in (by omega)).mp (by rwa [hφ_eq v hv])
              rcases hnf_v v hvnf with hvh0 | hge
              · exact hvh0
              · omega
            · obtain ⟨L_sh, hL_sh, hFL_sh⟩ := List.mem_flatten.mp hFsub
              obtain ⟨k, hk_sub, rfl⟩ := List.mem_iff_getElem.mp hL_sh
              have hk_P' : rest.length + k < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
              have hF_in' : F ∈ H'[rest.length + k]'(by omega) := by
                simpa [H_sub, List.getElem_drop] using hFL_sh
              have hv_sh := hH'_own (rest.length + k) hk_P' (by omega) F hF_in' v (by omega) (by rwa [hφ_eq v hv])
              have hsh_mem : P'.holes[rest.length + k]'hk_P' ∈ subHoles := by
                have hk_s : k < subHoles.length := by omega
                simp [hP'_hol, List.getElem_append_right (Nat.le_add_right rest.length k)]
              rcases hsh_v _ hsh_mem v hv_sh with hvh0 | hge
              · exact hvh0
              · omega
          | succ j' =>
            simp only [List.getElem_cons_succ] at hF ⊢
            have hj'_rest : j' < rest.length := by simp at hj; omega
            have hj'_P' : j' < P'.holes.length := by rw [hP'_hol, List.length_append]; omega
            have hF_in' : F ∈ H'[j']'(by omega) := by simpa [H_rest, List.getElem_take] using hF
            have hv_r := hH'_own j' hj'_P' (by omega) F hF_in' v (by omega) (by rwa [hφ_eq v hv])
            simpa [hP'_hol, List.getElem_append_left hj'_rest] using hv_r

private theorem hole_partition_of_embeds
    {maxFace : ℕ} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht10 : tame10F L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {P : PeelState} {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) :
    ∃ H_faces : List (List (List ℕ)),
      H_faces.length = P.holes.length ∧
      (unplacedFaces P φ L).Perm H_faces.flatten ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (v : ℕ), v ∈ P.holes[j]'hj →
        ∃ F ∈ H_faces[j]'hj', φ v ∈ F) ∧
      (∀ (j : ℕ) (hj : j < P.holes.length) (hj' : j < H_faces.length) (F : List ℕ), F ∈ H_faces[j]'hj' →
        ∀ v < P.nv, φ v ∈ F → v ∈ P.holes[j]'hj) :=
  hole_partition_of_embeds_aux hUniq hGN hRest hmaxF (maxV_of_tame10 ht10)
    (listOfDarts L).length P φ hemb (Nat.sub_le _ _)

/-! ## §3 `minVertexWeight` Lower Bound (`maxFace ≤ 4`) -/

private theorem minVWeightTQ_T_le (q' minDeg : ℕ) :
    ∀ (fuel t0 best : ℕ) (t' : ℕ),
      t0 ≤ t' → t' < t0 + fuel →
      3 ≤ t' + q' → t' + q' ≤ 7 → minDeg ≤ t' + q' →
      minVWeightTQ_T q' minDeg fuel t0 best ≤ squanderVertexFast t' q' := by
  have hmon : ∀ (fl a b : ℕ), minVWeightTQ_T q' minDeg fl a b ≤ b := by
    intro fl; induction fl with
    | zero => intro _ _; exact le_refl _
    | succ k ihk =>
      intro a b; simp only [minVWeightTQ_T]
      refine le_trans (ihk _ _) ?_
      split
      · unfold natMin
        by_cases h : b ≤ squanderVertexFast a q'
        · rw [if_pos (Nat.ble_eq.mpr h)]
        · have hb : Nat.ble b (squanderVertexFast a q') = false := by
            cases h1 : Nat.ble b _; rfl; exact absurd (Nat.ble_eq.mp h1) h
          rw [if_neg (by rw [hb]; simp)]; omega
      · exact le_refl _
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h1 h2; omega
  | succ f ih =>
    intro t0 best t' hge hlt h3 h7 hmd
    simp only [minVWeightTQ_T]
    by_cases heq : t' = t0
    · subst heq
      have hc : (Nat.ble 3 (t' + q') && Nat.ble (t' + q') 7 && Nat.ble minDeg (t' + q')) = true := by
        simp [Nat.ble_eq, h3, h7, hmd]
      rw [if_pos hc]
      refine le_trans (hmon f (t' + 1) _) ?_
      unfold natMin
      by_cases h : best ≤ squanderVertexFast t' q'
      · rw [if_pos (Nat.ble_eq.mpr h)]; exact h
      · have hb : Nat.ble best (squanderVertexFast t' q') = false := by
          cases h1 : Nat.ble best _; rfl; exact absurd (Nat.ble_eq.mp h1) h
        rw [if_neg (by rw [hb]; simp)]
    · exact ih (t0 + 1) _ t' (by omega) (by omega) h3 h7 hmd

private theorem minVWeightTQ_Q_le (t minDeg : ℕ) :
    ∀ (fuel q0 best : ℕ) (t' q' : ℕ),
      t ≤ t' → q0 ≤ q' → q' < q0 + fuel →
      3 ≤ t' + q' → t' + q' ≤ 7 → minDeg ≤ t' + q' →
      minVWeightTQ_Q t minDeg fuel q0 best ≤ squanderVertexFast t' q' := by
  have hmonT : ∀ (q1 fl a b : ℕ), minVWeightTQ_T q1 minDeg fl a b ≤ b := by
    intro q1 fl; induction fl with
    | zero => intro _ _; exact le_refl _
    | succ k ihk =>
      intro a b; simp only [minVWeightTQ_T]
      refine le_trans (ihk _ _) ?_
      split
      · unfold natMin
        by_cases h : b ≤ squanderVertexFast a q1
        · rw [if_pos (Nat.ble_eq.mpr h)]
        · have hb : Nat.ble b (squanderVertexFast a q1) = false := by
            cases h1 : Nat.ble b _; rfl; exact absurd (Nat.ble_eq.mp h1) h
          rw [if_neg (by rw [hb]; simp)]; omega
      · exact le_refl _
  have hmonQ : ∀ (fl a b : ℕ), minVWeightTQ_Q t minDeg fl a b ≤ b := by
    intro fl; induction fl with
    | zero => intro _ _; exact le_refl _
    | succ k ihk =>
      intro a b; simp only [minVWeightTQ_Q]
      refine le_trans (ihk _ _) ?_
      split
      · exact hmonT a _ t b
      · exact le_refl _
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h1 h2; omega
  | succ f ih =>
    intro q0 best t' q' ht hq hlt h3 h7 hmd
    simp only [minVWeightTQ_Q]
    by_cases heq : q' = q0
    · subst heq
      have hused : Nat.ble (t + q') 7 = true := Nat.ble_eq.mpr (by omega)
      rw [if_pos hused]
      refine le_trans (hmonQ f (q' + 1) _) ?_
      exact minVWeightTQ_T_le q' minDeg (8 - (t + q')) t best t' ht (by omega) h3 h7 hmd
    · exact ih (q0 + 1) _ t' q' ht (by omega) (by omega) h3 h7 hmd

theorem facesAtF_perm_split {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {v : ℕ} (hv : v < P.nv) :
    (facesAtF L (φ v)).Perm
      ((P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ) ++
       (unplacedFaces P φ L).filter fun F => F.contains (φ v)) := by
  have hp := (perm_L_finals_unplaced hUniq hemb).filter (fun F => F.contains (φ v))
  rw [List.filter_append] at hp
  refine hp.trans (List.Perm.append_right _ ?_)
  have hmf : (P.finals.map (faceOfFinal P L φ)).filter (fun F => F.contains (φ v)) =
      (P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ) := by
    rw [List.filter_map]; congr 1
    have hcongr : ∀ (l : List (List ℕ)), (∀ f ∈ l, f ∈ P.finals) →
        l.filter (fun x => (faceOfFinal P L φ x).contains (φ v)) =
        l.filter (fun f => decide (v ∈ f)) := by
      intro l hl; induction l with
      | nil => rfl
      | cons a rest ih =>
        have ha := hl a List.mem_cons_self
        have heq : (faceOfFinal P L φ a).contains (φ v) = decide (v ∈ a) := by
          apply Bool.eq_iff_iff.mpr
          simp [mem_faceOfFinal_iff hemb ha hv]
        simp only [List.filter_cons, heq, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    exact hcongr P.finals (fun _ h => h)
  rw [hmf]

private theorem vCountHoles_le_unplaced {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht10 : tame10F L) {maxFace : ℕ} (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) {v : ℕ} (hv : v < P.nv) :
    vCountHoles P v ≤ ((unplacedFaces P φ L).filter fun F => F.contains (φ v)).length ∧
    (vCountHoles P v = 0 → ((unplacedFaces P φ L).filter fun F => F.contains (φ v)) = []) := by
  obtain ⟨H_faces, hlen, hperm, hcov, hown⟩ := hole_partition_of_embeds hUniq hGN hRest ht10 hmaxF hemb
  rw [vCountHoles, vCountHolesAux_eq, Nat.zero_add]
  have hpf := (hperm.filter (fun F => F.contains (φ v))).length_eq
  rw [hpf]
  constructor
  · -- For each `j` with `v ∈ P.holes[j]`, `H_faces[j].filter (·.contains (φ v))` is nonempty!
    have hzip : ∀ (hs : List (List ℕ)) (H : List (List (List ℕ))),
        H.length = hs.length →
        (∀ (j : ℕ) (hj : j < hs.length) (hj' : j < H.length), v ∈ hs[j]'hj → ∃ F ∈ H[j]'hj', φ v ∈ F) →
        (hs.filter fun h => decide (v ∈ h)).length ≤ (H.flatten.filter fun F => F.contains (φ v)).length := by
      intro hs; induction hs with
      | nil => intro H hH _; cases H <;> simp at hH ⊢
      | cons h0 rest ih =>
        intro H hH hcov'
        cases H with
        | nil => simp at hH
        | cons H0 Hrest =>
          simp only [List.flatten_cons, List.filter_append, List.length_append, List.filter_cons]
          have hih := ih Hrest (by simpa using hH) (fun j hj hj' hvj => hcov' (j + 1) (by simpa using hj) (by simpa using hj') hvj)
          by_cases hv0 : v ∈ h0
          · simp only [hv0, decide_true, ↓reduceIte, List.length_cons]
            obtain ⟨F, hFH0, hFv⟩ := hcov' 0 (by simp) (by simp) hv0
            have hpos : 1 ≤ (H0.filter fun F => F.contains (φ v)).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hFH0, by simp [hFv]⟩)
            omega
          · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    exact hzip P.holes H_faces hlen (fun j hj hj' hvj => hcov j hj hj' v hvj)
  · intro h0
    refine List.eq_nil_iff_forall_not_mem.mpr fun F hF => ?_
    obtain ⟨hFu, hFv_b⟩ := List.mem_filter.mp hF
    have hFv : φ v ∈ F := by simpa using hFv_b
    obtain ⟨L_j, hLj, hFLj⟩ := List.mem_flatten.mp (hperm.subset hFu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hLj
    have hj_P : j < P.holes.length := by omega
    have hv_in : v ∈ P.holes[j]'hj_P := hown j hj_P hj F hFLj v hv hFv
    have hmem_filt : P.holes[j]'hj_P ∈ P.holes.filter (fun h => decide (v ∈ h)) :=
      List.mem_filter.mpr ⟨List.getElem_mem hj_P, decide_eq_true hv_in⟩
    have hpos : 0 < (P.holes.filter (fun h => decide (v ∈ h))).length := List.length_pos_of_mem hmem_filt
    omega

private theorem minVWeightTQFast_eq_Q :
    ∀ t ∈ List.range 8, ∀ q ∈ List.range 8, ∀ h0 ∈ List.range 7,
      t + q + (h0 + 1) ≤ 7 →
      minVWeightTQFast q (t + q + (h0 + 1)) =
        minVWeightTQ_Q t (t + q + (h0 + 1)) (8 - (t + q)) q squanderTarget := by
  decide +kernel

private theorem minVertexWeight_le_facesAt
    {maxFace : ℕ} (hmax4 : maxFace ≤ 4) {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL) (hRest : StaticIsRestricted (HL L hL))
    (ht : tameTightS7_fgraph L) (hmaxF : ∀ F ∈ L, F.length ≤ maxFace)
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {w : List ℕ → ℕ} (hadm : admissibleS7F w L) (hw_lt : (L.map w).sum < squanderTarget)
    {v : ℕ} (hv : v < P.nv) :
    let noMoreQuads := Nat.ble squanderTarget (faceSqSum P.finals + 2058)
    minVertexWeight maxFace (vCountFinals P v) (vCountHoles P v) noMoreQuads ≤
      ((facesAtF L (φ v)).map w).sum := by
  dsimp only
  set c := vCountFinals P v
  set hOcc := vCountHoles P v
  set noMoreQuads := Nat.ble squanderTarget (faceSqSum P.finals + 2058)
  have hvv : φ v ∈ vertsF L := mem_vertsF_of_lt_nv hemb hv
  -- Every face in `L` has length 3 or 4
  have hlen34 : ∀ F ∈ L, F.length = 3 ∨ F.length = 4 := fun F hFL => by
    have h9 := ht.1 F hFL; have hm := hmaxF F hFL; omega
  have hex0 : exceptF L (φ v) = 0 := by
    unfold exceptF
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro F hF
    have hFL : F ∈ L := (List.mem_filter.mp hF).1
    have hm := hmaxF F hFL
    cases hb : Nat.ble 5 F.length
    · simp
    · exact absurd (Nat.ble_eq.mp hb) (by omega)
  have hadm2 : squanderVertex (triF L (φ v)) (quadF L (φ v)) ≤ ((facesAtF L (φ v)).map w).sum :=
    hadm.2.1 (φ v) hvv hex0
  have hdeg_eq : degF L (φ v) = triF L (φ v) + quadF L (φ v) := by
    unfold degF triF quadF
    have hpart : ∀ (l : List (List ℕ)), (∀ F ∈ l, F.length = 3 ∨ F.length = 4) →
        l.length = (l.filter fun f => Nat.beq f.length 3).length +
                   (l.filter fun f => Nat.beq f.length 4).length := by
      intro l hl; induction l with
      | nil => simp
      | cons F rest ih =>
        have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        rcases hl F List.mem_cons_self with h3 | h4
        · simp [h3]; omega
        · simp [h4]; omega
    exact hpart (facesAtF L (φ v)) (fun F hF => hlen34 F (List.mem_filter.mp hF).1)
  have hdeg3 : 3 ≤ triF L (φ v) + quadF L (φ v) := hdeg_eq ▸ ht.2.2.1 (φ v) hvv
  have hdeg7 : triF L (φ v) + quadF L (φ v) ≤ 7 := hdeg_eq ▸ ht.2.2.2.1 (φ v) hvv
  -- Relate `c = vCountFinals P v` to `triF`, `quadF`, and `unplaced`
  have hc_eq : c = ⟨(P.finals.filter fun f => decide (v ∈ f ∧ f.length = 3)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 4)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 5)).length,
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = 6)).length⟩ := by
    simpa [c, vCountFinals] using vCountFinalsAux_eq v P.finals 0 0 0 0
  have hcr5 : c.r5 = 0 := by
    rw [hc_eq]; simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro f hf hdec
    have h5 : f.length = 5 := (of_decide_eq_true hdec).2
    have hFL := (faceOfFinal_spec hemb hf).1
    have hl := length_faceOfFinal hemb hf
    have hm := hmaxF _ hFL; omega
  have hcr6 : c.r6 = 0 := by
    rw [hc_eq]; simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro f hf hdec
    have h6 : f.length = 6 := (of_decide_eq_true hdec).2
    have hFL := (faceOfFinal_spec hemb hf).1
    have hl := length_faceOfFinal hemb hf
    have hm := hmaxF _ hFL; omega
  have hsplit := facesAtF_perm_split hUniq hemb hv
  -- Helper: filtering `P.finals` by `v ∈ f ∧ f.length = k` matches mapped placed faces of length `k`
  have hfilt_k : ∀ (k : ℕ),
      (((P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ)).filter fun F => Nat.beq F.length k).length =
      (P.finals.filter fun f => decide (v ∈ f ∧ f.length = k)).length := by
    intro k
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    have hcongr : ∀ (l : List (List ℕ)), (∀ f ∈ l, f ∈ P.finals) →
        l.filter (fun a => ((fun F => Nat.beq F.length k) ∘ faceOfFinal P L φ) a && decide (v ∈ a)) =
        l.filter (fun f => decide (v ∈ f ∧ f.length = k)) := by
      intro l hl; induction l with
      | nil => rfl
      | cons a rest ih =>
        have ha := hl a List.mem_cons_self
        have heq : (((fun F => Nat.beq F.length k) ∘ faceOfFinal P L φ) a && decide (v ∈ a)) = decide (v ∈ a ∧ a.length = k) := by
          apply Bool.eq_iff_iff.mpr; simp [length_faceOfFinal hemb ha, Nat.beq_eq, and_comm]
        simp only [List.filter_cons, heq, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    exact hcongr P.finals (fun _ h => h)
  set U := (unplacedFaces P φ L).filter fun F => F.contains (φ v)
  have htri_eq : triF L (φ v) = c.t + (U.filter fun F => Nat.beq F.length 3).length := by
    unfold triF
    rw [(hsplit.filter _).length_eq, List.filter_append, List.length_append, hfilt_k 3, hc_eq]
  have hquad_eq : quadF L (φ v) = c.q + (U.filter fun F => Nat.beq F.length 4).length := by
    unfold quadF
    rw [(hsplit.filter _).length_eq, List.filter_append, List.length_append, hfilt_k 4, hc_eq]
  have hU_len : U.length = (U.filter fun F => Nat.beq F.length 3).length +
      (U.filter fun F => Nat.beq F.length 4).length := by
    have hpart : ∀ (l : List (List ℕ)), (∀ F ∈ l, F.length = 3 ∨ F.length = 4) →
        l.length = (l.filter fun f => Nat.beq f.length 3).length +
                   (l.filter fun f => Nat.beq f.length 4).length := by
      intro l hl; induction l with
      | nil => simp
      | cons F rest ih =>
        have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        rcases hl F List.mem_cons_self with h3 | h4
        · simp [h3]; omega
        · simp [h4]; omega
    exact hpart U (fun F hF => hlen34 F (mem_unplacedFaces_iff.mp (List.mem_filter.mp hF).1).1)
  obtain ⟨hh_le, hh_zero⟩ := vCountHoles_le_unplaced hUniq hGN hRest ht.2.1 hmaxF hemb hv
  have hh_le_U : hOcc ≤ U.length := hh_le
  -- Now evaluate `minVertexWeight`
  refine le_trans ?_ hadm2
  rw [← squanderVertexFast_eq]
  unfold minVertexWeight
  dsimp only
  have hdeg0_le : c.t + c.q + c.r5 + c.r6 + hOcc ≤ 7 := by omega
  have hnot_gt7 : Nat.blt 7 (c.t + c.q + c.r5 + c.r6 + hOcc) = false := by
    cases hb : Nat.blt 7 _; rfl; exact absurd (Nat.blt_eq.mp hb) (by omega)
  rw [if_neg (by rw [hnot_gt7]; simp)]
  by_cases hh0 : hOcc = 0
  · rw [if_pos (Nat.beq_eq.mpr hh0)]
    have hUnil : U = [] := hh_zero hh0
    have ht_eq : triF L (φ v) = c.t := by rw [htri_eq, hUnil]; simp
    have hq_eq : quadF L (φ v) = c.q := by rw [hquad_eq, hUnil]; simp
    rw [hcr5, hcr6, ht_eq, hq_eq]; rfl
  · have hhb : Nat.beq hOcc 0 = false := by cases hb : Nat.beq hOcc 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hh0
    rw [if_neg (by rw [hhb]; simp)]
    have hcond4 : (Nat.ble maxFace 4 && Nat.beq c.r5 0 && Nat.beq c.r6 0) = true := by
      simp [Nat.ble_eq, hmax4, hcr5, hcr6]
    rw [if_pos hcond4]
    simp only [hcr5, hcr6, Nat.add_zero]
    cases hh : hOcc with
    | zero => exact absurd hh hh0
    | succ h0 =>
      rw [minVWeightTQFast_eq_Q c.t (List.mem_range.mpr (by omega))
        c.q (List.mem_range.mpr (by omega)) h0 (List.mem_range.mpr (by omega)) (by omega)]
      exact minVWeightTQ_Q_le c.t (c.t + c.q + (h0 + 1)) (8 - (c.t + c.q))
        c.q squanderTarget (triF L (φ v)) (quadF L (φ v))
        (by omega) (by omega) (by omega) hdeg3 hdeg7 (by omega)

/-! ## §4 Soundness of All 5 Pruners & `effSplitMaxFace` Step -/

private theorem placedFaceSq_eq {P : PeelState} {L : fgraph ℕ} {hL : GoodList L}
    {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) (hmax4 : ∀ F ∈ L, F.length ≤ 4) (ht9 : tame9aF L)
    {v : ℕ} :
    placedFaceSq (vCountFinals P v) =
      ((P.finals.filter fun f => decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
  have haux : ∀ (fs : List (List ℕ)), (∀ f ∈ fs, f.length = 3 ∨ f.length = 4) →
      placedFaceSq (vCountFinalsAux v fs 0 0 0 0) =
        ((fs.filter fun f => decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
    intro fs hfs
    rw [vCountFinalsAux_eq]; simp only [Nat.zero_add, placedFaceSq]
    have h5 : (fs.filter fun f => decide (v ∈ f ∧ f.length = 5)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro f hf h; rcases hfs f hf with h3 | h4 <;> have := (of_decide_eq_true h).2 <;> omega
    have h6 : (fs.filter fun f => decide (v ∈ f ∧ f.length = 6)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro f hf h; rcases hfs f hf with h3 | h4 <;> have := (of_decide_eq_true h).2 <;> omega
    rw [h5, h6]; simp only [Nat.mul_zero, Nat.add_zero]
    clear h5 h6
    have hsq3 : squanderFace 3 = 0 := rfl
    have hsq4 : squanderFace 4 = 2058 := rfl
    induction fs with
    | nil => simp
    | cons f rest ih =>
      have hih := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
      rcases hfs f List.mem_cons_self with h3 | h4
      · by_cases hv : v ∈ f
        · have hd1 : decide (v ∈ f ∧ f.length = 4) = false := by simp [h3]
          have hd2 : decide (v ∈ f) = true := decide_eq_true hv
          rw [List.filter_cons, List.filter_cons, hd1, hd2]
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, h3, hsq3, Nat.zero_add]
          exact hih
        · have hd1 : decide (v ∈ f ∧ f.length = 4) = false := by simp [hv]
          have hd2 : decide (v ∈ f) = false := decide_eq_false hv
          rw [List.filter_cons, List.filter_cons, hd1, hd2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hih
      · by_cases hv : v ∈ f
        · have hd1 : decide (v ∈ f ∧ f.length = 4) = true := decide_eq_true ⟨hv, h4⟩
          have hd2 : decide (v ∈ f) = true := decide_eq_true hv
          rw [List.filter_cons, List.filter_cons, hd1, hd2]
          simp only [↓reduceIte, List.length_cons, List.map_cons, List.sum_cons, h4, hsq4]
          omega
        · have hd1 : decide (v ∈ f ∧ f.length = 4) = false := by simp [hv]
          have hd2 : decide (v ∈ f) = false := decide_eq_false hv
          rw [List.filter_cons, List.filter_cons, hd1, hd2]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hih
  exact haux P.finals fun f hf => by
    have hFL := (faceOfFinal_spec hemb hf).1
    have hl := length_faceOfFinal hemb hf
    have h9 := ht9 _ hFL; have hm := hmax4 _ hFL; omega

theorem pruneSingleV_sound {maxFace : ℕ} (hmax4 : maxFace ≤ 4) {P : PeelState} {v : ℕ}
    (hpr : pruneSingleV maxFace P v = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  unfold pruneSingleV at hpr
  by_cases hv : P.nv ≤ v
  · rw [if_pos (Nat.ble_eq.mpr hv)] at hpr; exact Bool.noConfusion hpr
  · have hvb : Nat.ble P.nv v = false := by cases hb : Nat.ble P.nv v; rfl; exact absurd (Nat.ble_eq.mp hb) hv
    rw [if_neg (by rw [hvb]; simp)] at hpr
    rw [singleVScanFinals_eq] at hpr
    dsimp only at hpr
    have hble := Nat.ble_eq.mp hpr
    obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
    have hminW := minVertexWeight_le_facesAt hmax4 hUniq hGN hRest ht hmaxF hemb hadm hw_lt (by omega : v < P.nv)
    -- Split `P.finals` into faces containing `v` and faces not containing `v`
    have hP_part := list_perm_filter_partition (fun f => decide (v ∈ f)) P.finals
    have hfsq_split : faceSqSum P.finals =
        placedFaceSq (vCountFinals P v) +
        ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
      rw [faceSqSum_eq, (hP_part.map _).sum_eq, List.map_append, List.sum_append]
      rw [placedFaceSq_eq hemb (fun F hF => le_trans (hmaxF F hF) hmax4) ht.1]
    have hnotv_le : ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => squanderFace f.length).sum ≤
        ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => w (faceOfFinal P L φ f)).sum := by
      refine list_sum_map_le _ _ _ fun f hf => ?_
      have hfP : f ∈ P.finals := (List.mem_filter.mp hf).1
      rw [← length_faceOfFinal hemb hfP]
      exact hadm.1 _ (faceOfFinal_spec hemb hfP).1
    have hsum_L : ((facesAtF L (φ v)).map w).sum +
        ((P.finals.filter fun f => !decide (v ∈ f)).map fun f => w (faceOfFinal P L φ f)).sum ≤ (L.map w).sum := by
      have hpL := (perm_L_finals_unplaced hUniq hemb).map w
      have hpF := ((hP_part.map (faceOfFinal P L φ)).map w).sum_eq
      have hpAt := (facesAtF_perm_split hUniq hemb (by omega : v < P.nv)).map w
      have hpU := (list_perm_filter_partition (fun F => F.contains (φ v)) (unplacedFaces P φ L)).map w
      rw [hpL.sum_eq, List.map_append, List.sum_append, hpF, List.map_append, List.map_append, List.sum_append,
          hpU.sum_eq, List.map_append, List.sum_append, hpAt.sum_eq, List.map_append, List.sum_append]
      simp only [List.map_map, Function.comp_def]; omega
    have hfsq_eq : faceSqSumAux P.finals 0 = faceSqSum P.finals := rfl
    have hvcf_eq : vCountFinalsAux v P.finals 0 0 0 0 = vCountFinals P v := rfl
    rw [hfsq_eq, hvcf_eq] at hble
    omega

theorem prunePairV_sound {maxFace : ℕ} (hmax4 : maxFace ≤ 4) {P : PeelState} {u v : ℕ}
    (hpr : prunePairV maxFace P u v = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  unfold prunePairV at hpr
  by_cases hbad : (Nat.ble P.nv u || Nat.ble P.nv v || Nat.beq u v) = true
  · rw [if_pos hbad] at hpr; exact Bool.noConfusion hpr
  · rw [if_neg hbad] at hpr
    have hu_lt : u < P.nv := by
      by_contra h; apply hbad; simp [Nat.ble_eq.mpr (Nat.le_of_not_lt h)]
    have hv_lt : v < P.nv := by
      by_contra h; apply hbad; simp [Nat.ble_eq.mpr (Nat.le_of_not_lt h)]
    cases hH : pairVScanHoles u v P.holes 0 0 with
    | none => rw [hH] at hpr; exact Bool.noConfusion hpr
    | some pH =>
      rw [hH] at hpr
      cases hF : pairVScanFinals u v P.finals 0 0 0 0 0 0 0 0 0 with
      | none => rw [hF] at hpr; exact Bool.noConfusion hpr
      | some pF =>
        rw [hF] at hpr
        obtain ⟨hH_disj, rfl⟩ := pairVScanHoles_eq hH
        obtain ⟨hF_disj, rfl⟩ := pairVScanFinals_eq hF
        dsimp only at hpr
        have hble := Nat.ble_eq.mp hpr
        obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
        have hwu := minVertexWeight_le_facesAt hmax4 hUniq hGN hRest ht hmaxF hemb hadm hw_lt hu_lt
        have hwv := minVertexWeight_le_facesAt hmax4 hUniq hGN hRest ht hmaxF hemb hadm hw_lt hv_lt
        -- Unplaced faces containing `φ u` and `φ v` are disjoint (via `hole_partition_of_embeds`)!
        obtain ⟨H_faces, hlen, hperm, _, hown⟩ := hole_partition_of_embeds hUniq hGN hRest ht.2.1 hmaxF hemb
        have hU_disj : ∀ F ∈ unplacedFaces P φ L, ¬(φ u ∈ F ∧ φ v ∈ F) := by
          intro F hFu ⟨hFu1, hFv1⟩
          obtain ⟨Lj, hLj, hFLj⟩ := List.mem_flatten.mp (hperm.subset hFu)
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hLj
          have hjP : j < P.holes.length := by omega
          exact hH_disj _ (List.getElem_mem hjP) ⟨hown j hjP hj F hFLj u hu_lt hFu1, hown j hjP hj F hFLj v hv_lt hFv1⟩
        -- Disjoint sum on `unplacedFaces P φ L`
        have hsum_U : (((unplacedFaces P φ L).filter fun F => F.contains (φ u)).map w).sum +
            (((unplacedFaces P φ L).filter fun F => F.contains (φ v)).map w).sum ≤
            ((unplacedFaces P φ L).map w).sum := by
          have haux : ∀ (l : List (List ℕ)), (∀ F ∈ l, ¬(φ u ∈ F ∧ φ v ∈ F)) →
              ((l.filter fun F => F.contains (φ u)).map w).sum +
              ((l.filter fun F => F.contains (φ v)).map w).sum ≤ (l.map w).sum := by
            intro l hl; induction l with
            | nil => simp
            | cons F rest ih =>
              have hih := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              by_cases huF : φ u ∈ F
              · have hvF : φ v ∉ F := fun hvF => hl F List.mem_cons_self ⟨huF, hvF⟩
                have hcu : F.contains (φ u) = true := List.contains_iff_mem.mpr huF
                have hcv : F.contains (φ v) = false := by cases hb : F.contains (φ v); rfl; exact absurd (List.contains_iff_mem.mp hb) hvF
                simp only [List.filter_cons, List.map_cons, List.sum_cons, hcu, hcv, ↓reduceIte, Bool.false_eq_true]; omega
              · have hcu : F.contains (φ u) = false := by cases hb : F.contains (φ u); rfl; exact absurd (List.contains_iff_mem.mp hb) huF
                by_cases hvF : φ v ∈ F
                · have hcv : F.contains (φ v) = true := List.contains_iff_mem.mpr hvF
                  simp only [List.filter_cons, List.map_cons, List.sum_cons, hcu, hcv, ↓reduceIte, Bool.false_eq_true]; omega
                · have hcv : F.contains (φ v) = false := by cases hb : F.contains (φ v); rfl; exact absurd (List.contains_iff_mem.mp hb) hvF
                  simp only [List.filter_cons, List.map_cons, List.sum_cons, hcu, hcv, Bool.false_eq_true, ↓reduceIte]; omega
          exact haux (unplacedFaces P φ L) hU_disj
        -- Disjoint sum on `P.finals`
        have hsum_P : faceSqSum P.finals +
            (((P.finals.filter fun f => decide (u ∈ f)).map (faceOfFinal P L φ)).map w).sum +
            (((P.finals.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ)).map w).sum ≤
            (P.finals.map fun f => w (faceOfFinal P L φ f)).sum +
              placedFaceSq (vCountFinals P u) + placedFaceSq (vCountFinals P v) := by
          rw [faceSqSum_eq, placedFaceSq_eq hemb (fun F hF => le_trans (hmaxF F hF) hmax4) ht.1,
              placedFaceSq_eq hemb (fun F hF => le_trans (hmaxF F hF) hmax4) ht.1]
          have haux : ∀ (fs : List (List ℕ)), (∀ f ∈ fs, f ∈ P.finals) → (∀ f ∈ fs, ¬(u ∈ f ∧ v ∈ f)) →
              (fs.map fun f => squanderFace f.length).sum +
              (((fs.filter fun f => decide (u ∈ f)).map (faceOfFinal P L φ)).map w).sum +
              (((fs.filter fun f => decide (v ∈ f)).map (faceOfFinal P L φ)).map w).sum ≤
              (fs.map fun f => w (faceOfFinal P L φ f)).sum +
              ((fs.filter fun f => decide (u ∈ f)).map fun f => squanderFace f.length).sum +
              ((fs.filter fun f => decide (v ∈ f)).map fun f => squanderFace f.length).sum := by
            intro fs hfs hd; induction fs with
            | nil => simp
            | cons f rest ih =>
              have hfP := hfs f List.mem_cons_self
              have hih := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx))
              have hsq_le : squanderFace f.length ≤ w (faceOfFinal P L φ f) := by
                rw [← length_faceOfFinal hemb hfP]; exact hadm.1 _ (faceOfFinal_spec hemb hfP).1
              by_cases huf : u ∈ f
              · have hvf : v ∉ f := fun hvf => hd f List.mem_cons_self ⟨huf, hvf⟩
                simp only [List.filter_cons, List.map_cons, List.sum_cons, huf, hvf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
              · by_cases hvf : v ∈ f
                · simp only [List.filter_cons, List.map_cons, List.sum_cons, huf, hvf, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
                · simp only [List.filter_cons, List.map_cons, List.sum_cons, huf, hvf, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
          exact haux P.finals (fun _ h => h) hF_disj
        -- Combine placed + unplaced!
        have hpL := ((perm_L_finals_unplaced hUniq hemb).map w).sum_eq
        rw [List.map_append, List.sum_append, List.map_map] at hpL
        have hpu := ((facesAtF_perm_split hUniq hemb hu_lt).map w).sum_eq
        rw [List.map_append, List.sum_append] at hpu
        have hpv := ((facesAtF_perm_split hUniq hemb hv_lt).map w).sum_eq
        rw [List.map_append, List.sum_append] at hpv
        have hfsq_eq : faceSqSumAux P.finals 0 = faceSqSum P.finals := rfl
        have hcu_eq : vCountFinalsAux u P.finals 0 0 0 0 = vCountFinals P u := rfl
        have hcv_eq : vCountFinalsAux v P.finals 0 0 0 0 = vCountFinals P v := rfl
        have hhu_eq : vCountHolesAux u P.holes 0 = vCountHoles P u := rfl
        have hhv_eq : vCountHolesAux v P.holes 0 = vCountHoles P v := rfl
        rw [hfsq_eq, hcu_eq, hcv_eq, hhu_eq, hhv_eq] at hble
        simp only [Function.comp_def] at hpL
        omega

private theorem dualSumOnList_eq (l : List ℕ) (duals : List (ℕ × ℕ)) (acc : ℕ) :
    dualSumOnList l duals acc = acc + (duals.map fun p => if p.1 ∈ l then p.2 else 0).sum := by
  induction duals generalizing acc with
  | nil => simp [dualSumOnList]
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    unfold dualSumOnList
    by_cases hv : v ∈ l
    · rw [if_pos ((natContains_eq v l).mpr hv), ih]; simp [hv]; omega
    · have hf : natContains v l = false := by
        cases hb : natContains v l; rfl; exact absurd ((natContains_eq v l).mp hb) hv
      rw [if_neg (by rw [hf]; simp), ih]; simp [hv]

private theorem dualSumOnList_mono {l₁ l₂ : List ℕ} (hsub : ∀ x ∈ l₁, x ∈ l₂) (duals : List (ℕ × ℕ)) :
    dualSumOnList l₁ duals 0 ≤ dualSumOnList l₂ duals 0 := by
  rw [dualSumOnList_eq, dualSumOnList_eq, Nat.zero_add, Nat.zero_add]
  refine list_sum_map_le duals _ _ fun p _ => ?_
  by_cases h1 : p.1 ∈ l₁
  · rw [if_pos h1, if_pos (hsub p.1 h1)]
  · rw [if_neg h1]; exact Nat.zero_le _

private theorem sumDualRhs_sound {maxFace : ℕ} {P : PeelState} {noMoreQuads : Bool}
    {duals : List (ℕ × ℕ)} {acc res : ℕ}
    (h : sumDualRhs maxFace P noMoreQuads duals acc = some res) :
    (∀ p ∈ duals, p.1 < P.nv) ∧
    res = acc + (duals.map fun p => p.2 * minVertexWeight maxFace (vCountFinals P p.1) (vCountHoles P p.1) noMoreQuads).sum := by
  induction duals generalizing acc with
  | nil =>
    simp only [sumDualRhs, Option.some.injEq] at h
    exact ⟨fun _ hp => absurd hp (List.not_mem_nil), by simp [h]⟩
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    simp only [sumDualRhs] at h
    by_cases hv : P.nv ≤ v
    · rw [if_pos (Nat.ble_eq.mpr hv)] at h; cases h
    · have hvb : Nat.ble P.nv v = false := by cases hb : Nat.ble P.nv v; rfl; exact absurd (Nat.ble_eq.mp hb) hv
      rw [if_neg (by rw [hvb]; simp)] at h
      obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun q hq => ?_, by simp only [List.map_cons, List.sum_cons, hres]; omega⟩
      rcases List.mem_cons.mp hq with rfl | hqr
      · omega
      · exact hr q hqr

private theorem checkFinalsDual_sound {D : ℕ} {duals : List (ℕ × ℕ)} {fs : List (List ℕ)} {acc res : ℕ}
    (h : checkFinalsDual D duals fs acc = some res) :
    (∀ f ∈ fs, dualSumOnList f duals 0 ≤ D) ∧
    res = acc + (fs.map fun f => (D - dualSumOnList f duals 0) * squanderFace f.length).sum := by
  induction fs generalizing acc with
  | nil =>
    simp only [checkFinalsDual, Option.some.injEq] at h
    exact ⟨fun _ hf => absurd hf (List.not_mem_nil), by simp [h]⟩
  | cons f rest ih =>
    simp only [checkFinalsDual] at h
    by_cases hgt : D < dualSumOnList f duals 0
    · rw [if_pos (Nat.blt_eq.mpr hgt)] at h; cases h
    · have hbf : Nat.blt D (dualSumOnList f duals 0) = false := by
        cases hb : Nat.blt D _; rfl; exact absurd (Nat.blt_eq.mp hb) hgt
      rw [if_neg (by rw [hbf]; simp)] at h
      obtain ⟨hr, hres⟩ := ih h
      refine ⟨fun g hg => ?_, ?_⟩
      · rcases List.mem_cons.mp hg with rfl | hgr
        · omega
        · exact hr g hgr
      · simp only [List.map_cons, List.sum_cons, hres, listLenAux_eq, Nat.zero_add, squanderFaceFast_eq]; omega

private theorem checkHolesDual_sound {D : ℕ} {duals : List (ℕ × ℕ)} {hs : List (List ℕ)}
    (h : checkHolesDual D duals hs = true) :
    ∀ hc ∈ hs, dualSumOnList hc duals 0 ≤ D := by
  induction hs with
  | nil => intro _ hx; cases hx
  | cons hc rest ih =>
    simp only [checkHolesDual] at h
    by_cases hgt : D < dualSumOnList hc duals 0
    · rw [if_pos (Nat.blt_eq.mpr hgt)] at h; exact Bool.noConfusion h
    · have hbf : Nat.blt D (dualSumOnList hc duals 0) = false := by
        cases hb : Nat.blt D _; rfl; exact absurd (Nat.blt_eq.mp hb) hgt
      rw [if_neg (by rw [hbf]; simp)] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxr
      · omega
      · exact ih h x hxr

private theorem sum_duals_swap (duals : List (ℕ × ℕ)) (L : List (List ℕ)) (φ : ℕ → ℕ) (w : List ℕ → ℕ) :
    (duals.map fun p => p.2 * ((facesAtF L (φ p.1)).map w).sum).sum =
    (L.map fun F => (duals.map fun p => if φ p.1 ∈ F then p.2 else 0).sum * w F).sum := by
  induction duals with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨v, y⟩
    simp only [List.map_cons, List.sum_cons, ih]
    have hsingle : y * ((facesAtF L (φ v)).map w).sum =
        (L.map fun F => (if φ v ∈ F then y else 0) * w F).sum := by
      clear ih
      unfold facesAtF
      induction L with
      | nil => simp
      | cons F tl ihtl =>
        by_cases hFv : φ v ∈ F
        · have hcf : F.contains (φ v) = true := List.contains_iff_mem.mpr hFv
          simp only [List.filter_cons, List.map_cons, List.sum_cons, hcf, hFv, ↓reduceIte, Nat.mul_add, ihtl]
        · have hcf : F.contains (φ v) = false := by cases hb : F.contains (φ v); rfl; exact absurd (List.contains_iff_mem.mp hb) hFv
          simp only [List.filter_cons, List.map_cons, List.sum_cons, hcf, hFv, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, ihtl]
    rw [hsingle]
    clear ih hsingle
    induction L with
    | nil => simp
    | cons F tl ihtl =>
      simp only [List.map_cons, List.sum_cons, ← ihtl]
      rw [Nat.add_mul]; omega

theorem pruneFarkas_sound {maxFace : ℕ} (hmax4 : maxFace ≤ 4) {P : PeelState}
    {D : ℕ} {duals : List (ℕ × ℕ)} (hpr : pruneFarkas maxFace P D duals = true)
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ) : False := by
  unfold pruneFarkas at hpr
  dsimp only at hpr
  by_cases hD0 : D = 0
  · rw [if_pos (Nat.beq_eq.mpr hD0)] at hpr; exact Bool.noConfusion hpr
  · have hDb : Nat.beq D 0 = false := by cases hb : Nat.beq D 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hD0
    rw [if_neg (by rw [hDb]; simp)] at hpr
    cases hR0 : sumDualRhs maxFace P (Nat.ble squanderTarget (faceSqSum P.finals + 2058)) duals 0 with
    | none => rw [hR0] at hpr; exact Bool.noConfusion hpr
    | some rhs0 =>
      rw [hR0] at hpr; dsimp only at hpr
      cases hFD : checkFinalsDual D duals P.finals rhs0 with
      | none => rw [hFD] at hpr; exact Bool.noConfusion hpr
      | some rhs =>
        rw [hFD] at hpr; dsimp only at hpr
        cases hHD : checkHolesDual D duals P.holes with
        | false => rw [hHD] at hpr; exact Bool.noConfusion hpr
        | true =>
          rw [hHD] at hpr; simp only [↓reduceIte] at hpr
          have hble := Nat.ble_eq.mp hpr
          obtain ⟨hduals_lt, hrhs0⟩ := sumDualRhs_sound hR0
          obtain ⟨hfin_leD, hrhs⟩ := checkFinalsDual_sound hFD
          have hhol_leD := checkHolesDual_sound hHD
          obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
          -- 1. `rhs0 ≤ ∑_{(v,y)} y * ∑_{F ∈ facesAtF L (φ v)} w F = ∑_{F ∈ L} cs(F) * w F`
          have hrhs0_le : rhs0 ≤
              (L.map fun F => (duals.map fun p => if φ p.1 ∈ F then p.2 else 0).sum * w F).sum := by
            rw [hrhs0, Nat.zero_add, ← sum_duals_swap]
            refine list_sum_map_le duals _ _ fun p hp => Nat.mul_le_mul_left p.2 ?_
            exact minVertexWeight_le_facesAt hmax4 hUniq hGN hRest ht hmaxF hemb hadm hw_lt (hduals_lt p hp)
          -- 2. Split `L` into `P.finals.map (faceOfFinal ...)` and `unplacedFaces P φ L`
          have hL_split := (perm_L_finals_unplaced hUniq hemb).map (fun F => (duals.map fun p => if φ p.1 ∈ F then p.2 else 0).sum * w F)
          have hL_Dw := (perm_L_finals_unplaced hUniq hemb).map (fun F => D * w F)
          have hD_sum : D * (L.map w).sum = (L.map fun F => D * w F).sum := by
            have hmul : ∀ l : List (List ℕ), D * (l.map w).sum = (l.map fun F => D * w F).sum := by
              intro l; induction l with
              | nil => simp
              | cons F tl ih => simp [Nat.mul_add, ih]
            exact hmul L
          -- On placed faces: `cs(faceOfFinal f) = dualSumOnList f duals 0` and `(D - cs) * sq(f) + cs * w(F) ≤ D * w(F)`
          have hplaced_le :
              (P.finals.map fun f => (D - dualSumOnList f duals 0) * squanderFace f.length).sum +
              ((P.finals.map (faceOfFinal P L φ)).map fun F => (duals.map fun p => if φ p.1 ∈ F then p.2 else 0).sum * w F).sum ≤
              ((P.finals.map (faceOfFinal P L φ)).map fun F => D * w F).sum := by
            rw [List.map_map, List.map_map]
            have haux : ∀ (fs : List (List ℕ)), (∀ f ∈ fs, f ∈ P.finals) →
                (fs.map fun f => (D - dualSumOnList f duals 0) * squanderFace f.length).sum +
                (fs.map fun f => (duals.map fun p => if φ p.1 ∈ faceOfFinal P L φ f then p.2 else 0).sum * w (faceOfFinal P L φ f)).sum ≤
                (fs.map fun f => D * w (faceOfFinal P L φ f)).sum := by
              intro fs hfs; induction fs with
              | nil => simp
              | cons f rest ih =>
                have hfP := hfs f List.mem_cons_self
                have hih := ih (fun x hx => hfs x (List.mem_cons_of_mem _ hx))
                have hcs_eq : (duals.map fun p => if φ p.1 ∈ faceOfFinal P L φ f then p.2 else 0).sum =
                    dualSumOnList f duals 0 := by
                  rw [dualSumOnList_eq, Nat.zero_add]
                  congr 1; apply List.map_congr_left
                  intro p hp; simp [mem_faceOfFinal_iff hemb hfP (hduals_lt p hp)]
                have hleD := hfin_leD f hfP
                have hsq_le : squanderFace f.length ≤ w (faceOfFinal P L φ f) := by
                  rw [← length_faceOfFinal hemb hfP]; exact hadm.1 _ (faceOfFinal_spec hemb hfP).1
                have h1 : (D - dualSumOnList f duals 0) * squanderFace f.length ≤
                    (D - dualSumOnList f duals 0) * w (faceOfFinal P L φ f) := Nat.mul_le_mul_left _ hsq_le
                have h2 : (D - dualSumOnList f duals 0) * w (faceOfFinal P L φ f) +
                    dualSumOnList f duals 0 * w (faceOfFinal P L φ f) = D * w (faceOfFinal P L φ f) := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel hleD]
                simp only [List.map_cons, List.sum_cons, hcs_eq]; omega
            exact haux P.finals (fun _ h => h)
          -- On unplaced faces: by `hole_partition_of_embeds`, `cs(F) ≤ dualSumOnList P.holes[j] duals 0 ≤ D`!
          obtain ⟨H_faces, hlen, hperm, _, hown⟩ := hole_partition_of_embeds hUniq hGN hRest ht.2.1 hmaxF hemb
          have hunp_le :
              ((unplacedFaces P φ L).map fun F => (duals.map fun p => if φ p.1 ∈ F then p.2 else 0).sum * w F).sum ≤
              ((unplacedFaces P φ L).map fun F => D * w F).sum := by
            refine list_sum_map_le _ _ _ fun F hFu => Nat.mul_le_mul_right (w F) ?_
            obtain ⟨Lj, hLj, hFLj⟩ := List.mem_flatten.mp (hperm.subset hFu)
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hLj
            have hjP : j < P.holes.length := by omega
            refine le_trans ?_ (hhol_leD _ (List.getElem_mem hjP))
            rw [dualSumOnList_eq, Nat.zero_add]
            refine list_sum_map_le duals _ _ fun p hp => ?_
            by_cases hFv : φ p.1 ∈ F
            · rw [if_pos hFv, if_pos (hown j hjP hj F hFLj p.1 (hduals_lt p hp) hFv)]
            · rw [if_neg hFv]; exact Nat.zero_le _
          have hrhs_le_Dw : rhs ≤ D * (L.map w).sum := by
            rw [hrhs, hD_sum, hL_Dw.sum_eq, List.map_append, List.sum_append]
            rw [hL_split.sum_eq, List.map_append, List.sum_append] at hrhs0_le
            omega
          have hlt_Dw : D * (L.map w).sum < squanderTarget * D := by
            rw [Nat.mul_comm squanderTarget D]
            exact Nat.mul_lt_mul_of_pos_left hw_lt (Nat.pos_of_ne_zero hD0)
          omega

/-! ### `effSplitMaxFace` Step Lemma (Handling `noMoreQuads` Reduction `4 → 3`) -/

private def specLen : PeelSpec → ℕ
  | ⟨[], pClose⟩ => pClose
  | ⟨(_, p) :: rest, pClose⟩ => p + 1 + specLen ⟨rest, pClose⟩

private theorem applyContacts_len {C : List ℕ} {cs : List (ℕ × ℕ)} {lastCi nextV : ℕ}
    {faceAcc : List ℕ} {holesAcc : List (List ℕ)} :
    (applyContacts C cs lastCi nextV faceAcc holesAcc).2.2.1.length =
      faceAcc.length + (cs.map fun c => c.2 + 1).sum := by
  induction cs generalizing lastCi nextV faceAcc holesAcc with
  | nil => simp [applyContacts]
  | cons hd tl ih =>
    rcases hd with ⟨nextCi, p⟩
    simp only [applyContacts, ih, List.length_append, List.length_singleton, freshRange,
      List.length_map, List.length_range, List.map_cons, List.sum_cons]
    omega

private theorem applyPeelSpec_newFace_len (P : PeelState) (holeIdx rot : ℕ) (sp : PeelSpec) :
    ((applyPeelSpec P holeIdx rot sp).finals.head (by simp [applyPeelSpec])).length =
      2 + specLen sp := by
  unfold applyPeelSpec
  simp only [List.head_cons, List.length_append, applyContacts_len, freshRange,
    List.length_map, List.length_range, List.length_cons, List.length_nil]
  have hsp : (sp.contacts.map fun c => c.2 + 1).sum + sp.pClose = specLen sp := by
    rcases sp with ⟨cs, pc⟩
    induction cs with
    | nil => simp [specLen]
    | cons hd tl ih => rcases hd with ⟨_, p⟩; simp [specLen, ← ih]; omega
  omega

private theorem validPeelSpecsAux_shrink {maxFace maxFace' maxVerts : ℕ} {P : PeelState} {C : List ℕ}
    {m fuel fuel' lastCi curLen curFresh : ℕ} {sp : PeelSpec}
    (hsp : sp ∈ validPeelSpecsAux maxFace maxVerts P C m fuel lastCi curLen curFresh)
    (hlen : curLen + specLen sp ≤ maxFace')
    (hfuel : sp.contacts.length < fuel') :
    sp ∈ validPeelSpecsAux maxFace' maxVerts P C m fuel' lastCi curLen curFresh := by
  induction fuel generalizing fuel' lastCi curLen curFresh sp with
  | zero => simp [validPeelSpecsAux] at hsp
  | succ f ih =>
    cases fuel' with
    | zero => omega
    | succ f' =>
      unfold validPeelSpecsAux at hsp ⊢
      dsimp only at hsp ⊢
      rcases List.mem_append.mp hsp with hcl | hco
      · apply List.mem_append_left
        split at hcl
        · rename_i hc1
          by_cases hmp : (if curLen < 3 then 3 - curLen else 0) ≤
              (if maxFace - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace - curLen else maxVerts - (P.nv + curFresh))
          · rw [if_pos hmp] at hcl
            obtain ⟨dp, hdp, hfm⟩ := List.mem_filterMap.mp hcl
            by_cases hnoedge : ((if curLen < 3 then 3 - curLen else 0) + dp == 0 && decide (lastCi + 1 < m) && hasEdge P (C.getD lastCi 0) (C.getD 0 0)) = true
            · rw [if_pos hnoedge] at hfm; cases hfm
            · rw [if_neg hnoedge] at hfm
              cases hfm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
              simp only [specLen] at hlen
              rw [List.mem_range] at hdp
              have hc1' : (decide (curLen ≤ maxFace') && decide (P.nv + curFresh ≤ maxVerts)) = true := by
                simp; omega
              rw [if_pos hc1']
              have hmp' : (if curLen < 3 then 3 - curLen else 0) ≤
                  (if maxFace' - curLen ≤ maxVerts - (P.nv + curFresh) then maxFace' - curLen else maxVerts - (P.nv + curFresh)) := by
                by_cases hlt3 : curLen < 3 <;> by_cases hle1 : maxFace' - curLen ≤ maxVerts - (P.nv + curFresh) <;>
                  by_cases hle2 : maxFace - curLen ≤ maxVerts - (P.nv + curFresh) <;>
                  simp only [hlt3, hle1, hle2, ↓reduceIte] at hdp hlen hmp ⊢ <;> omega
              rw [if_pos hmp']
              refine List.mem_filterMap.mpr ⟨dp, List.mem_range.mpr ?_, ?_⟩
              · by_cases hlt3 : curLen < 3 <;> by_cases hle1 : maxFace' - curLen ≤ maxVerts - (P.nv + curFresh) <;>
                  by_cases hle2 : maxFace - curLen ≤ maxVerts - (P.nv + curFresh) <;>
                  simp only [hlt3, hle1, hle2, ↓reduceIte] at hdp hlen hmp ⊢ <;> omega
              · rw [if_neg hnoedge]
          · rw [if_neg hmp] at hcl; cases hcl
        · cases hcl
      · apply List.mem_append_right
        split at hco
        · rename_i hc2
          obtain ⟨dci, hdci, hco1⟩ := List.mem_flatMap.mp hco
          obtain ⟨p, hp, hco2⟩ := List.mem_flatMap.mp hco1
          split at hco2
          · cases hco2
          · rename_i hnoedge
            obtain ⟨sp', hsp', rfl⟩ := List.mem_map.mp hco2
            rcases sp' with ⟨cs', pc'⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
            simp only [specLen] at hlen
            simp only [List.length_cons] at hfuel
            rw [List.mem_range] at hp
            have hc2' : (decide (curLen + 1 ≤ maxFace') && decide (P.nv + curFresh ≤ maxVerts) && decide (lastCi + 1 < m)) = true := by
              simp; omega
            rw [if_pos hc2']
            refine List.mem_flatMap.mpr ⟨dci, hdci, List.mem_flatMap.mpr ⟨p, List.mem_range.mpr ?_, ?_⟩⟩
            · by_cases hle1 : maxFace' - (curLen + 1) ≤ maxVerts - (P.nv + curFresh) <;>
                by_cases hle2 : maxFace - (curLen + 1) ≤ maxVerts - (P.nv + curFresh) <;>
                simp only [hle1, hle2, ↓reduceIte] at hp ⊢ <;> omega
            · rw [if_neg hnoedge]
              exact List.mem_map.mpr ⟨⟨cs', pc'⟩, ih hsp' (by omega) (by dsimp only; omega), rfl⟩
        · cases hco

theorem staticPeel_step_eff {maxFace : ℕ} (_hmax4 : maxFace ≤ 4) {P : PeelState}
    {L : fgraph ℕ} {hL : GoodList L} (hUniq : AllUniq L) (hGN : GoodListNodesStatic L hL)
    (hRest : StaticIsRestricted (HL L hL)) (ht : tameTightS7_fgraph L)
    (hmaxF : ∀ F ∈ L, F.length ≤ maxFace) {φ : ℕ → ℕ} (hemb : Embeds P L hL φ)
    {holeIdx rot : ℕ} (hidx : holeIdx < P.holes.length) :
    ∃ P' ∈ staticPeelSuccs (effSplitMaxFace maxFace P) 15 P holeIdx rot, ∃ φ', Embeds P' L hL φ' := by
  obtain ⟨P', hP'_mem, φ', hφ_eq, hemb', _⟩ :=
    staticPeel_step hUniq hGN hRest hemb hmaxF (maxV_of_tame10 ht.2.1) hidx rot
  unfold effSplitMaxFace
  by_cases heff : (Nat.ble 4 maxFace && Nat.ble squanderTarget (faceSqSum P.finals + 2058)) = true
  · rw [if_pos heff]
    simp only [Bool.and_eq_true, Nat.ble_eq] at heff
    obtain ⟨w, hadm, hw_lt⟩ := ht.2.2.2.2.2
    -- `P' = applyPeelSpec P holeIdx rot sp` for some `sp ∈ validPeelSpecs maxFace 15 P C`
    unfold staticPeelSuccs at hP'_mem ⊢
    obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hP'_mem
    -- Show the new face `newFace` of `applyPeelSpec P holeIdx rot sp` is unplaced in `P`, so length ≤ 3!
    let P' := applyPeelSpec P holeIdx rot sp
    have hnf_in : P'.finals.head (by simp [P', applyPeelSpec]) ∈ P'.finals := List.head_mem _
    set newFace := P'.finals.head (by simp [P', applyPeelSpec])
    let F₀ := faceOfFinal P' L φ' newFace
    have hF₀_unp : F₀ ∈ unplacedFaces P φ L := by
      refine mem_unplacedFaces_iff.mpr ⟨(faceOfFinal_spec hemb' hnf_in).1, fun f hf hc => ?_⟩
      -- If `F₀` were already placed in `P.finals`, `P'.finals` would duplicate `F₀`, contradicting `finals_map_faceOfFinal_nodup`!
      have hnd := finals_map_faceOfFinal_nodup hUniq hemb'
      have hP'fin : P'.finals = newFace :: P.finals := rfl
      rw [hP'fin, List.map_cons, List.nodup_cons] at hnd
      apply hnd.1
      refine List.mem_map.mpr ⟨f, hf, ?_⟩
      have hmf : f.map φ' = f.map φ := List.map_congr_left fun u hu => hφ_eq u (hemb.finals_verts f hf u hu)
      obtain ⟨hFL1, hc1⟩ := faceOfFinal_spec hemb' (by rw [hP'fin]; exact List.mem_cons_of_mem _ hf)
      obtain ⟨hFL0, _⟩ := faceOfFinal_spec hemb' hnf_in
      rw [hmf] at hc1
      exact cong_eq_of_allUniq hL hUniq hFL1 hFL0 (cong_trans (cong_sym hc1) hc)
    have hF₀_le3 : F₀.length ≤ 3 :=
      unplaced_len_le3_of_noMoreQuads hUniq hemb hadm.1 hw_lt heff.2 hF₀_unp
    have hnf_le3 : newFace.length ≤ 3 := by
      rwa [← length_faceOfFinal hemb' hnf_in]
    have hsp_len : 2 + specLen sp ≤ 3 := by
      rwa [← applyPeelSpec_newFace_len P holeIdx rot sp]
    have hcs_len : sp.contacts.length < 3 := by
      have hge : ∀ (cs : List (ℕ × ℕ)) (pc : ℕ), cs.length ≤ specLen ⟨cs, pc⟩ := by
        intro cs; induction cs with
        | nil => intro _; simp [specLen]
        | cons hd tl ih => intro pc; rcases hd with ⟨_, p⟩; have := ih pc; simp only [specLen, List.length_cons]; omega
      rcases sp with ⟨cs, pc⟩
      have := hge cs pc
      dsimp only; omega
    have hsp3 : sp ∈ validPeelSpecs 3 15 P (rotateList (P.holes.getD holeIdx []) rot) :=
      validPeelSpecsAux_shrink hsp hsp_len hcs_len
    exact ⟨P', List.mem_map.mpr ⟨sp, hsp3, rfl⟩, φ', hemb'⟩
  · rw [if_neg heff]
    exact ⟨P', hP'_mem, φ', hemb'⟩


end TQBase

end Kepler.Graphs.StaticCert
